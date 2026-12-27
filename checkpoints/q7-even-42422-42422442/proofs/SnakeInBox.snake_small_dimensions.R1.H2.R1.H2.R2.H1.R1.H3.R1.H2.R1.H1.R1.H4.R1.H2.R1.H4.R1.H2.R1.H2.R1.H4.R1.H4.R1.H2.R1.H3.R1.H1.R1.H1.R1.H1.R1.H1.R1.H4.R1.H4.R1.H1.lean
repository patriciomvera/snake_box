import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s39051 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711436586065756252) (lf 57349) (lf 57349)) (node (lf 1279072873654468620) (lf 139648916504604) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115941660810297348) (lf 1080950779503951900) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 116012436914256) (lf 843843) (lf 843843))) (node (node (lf 40134926082057) (lf 3440925) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 16107462768) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027415749) (lf 1008900885134966814) (lf 14027415749) (lf 14027415749)) (node (lf 108807751488355205487820840) (lf 10738565132) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43431850270727) (lf 3375445) (lf 43431850270727) (lf 43431850270727)) (node (lf 62125695639569) (lf 1143993478645252112) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101206673) (lf 9371954888128416448552) (lf 15101206673) (lf 15101206673)) (node (lf 69826572574799) (lf 13959954512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 3416479) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 7822131139562495524888) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711950553) (lf 139654620758136) (lf 16711950553) (lf 16711950553)) (node (lf 13724936103172250681444) (lf 127555160834096) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 1597587) (lf 140204578889967) (lf 1597587) (lf 1597587)) (node (lf 8191075032088930599054) (lf 954870333990141982) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 16107044892) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 846753704886501384) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3227943) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727649128457) (lf 1080969471201927232) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970472298791108) (lf 9150449838557864919070) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 136905372803273) (lf 10738581518) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394321764486) (lf 3440993) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 132503030800529) (lf 927836090902626320) (lf 132503030800529) (lf 132503030800529)) (node (lf 102762974726248130400632900) (lf 1144024268058640456) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788341966) (lf 103365099323428) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 954846693886673028) (lf 107213927612432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004373065121946) (lf 927836091439497240) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1810643) (lf 9371954901322555981888) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513108) (lf 1044942878306795588) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453079192) (lf 1116985077504344104) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 1144024264971190300) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 8560027915313891016712) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3277107) (lf 2885804043) (lf 2885804043)) (node (lf 1044931881915957384) (lf 1135030264486920288) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131405532717199) (lf 9298167906335885885470) (lf 131405532717199) (lf 131405532717199)) (node (lf 7181262891) (lf 130851414065166) (lf 7181262891) (lf 7181262891))) (node (node (lf 79724190736521) (lf 3195245) (lf 79724190736521) (lf 79724190736521)) (node (lf 12013838485) (lf 7600923328666862616592) (lf 12013838485) (lf 12013838485)) (node (lf 974871) (lf 113262583201856) (lf 974871) (lf 974871)) (node (lf 13577312605488242360368) (lf 96768163708966) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759285257) (lf 734173610880778264) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523341855) (lf 7379562404179991855128) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 9150593983432754987092) (lf 8389369885) (lf 8389369885)) (node (lf 13872496543863466164280) (lf 127556503011396) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11208302727) (lf 3440913) (lf 11208302727) (lf 11208302727)) (node (lf 125905692598437) (lf 12886237248) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668971721) (lf 1144046255204073500) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 882808890184990728) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887580933094851559428) (lf 3260741) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 7379382255796850196496) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843385361) (lf 138549740404776) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175177963) (lf 792724804620124198) (lf 16175177963) (lf 16175177963))) (node (node (lf 97317584773257) (lf 3424627) (lf 97317584773257) (lf 97317584773257)) (node (lf 7986421799) (lf 711652306021744664) (lf 7986421799) (lf 7986421799)) (node (lf 1777753) (lf 136353267253326) (lf 1777753) (lf 1777753)) (node (lf 1085498367650955440) (lf 1044931877552980016) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 972865490711134344) (lf 107213658325020) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 869299194305052832) (lf 9298113859841822457880) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 12986944728738600517712) (lf 14966390792) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8389615723)))) (node (node (node (node (lf 1106053) (lf 1139548161054703836) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 94568940027934) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490495621) (lf 864783491727163420) (lf 13490495621) (lf 13490495621)) (node (lf 1925349) (lf 1540191) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869319544422404) (lf 3440927) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 16644595832) (lf 57727649128487) (lf 57727649128487)) (node (lf 13624713357) (lf 1144008873956327454) (lf 13624713357) (lf 13624713357)) (node (lf 108807751488355205353373736) (lf 846773496364531724) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9961593089371192508422) (lf 3490133) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1369155862660448272) (lf 9150296708473952649232) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178546321) (lf 13423181896) (lf 132505178546321) (lf 132505178546321)) (node (lf 13503521126143666995278) (lf 1071986464424575084) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 15944596496389) (lf 3383707) (lf 15944596496389) (lf 15944596496389)) (node (lf 12819341483) (lf 9297870665461944008728) (lf 12819341483) (lf 12819341483)) (node (lf 16711884953) (lf 8855337980866691924032) (lf 16711884953) (lf 16711884953)) (node (lf 16712114419) (lf 134152230699056) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 2483101701) (lf 1148555360443547838) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 1135014319085289502) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893165191) (lf 900825483422728220) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 8781289765007005958152) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 3195179) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402149) (lf 1135014321366990912) (lf 128104447402149) (lf 128104447402149)) (node (lf 1062970471896088716) (lf 8855337962174994251806) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 9150666052579048063176) (lf 91268994875406) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 26939175854093) (lf 3539297) (lf 26939175854093) (lf 26939175854093)) (node (lf 1080961228892078224) (lf 1135001673762045968) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 134705007206597) (lf 1080980470345105492) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856946257) (lf 936852087592583204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677910023) (lf 13087408144) (lf 1677910023) (lf 1677910023)) (node (lf 12953559213) (lf 1116987275789402136) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 9372062987713613070400) (lf 1728715) (lf 1728715)) (node (lf 974963) (lf 1071971073140834384) (lf 974963) (lf 974963)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 1409091) (lf 319523) (lf 319523)) (node (lf 99135754527523827993837576) (lf 1135020364117164060) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547813) (lf 747672308692598792) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 3277113) (lf 10403029131) (lf 10403029131)) (node (lf 1342130965958639626) (lf 1117024662070427760) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125297806) (lf 9372026940224896368670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726059) (lf 10738630676) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417992841) (lf 3162479) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443220117) (lf 9298023783451228373008) (lf 16443220117) (lf 16443220117)) (node (lf 1777863) (lf 136352327729216) (lf 1777863) (lf 1777863)) (node (lf 132507192107185) (lf 1098969576328593446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573028832560988180) (lf 94568201084952) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325151) (lf 9298023787849274884120) (lf 17114325151) (lf 17114325151)) (node (lf 1810645) (lf 9372026969911710318676) (lf 1810645) (lf 1810645)) (node (lf 13872496542763149099064) (lf 127557308317776) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13355835527) (lf 3391763) (lf 13355835527) (lf 13355835527)) (node (lf 125905692565637) (lf 13422362691) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560226109437932765320) (lf 92369580261406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 104462731952136) (lf 16577781927) (lf 16577781927))) (node (node (lf 1206980094170578948) (lf 3211591) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304007577741) (lf 9371630615761105649680) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948559) (lf 7822284270745919422504) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091621) (lf 11141382182) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7674566190327676371080) (lf 3252619) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228177943) (lf 900803493189877784) (lf 4228177943) (lf 4228177943)) (node (lf 5973385241) (lf 131955623329876) (lf 5973385241) (lf 5973385241)) (node (lf 111830139851395719213236274) (lf 936852088397889584) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1946378259) (lf 105564055535644) (lf 1946378259) (lf 1946378259)) (node (lf 106115624206496) (lf 9298167903037351002136) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315920) (lf 10738098232) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 16980599027)))) (node (node (node (node (lf 1138823) (lf 9335178535360133824700) (lf 1138823) (lf 1138823)) (node (lf 88521357615255) (lf 10603749406) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369674949) (lf 109962706092060) (lf 15369674949) (lf 15369674949)) (node (lf 1925351) (lf 13959323728) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454791) (lf 3178789) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339370061861) (lf 17047249022) (lf 31339370061861) (lf 31339370061861)) (node (lf 14027366541) (lf 116558836432926) (lf 14027366541) (lf 14027366541)) (node (lf 136904835915977) (lf 936852085981970444) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113809185431687) (lf 3424599) (lf 113809185431687) (lf 113809185431687)) (node (lf 106114751766697) (lf 7084306408210998558736) (lf 106114751766697) (lf 106114751766697)) (node (lf 942163) (lf 16107536496) (lf 942163) (lf 942163)) (node (lf 132507192058063) (lf 747687701855387684) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981046450943836164) (lf 3506559) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16845889715) (lf 7822176175558769311768) (lf 16845889715) (lf 16845889715)) (node (lf 761883) (lf 8265069192104676802624) (lf 761883) (lf 761883)) (node (lf 139104933028053) (lf 1540152) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630618117) (lf 3162371) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954577) (lf 864783491727163427) (lf 123705863954577) (lf 123705863954577)) (node (lf 44535120453701) (lf 1080969471201902620) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 792721504474628104) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454313395251101828) (lf 3178801) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121808009) (lf 1080973874818842696) (lf 97318121808009) (lf 97318121808009)) (node (lf 43435743043599) (lf 9298086841542593069086) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579047833768) (lf 936826793187803150) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44533509398543) (lf 3309923) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466419) (lf 113259361976336) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1135030262943416416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856716849) (lf 114360215797796) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 188423) (lf 878307490117713936) (lf 188423) (lf 188423)) (node (lf 16980091053) (lf 109961363914776) (lf 16980091053) (lf 16980091053)) (node (lf 2056347) (lf 9371900862525073948744) (lf 2056347) (lf 2056347)) (node (lf 16712130791) (lf 15570796648) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 123158389948512) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 1117009263874179100) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274567) (lf 792708304966385672) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3440961) (lf 11476787339) (lf 11476787339)) (node (lf 1053936882281627786) (lf 1135039060579942512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 11544100904) (lf 53331750412361) (lf 53331750412361)) (node (lf 15772246187) (lf 9002893894868871446548) (lf 15772246187) (lf 15772246187))) (node (node (lf 114909770817679) (lf 3375473) (lf 114909770817679) (lf 114909770817679)) (node (lf 134153036513428) (lf 8855337954478412857360) (lf 134153036513428) (lf 134153036513428)) (node (lf 2023635) (lf 123158724870216) (lf 2023635) (lf 2023635)) (node (lf 132507057856721) (lf 114360350015526) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84122774184073) (lf 878307490654584856) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047669808) (lf 8855337958876459368472) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778319) (lf 9372026976508780085344) (lf 778319) (lf 778319)) (node (lf 136905708437736) (lf 8781713156148537688168) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 14228414548) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663051) (lf 8855193846986918133790) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 130851011411976) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731940485) (lf 3457353) (lf 9731940485) (lf 9731940485)) (node (lf 6936768500368374268044) (lf 9663905808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858284177) (lf 9298023796645367906344) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175177901) (lf 11812470832) (lf 16175177901) (lf 16175177901))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544570589206) (lf 1080947480969052184) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 8120901705) (lf 131956428636256) (lf 8120901705) (lf 8120901705)) (node (lf 9224480056519836713138) (lf 104465416306736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579283) (lf 116559171977244) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 9372026936926361485336) (lf 581699) (lf 581699)) (node (lf 8302034753247350751392) (lf 14966620196) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 17114816747)))) (node (node (node (node (lf 1204363) (lf 14093884496544902398014) (lf 1204363) (lf 1204363)) (node (lf 105014166282391) (lf 900827138461597726) (lf 105014166282391) (lf 105014166282391)) (node (lf 5302198343) (lf 13422362652) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 15972810835) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111943) (lf 3309861) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999397) (lf 954868685058244672) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906611397) (lf 138549069316126) (lf 15906611397) (lf 15906611397)) (node (lf 132506789388489) (lf 130851279847436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 711647915559436422) (lf 3440987) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 132504104607917) (lf 9150341744470226436112) (lf 132504104607917) (lf 132504104607917)) (node (lf 1990867) (lf 954873083708735560) (lf 1990867) (lf 1990867)) (node (lf 9372026984762366017742) (lf 91270471270436) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876933) (lf 878285499884830736) (lf 10268876933) (lf 10268876933)) (node (lf 16845791403) (lf 9297915701458217795608) (lf 16845791403) (lf 16845791403)) (node (lf 1007691) (lf 9371900858127027437632) (lf 1007691) (lf 1007691)) (node (lf 16712114389) (lf 15570108472) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 9463472261) (lf 3260675) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454617) (lf 954870334661230632) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874309) (lf 954873077803057180) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 10738532360) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3326257) (lf 1138699) (lf 1138699)) (node (lf 792726454291169416) (lf 1080980471888609364) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929432590) (lf 9298113863140357341214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 12617629710) (lf 7315742795) (lf 7315742795))) (node (node (lf 44533509398537) (lf 3228009) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308920467) (lf 136349106503696) (lf 16308920467) (lf 16308920467)) (node (lf 729111) (lf 1144046258291196016) (lf 729111) (lf 729111)) (node (lf 62129454063665) (lf 93469628776486) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546515) (lf 1134996725959720976) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 131951596797976) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 9150539936938691559502) (lf 8389402717) (lf 8389402717)) (node (lf 2039929) (lf 16376103028) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617434119) (lf 3326221) (lf 2617434119) (lf 2617434119)) (node (lf 1315106069458231330) (lf 136352529481848) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 114912455598217) (lf 1135030259721961500) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 103363220275208) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 6198790635077291409424) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412305) (lf 116559507521576) (lf 53331750412305) (lf 53331750412305)) (node (lf 1639371844329750628) (lf 747687708834709540) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228325415) (lf 9371954874934276915216) (lf 4228325415) (lf 4228325415)) (node (lf 2023623) (lf 139651399532616) (lf 2023623) (lf 2023623)) (node (lf 1085498367919587536) (lf 12617859114) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 720660063086346376) (lf 1080971123154092056) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 175926222979120) (lf 7822347312344609701912) (lf 175926222979120) (lf 175926222979120)) (node (lf 1827023) (lf 9372081028500401651824) (lf 1827023) (lf 1827023)) (node (lf 136905574121688) (lf 130857722298476) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 40134925950981) (lf 3490073) (lf 40134925950981) (lf 40134925950981)) (node (lf 126455045701766) (lf 15033720928) (lf 126455045701766) (lf 126455045701766)) (node (lf 1925323) (lf 11544018974) (lf 1925323) (lf 1925323)) (node (lf 66528037642313) (lf 846754804666581004) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3440975) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488437388) (lf 1008885487810871312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 8855364989270316662824) (lf 15101206729) (lf 15101206729)) (node (lf 16980484269) (lf 1540256) (lf 16980484269) (lf 16980484269))) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 8120705081) (lf 6198817661073102192664) (lf 8120705081) (lf 8120705081)) (node (lf 14564368585) (lf 136355548954736) (lf 14564368585) (lf 14564368585)) (node (lf 68727329415253) (lf 8781587024572645507120) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269899) (lf 131952334995484) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 864777994168942620) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 14161412144) (lf 843877) (lf 843877)) (lf 2072701))))) (node (node (node (node (node (lf 90117) (lf 1711436586065690716) (lf 90117) (lf 90117)) (node (lf 1279072873654419468) (lf 139651063988252) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11953940565910645915652) (lf 1134993975837704220) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942115) (lf 122609506680912) (lf 942115) (lf 942115))) (node (node (lf 79790579942186610048679940) (lf 3522845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 16107044931) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906513099) (lf 1080958479173025822) (lf 15906513099) (lf 15906513099)) (node (lf 108807456308923179341512744) (lf 90169349013516) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 43432789811215) (lf 3391829) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446929) (lf 774706006990241808) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948497) (lf 9150666016837537234984) (lf 16174948497) (lf 16174948497)) (node (lf 69826438324303) (lf 1062977066146562152) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 15944596496403) (lf 3441021) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023577) (lf 8264852997332330070040) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101272217) (lf 139654889193596) (lf 15101272217) (lf 15101272217)) (node (lf 13724936103172250566740) (lf 8781713125362212110384) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 7158066364012550996100) (lf 140204578824383) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 1008913529518686238) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 16643981340) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 76974940848136) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3309863) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999369) (lf 1080971125838446656) (lf 57728185999369) (lf 57728185999369)) (node (lf 990906280788394124) (lf 9298023791147809767454) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 136905372803241) (lf 846766899428884494) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927828394254614662) (lf 3473761) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 132504104607889) (lf 1008900884195442704) (lf 132504104607889) (lf 132504104607889)) (node (lf 102762089264516544363790356) (lf 1117005968829251662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144045712696983758) (lf 1044925280483213348) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 9663963152) (lf 1237015) (lf 1237015)) (node (lf 1126003272882405530) (lf 954857689203769368) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 1810635) (lf 9150666030031676768320) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 13154877508) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 1008911880453079184) (lf 1144021519011135528) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874249) (lf 954876376337989660) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 8781388844198808289288) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 3359031) (lf 5033287691) (lf 5033287691)) (node (lf 1044931881915941000) (lf 1144037459110920227) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405532684431) (lf 9371954882630858309662) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040960235) (lf 1044923084413141012) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417992845) (lf 3244397) (lf 88520417992845) (lf 88520417992845)) (node (lf 16443138213) (lf 8265006115321614434320) (lf 16443138213) (lf 16443138213)) (node (lf 103367511432038938879508502) (lf 116561118134336) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13577312604388730732592) (lf 103365233541158) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 48932092846089) (lf 878288798956634136) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953575583) (lf 7600923333064909127704) (lf 12953575583) (lf 12953575583)) (node (lf 15101305045) (lf 9371954912317672259668) (lf 15101305045) (lf 15101305045)) (node (lf 13872496543863466033208) (lf 130855037943876) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 13355786375) (lf 13355786375)) (node (lf 11342749829) (lf 12885450816) (lf 11342749829) (lf 11342749829)) (node (lf 128107132035209) (lf 1135043453861691420) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 936852085713534984) (lf 16577847527) (lf 16577847527))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130304007577765) (lf 7600743184681767469072) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192721) (lf 139649252048936) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484331) (lf 91270202982438) (lf 16980484331) (lf 16980484331))) (node (node (lf 114909770817673) (lf 3178869) (lf 114909770817673) (lf 114909770817673)) (node (lf 4228276263) (lf 756688302966538264) (lf 4228276263) (lf 4228276263)) (node (lf 6510288981) (lf 138552290541646) (lf 6510288981) (lf 6510288981)) (node (lf 1085497268139327664) (lf 11811618864) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 972865490711117960) (lf 13087637532) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115624304816) (lf 9371900836136794882072) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944728738600517712) (lf 14966423564) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8523833459)))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 107213927727134) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 900812289282998300) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 1827004) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209030) (lf 3473695) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 16912769148) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906463885) (lf 105563719991326) (lf 15906463885) (lf 15906463885)) (node (lf 136905372803303) (lf 7674638245168773726220) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 87420906365067) (lf 3539285) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369155863667154960) (lf 9297870661063897497616) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 132506252353681) (lf 13825835086) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203907735787) (lf 15973220462) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845873331) (lf 9371657641756916432920) (lf 16845873331) (lf 16845873331)) (node (lf 9150593986187708924056) (lf 9150485886046581620800) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16980549875) (lf 12617924658) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4630585349) (lf 1148555359906676926) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 1144021518340046878) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503777927) (lf 927847081589604380) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 78074452492296) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261243017) (lf 3244331) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 1144019869408149568) (lf 97318121824393) (lf 97318121824393)) (node (lf 1062970472298741900) (lf 9150485867354883948574) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 9150666052579048063144) (lf 792711603501269006) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44531361898509) (lf 3162467) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475564863632) (lf 1144008873016803344) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9003002018649834406084) (lf 1144030865128407124) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946225) (lf 1044938478649671716) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 204823) (lf 864770297587589136) (lf 204823) (lf 204823)) (node (lf 16980123837) (lf 1135001674298916888) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 9372081002112122585152) (lf 2056403) (lf 2056403)) (node (lf 1040503) (lf 13960183888) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13221798021) (lf 3227913) (lf 13221798021) (lf 13221798021)) (node (lf 352291) (lf 1597612) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 1144027563506122780) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 1342130965958639626) (lf 1135039055815114787) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125265038) (lf 9298275992726942973982) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846282987) (lf 96766955749396) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316511015049) (lf 3244399) (lf 97316511015049) (lf 97316511015049)) (node (lf 16443023509) (lf 9371810759746200797200) (lf 16443023509) (lf 16443023509)) (node (lf 2023641) (lf 138551351017536) (lf 2023641) (lf 2023641)) (node (lf 132507192074449) (lf 11140530214) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84628054252196339615170568) (lf 10939990040) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 139650863194270) (lf 7600959361861928157208) (lf 139650863194270) (lf 139650863194270)) (node (lf 16980353237) (lf 9298276022413756923988) (lf 16980353237) (lf 16980353237)) (node (lf 136905775554793) (lf 8781713142954398154832) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 13423370312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262138234951729288) (lf 7379454321087469649950) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 114358336749576) (lf 15503777959) (lf 15503777959))) (node (node (lf 1206980094371930116) (lf 3342663) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 130304812884133) (lf 711647907975233552) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448465) (lf 8265006128515753967656) (lf 14027448465) (lf 14027448465)) (node (lf 16175177957) (lf 1044931881311469616) (lf 16175177957) (lf 16175177957))) (node (node (lf 7674638247921714299016) (lf 3375481) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7986470951) (lf 927825091356753944) (lf 7986470951) (lf 7986470951)) (node (lf 6510288969) (lf 136353669906516) (lf 6510288969) (lf 6510288969)) (node (lf 16577896691) (lf 1044938479454978096) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946378251) (lf 107215269134364) (lf 1946378251) (lf 1946378251)) (node (lf 106115489988768) (lf 9371954879332323426328) (lf 106115489988768) (lf 106115489988768)) (node (lf 123709890896033) (lf 14161510560) (lf 123709890896033) (lf 123709890896033)) (lf 16980599019)))) (node (node (node (node (lf 1204359) (lf 1139544861982818492) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 13087522846) (lf 88521357615247) (lf 88521357615247)) (node (lf 14295801989) (lf 116559775957020) (lf 14295801989) (lf 14295801989)) (node (lf 1990887) (lf 14966980688) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 3195173) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786647049) (lf 900825489529700416) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611409) (lf 123155906297886) (lf 15906611409) (lf 15906611409)) (node (lf 136904835915945) (lf 1044938477039058956) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113810124972175) (lf 3473751) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318390276241) (lf 7379454313390888255504) (lf 97318390276241) (lf 97318390276241)) (node (lf 679955) (lf 16644407416) (lf 679955) (lf 679955)) (node (lf 140203907735759) (lf 846768000416923684) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268876947) (lf 3539327) (lf 10268876947) (lf 10268876947)) (node (lf 12819194011) (lf 8264898033328603856920) (lf 12819194011) (lf 12819194011)) (node (lf 680011) (lf 9150512907644345892928) (lf 680011) (lf 680011)) (node (lf 16980582645) (lf 12751192120) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454623) (lf 864783491928686632) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259987013) (lf 1116998268757737500) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 103364831543304) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 3211569) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289445) (lf 1135017070347386952) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465414) (lf 8265096195010743402526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052578913616040) (lf 9529917454) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 26939175837705) (lf 3342691) (lf 26939175837705) (lf 26939175837705)) (node (lf 1378164161560985618) (lf 116557896908816) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9003002017000365523092) (lf 1144037462198173792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 8781695104366632828964) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893331) (lf 900827137522073616) (lf 10268893331) (lf 10268893331)) (node (lf 12953559213) (lf 113259898847256) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 9371954905720602493000) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783987) (lf 1071986466303623276) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 131954482970736) (lf 1400995) (lf 1400995)) (node (lf 128106595147913) (lf 1135023662652096540) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 846773496096096264) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3473729) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292645) (lf 1144046259834699888) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434569) (lf 105564391079976) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224444023324234301610) (lf 9003056024455457079316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559503) (lf 3408241) (lf 114910844559503) (lf 114910844559503)) (node (lf 134152365310100) (lf 9150485859658302554128) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728663) (lf 131954818023496) (lf 1728663) (lf 1728663)) (node (lf 132507057856689) (lf 8781695105466144456742) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88520954929289) (lf 900827138058944536) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926223028280) (lf 9150485864056349065240) (lf 175926223028280) (lf 175926223028280)) (node (lf 1040479) (lf 9298276029010826690656) (lf 1040479) (lf 1040479)) (node (lf 136905708437720) (lf 129757942218856) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13745036271623) (lf 3408153) (lf 13745036271623) (lf 13745036271623)) (node (lf 92370185240710) (lf 14227767363) (lf 92370185240710) (lf 92370185240710)) (node (lf 7181295691) (lf 9150341752166807830558) (lf 7181295691) (lf 7181295691)) (node (lf 66527500755017) (lf 134149546344456) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11611021453) (lf 3490121) (lf 11611021453) (lf 11611021453)) (node (lf 8707709976289488486564) (lf 864770297587531792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 9371810772940340330536) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980484325) (lf 12617777208) (lf 16980484325) (lf 16980484325))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 11437512784544167936022) (lf 1116976278524887064) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 5973286937) (lf 136354475212896) (lf 5973286937) (lf 5973286937)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 116553870237724) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 9298275989428408090648) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764448) (lf 14161362986) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 2089211)))) (node (node (node (node (lf 1335435) (lf 14093884496544365527102) (lf 1335435) (lf 1335435)) (node (lf 105014166282383) (lf 954849988058570782) (lf 105014166282383) (lf 105014166282383)) (node (lf 4899528711) (lf 13825064988) (lf 4899528711) (lf 4899528711)) (node (lf 1925315) (lf 15973736558) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432581) (lf 3326245) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 954870336271843392) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832672909) (lf 139648580960286) (lf 14832672909) (lf 14832672909)) (node (lf 132506789388457) (lf 8781316789903305113614) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7600770206283894702214) (lf 3318163) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833297) (lf 9371702673355143708688) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728659) (lf 1080973873275338824) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374758) (lf 792723698129174564) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117108257235077) (lf 107212047613968) (lf 117108257235077) (lf 117108257235077)) (node (lf 855787295240175770) (lf 9371702677753190219800) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 614427) (lf 8855446067257749012544) (lf 614427) (lf 614427)) (node (lf 16980549861) (lf 15972810808) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 1080956280485314600) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120437257) (lf 1080973869248479260) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 6125057697579801018376) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 3162419) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881915957412) (lf 1135023667417153620) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644899552838074382) (lf 9371900839435329765406) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315742763) (lf 9003056021156922195982) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12685041829) (lf 138548129792016) (lf 12685041829) (lf 12685041829)) (node (lf 778263) (lf 1135043457082949752) (lf 778263) (lf 778263)) (node (lf 13577312605488510992464) (lf 792724797640802342) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546503) (lf 1135014318145765392) (lf 10671546503) (lf 10671546503)) (node (lf 4362592287) (lf 136349643374616) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 9298113889528636407886) (lf 6510321693) (lf 6510321693)) (node (lf 66528440295481) (lf 107764890763326) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 4765048839) (lf 3162383) (lf 4765048839) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 139649520787582) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107668906181) (lf 1144037459110920220) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 1044909887320424456) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 774702708455309328) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434513) (lf 123156577386536) (lf 62127843434513) (lf 62127843434513)) (node (lf 1639378441399517284) (lf 792723705108496420) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 97317584773261) (lf 3506545) (lf 97317584773261) (lf 97317584773261)) (node (lf 4228325399) (lf 9298239956233342550032) (lf 4228325399) (lf 4228325399)) (node (lf 1630359) (lf 116562057658446) (lf 1630359) (lf 1630359)) (node (lf 1085498367919587504) (lf 97868346441776) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7969714099905612644488) (lf 1135014318682636312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691421873) (lf 8265096191712208519192) (lf 106115691421873) (lf 106115691421873)) (node (lf 2089183) (lf 9372081032898448162936) (lf 2089183) (lf 2089183)) (lf 2056315))) (node (node (node (lf 22541666230281) (lf 3522841) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 15033172035) (lf 1384489) (lf 1384489)) (node (lf 1663115) (lf 900814494077878302) (lf 1663115) (lf 1663115)) (node (lf 66528037642281) (lf 7674485122781442850828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 17043571204107) (lf 3457359) (lf 17043571204107) (lf 17043571204107)) (node (lf 1450033) (lf 1080943082922541072) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 9298086847040151207976) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368016167084) (lf 12751994942) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 82814444134824463330082835) (lf 3219847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825541145) (lf 774706007527112728) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 138554572243056) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867093) (lf 114361021104176) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1279038238836817932) (lf 131954482479132) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 900806791724777500) (lf 55531042054213) (lf 55531042054213)) (node (lf 876645) (lf 14966718512) (lf 876645) (lf 876645)) (lf 68727732084845))))) (node (node (node (node (node (lf 90119) (lf 1711436585663037532) (lf 90119) (lf 90119)) (node (lf 1302559) (lf 756694358199435294) (lf 1302559) (lf 1302559)) (node (lf 14295834821) (lf 1144001175226662940) (lf 14295834821) (lf 14295834821)) (node (lf 106994141370981130044981282) (lf 1540179) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79791760533807327459983364) (lf 3359007) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31339370061863) (lf 16107724912) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027415693) (lf 1116987276192055326) (lf 14027415693) (lf 14027415693)) (node (lf 108807751456828358694338600) (lf 91268860657676) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43432789794827) (lf 3424597) (lf 43432789794827) (lf 43432789794827)) (node (lf 1369129474381381648) (lf 86871082516496) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 132506252353737) (lf 9298239969427482083368) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438291535) (lf 1071984265401319528) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46730922074131) (lf 3506557) (lf 46730922074131) (lf 46730922074131)) (node (lf 66524279021593) (lf 8855148807692109463576) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885001) (lf 7600959383852160712768) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028083) (lf 129754184122416) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 872488965) (lf 140204310388927) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104910) (lf 1080971123556745246) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 16912449564) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 6493893499862860808200) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001391241) (lf 3326247) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824421) (lf 1116999922857476160) (lf 97318121824421) (lf 97318121824421)) (node (lf 1062963874826322060) (lf 9371810767442782191646) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 132506789159081) (lf 90169483231246) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 864788446778294416) (lf 1080958478233501712) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 102762974726248130400632852) (lf 1144027566593523790) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 1071946878650089508) (lf 1974385) (lf 1974385))) (node (node (lf 1677910035) (lf 10939924496) (lf 1677910035) (lf 1677910035)) (node (lf 1126004372394033306) (lf 1008900884732313624) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 2056413) (lf 9298239982621621616704) (lf 2056413) (lf 2056413)) (node (lf 8523817079) (lf 1044949475376562256) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 1008911880453030032) (lf 1409059) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99135754527527676485877828) (lf 1008919572671741980) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033517067) (lf 3424567) (lf 5033517067) (lf 5033517067)) (node (lf 163830118498314) (lf 1144037459110920259) (lf 163830118498314) (lf 163830118498314)) (node (lf 8781650092566125297862) (lf 9150666011339979096094) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846266603) (lf 1071944682177413140) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015053) (lf 3309933) (lf 97316511015053) (lf 97316511015053)) (node (lf 16443138197) (lf 8855301925681393827856) (lf 16443138197) (lf 16443138197)) (node (lf 1777875) (lf 123158187999296) (lf 1777875) (lf 1777875)) (node (lf 132507192107241) (lf 1044926379994841126) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 878294296514854936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114341567) (lf 8855301930079440338968) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 9150666041026793046100) (lf 1843421) (lf 1843421)) (node (lf 113643491687329514818043960) (lf 8707908152260916215888) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 10134610055) (lf 3490065) (lf 10134610055) (lf 10134610055)) (node (lf 11611185285) (lf 13087801408) (lf 11611185285) (lf 11611185285)) (node (lf 8560262142083443769540) (lf 1144050653250650140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911047) (lf 1044938476770623496) (lf 16040911047) (lf 16040911047))) (node (node (lf 1206973497100812292) (lf 3342661) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915728511117) (lf 9150269686876188377104) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448521) (lf 7379562412976084877352) (lf 14027448521) (lf 14027448521)) (node (lf 139104127639725) (lf 103365234393126) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559497) (lf 3195253) (lf 114910844559497) (lf 114910844559497)) (node (lf 4228276247) (lf 10200776728) (lf 4228276247) (lf 4228276247)) (node (lf 5973385289) (lf 139651802185806) (lf 5973385289) (lf 5973385289)) (node (lf 8255348851) (lf 855787295105073200) (lf 8255348851) (lf 8255348851))) (node (node (lf 1269787) (lf 1335324) (lf 1269787) (lf 1269787)) (node (lf 106115624304800) (lf 8855446045267516456984) (lf 106115624304800) (lf 106115624304800)) (node (lf 1585320401457348696) (lf 14966439950) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 8523833451)))) (node (node (node (node (lf 1335429) (lf 1139548161054572732) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777367054) (lf 10603487262) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 1116985074618007580) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 14966833214) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209028) (lf 3490079) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 16913031292) (lf 57728185999399) (lf 57728185999399)) (node (lf 14832771269) (lf 109961766567966) (lf 14832771269) (lf 14832771269)) (node (lf 132506789404873) (lf 96766418878476) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431691) (lf 3359063) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124835161333628944) (lf 9371657637358869921808) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8855446076609906933904) (lf 14228488276) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192090831) (lf 16375873652) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190509573) (lf 3441023) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819259563) (lf 92369177608216) (lf 12819259563) (lf 12819259563)) (node (lf 761931) (lf 9298059838636526469184) (lf 761931) (lf 761931)) (node (lf 16443662549) (lf 127555295051826) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1409392645) (lf 1148553160883421374) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954585) (lf 11275624488) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 954868679756480540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 720657313366704136) (lf 7852630117) (lf 7852630117))) (node (node (lf 6198790635083801870468) (lf 3309867) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 1144021520621748288) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695823) (lf 9298059819944828796958) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 7674638246268285353998) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175854089) (lf 3195235) (lf 26939175854089) (lf 26939175854089)) (node (lf 1080969475564830864) (lf 105562780467216) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8117540287063797563540) (lf 1080987067414872160) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856913489) (lf 12617809956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188435) (lf 864780748316999696) (lf 188435) (lf 188435)) (node (lf 1548461) (lf 1144008873553674264) (lf 1548461) (lf 1548461)) (node (lf 2056395) (lf 9150539933640156676168) (lf 2056395) (lf 2056395)) (node (lf 16712130803) (lf 1062977068025610344) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417827) (lf 109962706092067) (lf 417827) (lf 417827)) (node (lf 99135754527527676485861384) (lf 1008922871206674460) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9003074085041038983332) (lf 8781397851398063046664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3375425) (lf 13624254603) (lf 13624254603)) (node (lf 11611234443) (lf 1135039058432458864) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 9372062969021915398174) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943819) (lf 12617678868) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 3285391) (lf 114908697059465) (lf 114908697059465)) (node (lf 103366039732372) (lf 7600959357463881646096) (lf 103366039732372) (lf 103366039732372)) (node (lf 1777815) (lf 139650862661696) (lf 1777815) (lf 1777815)) (node (lf 132507192074417) (lf 1044938478783889446) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330573028832560988168) (lf 13087473688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 7822320290746845429784) (lf 1581121) (lf 1581121)) (node (lf 2072797) (lf 9372062998708729348180) (lf 2072797) (lf 2072797)) (node (lf 136905641238745) (lf 129756331606096) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 13826023502) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 7822176178857304195102) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9076870068535266164902) (lf 8781695088973470040072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940491) (lf 3375433) (lf 9731940491) (lf 9731940491)) (node (lf 130303739076749) (lf 756683904920027152) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 8855301938875533361192) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980517101) (lf 1062946279820984368) (lf 16980517101) (lf 16980517101))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570687510) (lf 954846689523630104) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 8120967257) (lf 138552693194836) (lf 8120967257) (lf 8120967257)) (node (lf 16443662515) (lf 12617908272) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595987) (lf 109964249595932) (lf 2080595987) (lf 2080595987)) (node (lf 1597507) (lf 9150666008041444212760) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 1728672) (lf 123709622460577) (lf 123709622460577)) (lf 2072827)))) (node (node (node (node (lf 1335431) (lf 2089087) (lf 1335431) (lf 1335431)) (node (lf 105014166282395) (lf 864780749256523806) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412670170696942895236) (lf 131952938975260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 15571083368) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3227941) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727649128485) (lf 900827140743299136) (lf 57727649128485) (lf 57727649128485)) (node (lf 14832771213) (lf 131951999451166) (lf 14832771213) (lf 14832771213)) (node (lf 128108608430249) (lf 12617613324) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955787) (lf 3490135) (lf 113810124955787) (lf 113810124955787)) (node (lf 132503030833321) (lf 8264898028930557345808) (lf 132503030833321) (lf 132503030833321)) (node (lf 1745107) (lf 16912842876) (lf 1745107) (lf 1745107)) (node (lf 140203773485263) (lf 8560036937906308562980) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108257235091) (lf 107215269134371) (lf 117108257235091) (lf 117108257235091)) (node (lf 16845889707) (lf 8855193843688383250456) (lf 16845889707) (lf 16845889707)) (node (lf 1007699) (lf 9298086860234290741312) (lf 1007699) (lf 1007699)) (node (lf 136905641205973) (lf 13153894456) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 878307491728326696) (lf 106113677861009) (lf 106113677861009)) (node (lf 40136939708425) (lf 1144019866924613660) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1044923083607834632) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399558) (lf 3244337) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 1144024269602144328) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 8855392005370522796062) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 936852086116188174) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466515) (lf 123154966773776) (lf 1466515) (lf 1466515)) (node (lf 729159) (lf 1117024660526923888) (lf 729159) (lf 729159)) (node (lf 62129722695729) (lf 127554355527716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671562903) (lf 1080971122617221136) (lf 10671562903) (lf 10671562903)) (node (lf 16980123837) (lf 116558433779736) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 9372026963314640552008) (lf 1810525) (lf 1810525)) (node (lf 17114783975) (lf 15839232108) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4764803079) (lf 3244301) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 136350985551907) (lf 1466531) (lf 1466531)) (node (lf 119311039013061) (lf 1144030862041055260) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449927719) (lf 8560081958509419560968) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476885643) (lf 3506497) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 1144052856904466556) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523123217) (lf 109962437656616) (lf 44535523123217) (lf 44535523123217)) (node (lf 1941613) (lf 127553281785876) (lf 1941613) (lf 1941613))) (node (node (lf 88520417976457) (lf 3441009) (lf 88520417976457) (lf 88520417976457)) (node (lf 134153036398740) (lf 9298059812248247402512) (lf 134153036398740) (lf 134153036398740)) (node (lf 2023647) (lf 136352864600136) (lf 2023647) (lf 2023647)) (node (lf 132507057660081) (lf 130853024677926) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520954912905) (lf 954870333587488792) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 9298059816646293913624) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 9372063005305799114848) (lf 778271) (lf 778271)) (node (lf 1121531563521933528) (lf 130857453863016) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 40133315338247) (lf 3424537) (lf 40133315338247) (lf 40133315338247)) (node (lf 126455112851618) (lf 14228676692) (lf 126455112851618) (lf 126455112851618)) (node (lf 5302214667) (lf 9297915704756752678942) (lf 5302214667) (lf 5302214667)) (node (lf 66528037642341) (lf 6493893502061884063756) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11610988677) (lf 3539273) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488486540) (lf 900799095143366672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573265) (lf 8265042157312772997160) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104127590573) (lf 1310776) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 1134990677302804504) (lf 4362543145) (lf 4362543145)) (node (lf 8120901657) (lf 138553498501216) (lf 8120901657) (lf 8120901657)) (node (lf 68727597867123) (lf 8560226095687728234544) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1302683) (lf 116561319460892) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 9372080980121890029592) (lf 1630403) (lf 1630403)) (node (lf 1013431976714698912) (lf 14966669354) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2056435)))) (node (node (node (node (lf 1597579) (lf 14093884494345342271550) (lf 1597579) (lf 1597579)) (node (lf 105014032031887) (lf 954852741804097566) (lf 105014032031887) (lf 105014032031887)) (node (lf 6912860231) (lf 14227767324) (lf 6912860231) (lf 6912860231)) (node (lf 1925283) (lf 5239505895649074839560) (lf 1925283) (lf 1925283))) (node (node (lf 92918464454789) (lf 3162407) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061833) (lf 1008913531800387648) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906414733) (lf 7600923336363444011038) (lf 15906414733) (lf 15906414733)) (node (lf 136904835899561) (lf 81373390077966) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927820697673220230) (lf 3375457) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 106114751733905) (lf 11543904272) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 1117002670294368328) (lf 1744981) (lf 1744981)) (node (lf 1080995317913796814) (lf 8560081973902582349860) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295441557) (lf 878294295977984016) (lf 14295441557) (lf 14295441557)) (node (lf 1126004373065187498) (lf 11543969816) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1007643) (lf 9150593972437638709312) (lf 1007643) (lf 1007643)) (node (lf 16980549845) (lf 12752224318) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 11074084997) (lf 11074084997)) (node (lf 864779649745617040) (lf 1080956277062393896) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 57730333745221) (lf 1117002666804314140) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 6493992579054663139336) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885787659) (lf 3195187) (lf 2885787659) (lf 2885787659)) (node (lf 8560081976655523119240) (lf 1144030866671910996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405666967695) (lf 8855446048566051340318) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449960523) (lf 127552879132686) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389090457605750792) (lf 3342697) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12685041813) (lf 139647641436176) (lf 12685041813) (lf 12685041813)) (node (lf 974919) (lf 1144050656337707128) (lf 974919) (lf 974919)) (node (lf 13577312605488510992432) (lf 846773498109362214) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 711652314142883974) (lf 1144021517400522768) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523358271) (lf 138548666662936) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 9371900865823608832078) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 114361960628286) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9597689991) (lf 3293455) (lf 9597689991) (lf 9597689991)) (node (lf 1315106069256880132) (lf 139651064365182) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 119310502109321) (lf 1117024657037197340) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 1071931485487300616) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944059559947) (lf 3195205) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739125901) (lf 83572547584016) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192777) (lf 131952670539816) (lf 62128917192777) (lf 62128917192777)) (node (lf 1639378441600868452) (lf 1044925284241702948) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 114909770817677) (lf 3359091) (lf 114909770817677) (lf 114909770817677)) (node (lf 7986470969) (lf 9372062961325334003728) (lf 7986470969) (lf 7986470969)) (node (lf 2023575) (lf 123159127523406) (lf 2023575) (lf 2023575)) (node (lf 8892402629997261095088) (lf 103365904629808) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972865490711134356) (lf 1144021517937393688) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115691421857) (lf 8855392002071987912728) (lf 106115691421857) (lf 106115691421857)) (node (lf 1826975) (lf 855758701561626632) (lf 1826975) (lf 1826975)) (lf 8523849851))) (node (node (node (lf 40133852274697) (lf 3375389) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663461) (lf 15033983072) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 927836091842150430) (lf 15772278987) (lf 15772278987)) (node (lf 62129453998121) (lf 78074720927756) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43431850270731) (lf 3490127) (lf 43431850270731) (lf 43431850270731)) (node (lf 35737416572945) (lf 1116971880478375952) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027399313) (lf 9371900844932887904296) (lf 14027399313) (lf 14027399313)) (node (lf 1957999) (lf 1071964474192019524) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 8120639529) (lf 86871619387416) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 139654083887216) (lf 14564368537) (lf 14564368537)) (node (lf 66528306045013) (lf 8707908134668730171440) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10478164980977407000588) (lf 138549404860444) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734143692805) (lf 954849988058529820) (lf 46734143692805) (lf 46734143692805)) (node (lf 876647) (lf 1826872) (lf 876647) (lf 876647)) (lf 14020088513050675347548))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139105067245805) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 878294296917508126) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15369576645) (lf 11274616860) (lf 15369576645) (lf 15369576645)) (node (lf 1892581) (lf 1728700) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605864921497911300) (lf 3408159) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 16644333688) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906463941) (lf 1135001674701570078) (lf 15906463941) (lf 15906463941)) (node (lf 108807751488355205487591464) (lf 792710503989641228) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9961376916589078724614) (lf 3473749) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369155863667154984) (lf 7084261372214724771856) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709085524113) (lf 12886310976) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503584177088541573222) (lf 15570567272) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46731190509587) (lf 3359103) (lf 46731190509587) (lf 46731190509587)) (node (lf 11511308769138242289688) (lf 9150296712871999160344) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14564270233) (lf 8265042170506912530496) (lf 14564270233) (lf 14564270233)) (node (lf 136905641320661) (lf 130853695766576) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1409359877) (lf 1148555360443678942) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 1134996726899245086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503843527) (lf 17046683676) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 846754804398145544) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 3162411) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 1135012670153392192) (lf 92919941079177) (lf 92919941079177)) (node (lf 1062970472298791052) (lf 7822320294045380313118) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 136904835670185) (lf 846767998940528654) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080969475564863656) (lf 1116987275252531216) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 134704738771141) (lf 1008922876307046484) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 11006312484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 9664225296) (lf 2080579607) (lf 2080579607)) (node (lf 1581245) (lf 1080958478770372632) (lf 1581245) (lf 1581245)) (node (lf 1810587) (lf 9298276011418640646208) (lf 1810587) (lf 1810587)) (node (lf 991351) (lf 1062963873886077008) (lf 991351) (lf 991351)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 1409187) (lf 303139) (lf 303139)) (node (lf 99135164195684672269221896) (lf 1080977167783411740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 6494001586253917896712) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3506487) (lf 9597722763) (lf 9597722763)) (node (lf 163834346430498) (lf 1144037463741677664) (lf 163834346430498) (lf 163834346430498)) (node (lf 8191291231262545068174) (lf 9298239963929923944478) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726091) (lf 1098966279941685268) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 3342701) (lf 114908697059469) (lf 114908697059469)) (node (lf 12684927125) (lf 9150449830861283524624) (lf 12684927125) (lf 12684927125)) (node (lf 1827033) (lf 131954281152576) (lf 1827033) (lf 1827033)) (node (lf 132507192107217) (lf 1071947978161717286) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573011789929414664) (lf 94568200822808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117023) (lf 9150449835259330035736) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980386013) (lf 9298239993616737894484) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543862660726840) (lf 8781695128555888640080) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 11208351879) (lf 11208351879)) (node (lf 15369347237) (lf 13422362659) (lf 15369347237) (lf 15369347237)) (node (lf 7969930299079227113608) (lf 1144052852273938460) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911015) (lf 12617580552) (lf 16040911015) (lf 16040911015))) (node (node (lf 1206980094371930122) (lf 3162439) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 130304812916909) (lf 9297843639466133225488) (lf 130304812916909) (lf 130304812916909)) (node (lf 15101206735) (lf 7600923341861002149928) (lf 15101206735) (lf 15101206735)) (node (lf 15906726061) (lf 1044926383753330726) (lf 15906726061) (lf 15906726061))) (node (node (lf 114910844690577) (lf 3277173) (lf 114910844690577) (lf 114910844690577)) (node (lf 3422871575) (lf 864774695634042904) (lf 3422871575) (lf 3422871575)) (node (lf 8120901717) (lf 123159530176596) (lf 8120901717) (lf 8120901717)) (node (lf 7852679219) (lf 882808892869345328) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080612379) (lf 1597468) (lf 2080612379) (lf 2080612379)) (node (lf 869299194305052832) (lf 9150593950447406153752) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457348688) (lf 122606285127700) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17114833147)))) (node (node (node (node (lf 1597573) (lf 1139548160517701820) (lf 1597573) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 10940039198) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125907571875973) (lf 1409052) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 1099000917779185732) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432583) (lf 3522847) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 17046986878) (lf 57727112241161) (lf 57727112241161)) (node (lf 15906513093) (lf 113260301500446) (lf 15906513093) (lf 15906513093)) (node (lf 132506789404841) (lf 936825693676175372) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 87420906365063) (lf 3408215) (lf 87420906365063) (lf 87420906365063)) (node (lf 11216124835161333628944) (lf 92368640737296) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 696403) (lf 15033794656) (lf 696403) (lf 696403)) (node (lf 140203907735783) (lf 6494001601647080685604) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182728842672787832836) (lf 3473791) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819259547) (lf 7084306412609045069848) (lf 12819259547) (lf 12819259547)) (node (lf 1007709) (lf 9371846814931498893376) (lf 1007709) (lf 1007709)) (node (lf 139104933028069) (lf 127555966140472) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483134469) (lf 9408965512754617893054) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910161) (lf 13087604776) (lf 106113677910161) (lf 106113677910161)) (node (lf 1646665) (lf 1008911876090232860) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 8781316786604770230280) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 3326251) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447402121) (lf 954873085252239432) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806735) (lf 7822347315643144585246) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150634525732254580904) (lf 96766553096206) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361898505) (lf 3260771) (lf 44531361898505) (lf 44531361898505)) (node (lf 8855301943827363070096) (lf 109960827043856) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9003002018649834406036) (lf 1117015864433901664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 104464611000356) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253975) (lf 864770297789153296) (lf 253975) (lf 253975)) (node (lf 2072765) (lf 105563317338136) (lf 2072765) (lf 2072765)) (node (lf 1663131) (lf 9298113886230101524552) (lf 1663131) (lf 1663131)) (node (lf 17114800375) (lf 1071984267280367720) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1105927) (lf 3326217) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 116561320181844) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1080980466318344220) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 91268592222216) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403045515) (lf 3408193) (lf 10403045515) (lf 10403045515)) (node (lf 15772000427) (lf 1135039055815114819) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 9372080983420424912926) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 8781532965983954173972) (lf 16040943787) (lf 16040943787))) (node (node (lf 97317584773263) (lf 3342703) (lf 97317584773263) (lf 97317584773263)) (node (lf 134153036513444) (lf 8265042144118633463824) (lf 134153036513444) (lf 134153036513444)) (node (lf 1728711) (lf 116561655005256) (lf 1728711) (lf 1728711)) (node (lf 132507191877809) (lf 12617826342) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573028832560971784) (lf 864780748853870616) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356228145) (lf 8265042148516679974936) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 9372081013107238862932) (lf 794719) (lf 794719)) (node (lf 1121531563521933528) (lf 130855843250256) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 14227767331) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 8264898036627138740254) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 3424585) (lf 11610988683) (lf 11610988683)) (node (lf 130304812884109) (lf 94567663894544) (lf 130304812884109) (lf 130304812884109)) (node (lf 132505178595529) (lf 9150449844055423057960) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091565) (lf 1071953479075741744) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11437512781245633052694) (lf 1008889885857382424) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 6510288921) (lf 139652204838996) (lf 6510288921) (lf 6510288921)) (node (lf 16577880243) (lf 8560145030894435418160) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080595979) (lf 116553869975580) (lf 2080595979) (lf 2080595979)) (node (lf 565315) (lf 9298239960631389061144) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 1826976) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 17114816755)))) (node (node (node (node (lf 1597575) (lf 14093884496544902529118) (lf 1597575) (lf 1597575)) (node (lf 88521357582479) (lf 878307491057238046) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630279) (lf 12885426204) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 1099008066416705644) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3260709) (lf 110511187370119) (lf 110511187370119)) (node (lf 31338833158153) (lf 927847087293972544) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906513037) (lf 136350046027806) (lf 15906513037) (lf 15906513037)) (node (lf 136905372803301) (lf 127552744914956) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113810124955783) (lf 3359067) (lf 113810124955783) (lf 113810124955783)) (node (lf 106114751766673) (lf 8855193839290336739344) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728707) (lf 17047060606) (lf 1728707) (lf 1728707)) (node (lf 140203773452495) (lf 8781397866791225835556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408787) (lf 139651063988259) (lf 14295408787) (lf 14295408787)) (node (lf 12013887643) (lf 9150341748868272947224) (lf 12013887643) (lf 12013887643)) (node (lf 679963) (lf 9150539929242110165056) (lf 679963) (lf 679963)) (node (lf 16712114405) (lf 13959299128) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 900827139132686376) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259986953) (lf 927851479636181020) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1071944681372106760) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399556) (lf 3309873) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289417) (lf 1008922877850550356) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929465358) (lf 9150539910550412492830) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255283307) (lf 1044938477173276686) (lf 8255283307) (lf 8255283307))) (node (node (lf 44533509398541) (lf 3211625) (lf 44533509398541) (lf 44533509398541)) (node (lf 1990835) (lf 131951059927056) (lf 1990835) (lf 1990835)) (node (lf 974937) (lf 1135039059036438640) (lf 974937) (lf 974937)) (node (lf 62129722499121) (lf 130852890460196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893319) (lf 1134986279256350736) (lf 10268893319) (lf 10268893319)) (node (lf 16980091053) (lf 123155503644696) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 8855392031758801862734) (lf 6510321749) (lf 6510321749)) (node (lf 1144050661371822310) (lf 15973449838) (lf 1144050661371822310) (lf 1144050661371822310)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 2617368583) (lf 2617368583)) (node (lf 1315073083908046852) (lf 136350985551939) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 128107132035269) (lf 1080987063388209180) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 96766150443016) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624500363) (lf 3522881) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577771) (lf 684626310076760080) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 113260972589096) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930667) (lf 130851816718356) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 97316510998665) (lf 3457393) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825623079) (lf 9298086833846011674640) (lf 3825623079) (lf 3825623079)) (node (lf 1826967) (lf 138551887888456) (lf 1826967) (lf 1826967)) (node (lf 132506789224625) (lf 1044938479052324906) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 119307817394313) (lf 1008913529116033048) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187619047669808) (lf 9371846792941266337816) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843423) (lf 9372081019704308629600) (lf 1843423) (lf 1843423)) (node (lf 136905708339416) (lf 134155988795496) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 13745036271621) (lf 3473689) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035920284480454790) (lf 15033172003) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1695947) (lf 9371702681051725103134) (lf 1695947) (lf 1695947)) (node (lf 62129454227529) (lf 639588116658765836) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 774698310208405636) (lf 3359055) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 927820693310242832) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595473) (lf 9298059825442386935848) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906676909) (lf 104466222415934) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (node (lf 4362543129) (lf 1143997876691763224) (lf 4362543129) (lf 4362543129)) (node (lf 15101272277) (lf 139653010145376) (lf 15101272277) (lf 15101272277)) (node (lf 66528306159701) (lf 8707800048277673082928) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269907) (lf 123158389325852) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 10603446300) (lf 1663171) (lf 1663171)) (node (lf 1013431976446263456) (lf 116011094638640) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 2056427)))) (node (node (node (node (lf 1335443) (lf 115457101795695841518534718) (lf 1335443) (lf 1335443)) (node (lf 105014031999119) (lf 954849988058832926) (lf 105014031999119) (lf 105014031999119)) (node (lf 98531217785703672605851654) (lf 15033171996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 6493884492663606050824) (lf 1990851) (lf 1990851))) (node (node (lf 110510650499205) (lf 3211559) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728186064937) (lf 1080969474624847936) (lf 57728186064937) (lf 57728186064937)) (node (lf 15906611341) (lf 7822284265248361283614) (lf 15906611341) (lf 15906611341)) (node (lf 128108474212521) (lf 103364831592462) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927828394321764490) (lf 3408225) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 132504104607913) (lf 900814493138354192) (lf 132504104607913) (lf 132504104607913)) (node (lf 64327135043605) (lf 1135017068803883080) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374734) (lf 96768029491236) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295408773) (lf 94568939913232) (lf 14295408773) (lf 14295408773)) (node (lf 1126004373065187482) (lf 900814493675225112) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 104576584825608356753915930) (lf 9298167925027583557696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443547861) (lf 936856487249707076) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221568645) (lf 3326211) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837821472912) (lf 1080971124227833896) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 48933166948361) (lf 1135017065582231580) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 738665109437841416) (lf 15638241445) (lf 15638241445))) (node (node (lf 1812062219) (lf 3227955) (lf 1812062219) (lf 1812062219)) (node (lf 1044928033423917192) (lf 1080987068958376032) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 113813078204559) (lf 9150593953745941037086) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960491) (lf 129751902421006) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605734408) (lf 3178861) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16443220147) (lf 7379562399781945344016) (lf 16443220147) (lf 16443220147)) (node (lf 581655) (lf 109964048269376) (lf 581655) (lf 581655)) (node (lf 13577312605488510795824) (lf 8560081975002093977638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253401) (lf 107212584484888) (lf 1253401) (lf 1253401)) (node (lf 69823350956063) (lf 139648178307096) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 9372026966613175435342) (lf 6241820701) (lf 6241820701)) (node (lf 13872496543863466164312) (lf 130854635290686) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10134560903) (lf 3375377) (lf 10134560903) (lf 10134560903)) (node (lf 11611218085) (lf 12885426211) (lf 11611218085) (lf 11611218085)) (node (lf 128106595131529) (lf 1135039055815114780) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 9127264264) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559941) (lf 3227973) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915728511141) (lf 7084234350616960499728) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750363153) (lf 136350717116456) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104396091627) (lf 11007164452) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 114910844559501) (lf 3391859) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825524759) (lf 9372080975723843518480) (lf 3825524759) (lf 3825524759)) (node (lf 9076798002143725928598) (lf 131955220676686) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1085498367919390896) (lf 936845484885475376) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 972861642219094152) (lf 107212987154460) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115691323553) (lf 9150539907251877609496) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 9127485448) (lf 1843297) (lf 1843297)) (lf 8389615731))) (node (node (node (lf 40134926016521) (lf 3391773) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174565) (lf 16107044899) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 954857689606422558) (lf 13893197963) (lf 13893197963)) (node (lf 66527500509225) (lf 103364831576076) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 17043571204103) (lf 3539279) (lf 17043571204103) (lf 17043571204103)) (node (lf 62126769446953) (lf 1134986279256293392) (lf 62126769446953) (lf 62126769446953)) (node (lf 16175079633) (lf 8855446054063609479208) (lf 16175079633) (lf 16175079633)) (node (lf 69826572574823) (lf 13154648132) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639513) (lf 7379409281792660979736) (lf 8120639513) (lf 8120639513)) (node (lf 15101272265) (lf 138555109113976) (lf 15101272265) (lf 15101272265)) (node (lf 68727329300565) (lf 8781695110963702595632) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1279072873654468628) (lf 138551552344092) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11953940559313576148996) (lf 1008893184392282140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 942183) (lf 114361826435152) (lf 942183) (lf 942183)) (lf 1711436586065756268))))))
set_option maxRecDepth 524288 in
private def p39051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223489683d4a2c3176c3f983c9105d457e08984c6a2bb14542e4852ea2b714542975159880a14aa8abc4eb08ee128a8aac5b90b9e233448e897d07aa179c39b8802a2a718e437d51518a2a14aa8a7c927124945360ff914b90fe21ca867c1e7034e433c10451499fe2072205bc1bb084a157a05ac0b5001202da8a3c5c7101943a634b90e88fb3196c31c87d8a28b14e42f251438cde1f5a8a0c7890f2e188a89fc7af0bb61e143c787e7227d43c60c5850f21e144fe413913d8e161c3c311513b8b12077287ec5d321f944e64c4891ca26f1e8c3eb50fd8bca24744c48885130e43f2889c5d3222544662eb9118a26b07cc0858220a20315a42879100a2673f7c898c3d3225f2494896c92711a944ae2c286a10fad440e8818902a2531f747ef911d224f2474892c989130d448e09381fca2431734376880ea23f174c3d583bd103144762e987ab0782206288dc56f0bc944662bd85c30be5445e40c9115930e262446683d2a22716e4869910512fe14dc4c0891f0bc944463d583bd220943ce2eb90f2a21f1084236510d930225fa885c91f1fbd43be2c490ee920b25c448251098a1e158c2929107a01a3f7a882c5d30fba434c40c897f220726044c551018a4a072487fc903130221ca87ec2090a82206287dc885131224742f250f98fe61ebc87bc5db078a20a287ac9031302221a879c58121bd43c6292890512e222040ff50ef845606d40ee50ed8cb6209a875c8010bca23f647e897ea1d31ebc2ed868b0c461fc43858826a1cf14543ca86cd0c4543963c2878f0c45438e493888ca1c340140ff487f930221fa86fc5c70be54376492892712e9436e1dd86f521b30f4c86bc88521ab262446650d38fba2002868c1e70dea433e0ff90cd910a262443e50cb836a3f9281fc5d7207d43263d790c78f3243162bd87d284b700dc12d50c38b92101429650c1870615d40e6489d8196410a335c087113a25e442346698cd619a42af50bf8d9e1c6a85ec61d0c22018413b50bb92ea42e64938878a16f18e435550b58c761aaa859c14501ed251e4a38892a117198484550b18cce1c6a857c18b173942b636182f6a1571afc16450a98cc20ab483250a780ca157a635c5490a9631aa852c65b0e350b2606082c8a1470f2c38a811ea143170c297509f81a20b4284ec5cb1019100e1f78402a137229c448509981ee002408c48e39236238a24fc8a11121122e245849f0b65425e24d85b2a12b10940114895817a03a2200c3ef0a3e100212ec24701820b144558969112a0972849c893128e0c1a848c0bb02520382847c5790abd1f663a286ac8fa31f442a587d8927325a449c508d83f207dc011508b80ce09e2429c97b10a542262e6880ca10f26244b55085915620dc81e48319062001a841c129060942060fb839ea0ff22744bc907d91620c12419c833000d41ee32286faa0f3087c08c507792d2250a83ad05b061941ce2bc852ea0e3126424385b2917725e445d487b839a2116422887a902716b4253480b90161694409506f80da157a836c65b0d5941ae32d86aaa0d323844b3c94d12cd419e4a38940a0cb019c13b506390a6251e4bd88b2908321044a348a192f2227241bc837114124ce3028841126541861fa80690986199421646c78d8a1b1c2d9505f8d861c6a82ec30720b722744bc88b0a0b3227c454c97b115112ae152824f20b209ac303860909554166004800b04ee184416848c18d920b4241dc83b1181415e4538850a0ab0fcc025864b0829229e4bc88a6a0a7227c45ec97b117912ae13b801105a1129625585a3094941462c3846ca09f251442bc91b10ad413642a904b92d2237a824c24f0096192c1355047928641164b48894a0871b3c1685041914e25e449f503f8b8615dc2f8503d8496015c137503b90be40e64c488848243150c44489711221047e08f8011024140de029865304dd40d616082b90c7e1aa2819c0d70b6540c63b6863b0f4140be06985b2a05b199c361872299570f5c654c96f12e22342635c5d70bda209c2d684c48d671acc6358cab0cf632a2815c9732053256447850278bae15fc28385f08d671acc639867918e11ace33e867f19891ac635986070d6140961818bb8a047175c28a85770abd4086144827d1c81407e2eb85810be540762eb84e708ee131a7ffc5d91ffd406e06582d501ed116e22d844f0abd4066367871ca02f209438f50158746404e3fb87f50c4511be7f5822703e6008a234c46f0a9211a2366c6cd0d9616ca808c58703bd403e2c381e0a01b247c344c98112051a1e34485f90d0d402e0f980d8a01316fc291900783fa24144b88880a00b21fc47ec981123d210e42188fc9ffb15fc2eb84ed1ffa168c2f75003833a077a29dc5410a762062800c5d9084211dc27284c69fff10842654ffd8842175c27684c69ff71fcc4154ff98bae13e42e285ee9fef11dc2504ff5878a326a390ce471ca20a3472a471f8e42184438f4ff3839a3fc6442898910e13fbe2c481e0873b20640f1c88d124e26420ecc1e30a9a07621cdc39d0b620e6a7f6c64f0d7e1c227f5c1b903e2089a7f4c63b0d513f9e37186f30c451bd62ea81e71fc11b9637286f50c453f960fa82229fc715d41bf87c29fc30eec7ee4fad8e5a1ca47d64fdf8b9e158c2db85e49fbb06bc10440cd8ade1782064c0c9019a16ca7edc24704b5) (ReplayFast.packedGroup 6 0x17de2eb85f6885b0fd421642d184a60b42264c5d9099113162ec84c48997176426544cd8bb21332417c5db105d209e2ed88269057176c41542218bba08827f2c5dd1fc9088e2ee8222844b177411248298bb620a2416c5db1059499e2bf9266a50b1f9c8fa512d8f6644b2854c251215112ae16984aa9ff315fc7fc4feb8bba3faa941c1b303b5089e2ee8226a503081c2cd84b4819b06ac2b785cf039a45e4066527f88ee129a43dc87b125149f62c286a10f9d49ee8da87c2a4f3058c05a527783560dc2876c7b521d914ae33f852aa4eb1b7c8d85273850e3d0a938c1dd03c206548dd51358bba44d2937c4530abd499e2eb85c509f217c28fdc5cf06f647ea83bc6d911bf41dc46f523383ce45ca477d23311dd46364848984a2371dcc3e849038bae4632478c63f0d5921e63d787d30fae1e2487447c58b9e446a0e5c0810cfe072a295c515010215d41c292670a8214f40e6887710f2256449388f112ea11243e483f90ee614aa0e5c575031647343e289030a82260443981ca8f8b15d43bd91cd237a1f128e6c5750b82473291dc575070a020433f923aa4db11a4233863b0cbe1aaa935c1b5233517962e785e4a4d30df43d387c292ff25fc40052678a2a15d41c2867f24ca1f1c29f897312ea256449388f110f211240e283f9030214b2932c575070a020433f9263839a42ec3e3526188ee497e2e284e70941497632387a0a4b7175c11690caa4b325b43df52578baa069c104525589a248d286ac4dd0e81421e0c0915a87a343541e848f7a10e23da3f5c7eb0fd2188a90fc97111dd47c690f87d090eb21d44b888d107a523663c991f091072364441523ba4760732929c5c7235949461a481dc930f26242e989871031493e2eb90de917f25a445f524da1ba1f1a925c7930fa543f687e85390a6e0e72924c7930fa146762eb82312339457e2ee842109e2457a923c37d248b1e9c3e3452f8afa14ba078c0f10045148e2878522a4871fb41d79120a483062c880523f8b8e484a91ec07f1cad435e2ea90d6a47715043e352398cf63e0291bc67d1f0148d620c844aa46725c44aa523186023e028c1c57b230548be1ba82ff07ad48b62c487d2a4571f5c32f855ea1f716ec0f385d521f548a63d787d2a1f743ec7f0483d800e246c41e52278b76079c8bfc5d522fd14be3ce852ea087094c82152258c72188a911c1a7039148860fc847b0b65221648e8989110a1bd290fc74510153f762ea83c11fb948761518e44a437143c0c08524a4330c047784909924e2422433c8d910cd485e7368e430506393290ac98911ed484e3f683af0f262032908c03901ed483e2e388c18bae08b42c185f2839f094c46041c5839e14e40e2520d8b3a163c0ff520ba2ee23428c1c5152305456628a9158a187145486152098cfe15c403f841909aa112a903c8d707b148161de83d2a4070bf458e495792b2255a900c54d0aba1f4a8ffc5cd0dda20228fec7b10d161f3a8fdc1ab22f547e62e68808a3ef19ec3e351f58bb61ebc41450738a2a172c3ce9072a3e3202c8f887d2a3071e448c151f385fe34428d1c569234514be28a85cb0a5d47b60da85dd045208840f081dd021647b2390cf3f05461c828f8c6e90dbe45d28f7c5cd101d47b60c991ba924b249449388d507b147ae2778ffea3d306ac1b7828f0399479e0c581fea1b3175486c51d78a2a14ba4bfd1d712fd0e762e9839ca3b315d48ec51e58aea1704287818b0ef614948f1d1bd0f85445e2e99116a39b143c0c591cca3c3067c0cb8022a3bf19e422551dd88ee16ca8edc5af0951467e2e785b90fba467a8dfc5bd237d47660e490bb0f85475e4c0896ca37f1f743d2850f0ace1dec8df51d58b7e062c0d39100a32346443df439d873a08228e9c57d03b9469e2ed91a6a3a316942d3839ea39f143c8e6c77b0a49472e33c8740a39317042ba877b21e1435e10490d707ad471e25e811ea38b43541ea51c3814e403a8e0c5d7233946fe292890312122604493896d131626143df88170e4e1ff28dec68912d946ee04d808f004546e619183eaa20b1e9488250eb8b9e15b42dc90ea9187262446151b792da1f0a8dad12512d546ce20c890d931224342a151b18f661ed431151af8b3a44728d6c5d70a0a15fc2f748d791b2235a8d5c98f11f7256447d51a983161dec88051a78fce20a28d2c07d039942763ce909ca347062c0e451738baa0f048b951a18ada16ec2f2519f9032449c2f2519d8a1617d28cdc5dd07923f92297c19d0a5d46662b891978cf21f1a2f0c56b09ba17828cac5190b65464e33086ac8193032401151918a7a112a8c7c7dd223946362e284ff0bdd45be1d5916ea31714fc0e3518980fa071a8c2c5dd230945ce3ee91731fb9461e2b584df0bc546161e18fe4a307172c29751819312261c88f511b8b76446a8a2c8cd11aa26244938885124a451410450a18a2a42828bfd11b034e24a4104888f91b2223a8bec5c50a0217c2462c971118945ee2dd856f223607248bcc92122ef25c443a51758f621eb4311517383c6447286cd0d9041145c63ee9114a2df1fb4406516d8a8621c44c4890ca2d7233446a8989124e221449282090b22179288ac3bd222a447a86ad0d5130d45a646683d0a2cf176c1e382230b6220a289cd1391109459625e871ca2c71fc43f78622a25b14643f78770911b)) (q (ReplayFast.packedGroup 6 0x25ea9b9c7eb10114a9643f910d25494dc62e4915d0a5a1dcc1fc9204a6df246490f9204a6db079c0ff536ba29e179a9b4c095036e4d1a93ac6e924e94d9e3d68770a6cb16bc25353638c8e10529b0c5890d461f5a9afc11100454d7635187d0a56b4ad4292535b882a190c253535980ce09e29abc67f248d4c5e20c9316a6ab1fb49a9c3af10213fde2748ff6a6a302940ec534f8f5e209a9a6c5490ab6077a9a5c7ab25514d2634e8622a323487c48c9190a68f16240ef5031869a40c41aa534591f6248a9a1c1b503c14d0638084b9096e14fc99fc59b040d4cf61fc8522a677018415d533987f21dcc8a8533783560dfc8d153358cb61c728f1d1e30a4914ce03e8532a6671bf440b53318ee61492997c5d303561eac4748991102d4cb625991ab102d4cae0d38103038e4ca68bb92dc9bd337a448653278aba088a992c41902064c8c96e5281a5021492991d21f0895462e90f8446889b1134225851f23154c8629f81cca63f16b4254531d807e02ba973d2e723454c6e02e80aea60f1f743d29306a633069c98bc10313014c561e493138fe620a2988c829104e0ee437e820d096e4c3e47d888aa61b1fac2d9521b8ee6486a985c7dd102d4c26982846aa60f1c0440b53058ab21f5a981c03f00721292980c57503560dfc967910110e61dcc34488090a4616b41fc84a0a5ff12840228414a5fb010407b52fb8b32205a97cc59d10314bde81c9125235f46bc7ee50098aee402223ec47d0e1a131297ac6b50c4a1a0c979c6d9125e24da978c7dd25df1e9440b52ed88661efa8dac3990b65447688e91b51fc542ee96790bb24894bae0fa8226a5d300ec05752e7908a264a972c03909454b8e31d8fe90c261e82970d21509714b7e0689042a5bb222447c8980a5b74b3c85d8fe2a58b0f04962911c8a6719e4226844b07f214fc29e81c70f7e060429952d98daa1cfa96bc7a51031421e3b99086a48b0dfc92252d58842131a969c7eb10194b4623d84a2a59f06ac1bf81cca59b1e948cf52cb883212d2488c911126d46463bd867923214b2623c85b2a58f16042fb52c59322438c10652b9a5722402961c5810bdd401e2e0818b200e4732960c1a703ce081a95fc5b70ef63f7c8068520a57b16ec2f281e72577247495cd039040d4ade29192b58d12247c2f252b38a461a2448f85e2a56312cc39d88439086256a951d2a3105d4abe20c91dea55b06e401152ab8f4a4aa63ee8818a54f07d411052a5a41a2002951c6fd097146862c286a7234211aa950c66f0fa94a7e23b84c4a36f15a43bd85bd0a4a44043448541236d4a763d385690a1e1dec2de8fe312d625b44868689086a14824a3cfdb128e0c3a94dc59b09694a662db877b252f178c8068524a52b06e40bf52938cce09e2948c6cd0e394a3e3f3882aa51b20f4489528b8aea062c8e69281a1fe071a902d2050f7d14ce3b9853290d720c443552718ef63f8a902c53d088947a63f38826a34315643ea518788ee131a8bdc4830b6545ae3538468a28b226442b80eaa213017403184c6819b0dec06650f18ee61ff2873c03b007e14b2867c0630abd40de2089150a0431dcc0c08530a013170c2f74ff586f647a24c4c78721cd26062e8928092f715f493848798b1221e24bcc5cf22f525c62e7916a92df175486749698b7e43c24b2c5cf228911be2ee846e92c3143c804495f8b6e44224aec379240925662e7918684b718dc12d494f8b9e468205bc5dd016d0b2612482c8929b18bc2014949850e40824a0c28f206d24f62be9002924f0f0c7fa420b8baa082a2f4c5cf0bd10cce126833284df092413742c584960b12163c24b058d0b2e12582ca87ff0fbc1ff4259848e096225ac5d10969149628785248a43143c29045e78b9e179a40cc5d31031083e2ea820e840f1754103420d8baa083240dc5d31035205e2e98816903f174c40f44bb8ba212ea25cc5d1097112ce2e884b2896f174425b4257848e095a474c92711d12196493886491e7249c479483592d220d2436c96910d9212e4b4884a922325ec488483392f620ca498c97b12c923764bd88dc912725ec449492f92f62502431c95910c51da64b8876891d725c4475491992e225ba48bc981122d05ee4c0817a921f262448c48cb9312243a41fc8cb107d24b6465894e9237232c49e48e59196239242ec91b10b9213648d884c91932534464486f929a21ba48ac9791229107e4bc841e906325e4418492b92f2252242dc97910b51da64b08768923325743b4491792be1da2302c92f0c0924564958604922724c43024911925a18122cfc9190b3d243e48b859e8a87244c2a148eb9222150a474c9150a85239e4878542883f239c20f486991d2107a41fc8eb083d05ee434817a800f20fc00348399072001a41ac835000d17862e785e0a51306bc104c5d50411178e2e785e2a2b315e42e49158903b174c40e4fe38f4e3f8a7f0c5d51fc143b62ed90eca2fb175c8be51c184764702865c5dd2195437e2ed90dea117094484550ab849642aa84fc253213d41961289064913b094c44e52878cce40627fdc5db1ff510561f984148ee314643b8417f8a3605fa135c24f04d509e612882788beb175c2fa45f38bae17ca2f8c5d70be117be2eb85ee84ef094413b427584a209d2139c25104e514ce28a85328a5b145429645318a2a14c2263c5d9098d) (q (ReplayFast.packedGroup 6 0x34d233acc871a3608fc68e867503160f0c692d1fb1a3f0e9c9ec4d1da1f234e268dc22f27ca3202643d0e10ce92e7e6968b9f1a6d2c9e68981ab06fe2c9a63ecc8719092e8621a933d1a352e7e7ef900d23992c9e0c591b712f234c2003c0071a192c7e00580ae87bb4ef452a40079a0e303c1ee800694ab069c0f38569031616fc94085251202242c81c88832246081a1eeca5507ba2e724d0c18b0b7e453458f43dd8ad2062c2e385bf04660f743c787ab247e32141bf89a08f1f15a40c585c70b7e079c3c74adb831616fc1e0896e8f1f3f744438689266245ba1eec5690316171c2df823307ba28245058c890f1e32141bf87a713434ef48f1478f8b8e1e3a1eec3dd03ce062c2df914d266d0f760d385690316171c2df899f07ba3fe468e807d277a4a021eec1a703ce15a40c585bf0b02347c94283dd07721dcc10490f50a49267e2e3823b133e26845938b2b0f1f16043c74a55846608ec52a8b7b03ce2b6c5d59173175a3fe45cf8ba121f22ea25d0c4e10baa06bc28785670ef61e9c33c87bf12d640e490a890d040e4c5c20b80f9203a2e8252ac18b046608ec52a8a5794ae31f46434d239fe24e2a643d3df190d31f668a8b29834e079c80391cd2516049c95c4a578f722ca452b91b694ab08cc11d8a5518fa34ec9198c8498fb15a428785811a46321c3ee85c51ff217bc63d84e718fa1c0420c932e9a4715a40c581e71a46069c8b9938b11123fe48bb93b69a4745cc5944a558ad2062c119823b1a4a2c9c6428d3d0fe60f14414854b0b8a3fe42f78d1d099e139c03e8a551a4534962c090f91656322468fc5c51ff217bc69084cf09ce01f46928a5588324caa003c0071a191bfe02180f6800f1bfc0039393181e295468f8b9c9a5f03440114d1f9a0e343c68f837f1a25347e7ef892122ee062c1d585bf123e1a2429287730392068c3f681f507860e84113909f0d92202a58fd337164d295e1bf8b2694ab16fc3928d07047e29545d28c811a5e062c0d5837f266e44044388773207244948d78a571a6529562df8fdf123e1a2452a90af0a4929567ef891d224a40e43928d070ee629545bd91af14ae2eb252ac7731fbe24848bb8d07035629545268a578fce0eac8b783c507c6168c2d391a71ff6059c0a783a10ab21ed4263901894ab3f7c0c58979123a449481c837f235e3212526d3371a790f7694283dd13931f9c84446ff9a0e1bfc00349c78c721f4237fc7930dfd243e3b986ff8b9a45ba33ad0f91a65001e9c98c0f1a3e1bfc6868d07000e2e940f5cd311a5e01ce0c593de800f3f7c4909177000e4f745d540079fbe248448c891f221a1a2448e91250b7e143c00389c713922dec5d4877b257e4e843d38525175a1efc0c683c70fe60e9c33c86750ce207d41cf833100e61f7c3f093a480e71ff448786d72749001e7ef892122ee247c344887f0b7e062c8e685250a46321452a8a570efe08bc0d58b27038e01dc03e807303fe07a40f5800711ca0ffa37fcd0d0dfe2e7241fc4bd0a191bfe68f9393181e343c68393e51a0e43e42df818b0f8a247c43f81ff03d607a42ce818b0b7e1f1448f86890a460fbc2928773124245dc48e91250b9e143c0d591fb12f2071c668802b267a2c7c03e80731a42293400387ab102e243437f8701107d2c7e59593e1163d4f962df818b0f8a247c34485250ee6148c4909177123a173c287822f035625e40e391fb19a243e499e8c8918f64f863d584351219347e9c98c0f040a08fc68f8d0d27c22e945d58ba90ef64afc7ef83f9124224643d392690f7e33443378679173e02a49f1c4fd08d14f868708d0ea0f71b2483d53df86fe46da9eed3371a75347e6868c0f2726347c5ce50e1831616fc0f390e10f89347e68390f91a3e079c8b983c1244e34c268fc1a7031616fc28785d5040a34cc91387c512f247ec1ae891d123e2484668890d0d1245dc2928523038e1dcc21a933d1a3d4f6e98784b8a7b34f34668513f8fce44fc3d79285104e0f748f853d78ee624647f153d581960b429e9d2f712394f4627484c8a79f0fdc2d953cd863e0f8a9e5c3b907c54f268a78fdea4e349c49e3d0dd1fbd4f1603f813ca78716dc2f153c18e2613129dfd1391fbd4ef63b9916e83c7078c40e478f8fce1ebc942882707ba48a43eb880f0f1e1e1432d93a8a2531dec96d4d1f98f6347c8948d20a777196c8b153b980fa19e485d53b7838e01f468f46d18da2035c16853b5918e231487193b3931a46ba9d8c7a50f854ebe30482d08d2b1a5434f8622a75b20fc00353ab8c824ea63618622a74f43747f153a59226238c1ff53a38fe60e7a9d0c7dd0f4a1ff43df8727102d4e7e82683fea67f040c99f84b6a73b1a9c3eb539b8206081a99ec07103824cf48d05399924245dc48e88c3035607240e6818100e20d44160833104da0dba9cbc26b001209da9cac2931ec54e4e9c98ba30ade349a9c9c5690ac62e929c8c07b01993dce472889a9d973dcc28f8ecaa71f1c5c38a8622a70b209c41486fd07724e1425c538d83e60454110538b83ce3f729c4c1e7041140ae222902b0f7d10b6216855ea70f14848ded1bd0f7d4de690f88eb0896068c9bc538591fe223c10548e991d225d29c1c8eb13194e0623d84a8a6ff4db480285e4a6fb453c2f2537b818e03da9bcc07103c14dde32f8fe8a6eb1084262497ba26a) (ReplayFast.packedGroup 6 0x172c3c891508e231c4421384c4a8c3172423b84e90dd61044250530d8b9a4c32a2fc4170dfa1332a2ec45f0c7a00fc20a545b8b1251660ce915ca8af15ac26885e2a81b15aca0654558ad617a2a29c06728214dbe2b8867926dd4d1626b870128a6205c29b853d0bc64d142595453931e264447d914f096614d42f1544b8afa026c0cd81da9e1315ac26e898699eb19ec33c8cf49e0b3c2477787351e09001e1d580070fce47ba003c5cd000d50b60c591fa9dbb0eac1f24a5993b20dfc52c4e419dba3c8c78a828b1c813b7676e827f052e392a76ece5b05023d1252ccab913b249044fd4a5386860e6a003c6f9075650b476e86d5001e007400383e501ee056c1f140078fce0eac890942d1dba0fdc1f984a3099e001a4f1c4e70e391cfe4ab8922800f50b476e91a70fce0eac41586fd0a964a141e68a5314b20f941f1909d05f6001c52789e32866159c2df8a510bc61cfc491542d84a60eac12a839a9dcf10bc3544e478c86191c4054e3d9c7a0a5414482a11c7538f671e829b0506391a71ed42d1c793b761d587e728961734379880e9c6b38d477382811db9514601d80b2a89f059c77c544b8756469c3f3882b289646c2a26c28304b1512e36186cf27fa203aa24c14502be131aa23c00900260682a22c745216d510e10980cf0231510600a8017236150fe322826aa87b0c441f152978ac64a5a1f3c31707cd50ee4338928a87308ac111543786fa4d62a1ac4e70bdd50ce11c924ea86340141004d2d9a5a1f1aa17c095004550b61478f0ea6b315b433d924d0bc9080e333935883f707ec2c88202a85719743db54298092008aa13c56d0bc9509625b94238b1a178aa10c82b105a1ed48b1541d8ab606e40dd941d098d507e08b941d822a008aa0dc12d1d4150663b99158a2f315bc26f807d0bd245e4967491192221a0aa0bc047009614b2a0ac6150c361c72a09c6090e39504613c87b50cce20baa00c3b90dfa3fea641c1af0f4e15b41e08c8327a74f4c2f250c3923245dca004b038af24564861877303022c0a126c249049a0dba39fc9570e7d503e2c984b2a81b16e42f1540b911623ec44485d50206106447594098b2612d2a03c575039150162bb85c30be54ee62ba93b8a80315d4a008fe2a80716642595401a10e07229ffd125102d2c0e3d38b02a7fb16942d383a083c70f040f1938aa7f719a413c4ddd8ba206ac3d38575083201f48fe8ddd22d911fe7f5847f044e11bc2d78429098d11fe2ad81bb098e11fc01153f98af2430a9fbc041008a14b29fac6791fa94fce47d8542a7e318e415e53ef813a024401153ed818e04729f5c56f0bc943de3f990f6a7d3246c44d53bf835e079c1e093bf04114f9e11793e587860f9a112c1f504494f862a6855b08d54f7e9df9288a7bb3f8c86e87c4a7b310a408884c6a76f127c13753af8c8e11aa9d6c4330ca24eb29d0c7ab233d4ad62db92b4a7273dcc1ff529583e24a529b9c3c304494db62e686f9101d4cf634180872663213449d532b83e216ca993c1ab12f14c5e3b991d8a6031bbc40752ad83764ab2929c5c524a54ae60c5856924f7079c8854bcd8ace15c45e65167a4f617cc2a5854d22cd23a647487c6a4f7169c2d283c7264e0f1c41451b38ba246ca52ec5c514b949062df81ab248149d60f39256a4a714042fa51ff8afe14142fb51fd8aea01f496751af80e2119a8c6d3db041d438620c90e0a293411442a513f8dde0be2230c56d08c1442e0d3914924ad438603e932aa15f163c2f2500d903a401e89385e288c3159c2ba8bda88a31184228855e9fe3197c32e855e979f158c2b48565179d37065ef856f1b813f76125825a9a7b1eac4c3c9870bc534ee0d581c89a6f32e41e08dce9a6b46348694d318fba49ec40c4d2da1ba178a692c00b05a1347e06082c49a3b13cc2fa4d1b85ba073a643c0cb275d320e2c8858f07392ca618882f8964b0b3c3114b038356476252ec4ff0be9296e2208efe94af22a44594a0b89c6179a504c5bb26d925c61dd81af12e20f4a0f5c1eb1a1926862a485ee933f20a441587b324ea44f43c7c79b10150f7642086d883d72e7468381eb046608ec6078007164a295c92985c7031608cc11d85bf07ba2c9c3c78c85160631ec03e84ff0dda4c021eec5c7031608cc11d85bf133e0f746448c850fce06ac50543dd83ce0f744d0499f8b8e08cc3dc8581258628244cf8a550ee647f43e892290d2e1d4452d8a5d26e5295e52b8b271a25295e0c58a56964f16044814b25846608ec5928c8314aa1dcc5938d370b8e45ba593ca550ee6079c5948d350b0248a48b98d38930f261c48e41eb83d6341c5938ba58fda2e9263ec87f22152eae2e686ed09412ea61e183e2974f062c4bc4ba587564482593c0071a21282e1bf91010ee647fa504cc891412282c89f41eb981e001c0f58b2717392e7e3bd87c2964f4e4c5938b9e974316143508464964f2c9c9c98d0f031616fc7ef891f0d1214943b987d10d4647ec6684b9f9a5a2e7c0c585bf1fbe247c34485250ee6148c4909177123a174c28781ab0f5647ec4bc890d038e2e8466841eba726001c68381eb174a2eac5d38bad21f22ea43bd8fdf124224641e292691a3d07ae6079393000e07ac6834a4da1d21f4233ac66104f107ae0c58675173e07ac7ef892122ee29348708c7d078e062c6924b9f973e)))) (q (q (ReplayFast.packedGroup 6 0x145c2af52838afa06549415575866a05fe0d9817eaae706dc0374f958a3e3e52ab8c05d007202c24f8c9f113ea008a302c19d26a1023641d86048117022c000808c8f831f0429b87c8aadf02ac0ec52d589e24b52ab6c5490be155ae2e99125121a165496b556989ea17c42a4854d098e16bc1105473851251caab3c5bb27a550de3d39436a5b715d496d51978ad6465a85dc57521754b160d792c4a89b0ecca1e52978b6e4a5a967c29329054afe315944c9b8311846e052458ac64afa3b4c5752489144e2ba92ce82f7144c0bd45118a221da248bc511122d107e1f8841e90d30fc443455478bb6551aaa2c3b52a8955963ee911ea88b196ca2254358b8a50d2a1cc1b5287151960359464979b15d45e6425b8b0248a2123c24704b52536018894ca37f174c8df52b38ac616dc959554f836a553a89cc577227150ce2c19432a2cf08cc8b355638b8e4b0aab0c7ed2abf0ebc84e555d866e44b28d4c5c12351556e1bc90daaab31c04a01881aaaaf1f741df90fcaaab223410555538bc21374491955192ae1d0aaa7c22b23091ece3da87b322c644f4415508f8a2a423aaa6c4d1083212caaa5c355069a1db43d0547783ea17743f69476aa9308a40da81e1226a46eaaa3c51707ea16243d7855eaa8b1e4c4055543814a1ab2aa0c503094554fe3d58f08a4bf0fcc1fb925eaa7b15dc2e19150aa570fdc30d83f50c2a13d4a95553b87e60fdc2e28501094154e61f983f50c2a18342bf850708ca119c05486aaaa6f0c5c90bc3b307d538f671e9217051e0a6c78b55358b0254ce2e285f2aa631ebca44552f89fa5472a96c3f31f8f15f40ce852c9f8b3f147ba872b1f8d54ae38d84c4aa531c6c2665517856209aa7a9c5b1101d3cce5428e6d8e022a4271ece6d1ea60a0479949499c7a545c4a48f150526392aa93c3f307ea161c23555258a062eaaa91c3930b6554863f685b2aa3f13a45d5c3f307ee2eaaa8ec3f307ea029c2c38466aa3713dca8cc3f707ea4f02a8bce3d1caa3c741408f3e97430fcc1fa8ba0a86316dca1893c2aa1f0acca6054fd8af614b2a76c1b52275534e12f83110585522e0da855ea72f1e4c2c49228a6930e0ca035299875a097c1a748ef89a648d44778742a273170c29650df8d264d224b4c56912d1201632d86cb0c451ffe3ff858f100938562c190de9be337c46854e0f8ada4a626fac5e72272082a6f8c103163937be2c7859d22fd37962ba87a7035649141bf896b11860dba674ccef19d21dec6784de38012002c0914de195162a343114d1b8cc20a9431f93968c6b0d041cf415582aa382a2a3c25504a60e8a1c4c0cb1a3509763d5948a82ab378c1e685d70bba05547078dee82ab38541e681552a1e53f20aacde3079a175c2ee94d3071237bc6f88df5048653b40aa81430a8e37846f28349005218d412e4e159bc60f34a7f85d70bba37bc70a824329da05542a383470586334282dc05720b525061248940a87f010ca1f4e178ac64f4a707c15b048518d631b86350c62383c24e8e16aa0745043ea54c18c7e3836021826a8a8f175c2ab85dd0a8e540c0ee4de39bc60f342ed85dd079638326f1cde31bde53042eb85dd079a090c0a78de4aa2b053c08f55138cc209d2a88c767066552be00882d09bc737bc6f183cd295d543ea7f85570a8e0d1ca8681de9c2b38546fd550d8c7e0ad401e826aa93f0abca724de39bc6527ca69ce0d298353046fd54cdaa1a2262a4fc3cd29a604940b08e0b293e37f401783cd1bc20a5c02894cd01062124449948ea99b175c2ee94ccaa1b2134041549f9be20f342eb85570bba151ca4f550b909a2262a84c85b0211541e6318c0318b2320c633550588c602c270acdfd053e3852a81c24302aa077aa80c6bb059553fe1d68e0aa9fb53b46f75263834e498aa7dc7011ac553e63338274a9ef1c0460d54f580ce09caa79cc8b1a82040c59654f18d6a1b62a77c4af1fd953b62eb85dd048153ae01d80b0a9d3018413b54e780c209ca52bca570615539603094e38cc209daa70c12700a2020aa6fc8b529bb4114a4754db824a08faa6cc49f2961535e94382bca9ab452407054d38bae177412154d187960e7aa67c7dd21f953360df8240a997014ca5454c98556531e03094c58cce09daa61c0c1059553061e78dfca97f110c34154bd824a047aa5dc5d90bb61c7aa5cc6bf059552de39794b58c9e1a0aa59c139061152c602b94a8a95f176c2ee83caa95b015c13754ab8d76224445382c6a953195413754a78bb2176c3a2871ea94b1afca3c54a38d7e525aa50c0570ca609baa4fc34703be0902a4ec7d70fa61a2c8a0545b8f32516a9e1c5632785526e42588b4a933246c4525497818251e6a3c8304a92b17642ed94938e4a1c7aa48c66720c9523e0178256a137426c165548d8b0617caa45c1af07824ed41b954898b121f5aa43c5850b1202caa42c03107fe4134071548380523f6a036c06d00ce131aa40c6c905ae427aa3fc63128fa411e82386d8a8f702f4a3d51658d86199c3a39164a8fb00bc7ed547b8d7e0c24a3cca57059551de2e685b2a8e7015ca395475a0c60392a39c65320b70c2482d826ea8e317e42fe86d8a8df021ca36c8e5109d51ae05e82caa8d3160c11b917ca8cf106426884b4a8cb15749498826a8a318ec32d86cf1fd21e1c31141d180be0744a2854638af6) (q (ReplayFast.packedGroup 6 0x49a432887be9fef176423b84e90e223fdc37586e123295ab618c95868cdb109c336534182064d02b55d3f922b24c5e0c09316ad53400435451cf8ab201ba328c5b90ada143c8e79245121a00d4314865108661a0c1ff96a791ba24da9acc10312654cfe1c29358a5b31bf496c4933a67e14fc25c47758eea24cab52c77b0f7d5a8e23b84e526e95a8623b871723295a7e03e813ca847222c81c88fb123a508c25a55e58bb21c448ca5461a8c257928cac62320264652a12c88b207223ec48e9424ad3b11dc27493c0a31713448c59456a6ff16ec9bf569b8cf2554a8ded1bd0a4949b68ac840524d903262a981b701915a66213855ead2f3fc435556958cf6491ab49c1b30326076ab48c7e722415a3e0c58524ad1b062c50447b38f6620a2b3fd1172cfe0f4ab43c4dd2d0d5a2e4b283d4ad1313742f450af92d642bc4ba5687923a5152b42c92d1149435633c90d4a6fb4df446a4ee99c723b7c1408ee8aaeb064caba5683821a4002b40c1af07760832873c5870336439a857d125229e42bab3fc8cf10fe4832b3ec73f0e8159ee3ce90a0acf30a1ca655677875e3bca1cdc25504a60e6ab3ac6ed26a959ce38f8f0aa70f019c01144318ace143c3df938712d625d4486914f0862178ab38d6411df259be1d68d06acdb06749fc566b8de20c6c17c566983020762941d2830045599e3d3837d24995996413955d2279598e0c08a0891ff23fc4478206acc3190c37d565f84be0c4c17c48e98aea0dfc3d388e8ab9315642a586a52b9159762e485b2acb713ac8c356598a1211b2b2bc6110df5595648c87bea55746c42af5103a556440cad256538826128a7f9c1a71fe6081a853c069214d45fe2dc917eaca3097c18982b8973f159c5cf53578ae24d5ab27c5672c8d59362818170ac97159cb24c77b24d1591e3bd95daac8b19e45b456438dfa55b2857d0af25ad55d60fb9574ac830de477a535ba6b6128aaefd5df167558fe4638bbcac7b029418981e12c770b0c15c81b70ce958e605096378332076286bc3bb035e435ab1ac2ff19c158ce280903eac4b24544b156159ac6040c59d4d1d9a3a082a829c5030949231eaad96250ada583c49488d71242246448e88c320721e9c1bc83bb035e231cb0a8fe106e21f1c1eb820d0eea07b402b865305120ccc829826eac4b589460f563188ee13ac25356018b065802b17c8d707a95896b059624ac5b0eb477c562ba4160f62b14c3ad1f215896b12962787063bd2a0bd0c111114fde0338118a1cf103487393f7282e0132b12d55b16c9588e446820898d731ac38984f30b46169426296218ab2209ab0fc56d2c1d56962de95a4ac3b0bf41ec561b890216ca936c4fd24d955b62e284e72ada4a7ab0cc4e70be1584e208953ca317462c49048c78f4e06bc1b688c7229e438cb095617818e05c2b0ad5db12d625d481c914f2c273f84b08c5910bc9583e2dc85e4ac1b0ee498948438e82210c25c5207a40e25dab05c5c5291955f6181957cac130e0c9115607a04a2b72222c6790ae22464222853d2331581617d875aac070bfc1ec56018a1617daaffc7dd222d25c62b6837912e157f61be8ce4abf70df467655f984be0be26aecd710e263572afbce8d1cae049c75755f5860635c2af9c2fd19b54ebe2c380ab04be4d34aa5835520624eba902c571240957c605590108f371e6c3c58622abdf13cc80455ed81b60bc29c3c567270d57ae41b8854a40b14844838689205225b490255e98cf61f02655ccab0f85579e18183d8abcb404c2d955e3877e4aaaaf0c6790ed155f646883d8a14315dc850509587ea425299cc7a52af91f264298848888b246490f87c926721112aefc3031af54be646883d6a0770e0c2ba87a5077e4be268ed03b027531ae38984f31a3a31ac2f755dd89ea4f62aedc7a706f21f0aaecc6390d51575646890c1870624648bb88c50ed23f8c9a490c106da0dc43b381772ba919ae4a080530cd5575e6b882ff19b5575619990531281574e1aa86412a9557463bd8800917b227c45e8332ab9f0f2c1d055cd8f6a20baae5c4f11ffd4c063f39300ab9302a423655c784f2109c33384ccab8b183430a86aa8f6f185430f87b72aed570e30686150d5157067f886a8ab7f0ae484582c2aa5318541fa861b07ee54a28f1c56723c556f606395bb80ba0462adcc31107d556de892881ca5f31f0c4b59039224a4be492b526380f6498aadac4630d6156ce0c095b184be0d52ad7c0c70231026699d8099058501ae139827500d619a2ad6c24f04a60bc2ad5c6791f913fa616182b90cc23fa2ad4c3c52b0a17ca5c8c37f1721569e1c682f29653097c59455a58ace473aa0dce3928363bc25c8c37d1721568e1bf91d8ab43040c25a559f80ba02b2acec6090c321e82acdc25f03d5560e15d958305854d7e086935eab330c8c1f45597859a0e82046c36d06e20ccc32c808ca76722249d9435186fe1e9c48c88c51fc60db43b9833106a1565621484ccab271f9c4075591878a3fea99dd33b0585563e18c83e2ab1b099417c558ba9a6097c99dd33b015d56261e283e4ab0f0f141f155858a964c4a819c5db0fe640cc1d0558380c209e2ac0c24f069955fe2ba81cd0f8e01c433782c0a21f0024005811889db15fc276910eaafb0efc86c859d222d55ee2ba83830f8d498e2ba9262aaf3097c15c557787ea) (ReplayFast.packedGroup 6 0x1ac2b99c177031d5cc673384411f455cbe009801902395cb639787351fb14aee0f392bb0bcd5cae1278251057134b62b68d2cae5301acab957278ada4af26fac1e71be9409e1189026a87750ec09d57258fe6477423b8551094e12f44165723879207d49898ffb0aba4b7c1135721a8da0ffab8fc56d0cf2178486e87beae3b5c747c0872d1ef55c76398872f1f915c6e8d584b8a8a701440128127010d4b6e312865308861ccc34152658c5256144a0520391ba227a8f9c00b0239476629c853f0895260e0fa87f322c24b7c1d048818356341c1c1955b18f2220448c91771fc6501c99b877303023434a2990a11a1d2206683955b18f207d43d381ab07062344440892113060f4c1ec895d129e0ee417d8d171a1e1fcc9e292db23b2334493291f32406342411891fea5b706040c58d0d0aee4284b3d87731a2a4b6c2e088010b3a08040998b1d269308c48be51d98f4e06ac68383832692476443988450ee61a244bb87690cde1fcc31a90a11a1a473468a9719875e451a31ac2bb068f0d1c31a5453a8a6341c1c187c51252235c4909177123233441ec87690542144aa29cd0707061f1449488d707b20bec1e983b903ea24848bb8919077a06ac3d38d170fe655fc9e2d41128a606ec11351d78afa475a8dfd1670466345c8df8a5d1a2146fea028d0d278a46fc68a9717a49e15348c253c5a78a3432b8acd0f0863344c2188c78ae2715b42f45711a42a449425b570f8ef640eab86c57507061f0a362c6c90d8a0e82b85c29528f95c2605d80e4ae0f3c6c79182891e215c16334842ca28f1f9c8a343718f560dc2b4fc22d036a4a9a276c6a7015613b297dc4df2d3d12de25c84b70a7a4beaab4c1132ad208c42d185a7098e156c11056f992421e940d583bd2181163626c9359123a5be42c644bb841a082c29f85410b36167425d91ab103d5c0e3f98826ab0b227c46e83feaadf0094312954988820ffa6c3c1252d7e361c2708d9aa75b172c3c8916ea38b0ef48e29564a6c30eec0d791ed83ce588a885c50b258d42768f681f12a9129263d7936093930c0c4928a0a8ca31b2484f4431981e320c68b81e70ada10c468a83b5000e1f9c1dc8651213a2e74686837f0316442a218cc831a2e0f14ac28c0f2c3e247c3448431173a4734686892122ee06bc1bf9407030229149ee4431981e587c1d38c831a2e0f144908919086234342be819d139229163b9915c939306742b687a724d21efc66893cd1a2219e49fc8d088ca3553c63c83c51906345a218c5d50b7e1dec0d787a7148a2724684960b1a1e10c433c8650948b1e9c0d7877b03ce17542b3850f148a292411a8239163a343c7ef9245256a24744908187031a40e44868919040e1efc08180fb01fe4eb24e4c9c92ade499c687556f8ace3f7c95a892103022464ab7926919a127263b9877b1a2a50cc1da8d0f1906272468b57018b761792a12c77b21d54de6996859326f14f160c58c0e92df062c4b7453b877e449481c853aa6b3485481c935891ff0bf49e245359116509447d8535097116362f385e90b1a23fab7fc5b90bcd24ce0819039242a4a6c1dc882d0dfa24ca81bc4d90b234a6c48e85908f2b1e542bd9036aad308c4ab456b38ac65acaae4c5092b9155c60a09570a6f315c49bc53718ae24dc2861c37f218511362b9844ca32315948c8529d83564a72aabc5b92aad5146129945096070dfc581540b89aa502a894c56722514a062b49280931326248ac5661acc2128ab7ec761091e1d6ab7dc4790da55bce03886a708d54cce180867d027a112c07c84170a7a4ccc26656dd840e040c6b253058a924c12b50c5db2d4156860818d60a61f06bcb6e459182061364b7985e90b22163429a820b261e56829fbc0d127ed23fe29c88feadf316442f348ff820623fc25b562fac5e24a2b7bc2ad065914ee105820d0b3a14eab7ac4df28a95bce26c85e725362472b78c6a10fa1508e3758762930301f4735495989b2040c2b5895908322474a11921513015bbe3d887d6addb1fd43fb90df20261ec43ea4ead8fba200a73dce7b02663ab26edc39d1bb5434e3b990d2add7176c3f993cf094e128c3219194add30dd41eb5625ac4a1e02b73c81d0a7a55626f7c87122ee40e44908deeadcb01c48d056e3884e131aacac4772b295b8686f831305855b6e03d96daadbf138c9c84defa7d6164492b439d8ade069c1e087ab27a637bc2c8839cadbb1eac1ce536b8af645728c7c5b9231e138c9b58990819b020406656db86f60732489c7790efe244ab6cc017003a0fd408c84c6a537485481c8103041a082c29f929aa25f138c89756d781564f82897d12f0bd142be2b690aeadab02ac35293e0ad9f1a64b6753e18b0e4f840ef56d384be0d32b68cd1704be338ab67c68d0c455b361bc83bb07ad5b2e23d80d8ad932ccc2718d68a79f145c9e756c78e264f42af4c3812bd15b1627185e8ab6f56dc48e56c3a08a51f26c2cb3f09b23612b5fd6bf167e138c6c456c189be13445a056bf89be13745a256bd8b72434a48bc9172519560612a9580ad77025c80856b989d65ade23b84c890231be440856b5834e4d2247ec8fd10055ace2db8520ad6301c40ef56af8d4a11929e8c47727a1518628a85d908ee13a438894608ca315b4b0789211232247c344891d0ef619428eec5d923b9104e209852c8ca3))) (q (ReplayFast.packedGroup 6 0x60062b797ff83565b6aa30c5c928c15ff611b878292df16fc4b7518d83ce463243bc07d10ed5fee8228246aff315c4a0557f78c721d1437d57f58382009c04454998ca65262bf9c8a1128152663419499207922a645482caaf574004ad0d5a1192d1a1649d884f0d0a0dfc0445265888200ac932554980565522a88c65300ae5eaa8c9c2ad232505de0bb9510a167031c85957f191ca213c04457ef8ca65eaaa8bc03d2a2d5fb621780aeafd702947f756e985fa5ba2bf4c7a721815f9e06d82f8afcb08dcb3857e391a2487c8bb91d9a3b246928dbc18b236d5a2e0f385bb2d155ece05582bea1870674850488b8356430a25bc88f1326222c47d81030e0212da984c2392f653dce2c293089db73dcc1234e319dc23b6c1408e30afc3019c08e52b9848a090c0da92ea92cf0eec1bb92b891c34ab42af420f835e1eac1e0820e8973106426a84b88c070fbc31983ff11b623844b387810c061d9c0bd8830aee75dcc9e14d318ef61e9469857dfa74e509abeec23526a15f6e2e6880e9013062c29147918b9614543c8946320e22022becc2412ce156deadb87c4afaf1dec95a57d58f5e4c4abe9c23b203d5f4618b93e6af9f0604be551b5872e46d2b47c5bf2d1d5f3606e883111b6100abe5c79926d55f262df818b03f95ec635397b0af8f135496557c58f5e4c52aabc1e72aad5f0e11b90f2af8307d40da822904455efe0da8229254d203e37c880eaf7b162484e57bb8142077abdcc79923ad50eea1d85e6af6f5ac409e57b581f204a411383b907a95ece1d39588af1f097cbc756bd814a077a05bc0b700454f2e3b996bca5f345dc97c525783ce4f2c92b57b18b0a11b2bd7c4bd0e3d5a5e31f9696aa9318a4aa457ad83ea1fcc1e483a0ae93195435f974885932284453903d0bfa0b22bd5c26f29321a02bd4ce711faa11047e157a78f4a2072ae6c27529f25732bd2c6ef101d5e8e1e49284af43172420284a0a01f02ac807579f8366064c89d579d85e2341a898d1310f89595e09381c6a1af079c86b54fd86f2445298cc6bb017a03a4950d0570595498e12a8253074948d60da8220841f502c107513786062ce2069c0d302393eb682680e89be306dc86748818c0e595a064c1b30191141e6878507173a160c4308fad047208b411b858318f2139c08f8df11206341c58e8d1106560c0c75745078a0e343a2f5c67b070a498a283cc0f226e341c7d685eb046231e44408d130b02079c1bb83bb1fc24ae44448d0d22ee40242e187990a0e456c68481810ae634ea2f5c1ab1102344c2c085eb10c317142f745eb89fe2c744408d13226e3eb427c8d0900fa15cc2f584cf1a0e1604688832b0606139c68584192632218409f80df10ee48d447a884506ee469291acd0d083248d422386770cfa0fe4201953d2272238c1a58899048e3c7a43bc4190ba215cc287818b0b7e4a040e3877310e221dc48690290f464a8491a53198ae6487c8bb8447038e0fe40c0818b29fa343289bc1bf1f5a0f340f590092632220468981bf1f5a0f340f59009099e303c1198c7903ce08ec2c084e7163a01f42b981a71a164e6c992940b1fe719bc89b4881837e3eb444083cd03d640247f9931989f234227f9c1bf1f5a22041e681eb20123eb411d8b1d00fa303c1198c7903ce15d41bf8ff31be213cc9dc8d109103220460751bf89fe40227d9c7731f5f171c3f683af10193eb6b058b9d24ce1714684857314ba344492985f30bea2c742c084cf09ce01f46898d0b0cf2106491a88ed2072485498c8c79237e341c19583031de13ea632e8ff108b610542bd86b09f4f3ea47d68fa50e4e3e9a7d4cfa91f5e1ccc7d9579ba2e635d2bccc37b1f215e5e7c88f2d04fe3d3abcac1f304415e4e7dc87bd1f610f6e1ed83df1df15e461e28006af1f0c44a6982bb00c25042acbc09701461e3e011908d2b2d1ba6374878ea31b106426a810323195e3626d9358af1708a493557898b9a1be49aa57878b121ebc0da85dd045a52342d085a50b4e157c9a7906104415e161168782af0716249ce53678c461aac8098789066e4d9aa8ac21b2a295e06318947ca6e708cc9b9571b8e025c6c98356198b8a5862bbfc2cd00455df61bf9198aee355143c989c72ee123662c488d8a59b15b4966577ba6fa0f52bbcc7dd2ed95dde9648622aeeb139cb5b5773ae222472bb8c80d0fa21f4c32e87eaaedf06dc04b900e839306ac1bf81c8aedb0ddc88a51178f4a0e0c88b480f8fda0ec4407576b907a22b2bb4c5530a8a077a375c6eb0c45462e2b584192315271e3cb89c6aecf03bc07a8022a74b0fbc9d25765860e22d441b94b0a10b421416457638f5e20b2bb0c66120c910063198400aebf18f420a54c38d76530a834c43b07fd1e0e2c185f68803147c20090690f0524b64968708aebb1bc4252575b8ea642dabacc45f2e895366a6c8fdaaeaf195413e905aaeab004400580b0aea70b6ca8657518022002c056574f8e5653c2ba6c72929e15d2e06090ab0212217445648a5914a22bcba4c26f000a0b2a69dc3771a755d1e0d7820cae8b18f435757438afe17baba0c237291946962b991a4ae7f161c84a8023012e119ab9ec3c7000d5cee02e93ecae7307c4110573784725232ab4c4f52ad14b460db8229021e0882873c0a70b0e172420293f909fa439c2338195212a03b496857358ea6) (q (ReplayFast.packedGroup 6 0x2474a2b8a6a8643140ca9287f32faa0ee400b87af21f2176c2ef800f0a2e0904c2a816d02de521c190848b03ca2734509922722fe27fa1f4c23507d112c653684b12f8a0fdc28b947711fa279c30d861f0c2a1834c3b8e6d1bc161de556954f07862774c2b91fb148655361d398249cdb1eac3ee8a650786553c4e687c5123a449440b8e6d30222a129a2c9ed0ade54bc4df48fd87ee145ca3b98a711fa5de454848fd87ee145ca3b98a70bbe6184c5997eb2a5e432c1dc8a9127421f7488a856b06ea28da258c61b0c2a23f425887af0e3a458270cc377174d12c647e822f0452177cc3083f70a2e51dc536861b0c2a1c6470c89eb13a22aa45568aa3316a15bc3ee84d7096138661fb851728ee08a4c3b8e1915a2276c4ff84d70e021f147e7891d09fa48548928ab32a9a166488f4e19b0ee177c11498610fba62e4c3a89bf13f6179c2b784b18e024d1448e8e192e2212c499758b9b0ee08a42ef9861316262d2c3bc2290bbe6184c3b8a0313ba615c2f3856f315b24848bb8d3a91fb5f1428183f3045e08a42ef986107ee145ca3b8a6d11fa2ab44f589d115521f74c5a891f10fe443440186d520a6128406d85c903f6062c54d48fdaf8a0fcc11485df30c20fdc28b947714da62b482995410daa23f4c5a891f124221fc886917731723ab440189dd30ae4832c5cc9db157615bcc5bc18b1a7562d63e2986c91fb177cc3089ff30ea280cb7f87dd11f962b6be282290bbe61841fb851728ee036cc5998ad13fe5de450158b393b661b44ee98b1923a62be8929564b15b1f1448f887f03f606040c598572f965de455d580787e60fdc28085c509454d660fa93728a6b16ec0f384d9020614d49ac9806b1570f0ca2658a9847650128f3c5bb23cd57162c383f307ea119423380ab2b89629e30d861f0c2a18346f058a58ef608e478658a38ef62adac50c4a10946627e07986faaa830fcc1fb9540b13b06040c593f9157555062e49540b13727543bd89dab1332af43bd8ad4b12f2ae43bd8ad0b12b1dec55958939cda2b4ac48c30307ad61fe26c84d713695abe1f9800f07ea005c2bf96af0a0a61fac47c229238706d48e1588d8ef629d2c45c3831f2123a60d588e8b1130fcc927c79d2a7947a68f4924eb10f59c454458858462494ac41c22926a15d7628180f32eb962062e4952cb0ff02b423351e98a9650548f45633846258ca92cc801221a4962b57c3f307ea15fc28296aeb0fb0fcc00783f7003a17144818ff909fe15dc9ad84a10de203dac3dc11d044d61e64ed807d1565615e1f981810316615c55e587789a2135c55a850915a5566630d86152b321c72c3ac4d109ae27b428489fab0d713444d9552781561a9ca935861b0d627dc2e085bf30c1518e1f98aaf28c62acac35c5b930d561ce14e828b1e81582e116960a90ef21dc54a5871846e4d42c37d0572a015fae11497eab0db515c2f389d3099e135c5d089d8b0d716ec2db985eb0d306d4aa358678a0a2e82c32cb271ff22ac2284c5091741296e52d8f06b0c30fccc3058638e023b12c30cac128c62adac2fc3f3001e008400e801713e2518c4ff585d87e61e64a9e585b83ce453491158598fda4f3ac2bc57b0f3214c2c2ad3150379614e27f8baab0a315f429653cf8bba07d49e757d78ada0604beb584f8ada5f5ac26c5c32a592ca61d98b28b097175c2c09576b093185400b831d04ed3b761178edca4ab15ac92a4f538b4e3d4ac0dc1a730351b1e3639152b08f0f8c1f58149308b086cadd58438e6e04dc187584185a6545ac1fc6bb28d560f60948eb8b0770ecc77c58399af243cc6bd56a58aca19e4b5251f3801247ca698c37f1a61568ead18b8d00fa3352ad1c07b00fe2ec28e9c19d23a54aa60d587ab2b4514deb07853725513c2e3808f0ab06f15bc9d05835845e3be2c19c4cf2f0960c6378875eb05f29ac2688a6cb05b029433a582b9f160d5c7c85829aa9e33441178b9d06f63bd2c13c2911e8119d615c8675058540d613c9034b04b0c741f057eb836a5faabf4c5cd23b93b761e18edcaee7135c380977286430c843518762a7934f244c856cdafd223428b4c303077a5b9c8b455d586fe06ac3d383bd2baa0f5aa01c7a706f20c0c8cc8ca92d994256236846908124252977c41909a61c04a0192ee92e701f433c84e1233225cc4ba902921724762c11c27f1ec15896b4788090c665892b5ac1812d69142e285903ea00b40140fd582186f2435a488c4db1221607e3cc90a0adcf449490a870109b65b9a488c3bf09771c0425b81030975127e24f94828efb0e0c8db47778efa1ddc488510b8462442a9edc4190e02040c9ed939a8b2f502c4758597273546262b99188a653040c26a8419034e4ca48d2581d8b8a5cdac0dc573264b01f499258198bbe141ab82c5bf23cd41be8379704a4830ddc920496983ce25a2866c1e714124334104532b8a364caac0bc4e9094960563d8868b0fad4eae3d887ad0ec64eac3b0514ba296071ac09ce511c9209f471f50898fd24222c08c323045e0fa28dcc235237150a605391c32ede07640d994288da71c2c369580fae460ebcbd654238d32508a0dec017004206f4abb580d83560ddc97c91a4b0173d1414a8f3ab01308d4acc5807840e247429c85e2b00b13f425353bb8f5e5d8c9dd88288b57176ca7c806b0b564d3ac01c2372215) (ReplayFast.packedGroup 6 0xfb4501807714da003c010801d002e1714be99737023626f44ee985d0206615c0d08e9c841f0fb42e28a8907da16042f78501041e29b41fe89b10206005c03b801d02360fb45448b27102a29b430d861515461c643808ec0841f2a241f6858114da5f4cb9b85ef30ba133c10789f5166627540f381a7164e3fe455c93db155d083e54483ed2e6e5f4c536820f1336040c4cd89bf002e01dc00e811b102a0fb45448a6d001e186c30a8b271ff21c644fd89ed015e1c0403e8e28841f0fb4544820f2fa626a2107c00f07da2a24b9b802130ba06842c085ef099e005c03b801d2fa6046c536810303ce20541f68a890c3618545938ff90e32180c4e98565041d180e08185690316438474d870130c914462eb83f70a2e171ca9044b59512186c30a87af0e3a5c0a1fec3ed15120ff454889e70c36187c30a860d0dea223c4c99565247e37821feca8907da186c30a87af2e062c9c38e40fd89b612da03bc07714fa03f454484b507fa144459397c515a514461168511164e2762288c511164e27ea288d85d06ee06ac5938ab9234621c489295650a222b421feca89096a08b4c2e80fd07fa29b4be286030e021f7c599899913360ef43d5837703564b9c40e47df845a0fa44e64603b0ba26f45018abd13ba0c0cc2b85918ad20ddcb158d3a8a23171cc2c44b5aa6a2a2220ec9db07d30ddc8b440fd87fa2a2420e84b50a2203f44e88b27001e00844f5985d153606840c583e88a2326c45368b271546136c11689d130ba27ac0d58a9b1ff227444d8858110ed12d600e8017023a4d6220ec077153a0f0c20e83a92b1e01dc4fb8a8921f22b1caa789d714da003c30d80210c2a2afc38c870106422adc0d0818b1dad107603b8a5087fb01dc544836514f90fb603b8a7c86cb1714118901e837b1ebcb81415b874e0f8a07ec1b5003a005c0de40779512056c4d48a6d1512056c2ef807701fa0d941f683fd30c2107450185353126270c55a81af12b110761fe8a6d09b20f042c843fd81fa284a1f6d0f904850d9653680fd06ca005c0ad801d02363a821b2c103142503f60ad8a6d003a005c0da80fd037b047495340fd87ee145ca3b8a8d30d203f454841018ac613642f3892911ae247c8868689123a4854290929710021ffc01a859d0b321f843ef862f28625ed4a3384b5083a4e9207ed8692a9e13642ef98610bce247c886891d224a17742c481b52aee1e8c1f987dd1032205c1dc8701257228a407c89c301fa447c54d85c92796454207ec4d90ac6143c3ee85df30c2179c48e9125102e1c143818819242a24842c485d107da447c4ca8a950832519c486847506ca06b40d880fd2566462c0c096b081fb0fec1fe883d251a244c2884077939a2a2403b856f14da13642ef98610bc6003c190815b002e02bc0de80fd0e4a143453a8101130227b2080c1ab124245dc48f887f123a44940c591891a762a5490690f9142e2ad207ec00f002e02bc2b784d90bbe61842f1892122ee247c344891d0ba2003c010801d002e06ac07e89f113da143c20c97c5121a1eac50140fd835615bc2e880fd03162abc20c807d2f8a615c3d58ddf121903f60d596db23122ac45578a372d1e1a8c88d407787ee145c54481bd28ee15bc53684d90bbe0fcc1fa85851386618419085e3123a2484892917700ee27ec50c81ab2db6071cb798a3e80ef15bc53684d91512177c0de89c313c261842f1892122ee247c344891d224a186c30a815b048a43e438c83c3001e008419081a1085e0fdc28b947707e6290c380971101f2040407e92eb0346277c4ff989d15763b3c0e3968f142e01dc2ce8602948715bc1f98abd1406062cb4781ab23f61dcc0e396e5148528a6569911f154527860de858513860fdc28b94770ade29b426c85df07e6003c01083f530c20c842f181a1123a2484892917707d228644fd89ff035660044f086a708d601c40e6837713d643e44ef8a029433270c2c2856f07e60fd40c5989d157206acc008a390d4e11ac03881cd06ee2a6c87c985713bf1c043d5930a87d329b4be294151e663b120dec15b0bbe29b40078021003a005c08d9861064208fc0d08a190b0a270c51489df1442062c1f48de70f5e06f2514c1031d4128662b784d90bc6247481c800f004206842ef823f002e02bc50c81a7273625640f389ec943328644ef8a2111fb01f447e4a178e021eac40b49c389f62e8247ec18b1c5914261dc938887d328ac536861b0c2a1c64c318a2482b7056c2ef8a6d30c20fa4284987514060f043d588fd0fba261c2b5934491fb177cc308e1730bd14261f4815b14da142447e8e6d15a923f62ef986103ce0f04ab392f7073a4f7c2b5891d30da54bca31450987d2079c0ad84b1a2e62a421f4c5df30c2056c2588a6d0ba2277c51587ab11fa285c51487dd2a4a289428485030646286420c856b09a2515c4c38e11123a0ee448683e90356270aa92c701261626448a787c50bc2270ca978a18945328a4736c5cd242523f63d585df30c20ef447e952f143210642b584d128ae467c48e8a29242a4494a929559144923f64ef89c3064206ac1bb8ba714410c861f9857b0b921e648a8415b8fe60fcc30d8615269e1c74284850306421d24829815b305e3c02190c6150c361fcc9a7871d0a120074258801702465f541dc85df30c229b419095470346284c4f393892072))))) (q (q (q (ReplayFast.packedGroup 6 0x276c0c5851f1d8608ec4dd4959801e0fcca9e802103421ee44b8820f2b8625644ed8ad1031619e47694959801e0fcca9e802103421ee4ae1895913b2069c0c5928b1da21104769497187e654f43dc820f1572570c4acc6791fad147e26a90e087570eac53e80770202147c532979104310eaec2983aa91f3171cbd246038b0608f228fc3ab30a629f4080897100ed14460d792bc87571444bc883ab2ce201da288c0770202144410c8a7c8a230eac03b8a6d0c36185428887190a3e180c47c8f0b140523e6080807714da23e4a19967091f3003c0109889034223e455689d115361c040c58ec491f362242e3916f0ee63c2c4ee8abd0fc30dfc8ea46038b8e2a8ca19916f280a1dcc52c451fac8201da288d1e9075701dc080851f075629f428881e50f721e9c1dd8fe106f2222481c8919119a180c4fd98912332266ca9c89ec8c0701dc080955b0757147c1d5810100ee29b454e89eb0a2207943dc85d10f4e06bc30189b128d254e4c4489d1152a2a6c5e684190a1e45b499b4603a7363fe4bfc8a948a3f0eac080807712e229921d5c10100ee29b430d86152f221c64301856d0fc20eacc3f85e9123a40e490a851e8757279c11a97910f72003c30a860d07560c5c18e984902c209ac3558f331c7a28ba1d5c56d2e02247481c83ab24ae27323f0d7911521180e30d86152f221c641d587ed02021f843018ac70b8e50cc11d8a03101a62244ee89bd0ee6295455e47e1957e171ca19823b101a62244ec89fb136a1dcc52a8ab88c0704041028a6d001e008400e80170e0229f4a19823b3112046c0d08ec11dae040c4cc899b03162cca28fd87f150a4d044d4421999062a42080c101142607d400e801712b223e428f8a6d00ee284c30187e1043207d428889d1155227ac3d3837f23ca501454d495994da01dc50986030fc208642a6917c91f304749b9451f94da01dc50986030fc2068c10c88f903ea14441e687b907e6003c30f80210c1a3bfca0281a113021e847648f0d0a3e2a344ac89d491f3284c3f0841d8aba4c5210cc55d034607d428882310466086447c9313083a276c4ee87a706f20ef4aff441d87e60e0c20e8959130244e4a9e87a7262d25663d283bd2aca43044c6441d801e005c4dd8ad5083a0ef456896af015e377455948f9846607d428883f313a22aa44f587a706fe46a454d9139262e54f23f0ca13003a005c3f083c923364bac118811c8fc3284c0fa85110c06177403b87b90f6e15842bf85770fc223e48c28fe513a22aa454d8aad077234c247cc231046626c44e88aa915362a544f5807d03564a2a3f0c0770f72284c2ee87b70aee180c1e68a1303ea14444ac80768c07284c2ee80770f7206d430181010b061eda080c10114f9180e3f08a12896b23e44c692ee8203284c080954f0969162e3d381ab121912d64df80770ada177c2ee87b914da007400b83c3138a08bc4e1858b132e17a448e892122ee047497589930c06068c2ae89d7096a01dcc2a989893af10642b685d10f4a24342878a74932f1364c3549939386271403b89971325270e4e2822f078607d403b83f3003a005c08e92eb0a9a17248a8852d0ee6270c4e649c587860e9c1f249bf80ee26fc1e1822f044a46142a689c50f72185430683a7304a1aac19193e6938b0fcc1fa8465029a11aa4dfc9bf0ee645644df807714da271426784d930fe2ccc5d5877b137527164e289bf001e008400e801713ae27c403b856d0bd224848bb83f306fe3e540e449d7938a01dc3e2892122ee275c99b8b3293af1f144909177123216ec03b933727221da42898a390cde01c4a698a4e938b26fc03b83f70a2e50644ea877b28ee276a4dfc9bf139a01dc1e181f522b24fe44e1c3a703020d141cf87f327ba4aa450149bf80ee27344cbc99500ee4e9c7ef4995a7ba27d24c9c3f70a2e51dc03b87b90c1a2754007802103420f342b68fdf124224641d39269138a566caa547df83164ad2080ca1314ca1f7c5488101132a1f7c03b85dd0f72264c2bc8997036a1eda4cbc997123a587c4a789fe932f4494ab289ff13b65be44a7499382021f7c2ee80770f72264c0da857d0f6d264e0808995132629aa4cac5cb30b1264e536807709a2515448e9125242a4bbc49488d71242246448f910d0f4a1f7c30d86150e46279cc5389cd150a16ec75683832af60f6436a866f2c09040608093cf0fb661645468a75284a01da080c5b50fbe07d403b8a6d096a040454687dd311a43aa080c61f0f7218343d08aad132e2af456a9899140626040da8f0d020208a44de495992b226065568abd15aa280c3be89dc92b3186c30f86150c1a378453297791399223ec4a8aae90334ae411247df90321fcc9e785b500ee15b42f287df1242246425a800f0042007400b89eb13fe593c4f847df8fbe206453a48779fc640840e448198fe617249e747df8fe64f3c2da80770ada17944909177266e0f240fa801d002e20643ef89d090331fcc9e785b500ee15b42f28921123212d43f0964713b51f861e481f5003a005c3efc1b52f1661ea301caaf13da4cdc4e944b587ee145ca3b43fd8c36185438e9590841f17148e0987c80ef01dc1078a1287db54ecc4f9806841f2a241f685810bae29b41fe820f0c062ab43d797d52e0612d4c25985507721bf4c3381a3300627ac54a918d1361180e54490f9041e) (q (ReplayFast.packedGroup 6 0x19e40c6822b1e0d0636535800f139a48ec4ef8a2e804329f44d48a6b13a224a443389e7124245dc90f891f0d12138c0078021002e0634aa789cd015e0c8403e8a750342062c5148e2f0e5e11320c6c13d25f601c40c689cc85d723f417590f915110bae55888fd0c2a183454289a914fa138c5548a6b13a2248449189570a661ee43548a4b14d619e453e973d151a16e41e1861513522744491895709c6003c00b8aad0e765a6c37e82fb060228bc17580af29a50bae11583e10fc20bacac14aadae7a2a3407c83c314fa26a453589d11252219c271807707e60fdc36a8aad097a2acc395813b25f6036c4e684a90b4e50e2559d3f514d52ab636a8aac8a672864b9e90f915120fd403b83f7099a1bf42639177243e24645358a850c2a18343dc8532956318543068a8514fa26a447e8aa914d627444918957124245dc90f891909c601dc1fb83f5003a005c08c89d3099a286437e979121f22a24299c6a90cf21d04558853331022732558ca890cf22a3430f860d14ea1e843bd9191025a3aea554c077003a005c554811920012aa647e83c3150a26a45548301145e51345254aa994fa26a454284e300ee0fcc1fa8ab31512161455880f930c22aa44948867027a13948d74ab394fa2a144d484e300ee0fccb8989291246219c4ab8ab101f204ec06d84e52d464b642524ab1a00201da47eca8514fa26a453288fd1512279c2dd8ab114d62acc4e6838313912ac65428a7d1352138c47e8a892e26248c4ab8a9d00ee0fdc1fa86790e821bf455884c4956723f403b84e52b8923f647e832114e923f628e8ab314d626a40078021002e279c55a89cd015e068412288fc956b1854306861b150a187c53e8a65156629ac4e8891d224a40e41fb85170dea284cc348a912aca51dc6f04ab394fa2994542832114ea3f7c48e89292072235c4f38ab32a4e28bc37a922f14260ef4c348a909567299453e832114ea3f7c4f3892122ee158cc5b89cc95632a1453e89a914ca2a245588a8d0b720de44e44ab18fda2a142678a7d2e26248c4ab8a9d00ee0fdc1fa801d002e17349e7811909ca133453586fd23952abe03b83f707ea131c0898a130c1a186c53e80f907e662844f385c914ea158c2884533899e15d403b84e50b9214cc5354aad94fa16e403b83f307ee0fd426389f701f22a1452584a1094a03cc4f385a70b92036c4d489d314ea138c1e496ff2876247c54e868921f250e454491cd13992aa62f38a7c953b2994542830313512a560638147097a5f82200c0350801260e1e4898294db16ec95d49b5806e26d252cc02529c11f7e2b187de839315d40e44a5581a2611228fc5730a3d1b4e3f886d2901315a44044a518c5e41a2201c6370805293e16d907a948708ccb8b4a398d865fda51bc1412b7928a62b4968e93a70fdc4e94a19aa5201da501d52b00ed27fe170950e93f70bb4a1f47958b921e524fbd51900ed27d6a8d807693e3497c03b49edaa3e01da29fd0650c22427a046c53f011927ae38a96a093c31fccb32435183560d424efc3112b15277626d934093b7159c8de4099801202624ecc7a52ad5275e0fc903293ab03ccb3549d3adb201da4e8c56b2d11100e01b84029387205c8d584b8937f0abca7445398606588c1ea8539225d26f601c937a936b18dc9c98246936718c47ed499993324524bc04999805e04ac07249979e460a3c78849819c62265c4c08ed8932f0a1c14298128827172420949959d963e224c9d5330a1926061488ee28e4326044c98721053e0a7472549939302392479d82a11e8926064c08993050e0a2472d4993930239441478f6093030a14146828b1ca925c64c089712e0e0a141468f1c93032604c05829105323cfa4c0cf111e1e0a7c78a497184fa0a0cc1149599cbe0a04793488f8bba16cc2a9822290ef18c4a4147e19e0a1f84395872f1e051f8677687271dd512c67ed85f929590ff62dd8df48757466c2ae9160841f08dcb00418d8b1208ac9a141018b7e037c0c681fc80ef01dc1078a6480ef01dc080955b13cd08661819820841f0eac107810113ce079c25898a6841f083c0808a6d2b221bf42c689a92b220f1410c82352b31083e1078a7c843301dc08083ab13ce083c0f383fd04322b048b98ac687fb01dc08083ab13ce083c4e6857507fa0fcc87b854b14fa253c490891922ee21da1fec7e107fa27323f0d89b0fc2253c4909177266e29d23f0d8a315810ff63f083fc896f097c81843fd932a2ada107c3ab00ee1ee430f860d111e1e84c54861f0756183403b87b9111e0fcc3d09139030261342e185770ee6083c1fe85ef0c36185438c89e70202005c102801d0236079c1d5807714da003c26784f9015e12dc4d989b5137a15c433c84b50f4a595225bc10312e2256425b870130f238a24acc9d912b22ac24b8cab513ba25662b8851e896f040cb8d84b70a7e4e6a447cff907e654f408089e703ce0eac03b8a6d111e256455d917326122af24acc9e714da01dc08083ab111e1744287856712b210644b887a7035e23ac444938b26122b524b8c07702020eac4f38a6d314a223a4acc1e715664c248b98ab4911f0fcca9e800f004206844ac89d3111e2abc0c58a551d8e08ec4d9495987e654f44ac820f179a003c01081a10f72625cae1867909a625c44ea81a707da4c9459943ed8c3618341f649718ef6) (ReplayFast.packedGroup 6 0xfe42e697a11e025b2476184e31af649146bc4ec39672491459d49f18c7a196c74d8b351e0238e409a8e80934b1d343f0863d0cb618344f684c31d3626944f8895314f1269632d86c30e36209441194a71d863944067907092a72a044a989a49d8718f422d855f0d5215ec20a910f043a41c26aec5c924fd1f8676184c30fc21304a24865b1d9212946ae975b062628e2764cec309861f840a584c128923b14764865b0e9a3b3c18986ad0c721292767ca3909493b2676184c30fc21304a248d5c9d3b18fc15986ac8fc3196c3a687e10e363b3c30683c51d91394603290788fc33b3c3f08ec309861d3432d860d0c12394474e8ed11d933b241964ed187860c4451b8ec50d593a761958e9d0651394672884a49d9f39444ff84a49ca3003c76782e31ca13b3e32d874d0d861c6c3f08ecf21f20cb2767c60d1d9309ec7644ecb8c7e0acc35547e18c1a3c0476583c30fc242a43a6860d1d9e12944ff8a371d3a3ba472a4ecf9d963b0c260865b2eb60c4451c8e9d1ab93b2e3a6860d065a09ec1598ec9856e3c0471c8eff1dbe3b1e21d89b49d3b031c1e183112131254e2718f008fc30f6c761860d01f20bec1dc89530226494c6a287e1192535762e684a28fc31f8460f49538e9a0cb415b832b1d86130c256865b0cde1bf430682fb1d3a129436a86c30c721c6c74d8d5d166a1cf44a986891e0213846a8916b08ce1be46b985790b0e35d46b38bb7239a307a74ec74d1d3a0caa761c65b0e9a27b47618ec91d8e0caa764c3c3023e3b1e0a284a49d8b16142334ec38cb627b474e84a49d77135c7804e9d8c1a0b9477c4e9ba58e17dc2bf86a89cab33742718b0e9ca3196c31f824f0d861d1451c86230e361e2c896833b2111392e15494909b831e7c8ad44619b8211842b1856917cd38f60938b0e97232e446b54e3186fe3e42717c037128d38b6a05939a9c531bc407984a69c230fd403b89f50ffa1c4c2664df58c7a18ec8a84de7923a5c026f0c56d0ac6372a6efc63d094137761bb91309a63090477c4bab879e3e425d0d79719a12b563d7858104b618ec3eb4ad38b821f6c2d2887f221a07fc843880095a319149f84ac789ce11dc97f927e9583086c0a88242957f338c1e08c68957b0ef46be4abb826603aa55cd06306112ade094905a956b16a42d084a88a2f094c28c85170d924892559c28929412ac602b8249114220c430094ac955f0a24af594a0955b0aec4b88cd095232a444484aa9854e53a254ec21b04812a464539500951b0ddc0414a8591c6251449d94710d0529d6b53868294d7146c0d04a65909a22dc1824a4b8c560a0c3298682945f10bc05a4a138c721d4435649f78cb627c628c85170c724ea24f6c74913cf1b0c38e49d380a204b404349d1855653924e6c03b05dd26a62d485150b424d6a47ec65529625a1438448218c0e182438d47fd802e007408c47e183ce555225fc5d90a9e12fc2d9461f8e3642fc856460d8436053c1ef823d0486160ca1a95148a7700a412b950b011114ce35f94cb20b20b2a279c3952a4511360128135010d0bbe0be81a085d757d459a42e7887226d2105c2e7065506360fa93a2801f01dc01084e9031a29f4010861b0c3e1854306800f04162a245d08a6b09be0bbc4d4420b8042186c30f86150c1a0bac105400f8042186c30f86150c1a082c01089f71522063453e800f14ca01dc1fa83f7098a1bf42268a89174229acc58940c889b16e42b6900725e1003e00780210c36187c30a860d05df082c03b83f707ea131c0898a13004227dc54884c50dfa03e40c68a7d0fba0bac5448ba114d615ac4f39701257a24742a093fe85d7063453e802113ee2a4403b83f707ea131437e856d25e226448a7970113cd003e01089f7152201dc1fa83f7098a1bf40c68a7d001e29ac5d08a890ada27b4546960f224e4bc2007c9a9031a29f400784df1e01003e4e9822b139a279c0c68a7d004227dc548807707ea0fdc26286fd0c36187c30a860d0f8a2474892800f14d62e8454492f104172eac6f0400f831a29f44e689a9001e005c21784df00fa02bc735418d80422c9c03b802109e62eac03b802118d62a4454483f507ee13cc26286fd151a1f74978898b221a082c53a877b0b7a0632105c0772bde00820c6c7fd0daa27c2010c0770042139c2e285f500ee008427383f307ee171425183f5098a27c480e818d0bb2003c28b801d0c2a005c0a189d32886459c10b822d0b662a7407b882105de0ba4c258ff92bb229ac05797311f010636010807707ea0fdc30d86150e36139c2624021950a01dc1fb861b07ea185453e8021031a2994105871b14322a4426280f9022613c45098a6b0a765a1a105ca7d004201dc29980f90226284c2268077004214cc0898a1301f229f40c68a6505d62a141fb83f513ce079c9cb8a89310e253cb938151123a24844918541098a571481c891912ae1bf4535820b09ba19e48cc83cf0e8114ce010807707ee0fd427584c685d7008403b84eb155d06360108a7d00ee0fdc0c68a1305d613c496a951d01f211364e6856f034e4af44f342eb94fa29ac54284dd031a284c010807707ee0fd427584c713ce03e40d78a6c831b008403b8113045e0f0c112402191fa2ac430a860d0c362a1453e89a9155229ac4e8892312ae24848bb891909c614cc07c82eb0e36292c0108a890d52))) (q (ReplayFast.packedGroup 6 0x24848bb8919123a230c1d3856f088e35ac3d3876919b25a547fa88bd1b91111e87c8d6e86df124417c40cd87861f144909177123e443448e91250b7606ac1d387ab1ada1f7440b86fd031235a450b8d5b1a1a5a8c6a784dd019a336433b825f166646240c090d306a906263e2892122ee0f0c0ad9811063e2cccc008cd8820b2ed43e2892122ee246448e88c303560e9c2b784470cd6275c95e80f91ad235bc5378a7321f235ac3d3837f2efa501c6a7818906de40040828d5a93af1f1449089190b760e9c2b785df196a32ec87c8cb70f4e4f741bf94370ed21dcc636866f27320c7411f8ef48cd7275c3e2892122ee246448e88c3035615bc33592bd01f235bc5378a732d8e43e49e68d5b1ad62e44082940703120dba335c39b22ee24645108cbb21f24f3465b93130f663fec636923b0a26152c2ac9801194e01c459984fd0cd6508a4ebc3b9078a489c65d49cd8622097cbc79031139a0ae233bc22f3049163e2c78677183922f6198818c87a30ef41bb856f07a119de45e8676838b0ddc0e248bd875e22f44eb8a9b174635ac9ee87731e1634325d1c3af2f461e4c7858d2a95371f1448e90390dea32424ebc3af117a173454c8a9b1b322e8cbd183c92f5a365c9ee877326aa3c2c37986e32362260c4eb855325d52e8e2ef8241193e489c1dc92852ce2365a45ec1ab0f8a24a446b892122ee247489288c30ade1eac6a183771a760ef488f95b7039a0dc40c1836d07ae203e3f18287117a532a33bc5cd101e2e8a0e2c3bd0ade0f4c0e2976c8b1f2ed460e85cd242635ac9de93dc888f0e74648441dae465eb21e8c3d107ae07162c7937c835310748cd41a5abce234c43188d122ee0c0c03e90ad234a071409f84470cee06940d481892f99348e6918512a21f02ac16150e1860658ba864c7a71d750f4688f837707a142b603e97e307b139261418e48a14b12d4380841926f1164e9968593265d428ea7d8d82a13f17148ee44bf80d2153c2d984bf01a53b6e76d8402a133399c796829b1f61423e83c8970a10f41e46685081a0ea5282834c0530ca64cf278fd0691e6a39141508f1e89ef0fdc27b507b8b4e0e8a3f5c7eb224141e683c9069293e41ec7b1827d1e9541ee13f9826a0f33c9c78f829d050a3914a4f8f18a0d741a47938f1f053a3912834d0691cbe0a4472b5069852e4e52831c10910ba22da82cc5fb0e1140ce1fa83f7098a01da810c3352101403e36787229a4b349413550078d1e188a284c1a7145224041f190390a113f8e3af865b0ec513de1fa84f700ed3f5e006801f0342560227bc4f7098d3e5623b87109f131b0c3a290a4952302f454897809e7f3fc43574f33808a5d7a791c2fb027204b473d4f1da1f20f14355906b0f6a20b278ac3011af50f6e1ed83e49e23017408f811d03e650e4ba84f0f8cd253a2785c7ed10231734408409b846a026c0ec4f05836e5aea781c7a72af520ee3f990ec8ee30cdc3b848398b9215ec8a8436f8f4e4f741bf87690306144c0288839107a20ec451817782ee25041b747b38fe61eca131c009063a098c33a4eed87866042775d20d10053ba605491a09dc745649fc87730302342269ec3bd1a793b5e1db95b29da71604a1a497f8b7a1f741c187a50ef625fc5cf4ed187aa233446a9125229e14da1a8d17706a23b3e0c081c89d8719e427087409d770de490387c685a30b4436881f90b653a6e1ba87e093af275c1684e518f4614f49514ded8aa21b348ba4d0ba1be1f42684c5c125492e5e11694ec94d7162492544478ae6487c8bb9321088d06361e4818c93e3017425e814d1045269639394f092a718bc01883fe904b1c9c97a482381a204723f0c7e1171e0de45cb47e186ee0dfc677466b8e9a1d3c23645278c560a6c7ed44c19096113222dc0bd050214ca227c7850ee10b962e684a685bf0094335421f828a4fb210ec60d0cb61d3416f84bd02a65ebc80b871d023e176c10e821f1bda114436685c50a190b7e3a6865b0c1a1f841ed82df028a031c196832b1ca20ba4172845b089e1c6a22dc2df028a0f6c22d821d2145116e3f082df028a126c365874d07b6031c30e8045001e130428d845b004513068ee852688b7196c3a6860d028a031c196832b1ca20ba4172844f0e361c7c08b90a2889f53fc022865b104620948f784c10d4e113c847900f08b629ac25b44c18c7a1aa4864841485bf0f6c3a6860d12a60c9c26082df1df113063f0863d0e9a196c4a984c1029642a430689a51d3627c46848ee919b934267748f0109ae335a4d2c60d0e9a42a43f0863d07b613040a589530cb61ab408689a5001e50a47748ef519a60ddc5c649f19dd2336a4d2cee91459254e26083db0fc218f43a6865b0c1a0c4c4a986c313da28e438d849924a6208c4128ded23ba003c4d28a791a8a188cb208d7321ca0e3c3b849a59e0234444d284dd0d4e34224a9c9530a0e344475d8d0a92a7254c4d2cd072c82344a4a9c1130c7a0ee43538d5d082a01249a8850718f22e749138c0e89830f6c3f0874d0c1a0cb419582b3056e26946f685270982254c4f845278c7a196c38f9017023e176c10f845b0d5241842af857b23e61052260cded0c7a196c00784c113e23b0c35383ad0a4d3b262e491dc8a4f130c2ec861f05ee20949c780d1071a0f24728912d221e157c29393629d8718f432d86a9094e) (q (ReplayFast.packedGroup 6 0x4f3c9318d4f0afe13e4234846d0812156c21284bf08dd282e7fc8a0a98ff0e0c63f988521b65de465d4c7f8706436c6488c6d846206a2474c5d10f4e0dfc33c84d3233210644b588e9242a503a626c0532519287e27084b5243e2f7a50dcb33097608f450d8a1f24ce329c0d2c4e103492ff6102823d118d2f8e1d696d297bf15d403e92ae97bb12ec6a14bd98a7a4c8a5e6c6a304be560a5d1c0ab0ce92e460db81e09703585c0b7409b8332026a539c2352a6d29be12f963c948735bc6ad87011ad10f9e1dc858e87670f1c11783b307cd0ed61da85cd2ee120ae081841909aa4e1225dca210b8a20acad4926714ba12ec52194690b0650ccaa78b330be229bc65a8cbb194e32e427084e70cf2174c3d287dd214a32ba521c4bb144229cc52197db18fd29ce25d8a21105629cc537ca5d24ce54d42e295a91b9637146e68cb71b5a1f748c293590a9a03e43d5917d0be22ccc2738a6f1b7129ce25d8a211056297493385c52b522e048c293590a9a068c07c917d0be22ccc2738b911b8e29cc5f04b9197221e9c5e687dd174660ec68c4ba38ba62e8c5ee8db708320dfc8fe8de910e12e8e53793b917b12e466e48a0b17c52e063d39267170232d465d8ca719725df44b58919224a12d49789643195d12ee51084bb13875f6cc0c44bb944220ac52e92672a6a1714ad48b9128d2160c59985f1099e139c25d8c4f18a6314462a8c3918862e8c3ee87a50206270a25dcb3317be12ec6268dca8977079c1028bfd2466371c69b84bb1b752ff62b887a71b7a06bc7164b91944220ac52e92672a6a1714ad48b9116da313c6298c5118aa30e433c8ba325e2263448c876897471bf4380956d18852e46510882b2a6a35ac510882b0b8a56a45d1482b944217141e68239105613fc4308ff90a9643dc5c881ea97472e8c6368be097231bc418c85399fc61d7c5c884770a712f7e6d892331b5d2e8e1d38e309537125c74a482b905628841e682392fb607aa505d3b91b6120ae510823b166608e42e280cd10562a6c5b68a0b189e314c62890f90b023fe476992c318aa30e462184cf0fba1c04081981b1fe6270a54dc82b144208cc54d8cb51b8e371487c8bfc953728841198c91105628840f38ba304762ccc11982390b8a2f846e58a9b1da64b0c6e78d371b76133c25d4ba384722e8c5ef90f918db48cc5f14ba383ce2a6c5d14c4da466373254dc1a704762ccc87c83c50fe620a47fc854b0f4636b4a1a85731c5a36e2415ca2104762ccc11c882b16da313c9dc8ff9187120ae510823310562a6c65a8dc717fb48cc6e44a9b944208cc6488a2110561ee411d8b3304722e8c7fc8a9a9747079c8b98d6e90570f143f9882910563fe42a587b5286a0e9c3dc871d0c1256747c886a92f252e463b184a11e66129a54dcbe11b9629ce9dc8dae94e33db41ef8f9c94df1c044e14a21819a359a50ec23b24a5282e626823317f927ce9af900093df0cac7b649d784be5f9a46ac5bb141520368708a0a8dd716942d684a28a7311e439145378a061bc4bae945d0ec5111e0539542819b307406684470a7214da370c6e10dd51bb607a958c8cd7028415c45378b7614dc3768d430cd632446b48d6b2f160de44e48b328cd723542e687ed075e19ac40649cda1ba576a376c5371a861bb446a87f3192235b46b581f524d65e2c1e4961f06f22ccc9e2892911ae0f6417e8d0d0b1a336246acd6f1ada35ac1de92cc8ddb17341d786ed2d224d54335c7731ade35ac1de90af0ada576a2c6c3ad04be0c54abc82bb03aa12da29bc9cd1cda350c33585370b1a2ccc6b48d6f1ada0c0c46a49cd939a5f1450e8a2110f127369218d430b1216ec29b86a31ade35b41de87ab2222467c3b9856b0faa353c2ac84fb01565ec229bcd6f19b20ef41ba853691ab0ef4768466baf8a324229bc3d3119a2354892914f0a6e35b22c6d7eb192114e622380cd0a72350c37a9039123a253c6b5453983ce16ec2c68d430cd635a40d783bb2d1643344b2922f0a720bec0c08cd9166634349b4825f305919ae2c481bd0e261c3c385922900ee29c48a0458d8b1a0ebc335458d9a8634342c687931e1519ae6a1858d9ade555c6b64447819a111c33589cd088e16ec6b79791078a1fcc1d389d7166616346b5856d129e247c490887f123235a4b4a8d0d19b25e3cb3184b68b1b564437e87130b1a356a4ebc3a7078a08d44eb98251ad635a4a1b8cd893af0f14c04466baa9e19ac64849cdaa9e3242335c5bb03ce19ac9e991731bc119ae5d285bb0f564f4c64181e30ad6371437e87011b5a5a8c6dc44478cd6111a435d3ab0fa119aeaa78c911cda16ec0f383c121fa1f746b6458f8766563a0f7c4d72e2106261c28f90819b163c5da80cd03123072078c0ed01e106462ae854d0d461f520c4cd6d0f8a24a446b892122ee246448e9125031207d40d5856f032207bc6a18377039a0f646b787f3278a19ac3b497c51ad519ae17d80710cde0a841608cd883df0ee41e48ddd1b310646ab28d42831306ac2b7818913de27cc6298c2d17fa583c1bb83bb1bde247491181cd22fe40e401381ed03de5a040c8805110d506263e2891d2072324437a8d42819b033460e4105899a156c97540cd976a04141e181f5074e03340c484470cd61fccbd6818d278a2734b9148bd8f4e0dfcabf466b9c6237320c4c1890f8a) (ReplayFast.packedGroup 6 0x35ca708c58d003e603c6bf4bab8c0e1a6cac1499597563e722c6c51d08c20f240fa87f3278a007c3fc899524d638c42c685bf2f1638446e3cd7319be158c6e385e49c63007c6894e119a2616346f7cb3905fa337a6e3c375124931fe0cc97ba932b007c6bc801f08c21fe40da83c925d60e94101978b0b7e265425e91371ae62ce42b1977b09c627241ac8f50932b0f2498987b50a960e940da978b0fe60f3428e807720321c74bd68981023e5674195833b067a38c40ef8aad28ba26522c8c07d09aa39aa230c01f1776118400f8967192d11862c88cb908c116462308c7f1b8e0bec0c58590949b4c5452683a49bd31714273927e9b8f007c6bf801f031615a469d8dad10e645dc36a887f11a235e40fd8dbd01b6344c6d88cde88c3007c2308bba933f1fcc4cf44618316007c28e84610b7e35ccc5685e4997716fc8d190ff10112f3e0898a4d8f6a40624f0c1a9048a053c0de49c1848a06a24c0c3ad2f590e961e48ffa837b4c541e4855d25d5047e1e481f50749007e08f81bd003d10b67a9854686a7004c0d9842c837b0d4c10287af291229240de87450e9a1c5c43c824f04a626041d6908693030bcc84343538b121ebcc0a922d0f2e1e243d781bd262a1c2c38b8a0f0c45007e08f8b27023e0d4c00f8773040a06f4385870f0e2e45044b489ca803f081428e955d0e2e007c526471787ee3842228c71300ed0d4e228811e803f0954006801f049e06841a94451837a1c4c03b87af26260ee41e6931504821c3c385912b179e11443e89141138218660c5887488a31ebc89581bd0e2601dc387870b262a1a5c351874d29f211448a089e088a30054006824f140a02cc4c0411f9976047c30c85bf08a21ebc2c487d7286a1fcc87697030e3a406436181e70dea221c43f820101b6346417d8d11075a0bd2228c4511929186665d8717023d184e309861895ab0bfc63447178b1211443d787d70cde16fc38b87af2e065f541dc83030dfa0f5446989570e82275e26788608e2f111c12d8773272e2c140f386f5110e21fc886936105f6577c17f87ff163a2c3c10086d5075a275a223c7af0b121f5c56a825b046e5ff4ba084f50b4a169c41390ed088e07646e3834520320e8a228c5890f5e176c0da97872f0a23042d0855f08a24c1208fc717023e5f146f741a3a2c64d3a08fc717034632ec1e697c504865e7c2c487af0ac616fc2f2891d20721bd449488d71da224842e785db0a1e27244068dbd06ba0d6c6f4800f141e23acb1c841718f20eb412f8deb023e157a768c6f5160938c61e487f303ea498caba82fb06060bfc58e8b0f075a097cabc97ad0cd719ac716c0952efd38667ae8f6506b23cf238bc1a32f8a386208fc7f30bb6154c2ad81b700464234166847b01de16cc1d182f701b20cdc37386f70926047c3118717098938661759361192537863349064834737840d18cbb2f1637be2b185bf0bca247481c86f51929378665d81a30ac616fc2f2892911ae1ebc3f9891d207216246f087d70ee61e5c876895f088e06040ef94652f1637bcb288dca9bc35e2c2b185bf0bca248c4ab892911ae247c43f891d207237846f7cdbd1bd31bd46344de18f5e16243ea866f2f160294353955d0f5e37841ea83b9105a1bf43a084dd26c232326f0c00f05f6372c1d6929904be09541aa96e103020b3caf681fa9b971bd463c41a3997616243d787d30f2e1f5c6e587f321da111c6f087af26260ee453581a326c233020d1c3d5119e16243e987731a1206040ef81a323da324a6f0c7af2e061fcc2c487d30f121e5c2ed82fb2bae343c0078a792f0655e41d6938f28ca381c8374dcb8b1261a453c909c9a330eec0d796229977346465d83cd2f8a08f4a9a4d2b86ee34ec90595e6997734ac6e58cba9b9f0c0c9b04dcb9a5634645db83cd048a07d43f983c9278a158c2df85e51252235cb0383d507b20f341ac8ee11dca0eb41954d2b9a565f146e54dcdafb60caa6e5c9671925371e1a4825a8c33186438e4dc58df247e26dec3752c0536ee08996b89a335f1468c4db98226596a6dbc56903160ddc69d8dad10e645dc36a887f11a207ec1ec80db0a0e0becaeb8db1875a57e26d7c18b0ad216fc69d8dad10e61b5434484a507f220226d6c18b0ad216fc69d887310fe44347754d199a9e346465dccbb16f9365e1dd93de9ab7158c87d4cbb83ce0eec65d4d199a32353e2c08d378a02218268cc9671a3134ae0d58e189a33062c2b48c93315a1f12686c79304b532ee9ef8bb690eb0ddc43a8d3a996b4e3408b8022943735ac50d8bb48da746c416786d294372f7450d8bb514162f745108cb519731fcc1e488290a96240a65accb5196f23e4c0c4cb59ade32bebbc8d6c933f0ebc4cf4ca78ba215d48fe84d5083221c490a94090b15282e6b482199ad6282c25d8bdd1442160c10c94691666329c648822d1ade0de48b496191ab5329e5ee84bb1416288410c8c91193f08b49354219afca08645994a4387922062505cd69176a35ac5ee8a211416286c63f87a7035635bc1de95d521820c0c4c68b332f4e55a45214c7f83ea171c2eb83c9234e3fec2a585510f6a50d49484a1b9922079c3d381ab1fc20eeca0b4a0b9ad62ed46b48d6d17ba0e0c25d8a2118fe2ccc5fe95e711a224648bb8a1b2ef21da4289866f00e2282c59993b903ea17142eb87f30792)))) (q (q (ReplayFast.packedGroup 6 0x3c2c5ce441b83160ddc0d5897914f629dc5664333977e062c1bb81ab12f235da12ecc891ab634ca111c1b7011e07820f1c7ed0f5a0cdc22741218b9a455a06fc6bd1af6007c11180df06661af46c18b3b0f16163413d8b3b1b061e2c2df850f079a0ef43d5981907960eb412f8c9903ce4ecc97b81e3120a21f4a7d810109da355c2b281210ef2106c198825d2952227c44982571e5d20762e28ac68b1b0c0c3d5858d1222435c0f183750dfa33ec28784e708ee5a8c2628cf7082e1594090458d8f560ef463a8967245e45a446688d319624494431881d0dfa5dd4b5180f90b1a32b23c5d5750b02496cb4f81b5045a2e5c1dc9343033201c4933830301f200845458d57196a13846b1813d2dce217a3bcc25f25321d9e90d834c8dd3139c94f46bd803e037c19986bd1afa16fc36b923319291b5e3ee85df24b62e5c0c09565222a262c1ba8cdd0ef2141a35ec33301be088c35e85230b7e1b5cab2899121c63b4236bd25b172e0604ab291c513160bfc587877916391af600f822301be0ccc59e83030b3e4d8464d459f8606160492d969f036a08b41dc80f903c20f5403888d310c660cc09e4333803e143c36b878b1bb22fbc5678acb0ba61ba20bcc6590ece15a42e985bf0a1e58943c087e512c6207c45d86bd066605e42cf4acd8ba6143c374c1ab0ad21eac47f8871121a0ef41bb88c306e21964920836d0ece21cc34491250b7e1ba488f478b8dae2ef411186d7003e360c3c58aad8606200e1de88ff06ee4be23c5cae70c330ef430c46d78446007c36b877f1af91b5e11186d70eff5de4b0391c48daf088c00f86d716791de612f83ad221a21fc684920d03f61dcc40180db25321b541c682f68daf2efc0c585691a55037e3c5801f0446037c6bd878b0dae007c11180df1aea2cec1de85bf10191b5e00f82230f16037c00f8d8281bf037cab291c51322453c7ef82ea8a470c0c8e241ffb1623f7a06fcd7d0b7e037c77c83ad03fe148c7ef891d20721b5c181936119111b5e37a8b0c8a472d646e78cc283ff0eb48658d770772203459540df81be0eb468b40df879a090c0da85890b7e35dc2b18fdf123e24a4491887f0d1244344338957167a0c0c40684e31eda0ee440c80f92f6e04f409d818101be0374684920d03fe148c3b987790efe200c0f483ef0fa21b5c33790a90e823d3c1248655189929be1228ef88f17088c00f8a6f079a09143c58ef894df0f341228ef9075a29bcbbc8b9c94df0f341228ef91dea280e1bb83ad1759259e1ba8c7490030dd488a479b8c7a1ab2292cd350a491b4e31c919282431eac2e9938b035e0482111c223100208dc00f879b1b06259c97b88cd30720ef491786d319c1259e5018967159a5ef4663496792ce3262369c6d31a29259e11b85812ad25a7cbf5871f214658d4777814b2685200600f879b1b0635ec00f822314de20044b38bbc94df1eac1de9569214620744c69177177a23fe2b498b690030ef430c8b888f37088c3cd92330b0251a4bbc934916f91e6e00f879b28d2007c4b38bbe8f3716043cd8a0319362a3cbde479ba6922e2c644850101e636ba111c01f04451ba63f296248447088c37483cd0b7e0f2c3cd83bf1f3a0eb470b8d0e8f37079c6cb8d768dd3088c64d83bd0f56324c2b1919f19311b961bb8ef48447088c2c497eb036a5efc114957529ea042c08991c303c201dc0a591bb1df2183c30b824f075a1ab45564619831615a443a422384461ba430c8fdf123e21fc8f38bbd0fba2efa30cc6e50c3215a45f446e98dd23f7c48e891f224a21fc88f91e7177d1ba63748dd72eda2fa230cc6e51bae2fa41de86188dcb1f745f58dad0ff64902111c59d04462af4372879b22660ddc5f7479b8ac64e84899837717e11b966e8976d17c9088e2ce81f50b7e088c3b986e50f36044c6dc90010ab6089c1dc924117ea2fa4a9f8bd48f371c7c3cd4223844636e42a485590fa5088e2ce871f04461e6e8518fb70f170eb468a422383ea480411183b90dd2158c89993a106ee2efa374cdb7176d088e113822302a2050c6d78bb70ac6583c48e9125223e2efa372c5bf222220044c2914f12123f7c5148bea8b1b138447f44618dd235e2107c71323d5007e2c6820f08c2385411b822d003e1b9437788f91a251bbe6628eeb26c11b961d783cd0e4a1b941818dcd1ed91b9658481e7226e3462369c583046e29ba107ce310b1a1b9410786d3075a007c3778def08591bbe00f8e3104be1bbc9b08cc5062a3db2377c5bf0a3a0bec7758c97175643440c0954a8da7163471886e5041e007c89b842c841f11842c1801f041e08dc53786ef0da6331238bc37521b51bbe21686e985fe337a372c461193e1632369d0db06ea340a216d361192d0ede3c583b70fce1c5c98086ef0dd2168c216913d0da65c0a0fec25f06260294abc867504e21b9417c82f301b60b3c0fe879b1dad1e2e3c5955c9b7b0be489f95d28b1b007c2c68d618b7e35cc2b185e5123a40e44cfc6f5192d1636708858d076e1f9c7708461036a5e2c1e481f525d626041cd93c51ac211464cf8451251d35862b185bf0bca24a446b801f1dd60f64bbd80f9076e219c48e85cf08c206fc2878b391b8e35e470c8dbd06ba0d6c1ac825f09c60b54a40890d1e2604f402a853b0b9a5c9420c8d609dd744dc6bc458d8b1a007c6bf4ee1803e) (q (ReplayFast.packedGroup 6 0x934b038b8d001e272c2ce46979442516c6ba9779176d19963a78faa8043007c3bc844f0041153628a87950b9205e680997768043007c0bc80208a635f1459e40d38f6245d480992c88043007c1b2877901a6516c01043d18a2a166c2388ad30b650dce8ee87f7202645d4b4c41a5880a02ac3538f7280430f341228ef906e606941e88bf10d2e060401043d18b76280c4e441a5879a091477c8ac3158a37446eb8beb0606280c1ec81a5119e3b8c6d9437396b20dcc57440d38af614540fa85dd079a1ebc52183c90fe6458493183d1079a290c12280d2881b103429840d387923f940dd81f50fe6498c3d791610642034a1e8c1b530d2157c33290610b922622069c7950b92223c4f580d286cb0d942a6801f14421e4422783d08dbf15ac6ab43d187a21b7c3ff8375171a431c5de83bd0fba55949d091250ad645545d895c917711ffe8b88bbc87a31b7c5db436d8f8a24848bb891d224a230c2b787ab077a0ddc0d583d10d2e0dc488f95b706da07340c1880e8f2315340e2801f0a9a28843d583bd06ee5de4b3f8181230635d23bcd7c51add1d9e0ca817e8de71a8c37987d48dbf06d4114819d22751af626380768817102c298454d86ca1532227c5dd03ea1fb43c84179af8a05e4a2d844e8d2f0ddc993444f864207d42ee97cb030235dc547859d089e4c9c5df459d8f3217243ca857b0a2a1a8cb7687d50b6611e48ba454d803e1534bc5945b02f1153600f97c502f22efc6bb83738f8a24848bb856f2f9e34ea199c0cd17b50806079810b08f60b348054191819a349a0bcc0cd1b850086be58dc8803f0644c0c97db0402007c91983330042325c1d6819102f208b477c4333b032064212ec54d25d505e600f802117765de40bc4201804235fa0fec767069d06460fe8191003e3f7c48f887f123a44942b180210b7e14741de911f2ef6167490682fb0402060406d8eeb1a2637bc1d6825f1b7907f60fe80211ac107f60c8801f1fbe247c43f891d224a00841de81c5223e44cc906837503022eec11481b52aea07f40ec9883226a01dc52091ba832300846b9401f8042007c6c0402180422c9c0c841ff833209941a6419184ba00840ff8333032248cc9df858d1ae907ee378850306362754bae875d0d4241520c8c5bf03f63f7c48f887f123a44942c683bd226606443b99113193106462c683cd2aca447c4b3920d032206041b941fb8b1a0f341de8cc1269644448b88375131647143b98c6f10fe443417d819106e63ab40c086d503f6036c6d88c8084bb0ccc0ff8021003e09742c6c7ed0f2629ac92483af24261a5c8f8880b0b4e1b7c3a88547206645d212ecb2704b913b68ba949c84bb326c0f3825d1b2e375a12ecc9b04ba13b42b188852c1d13b638b8d0084bb079c2df83cd0dea4344443818110fe443410080db06e606443b987ff26c21b5417d8db104b90dce2c496bd048644ea138c3ad0ef107fe010833303fe49243c987ed03ea0ebc8f8880b0a8e1d4481988d883ff0ccc01081ff036a08b446085a7044247fc8858589172e4d0c02e94eb26ba0d2477c41ff89da0ccc010801f0b1a07fc40080210666158c7ef891d224a247c49488d72aca1a2443f88c3077a09c440f8b3a84e355d40fa81b50b12177463f837304e2345430a86e286e726e44dd86bc83ff20047ef892911ae0dcc0ff8b3b077a207eb748ce086e73f7c48f868910fe247489288c30ac601dcaba81f5036a16242ee8c7f03fe2cec138c6a30b7e1eac1de911f0b3a1f6c3f28d1502020eb412f83150ef2151c15d8bcd066209b413887b10cd20dcc01187d5035a06c405c82cd0ee637cc290824b05960fbcbb54801900235d459a95f3238920062df8d750d46162488891c50ee60bec3ea87b1179a141a388c00f004516362c68d770e22360c2b1960f12522cf446b88008e2355d4547800f0d7b06d42c486a318fe507c23b84e90e224f44263870d0ab2540a2c6c58d1aee360c2b1960f1252235c35e8b3d1003338c3c5c3752c391bce3d886e3862a2f3235ec6a304f6345cb6886f1075a0c545e682bb05e609c4411458d879a20641dc8d770b1a44cc1ba8ce28b1b360c2b183b90b7e583cbbd891f05f61a2468b86f1075a097c179838d0ef113b6010833303fa01dc2c4851d213a623c307800d082a5d74523433380422c9c199424d8fba20020bcc5d30ad2143c92081ab11fe0ddc3d583bd197621c44399177121a0fbc31988c3224a1a241b8824d02f20db2199c0212486007c19984ed177a55944c8914f1fbe2eda276c1ab2ef20ddc5d38d74889f0ddc1ba8b9a883743cc2c083cd01bf34dc11e4021804248fc06f41fd82265efa010c1fd1ae2007c6be8fdf1252235c2b185bf00424f4c64a402181be0084540801f08362ee42c497bd166e00845408abd2dd213b466e441b94fe2a0c00f8d7d0ff22b320fec3cd0b1a007c06f841b0796078c1d7844f1fbe247481c80210d7a0ef40fe82431ded07f61d783cd003e0f2c1cd8fdf1252235c48f887f123a449481c85630b7e372c1de83af27a6447c917859d03fa31a235ec6f51935163606f87ed075e07d42a3841b089e1e4c00f80212f7a1634bc485bf077a203458e458d8f265e2468b444f889e037a276c1e30f2617349aa86f31fce1b8c8ba86930fa9113e3c997890a0d106e06f87f9003e0ccc20d83af0f26) (ReplayFast.packedGroup 6 0xf3474d477f817626623bec72d29dd1de614792da823f1fcc08f45278052149a3b8c7f50ee11c5e0a089bc8e1f052452a470b8efa007a377c5bf10111b960158a508c0b556c00f45cb8c565c2a2cfc4bb1859066e2be819a8b17253c00f40218f720082298c70f0e161c4c03b86228a17054c8e3408d8a7a023225fc1ab218111861cd9596888b181c7d4442d81a2611a064c5570191106e2ba858a87db193c41243d189aa606a019c03328090f3e1818c9486934fe41a49158867b07e423d9194832b04a47154033a37e007c0ca955b006608b464a4195806606540ce85c323ae1dcc00f822d27f20de4181801f07b2234448c87c10cf2556cb148c7a832b00cc1168237003e556c58240338066065419e8d7b067a15dc00f9435177a0e0c38f90a31f350cf619e8bb9003e15dca1a8ff90aea5de46df8db50ba247f420c8d3910e2162c1d68e04867b007c2bb94351ff24024267833d06f20c0c2e1857707b223442228bcb22d22f5a19ec303003e15dc2e1838307b2222c4684033879a065419e803304790cfe39a8fb08067007c2bb8ff9286a0cfc5738b5b16ae2d7c5aa838300650cfe59b801f1ff215dca1a81f52012133c2e185d7067e2b8c5748ae10e021e943ee930708324cb41e8898a867f007c1c19629163900ce01984b4867b15dc69b4195879a065420d823c832b08c41f6801f2ab62df400f955b0a021e9c3f981ab0aea2c0c64a8a0f191a0654bbe8c79191e25ac1d685d109a610646ff890c8067170c2bb84d30889007e019801e838b286c2c18903141500ce0e289c3006507de19e833f214107160fb80330b8623040108d7f0066071409281f7083600841e7802122e2360220dc1f50b8614543f983c923ba14c42eb85c30a2a07d43f985b308f211ec1e49263279e15dc12b92ad00464bac03490232882104e3cf9612872f0e5c2d941f788260714092802103ee1bba209c021038a0c0c21641c5838a008459c963300650f3e1bb8bba86770cd494a41c5806600840e283cf06762ce21e7c1c50042106c59c8033046e00849b0860508c1071620d8021038a2eea19dc2370a150cce6fa86a884af067c209424d81e205aa0fbd1bf0065065628085c30a2a11dc84f95dd03ee03c4b29908c82ab13ecbd0847b27f2101427d81952e7d00ce019801f049a0ccc0ce93f90042267c6aa90390ad6379a019c333079e007c01088150a5e0cec0aa84bf033a0eb477c86e5075a3b346f7827b04be2654796834d043600cc12b838d1d7222447ac88a71a3d12fe2be81f5036a167a1e7c021079e36041e4833b075a3e721e7c0211b020ccc0da83b925d65f040fa815500421fcc931801f0afa067419d8981059e2a242e48515097e3704955433b8042344a00fc021003e35aa199c02117760cec00f80211436172c199879d2ce90cee1e7833b00423754bbc8dd2888f0f243f981f524c627d41d68981031a0b341678335066e4fbc22343cf879e09340108bbb0b3b1f141bb8924879f167401083cf0776325a1e7c02115120f3a2cec24d004237745dd43cf8fe60f3c1dc82fb049a008419981f5278a2eec2b787c5035624848bb81cd00e2344c4c083ad059e063419b844724e6337a223d26305821a6c8034365a3624582199c0211af20d94199859d04990d962238333049a007c0108a0b06ca1c5c2dd8021077a203459c471783ea15f40da85dd0b3f1edcbdf82290b3e4b44085944b032a2a1c01146e5a38a35fa36bcdd5197e48cc6e9459f836a08a40ee444780420ccc12684471af2167600f8021141616ec0ce857d0042106c0f383bb12ca2034917968b1672337c17d8d132d7a097c052963a888f00846bc80212f16007c5058eeb033a15f41e68447262a1ed40de978b074a06d44c083ad20323db425e832d1f5657c427184dd16a5111e3f997232f5a047c19f915c8837008464b433380422eec12683330f8a247481c8021133d0cce1e68333048a00847758ef12c5a0caa1b2c0211b010cce0108333049a2eec19dc02106da3602199c7f303524c540de83a50f6a043c089814f02924064bd68981023e0cec835867519a109366b9802186662c9c01040df86062cf2010c333049a170cbdc8021066609341e685c30b02037c80f424d86660934010801f06ca324420d97db1a51106ebe18dcf16650d960108333083609361998021003e0d94648824d1ada4d8438b85c1246643446e48cfd03020c0cc388b32849b32442238b33049a4d821b2c01f06ca07145da43658042007c6484333803e0ccca2d8a208667008400f859f066616741b2459f8042167a34bc5031c51066e0cd84128b3f0f341208ef9075a1b945bd459d8b765f3c868444f9252235c1ec8ad519290d960e28bb6866703341998cb3038b0ddc86d4021804248fc0e2424d860635a20e2c01f06ca008412685c3118209340e2844f164e2ef4aef87992a7a2cec20283bd301a355a227cb27089d14c6b978fea889f1dfc0e2424d838a09346b68b27166617042cf86d6849b2c9c0e2824d195e2f82126c1c51666148c6b441c5af8a07146b7822d223107163bc8b270a625f140e297c5177d07163cc90a1030245640e28db50ae62af443a41c586ee34ac2b996291a41008600f8021089e2882010c01f1442516c00f80210d2e09340e28bbc849b0d94010801f144207d42ee9779238a))) (q (ReplayFast.packedGroup 6 0xdc401083bd07ad00860d483b709ee162c4908919003e15b40108033079a0f5c1dc8c9b0fe632543d383790f8e465c63c866f191a097c05582bf0586504418982432edd0f5e0d483b709ee162c49488d71242246448e9039003e15b40108c951b96097c3d383790f8e465c1eb866f191a0bec88743b78042007c1bc84f7089e162a1b8c3b700420dc41dc8c9b0c0a0ebc1cd84508c0b007c1bc84f70b16248448c801f0ada00840d48c990f4e576c5cf877305d6324229dc3ad2b610dc627b858b1252235c1b8801e876f0edc27bc60509ed1486053965889ef00cc649802180420edc10444bf80ee044c27b8a188413007c10485068433512c94141918e2e031c37f82b8804307d401081a904325e2c1e487f3278a064425f8b1d003e162c49089190f4e15b41bc87c70cde16ec59b943723322c3c597825f2f6512fe0fa87f307924f142c5892911ae248448c801f0ada1e9c1bc878b0f8e579c1ec8cdd0cde344417d84b4832307d43f983c924c611440c887f3079207d49e2978b0b1624a446b89211232007c2b68b1d075a1e9c1bc87c707b219bc25f8b0f05123d0a25fc31509690f3e18a9578832307d43f983c9278a49ac2c5892911ae248448c801f0ada00cc3d383792bb61e2c3e383d90ee619bc17d83cf0c6a0b0425a81d71a2a2e7c8ae8190879f33845cf83ce896b097c15d43cf99b20bae2be94588433007c68b8209875a0de47c841c59bea1aaa010c1a900660084bc58d768043007c1bc8033079e0bac1ec88d1123207d40d4801f0f4e008413d820907921fcc9e28d710a0e46646a880ab075a097c7a18e59038a3c82104c0332c5234ca010c01f0f4e00cc17583d911a224640108d7119b64664104881f1aa2159c3b9915904310f3e0d4801f079e0de41e983b907b20bec00f8033096a07d46bb800f0a0e29e43f993c51302097caba866b2af112d61bc83d92be62cd21e7c01f06f20f3c25a8507062a07d40d480331aee29e43f993c5097e11446ba44bf806629e4007801f0f4e234448c81b5173e359c2be89812aea31fc7169578896b141c40088d11232233c019801f0f4e35d466d8b9f26ae359c7718d50879f00cc1e48d76876f162c49488d712ba007a0d4c1a9173907be38081ee83530f3c2c5892911ae007c4ae81a8838b014c29d41a980660f340e28725177e0eb469881a9037a4c541d28981179e09120e2c1c5076e22142c543b7838a12d4019820517d60edc5f244b5803e00cc1e68205048258fa23dc31b01e659321e7c033176d0dc61bc83d2838b07145df8371170a0ec60de9315074a260408987b5059e1c721b8cb7d06361fcc1d68033003e00840fa83c9278a111c3c88f5d1e862e345db82890ada599c4a741c580660f34122962c81bf290c8cd83ab03761c4c41140338c0a00cc1bc801e80670dc4a349819096a0dc4aba81c5075e037c00f83b10fda1c940108033043216fc1e7800f191a283c2e384f908f512d61d880df079e007c3d2919912ee235c58283bd31210dc606f83cf16fa0ec439280210066086406f83cf142228341b8447b8ace204437c8773276225b4344852107f21284252847b01ea5cfa1d8c3b111a6037c1e78c94876300cc0108a1b01be0f3c1d88b850c32037a1e7c1c5241e07142e383cf204e12fc25a80330042286c5348a6706e10f3e0198021143612fc1e78aad134e268c1b844bf896a07142e384bf204e2ec21e7c3cf0066008450d83b10c310f3e1d881c50b8e12d45e89027079d12d60198021143612d492087731f5e071230cca7f15060dc225ac6192ad20ec400f8bb906f21e948cc89190969186625f80330042186450d44bf838a0ec41e7c0330042286c00f856730325e24b0383bd0ee61dda06fc1c50b8e037cba083b1079e0714010803314162df47d99240879f007c0e280df06f208c4b3b43b1a486071206fc1c50e16606447c83b101be327c1e78b0487631c2c25f85bf038a007c47c83b12c0e0de40c5887d0ee6451c06fc0df1af91c2e0e283cd0e165f6c0e247778f4e0de4655470b875e490c4f744bf838a00cc010880f1435071630281c486e3007c0c583830b7e21f42b387a5077a200c99b81ab097e21c442289d9197626344618977223e5e9c1b887c70fca1cbc32782890eed07160e2870b2c1632623bbc4330eed0716019802114361c2c0e2861917791c2e0e287dd29fa007a0e2c01f038a0f34bf2886284131e9c33d82ff1d75071643981e70e1607141dd81af041222248bb8bbd003e159c0c5960890c7218c3858b3a90e71c2c4318d83167631b464c470b8c0a1c2a40fc2ff11751c2e40f81c510c61c2c43994690e1621cc64f8b0490e72b746368b7c90c718140e2887310c6221a445c2132521221e64c81251972577c64f801f06f20f644689177266e2ef2431c1c510e6222c43188d3079e221a469c5831205218e00f877b10c5222e385888b16f922ee1c092072bd1223e37084a091171c2c65c9025110f007c2b3877b0f4e0de4412487da20215048f148739b06207e40f81c5003e1dec64d88638b0606d41168f0d24a23be2412d2070f85207e0e28d830e162efa0e2c02100660712407c033241e3242019d5610065203659283a090130ef44ae81ab2d9920061d88f90896b12d45d947ff87a632a4b8647f79dd635223e0c6550e111ede31289a48f23) (q (ReplayFast.packedGroup 6 0xd863a884971d2a123c7d1824f0cc20aa450990b7085e13941ff80770bf618cca358fb91eb21b248a04089817e399c7b68fb501123a54012813301d62154428885910ae24e441b884b114e210445b983f1eb20d847d5873728e2150c7d88625054252fa2a1ce95004a04cc07588591082214442a88371096215c45b88a7307e3d641b08fab08063d3c02982873086234c04144038552544a1b0c24b1f6e04cc0f68fb10e6a0a8418441ed90b604cc012874b0cb623fc75c805101760d7c7a782871562020c1828107035607b41bb83bb21b10d7e32d863f250e0aa480086ac84975d3cb3c87b70c5e18b47a78fb11f463ee433082a90096115cba2879926c50316b9895492d4e280a044cc0f1eda399c0448fab027203cc57840899f6a02fc7338f6d09223e8c3178089018a3ec439a82a12e622a14aa440c59eda3ed40618fb709223e8c0158043298209ec1548f911e9e014c44e8f590d7603141258eb9292e0b244238a8c8497051c58e41739eda26541f18d06818b0494096937b1d7102262488fa30c5e02fc7338f6d05b23d6435d80891f621cd483b9548811302fc16c8f5901de03cc7b68e6701863edc2488fa3092a010c578865b0e9602fc733802b0c5e3db47038e0b025a3be475c8e4b097a3d3c0298287018a10bc7fc83ff11ca213c04481bf111608fa062cf6d017e399c0968eb91c963d3c02984bd1df21d2c01583ef049e418428685ed1f2205cc0628c19025a10fc21a8e051c120d841af854311f65f1c60d417380ee092c7038e0b2a0222ac41a817306b2008c7ce8065202e157a061c4911f4618bcba7893f12862284453904b2cf255247a78fb10cc20aa4a6082d91eb2530c4de40bf9cce3db47968029052602fc0618e95026603aca6e885481873db47968293092e12747d58ec71f4502fe7338f6d1e5a0a4c0148fb51366226442b80bf15763a5205fcf6d1f6a3cb47338029052626cc44988b3017e3eac39b94b2817f3db47da8f2d0c62399c01482931366226c420974f1f6e22644718891114e12447d183ff2a9210bc7d88ac5017e030c75c94c3113a3d62061c147097a606428640bf9eda3ed4796863100520a4c4d9889b10825d3c7db889911c612447d195491f62196c56283ff085e100c17980f304a61b3c47f8eb9025a014405f89e315f102fe4cd889b10825d3c7db865b158a14742678e051c12177c2db93c30a1a24742568ac7018602fc46587db0d6e4db436d87fb1f7245049714ac7aa122242562c7250e961b6435a8fb695872154822899e8e1f3d6477c870f132a0c1a200c7f905663a74765826b209210bc3dc8793008e3e8c7dc84011d992af60a78ef8955b3d3c547c28d1f212a2e1518f90951312b43844a8785163e42478c74b11e12a0e0a88ef894ff019c4114a7b853a3e4253cc38d1f1523f63158fab1d723edc39684af0d7e3fb44a5893912ca193c47e86831e9e10bc155975494ef1ce48404a4b8c56194c5258935126e2284449826f00023f6a535d4b900063f6a534cfdd11222284453974921563d3c75c82af2ae10216425808494ab399c7d19731005618a44e99331296d29467d88a47853e3e42520c03902b25412510c60704ed2846329868312362292506cf2d12c6399a501c7272969277601280e10f92274a4e4c1370062277407585fb0c5221447d888a72ea651ac7ac49bb885e18bc4a989bb11c627744ec8129128a3eac05e8eb913923d624f7c64505c6545a4f5c2d325bd27760188137273e03aa4ecc0311f5a0ffa4e4c46313e23ec44e1c7b71f6d26f68328eb8937700c44a9904d01d526e609a9484934f053405849a588720ffa4d1cf59017a52e24cfcf2d048e0a461488f9093330a9ca6348f18cb60ad4478498f8872263a4c8c0eb209e5d324c7c6292909241605e80bb120a3d624c5d44f1f5526260a18ef892f3058477c4977895e311a4b3c4591f45259614c8f9092c70a5c7c8496188b63d3a4aece671e5a4264140863923263d3a492caed16c601f460548cf865a0f7cc1d42c79f6e27c475c40e18176049c07042c59142229c68f82c5058e3ae400285fd0d7e09bc7db94911e9d196615882b3119d016e32c805b04dd2416a408eb891ff12f480c48f9a8e63d3a46cc28119a1234e1bb8f90919f5cc47d848bb982e0c0c5784887a9ee309a442cadf178201fc5c7487d965e020458743d387760f4a439caf110c7040c60d4845ac8a2dca40fc2471e592046a648f4e901f0ab47a7480d9f223cb4bcb82972992399a401d0572971200601c933a82ab066c0aa478b862e08d41f5477783ce5e6a385c3c1261d1bd600f8d408d57036c1fc896081fb03f4380939b13ba150447d898f261519ae3358b1101022cfa335c07d00f6339231acd470e02350230cd013101918160c0818b26d612ea2cec4d309ef15cc3d584f68b27007c6a1458b803e352a27bc7010832164a227c12d08950ede00f8d4686db007c6a442098b824412019c01f1a9900865d7801f803e00cc01081bf079a08241209626841308240fa858b124245dc48c83b70042007c1b683c90fe64f1478185130b3a01c433782fb05420b04668436d876e00841b68d1687a706ac1c196cd07a50f5e1308baa876f008400f83ad31150dc63d383790f8d09368249052804313dc2c5891d20721bd401041a988ee13ac9ec824c8043) (ReplayFast.packedGroup 6 0x9bc00083fe84fb063c16381731f5605d40448f6d2a1a0ad417687d91d2a10bc22f89c91f45063e7968f6d031e3ec414a81731f5610f40ba418f9e5a3db40448175058e1a1c7a7827d02e63eac0c78f5909623a54017813701d621544289045114e3f6c2fd946a89633db43438f4f04fa1d1432d8e071c16127401c8fa3048e26d4448842f0592576475c814120c24c6c2c48f89146e1ebca45418f858e05cc7d5817501123db41c48e95005e04dc0758855208a20dc0c78eb90d0e3d3c13e84b08d0f196c4df418f84a6381c705805d031e3e247a787f304fa091c7d183f3007e423483842c782e63eac7b68fb70e6205d404482c70e1e3ec43e08f590d7e1a1c24e89fb1f4609ec15384390c5228447a747c182e63edc163870f0ec205d47d58f6d0e620b6c60a470f82e63eac0ba80891eda5d4ca868f5905da1a1e35f8e9528d604dc05e87c111590b1e0b98fab02ea3db479682c71f620a5421ec6871d2a1274173c2e71f450b1e79681731f563db47db8731087a3ae409882c72eae3d3a21ec1731f563db47db873102ea022421e8f4f04fa1c3c74a849d07123e8c7ac89b5085e29a2387c02f026e2ae4075443d831e02220b9c175087a022401e84971d2a123c7d1803109263db40b98fb70e8e1fec7d886290e1e3d6405e80e913b22154217883713323d3c5598eb9029a12f498d850d1182471a387c089087a05cc7db87fb1f6205d4322803d092e3a542478fa300623db416d89f104d63ae41539091155e3d3a0b9c175087a125c74a848f1f4600c424984831c0e382c2e58f5905b613cc0b945cb817a200c074443d82ea123c7d18f6d158610f47db8175092e3a542478fa3006202247b6909101d23ae405e89f11eb110f60ba84971e5a3a542478fa3006202247b6843d1f620a5439785cb1132224c42b88b3212203a475c80bd0e1d10f60ba84971e5a3a542478fa3006202247b6899f112222644508857212203a475c8005031e3d3c13e94a8831f0abcbb0417581123db47da8175106a3ec439a843d1f561d8c0c78e95026e21bc7db89991e9e51cc75c8afb1117052477c486f8c4a1edc4c8894500061f0642b80e6831f10f47d58fb5106a3ec43128f6d0e6a05d4044818f13323d3c14486530c5a0f7475c8f5905b24b7a3d4c7171d71063e7da8fb70d6a10f441a87631f563db47d88735011205d40c787b7028224fc420892b11721ea47a782890f820fb426a83088f5301747db803d10dd10f67da88351f6218947b6873502ea022402c8e95087a3edc4cc8f4f0512194c1ee8f5913e23ae4383c12928e510f67da808902ea20d402c8e95087a3db47d887350d6a193c3db893f128a210445088a71256215c45c87071e9e0a2455997490f820c241378eb91eb212b4092804f10451c1e01e8061054e21640588eb9024a02ec073443d81123db44dd896680b33ed47d8849100b218947b6873513323d3c144865307ba3d641dec2d9113901667d18fb51f623db47028e091f6e222c7a782890492193c35a83ef0c4a1cd41f687b7087a10cc49f8943108222844958915127222e413787070f521f8c3408307077a01649c192d69117056401e8fb51eda0184437c2a7016210bc52383ec90b301744d34835811205d415a8f6d29ca3d3c3ed808902ea0ad460347fb88c623c23edc2851f211a1e09b802f228a172a0bacf6d0d0e05d43b18fb51f561cdc61043dd8d760f7445246db843628da343cfb51eda05d47d587371e5a18c41638f4f04fa150c7ac86bb0db224fc4a188a7208a540400189b28c5b1cdc098905b0612419ca3845439f220d9e1ac8f9d071a0d5c7c5418f9f6e3eac75c96b712ed05d67da8f6d1e5a05d474a82f9005e063c7a782c71f621cd414a85cb28fe226435a86bb10ae3edc7ac80e90172410a0c7c02f1eda18c4044827d1366224444c889b114e215c420983f031d0b1ea4f8088831f4244ba782c71eb105d67da8f6d1e5a18c40448e051c1200e424881591f4600dc1b08fb10e6a0a544d989b51db6224444b889b085e2284437884112361edca3886dd0db23edc34085bd0d761adc35c8f592ba227c44be89851d72232c4848ab32b4a3d3c0ba818f00c206fc05743619e5a00dc7da8f6d0c6219bc1af8f4f04fa26cc4da8edb1122226c2b288a110825d3c7db836129563d621b0c4cf00e2381470489f11d7252b402d8657089623b4486836906ce29e47ce435f80c20abc52041ed804a02eca2987c901c502fe256871c8113022405f8e671eda07b47d5813906c23a5401280eb10aa215c49c884b116e0d7c7d882a108861ce4343830f3116022a1afc0bf01123db473381ed06c23a540128fab027203ac42a883710a2229c2a1835f1eb251ac2fe862d1e9e014c143826e8c5b1d1432d86c31c960aa43ec85eda0021c721afc089017e3db473381ed06c23a540128fab027203ac42888a70a861d1442d82db25be3ae40b5835f00a202ec7a79819050e2c8c4ee84d10211150e74a8fb713463edc7b68e671f5604e416d86511d7205acb5b84af16410d8673381ed1f5604e424e82ed13f63e8c21d836108d230421b0c02b04f60aa47a78053010e211c42488a111ba0ffc2fc826e83db123c24b8fa31d2a00ac09980eb10aa214442b88372096212c45388b72a923ec41b08f4f00a60a1cb3c8fb703da3d64a3585fd04dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20461638fb1005a0004796886f21320a0c408486f800200b47da82c71f62096474a802f2f02226442b843d01d203ac7ac80bb1d72200c7d581351cce3be4a64860d106b3d3c407cf9d06b23e42401c74f0a1623fcbd786632629096612c8a8b0d0f399ca648aac84b3096479682e101123d6431286871cce055ca6482b11e9e41247d183290e4a1d3c7d5843929321ea2343c2591e5a0b843328f4f0f823eac3438f908f831244384d2651f451a1e0298779088624ec42697f506ae3b341a08f8a8ccb01c433382a5292209dc8248eb9009e3e8cb989549005623944278087024a04bc332832884b302247ac86bb093e399ca648f4f050653247a7865301123d6435d8625210a3ae402e821f097a3eac39986d91286411412c449f8c4a149c44c889b11c62104aa486d91f461ccc2488faa858f3ed401680010e9a196c24f8f4f0d0e3a5438488031d3a203c000802d04f618fc3e08f59017a009416348038e120004406802c8e130004016849f1e9e1a1c74a865b0e9a3ed43848f2d0c7e0acc74e87c11eb2200c407ce670ff6117c252480380a600943cd885511291f0616986cf1a491e6e217904b1096254c2268fa308ae3eaa384c001005a127c7a786871d2a196c3a68fb5005e5e0444c8857087a03ac0748f590176406475c84bd1aba3eac252813528ba399a343cfb513fe20344ff8f2d01123d6432d874d02ea3ae4164889110ee091c7338fa3056e117c3cd41759f22038677c860d096102263678174808f0ab4a7c402d80023edc016808913de399c0238fb101c23d3c14781ed1d2a2414012926529963e8c44f848f10a63eac09a80e283db193c7338497093a3eac7d197310e5a18a453a954881c3011c7d88001005a02244f78e6705c60a944fd90491d2a3e8cb9889050c5252144dc81251f561d541944047800200b404489ef1cce3edc4ff8e95120a07b47ac86bf008e3d3c042c8a9113e2a1ca654047811200b400082e30c8a0acc13580471d9a27bc73389ff1d2a009448287532152464c75c842f00a203847c880e30382021442a41ed811200b400082b313fe3a543a989ef1cce520413e8a4f1d723d3c2e6921301c25cd42178f91051607b2184c62b092e12747d58fa3006e2692173cfb11cce426409381ed08865cc42478faa81ef18dc01b828100a610ecac294a881c31d4c7038e0b024e04ac7338fab1df20adc2318a1324f256d40eb81d30cba48aa044cf2d005a02247d8862b01c23d6407b8f4f05060b9c74a843d229251f2173c497093a0b9c7d540f7805a1f047338fb70d7e1c240008687092e0c2401c815711fa03da3e0c5271132215c471843d2a921eda070cf2d01121c24070802c8f6f3e8c19ec49d1d2903867968fb10c560e240e78e95017200bc0748855208a25947ed40899e5a1c240168fb700021d4c0448f590d7e038413d833d1e9e0a04733870f0d0f3a5448286868e1f055c194433d805a18e400087531f6e42a48c98eb9085e42ac45588ad2096215c21e8e95093a3e8c01b863707fd03867ac8fb719a20adc1568e671e9e116ca658e95113e127444982471f4502260008f2d0e1202244e882b7174102260168f2d0e1200043a986c922a61734a408eb904a618e47db8e0b1cce00a40448e9501c2215441b870f050225747a796a30cc201dc19e81ce8e1f3344a58880e8e1300b47db800105d20b5c74a8f59120a1afc343d2a1087912c61ac8f9c818b399c0628fa2893f000413ec2ad2a2500b67db8fb50d6a00040168fb10c9e1c9c3db893f114e24ac13e849f1cce12c47a786871eb242aca5c87091d7202f4256805d043e3a52343c2b105a62a3c66844b18562539a24fc27d1f6e1edc4a288571286412c49f88a12a923e8c24f89411e9d127e00082a5095641247ac82e11d2a02f401280e884fb3edc3db894510ae250c822893f114e22840008f2d0a4e399c13e8f5921563ae421e8e9506123d3c1419748887b00bc44a43098556017410f96a32ae109f63db8943208a3cb42938e67127e228439386b5000209f47a782832f0252c474a8eb905aa1c5a13ecf2d0a4e399c00082ab217a05d474a896528fd05d616a93d4805b3ed47db800102ea27fc31f82b31d2a09f473398411eb202f4a5c88ad10ae03a4073802d006204947668fa30696517422f85c923ae02d213ec00113fe3a540128309056612ac1698f4f150e33420bacfb51f6e000479681751cce063c74a802f04fa0c2698c8f58858f61bc074427d9e5a00047db8fb502ea399c0c78e95005e274413e8eb9017603a442a90452f2e5e0213ec2b70296017406895bb10465a8ca7580b1016a4c0c3ab95b521de0cb20c7c2b71e5a18c435a818f1eb209f47a78655058e3ae4bcb9084858f18c402e9571148210bc22f8fab1f465d3401b88df07fd09f6854835f1d723eac85590412e99063e0ab8039203505d679686311f6e063c74a81751e9e3cb4014800121523ae40708855208a258cbc0418f8c623edc00080891eb205cc7a7817580a60a0432a849f04dd05ce8548eb9215622ac822896310ed022600082d5181d00067b681731f5609f47d88739031e0b1c0ba808900023a5409b843d1eb202f40738857116e291c184443d8c8a00f416d92df04d63ae415388f880033db439c849d13f63e8c13d82a70c5210e47a786530d0624d449b88a111ba) (ReplayFast.packedGroup 6 0x3ae2305cf6d0512000400f8cd105e627c475c8437a0ba2aca20dc0030ec6140c39280031f621d8c7b682891cce014c2678fb50c4a38147048001003e182c74a8133004a2c6458a9069061e16ec2b68437116a178c425891d0836020a305c7630f823ec2229c343305505567338fb50c4a3cb42938cd111360be448d868309225cc2001cf6d1f6a000400f877f0006399c3e5874b1f5618b475c888b0cb65d647d187cd0da600f41278cd10002567c0aa83eb07c610b436d82f482ab114c3a58fab0cb6382c703801f19d628d458884d90c16055477c8ce719d222ac3898fb90ed650aa3e6ccd11e5a0be44da842f2ae11f2e7b68cd10e4a000400f875f1f6e118cbb28eb910b255c401e82f880073344392805305ce3edc3a58fab02720c3c45a88b1208a212c45388771e5a1b4c217879b010e3a5400182d92a023d623bfc7db1ed90c2682e8940849b1f2c3e6926f0611055e0ab8fb51e9e3a5412688af101e1dfc79688cf10691dfe000801f005e5e046688899062e21346768ceb11b2399c0a581651d721dfc7d548d9824a014c04384dd1315233e18b90491df2059c252465980a61962407cf4f049a334445788cf101d22be1268813106b000400f8cd290270c64668424d9e9e09345438e6712f20bec7c88ef9065a0d64538424d82ae3a547da979710260c6c1264813af2e3d3c5438e6710262a3c7d848138e4a000400f8f4f0eae1d3431f950d1f563edcc2083190caa1ad47ac80bd05962cb46a288af09b224b2387c5a510251b462d2931e831f169c9b24157831e055c04482d51f6a3edc387814502be3ae47d586d1095e1ca42648d5e8e1f0b541944157831e20d40a2815f02ae3ed47a78f591d723eac733870f062e236479689ff20923ec4312828f0e665cc4a4c470f9e9e000400f81571cce24ec79682e10e1d24ee1408cd2926f366c00f8c56906b063c19488cf10691c3e7a789ff20923ec47d192650e1e399a0c7c18f13fe00047a78fb1003e24dc0ab83231cce2a2c669493785c241247d189ff1f623ed437f825924ca1d6473384fb2ea9063e0c7874d1f6a223e12c8fb08fd7122484b460b8fd644842e6860b1c8e16b4447418f831e0c645d0418f80023ed47a78f2d1f6e007c66982810506399c0c78fb0922b351400f8c1e921318fc83648fd8d961c6a036c47700d923b698297b091a7234c4768f8f04fe3caa47dce631c4204ac713487dab4621f456e421f80ce087a47cc8f91f42110c73048f9887210ec73248ed91da234a478c84b129523b614682831e41002613a82730c0e002413548e5807a2aa4030948730292386329862b0d024fa4a3e48dfaae213bcb9d48d39e9a3c4c14c8f4291771b3c99a48b996ee01f462048ab83ae074c2af4895917630823e4cd5d20a91e1e3c390c48c8b1f24322486f8bba2382427d2ad044d204633187229003181c39147c9827204cc74846d38cb618fc35746c785761a1e33395828d0b2004161466590e62fda075c6e90a9250d2073c0e7000603aa32cc025010d191671081371cd510f609681331cf1100602f80ac861302c405a85891be10b9e82e9678858f18c48238876839f04e44a340e382860faa06ac125023100b609689468003000401682c70e921b0c06a89ef05c6191473386fb05ce3ec4071827b051e09ac7a780092989038e000802d058e1d2406a82e30c8a1b0c37d82e71f6227bc73381cf1d2a241401286651e9e014c184848f1f5604d422180e30f92021a184c001005a0b1c06a82e313de399c3a486450d861bec1738fb10cca1c247a742e78cb610020e7c9ef1cce12744ff89fb1f463ec415286590c5200acaa48f4f1f22238c47280530ca61a1206ac02d0002203479682c7005a000406a8e670d0e3eac0e78f5905ce3a54017843d10aa41147ed82470c563e8c7d882b708be1f62173d4c91e9e3cb4174815705ce3ae43638fb10ca60c24901903c8d8f1d2415b832885cf0ba438b41cf858e00b40008e071c160b5ca408389039e0b9c75c8e950172173424c812b14723e8c4c78fb08d0f0b1c01680011c0e382c247849709263e8c74a82e71eb210f48a4824685cf1b0c3a482d705a21fb43f988210df503567968001058e01c43438f4f0d8e3eac06a8f590da63a5421e885105920b9a369c053005212747d1863708760ffc472884f010e04bc173c1751d710356163802d0002381c705825305ae52041c481cf0da23ae474a801d01aa0b9c31c865b261a28e2363c0711e5a0b1c24784971f463a5431b86c71eb210f48a494828d8f0b1c24b8e95092600b436180010e92381c70582d72902073c1688eb901aa1fb436382e68d0f01c401682c70002199c4f684770d0e01b413c468780020b1c016866713da1d2424b916509ca3a5475c86d305cd0b1e0168001058e3ec4408886f0d0d20464088001005a3ed41638fb104b218944378e6729920ac401e8f4f0ca622547d584a50e66192cc208f590d76421436c8eb91286052c02e8939016210bc3414895a9923d3c15881650e9e225475c88ab1eb222b635d908491570b4c19448958e9e059425e850b2f5e0cb41e38f1090df0b1c7d8886f1e9e00040168fb504b23a5401288951d7202ec09388ab01c52256000802d1f6a0b1c7d882591d2a009440889eb1eb22254455c855115320dc4a0486f800200b440882a529f1)) (q (ReplayFast.packedGroup 6 0x3767ac827b05ce0b247338891056a207a002c6bb0002007c13d8307116a22c44598837114e24bc16580050f9503160138f4f1f6a000c13d8311063a03747d8832b1eb2031474a80e10e4e1ccc7db8fab10063ae41b38f2d0562399c0938b1c86cf015c329827b276e5e02062c625113a406c7db804500720312195cf4f0ca60c7c13d80e10e4e1ccc7db8fab1f2222b475c97af0a160f1c25840e186220c7c68840dd80063d3c7da827b05660adc7968e671f2203741b38f5881bb114c0708eb8804f000400f800301ba009c2a143098002007c7338133061e22a445a4027804e3ec47da80dd1eda1cd4000801f1e9e000c13d8309065610f416c86ff0e2e04948408eb8887b3ed47b687350c4a194c1ee8f588657009c06e82bb00050c2601380dd0582000a0bacfb51eda1cd4000801f061103767da80271f623d3c3298001003e000c13d80dd1d2a05d41588f2d1f225e046838891062a0bdc450832b0e4e1ccc7db8fab13e252b475c432baf02226c420862511c224dc3de947f0dba1adc87541759e9e009c7d886531f6a000c13d8e6702ea10f439287270e663edc7d5832b1eb222b475c850b2f5a5eba195cfb11f6a1ccc7d5872505a6513c195443d8002007c1c3cd07062a05520bac0dd1d2a009c7d88001003e3d3c7da800304f63cb4bc08d0711360bdc420891b03d21de475c8fab1006270a06ec0271f62000400f8fb50006341c18a82591f6e1c9c0aa40278002007c7da800304f603743518693004e3db40ba872b0e6e3edc7d583871d2a341c17c82f5056a23fc7338eb9087a009435cc3051166214cb8443879f6a009c7b681750e6e3eac3958fb70006037435386a304f61f6c15a8e67077a0b9c75c8147107d0b9e7b68001003e3ed47ac86bb05cd05d600180dd0d460552013c00301ba1a9c34986a30f723d3c000801f1f6a09ec15982b702ea3cb47338f911d2a5e040298d071122225c44c831305ee2284464884d03d23ae401386b91f5623fca658fb6804f007c0138d8900fa0e1a2a1d5f91a0d037606e854300051f6e2488fa30cb63db4000801f000609ec79682471a0e224c17988b311fe3ae41b0c305025a0d8473345438a86000400f825f1a0d1f3615a8e6704f6014c7b68001003e3ed418388b5116620dc49787cba8e209ba2a1cf4f0002007c683854305e51b963188001003e00a431689471f6e04e47d5874b0dc91f0613d8001003e0c1c45a88b3106e24bca3894ac81bb3d3c1248001003e3ed47028e09000609ec15982b71e5a399c7c8805302ea3a54bc08d0711320c54189884d01ba07a475c86b91f560d647ce8ac11df11ae609a844d09ba2d0a0f4d7811132215c01480e481bb5e044488029003e2a8449b8da3004e16ec2b6813501ba178c1638831123a1ae435b81e9119505d60018f4f02ea0acc79682b71cce00a47da863104f63ae42298f59011253647db479b8aba473a3bfd0752cf11dd6164907c8dff032c16c86fe81cb02ec09380e48ed71f9c9b6470785c21bfa372c65b11fd1b6e01494cd10ed1b4e596801f15e1114e164889110ed0fb673f81271d3d055e0ab8e91024e3ad20abc135025e39e20aac3b71841009e57d801f1689000e0ab8fb51e9e3db400180271f621cd4144815508a600f466886d31d2a0bd436d87071d7227c442c8fb7085e0fb236dcf6d05123a547da87351f5604dca398b1711163ae2369cf6d1f620a2466880031f6a1cd40aa84530c4a016416c8fab1eb21b4c35d842f1421114e7b682891f6a1cd4000801f1e5a334417c8a4b060e10bc45a9571106e2acc75c41559eda0a247da8735147e000400f8ced147618943298e6702aa33443168fb708a63a5417a8133004a1b3ca3990691d72110cb988fab0c965ebc305d1b121ed114e1448cd100a63ed439a8a3d0c4a194c12482d908a63d644058fb90d76229468287752fdd073e74a8c871c1905567338fb50c4a3db439a8001003e3cb40aa8029039e3eaa013c1571e9e000c7b68fb50fb6009c733860b19ba1cdc3958fab0ff63eda305c0271cce3ed47b687db19a23cb417c860b1f5612441b08fa28c171b4c217845f136a3e8a013c00300023db43ed8fb5003e182c0138fab0c5a3edc484842f08ae3e8c36d8e9502661964a3689528db7009c7d5801f0fb618b47db890908ae3e8c015862f085e334416c8f5907fe0b1446d42e7825a525a013c0530fb6007c39b813919fe0b9c1878fb7116a2424425879b085e021c0458027200a1f12305cfb51eda00043ed8cd1003e3cb4179860b10ee10bc44888991126228447188b32cf23edc32d906d0c7a3e8c3728fab11fe3ae409683048d073edc316c72b05cd182e0298f6d1f6a3cb4179802910ee224444c88a1109a59e404389d31f6e04e475c865b11fe3eaa001cf6d1f6a1c9400187b90c5a3ec43b1875b0ca6189414495110d023ae449a88a1114e1a0c30589f100b23d64c1f8e948d072504733462d9eda3ed4000801f0d421f6c66886831cce1f2c3a58fab0db656b417c82f5007a18b475c805d01a202cc0589575237228d48dd46db9f563db47da86d3aae218b475c46838d421f6c39282e71f6e1d2c7d58139061e22d4822904b10ee1b947968fa320aa1e649b583413055106e02f90ce80071c947b680031f621d8c3ad86530512106c30580591d2a334417a89f1156e) (q (ReplayFast.packedGroup 6 0x16416c8e95008e12ac7b6872b000204a402d83b9078635c459b8c9514e602269138bb880b7000c002802709560f8c016405989563db4000801f0a7e412475c8fa3039e18bc39581292e9e419c18540479f6a12ac7b68fb70e56000400f875b0ebe5d84a4f8eb91cce04b418588b5116620dc497824a805b53e42558f6d0002007c7da8fb70e56351c7da84ab1eda3edc3958001003e1d6c3af97611d72341c16c8e9502520c2c45a88b3106e24bca4f824b1ccd009e0028003004e011c02c805b0cce00b4ac390be805b00b4796405b808e09ec7968fb5004e3db40008fb70e5618c400f8307116624bcba74059808e09ec7968fb5004e3db4002800300b2199c01690bf2526080c0de804f00c23ae4733812d0db606fc698402d84f63ed47b686310002007c39282031d72057c0164059804e000400f8fb51eda3edc3958d471f6a009c7b68fb70e56011c13d8f2d0002007c001875b055e399c8498876808f3cb47da80270006016466882f9008e3db4a7c8fb70e563372023cfb51eda18c4a7c8fb70e56000400f8046805b00b473340599e5a0a447b6402d805200b2023c75b0ebe5d84248835f1d723e8c733812d1c5d009e79680271f6a001402380891d2a000c1558e6704f60162023c003055a3ec47da8fb70d6a1c9c0714027800653e47da8fb7008e016c0138fb10e4e204c66e40478002007c02d8cd2800b3ed40018005008e030c7b6873508063ec2061c047000a1c947da8003054a030c7db94c92922399ca898eb91f621ccc7d581731516334418b82e11c7a3a520b9c2a5289e0cb2061c2a50e4e544c7d84047800a3ed40018f2d008e3db417987351f62030c13d82af1cce0b9c8458eb881870a4466840479e5a00147da8003008e09ec15682ab1f62399c3938fb704b23a5402cc1e904063ae2023cfb51e5a000c02d8cd105ee01647db8047111d01660028f591f6a0164001405b9e5a016c00140598e4e1ca47d88fab06be05cc73340059eb2000400f800300b2001413d80c3054a0a9c7b68e6707d60f8c1738eb901c23a5405e8133004a055ea3a830e81c3050c07040c3800a09ec7da8f590d76000400f80031e5a18c40718f6d02ae3edc061868682bf018494940c39eb209ec7da86bb055e030a0abc307116a22c482288a714d5051645a9045259d038e13d82ab01870b1c7334005800a3d647b68001003e009c7d880c3060e0b1445840c3948e3db2013d513000500160018fb51eb20164061800519ba3e44a898fb10546539c73340058d760c6419190491a36009c0028fa31f62399c74a956f0c5e41da061c0031e5a030c7b682f319a20a4c14a8e67293e3ec2061c0591e5a000c061805b19b9030e18c8cd100b73e4414b829901c50166000801f0006016413d805b054a0aa41538f6d1cce341c17382f51d72030c54a87631f5604e44c48b4481871d6c0aa405b80b23ed47ac86bb0002007c0018f2d1a0e0bdc17982ad05563ec424f8e6680b33d64000801f1f6a000c0a2805b1eda341c17a80c329223ae4a6188a711620c2c09681311cce3eac3fd80588187051402d8001003e341c17a8f910002007c7b68003018633b414f829d01c73ec4a728e6681873edc7b68fb500061d6c3af835f0186399a02dc00329f205147ac8001003e351c7c88fb71f6a1aec001815702be1ee44728e6700b63ec4312864f05464bcc340405ba1521d5ca718eb91f56016c02780e282bf000400f8f910006057c7d894e71cce0a8c669415f9f6e000400f866121521d5c31f86af1d723eac7ff84af1a81055e4ff82e10eb2057c19241459f6a3d6435d8001003e000c7968d0705e60514a648e67101a0b1a0a2c001003e3d647da8f2d1a0e0bcc17b86310d76000c36c8fb7127e250c453904521563ae40a290a9065a3ec43ac88df0a4e399a071c4af2e950386033821b2b5d037610d93f6818b0fb4719405b82ae23ea02bc6070c1252bc13b4027854a545c30394e8800b1c1c70680111441000e001827b00023ed47a7801f004e03147b6800501ba3a5402b8fb10e6a10dc75c842d0611015e7da8f6d1d2a000400f827b00ae3ae402d82b51cce0f8c31681331f6e196c36783c5217e1c8c39286a50e960c3c7d587c9116a3e8c825843b12a5016e7da8f6d1d2a000400f8f2d05f25e0496f88931f6e22cc395830680af0924000801f1c0a382413d8057025202ec84188b51162411441b884b10b65e04a56805b020e3cb4300865703ce06bc15a8e671f22009452c83571062070c0e0817b11cd03767b68001003e3d3c7da827b01ba3ec439a80e11d720aec37f82d902824b7c3418e6681c3000400f843681bb3db47da827b01ba1c9439587371f6e3eac32d88ff1d720ef47b684911f46000400f8f2d048e224c459836081bb3db413d87c11d72037479686e5085a399a06ec0e30dfd00160628f6d0002007c7da800304f63d6435d80051d2a02f4a358a9128f2229c79681331162399c18382b5067d00160628f591eda3d3c7da800304f600147d886530c4a1cd41ee4005818a00141798f4f1eda009c000801f1f6a000c13d82b51cce0fac1f182e70c5a0f0c75c8fb70286471c7d587370f9900160628f6d0002007c7a78fb5000609ec0028fb10e6a05d421b87a91ccd00160628f591eda3d3c7da8003000a1cdc7d584911f46037475c81470321) (ReplayFast.packedGroup 6 0x399c53d80270cc23db4733808501ba3eac09c811920ca054e01382a92b7d04667b68fb71f561cc400186390cc23ae425780f719f23ffc35640dd810a3edc0a98eb900ce3db4000801f07d60f8c0a8821b01ba038408c8f591d2a02e409994a482a702147db80030c7219847b68001003e04b407b86ad14ca096207bcf6d0002007c00182a91e5a03dc1c48e9529be420a07bcf6d0002007ca518f58810b000c1f183c51f11009e73380031e9e009c04283230e921d5418f87531f6e3eac7d8828f02a63ae4a408f5903d203dc74a4153825e2c3a042c0270e4a3d3c7338001003e000c7b68287010a3ec40a98fb72cf22284458830d032304cc0f641539e9e399c0138f6d010a3ec4329828700a6000400f80030e8e3eac09c826e810b0a1c000801f00061d143a88fb704923eaa013cf4f1cce000c013824b010a3ec414781531f6e064475c948105923d620f6c1ed1d2907a614782c700050646147805329620c1c4518fab109a04bc221829e82a7399c147819102a63eac14782a682a7000c0a984bd0652143424782e3085e3e8c4da8f2c8323399c14780531d7206447d5812f08860a7cbf988468323000c24b8e951cce049c14781e8810b092c0138e671e9e000c16f94811eb206447db86bf043a3eac07b8e95120a021207bc00313f60ba48598f2d008a03dc7d1421d800652047ac8153092e3a5422d8f2d05c60ca20c8c0030c72399ca2282911f122a1c25e819107e6087451693ba85bf092c0138f4f1cce3ae416f8fb706123eac54384af025e014c00194cb1146213442e829f021210ec48287b686132a1c183c003092e3a54093890500a6532c451884d10ba514c084842f095a3be40b3850c85bf000c12580270fb24004148c65b13d9092e7a78e670002007c7b6828704963edc32a82491f560b7c7b6424b9e9e009c1488e671eda0a1c0298001003e092c7d8865305be3eac09c873905cf110c187949b053d0b7e14380530002007c001826f02662a6a137d07f04dd092e7b6828700a6000400f800304961f647d5842f0272299414fc003089a021c74a802913f63cb2148ce671eda0a1c000801f1d7204b414f8fb1052a0a4214fcf6d1cce04b41438001003e41fc559429580061b0c3ec865b0bd9011e217828708ae09647d18847109200ac45088dd295a17e41ff40279e9e399c001827b004e011ca408f59052a3ec414f8fb705930b1474a82c7920a14ca162c1ed000507a60f48002853f399c0138047052a3ec40018311063a09ec7a7829f1f560a9e22180530006250493288a31f46213424e844d1d290a7ebd791c7097a5cf444089ec852b000ca408f5906220c7413d8f4f00a60acc7c88f2d052a3edca65845b11463a5442680c725fa127424b8ecd1f463eac21d97f4852b28e4bc88f88808f09ec7338f4f00a6000400f80031eda2b4414a8fab027209247db829f1f620af439c8443008e0c3c74a84c11169092609c8248853f3db409c80030d863e247b6827b00a6000400f800f060a22d4822883704de17e4a418f2d049e182a14ac0271e9e399c1608f6d04f6000400f800304963edcb3c88a11162125c74a81330609092e36184bd2669009e73380031d72009c18e824b053e3eac09782a7052a3ec4157c443166a2cdc59784d720022cc2153cfab1d723edc2578b35166e2cc426e8fff165d0a7e7338f4f004e092c14f8fb1053a000a14fc27b00060acc7968029052a3edca65848f113e3e8c44986371fb50a5631c865b2d5227b2125c027063a3ae473382951f5604bc1258fb111da4c142218b51169e135c8c38b4c84970c7417d800100061b5433786a704950a5600180271d723d3c73382951f620a762478708852b0c7417d800100061b5433786a7092e3a54093824b966a2cdc59785bb2aa5009e75c827b1e9e399c000801f00063db4568812d004e3eac1248fb70d8629dc7d8865b1f121c7487c96a884931cc43bf40279d723d3c7b68e67025a000c568827b0002007c124802704960a467db907f2cf10966217845713a600ac7d1424b8d86196c2f686a8804f3d3c7b6800f0492399c096827b00061a4c15c972b03a21b2401342499e9e3db4733812d04f6000c7d882bd008e3a540f4c2df091e5cc2013c027149d0746000801f0eea3d62004c2a505c600220bac8f902e9073e16d865083871b0c8584027804e439468541c19b46007c62e41b9a8de55220a0c1412e750646361865b0fb21c742618ec482f7176c27941759f4a398c2208f9e82e718ac014894682bf06e4b9c40e387ea0fdc35e40c38d92094c8d8970280b31b2402c408980222c7a02dc45f007e1ab44d481d1088901663f682d0808f0b044fd402d8c8a394c74481351ed1009e3c29088800b43949694003800600047da801f000a009c2558f6d005a09ec15482a71f62399c39a8047077a3a54099830f1166214c1018eb9004a3db40999708808f3ed40138003005a0aa47d88625000a12ac7b68735054e399c13d8001003e3edc3ad804707d60f8c02c8eb901ba04940a8830f1f5622d42218939140501661dc812d1ae22cdc1e1823501123252023c027000600b41548fb11f6a0014255875b1eda1cd41db8000805b000ca7c8003004e00142558f6d1f6a3edc395804719ba000c002802709563db40168eb92ec22942016c027000a000c7da802d1f6e)))) (q (q (ReplayFast.packedGroup 6 0x2dd45fe8b6080a7286c2cf40478b7a5742016c01f16c900a6014807b00fe2f4a014cb5301022b92002c01f180d000e00f8c1880030014000802700122af41964001804e001400483271cce00047d5802d1f62110c0028eb900520144013800305c63cb484c85272a160a7a016c02d1f6e399c002802700120c9c00182e9008e3a52016c0270529000673380050006000475c8029004e002400f802d289e0012023c00305ae0b8c7ac951312c23cb2016c32f16220b8c50640278012399c000801f0006009c01680471f56361c09a833d08d1011e0168fb1000a000c73380090002007c68382e31e5a149c44c88e32a92123c7d1402d9cce001401380291d7204940048001003e000c0168fab1b0e04d477c8e95048a090c10b82e9018e4bf4808402d85663cb473380291d7242a47a7800329023d6424b8e9508b63edc25e8290805302f40014027800a0024000801f1a0e0c4c3694005800a3db40048e670002007c0138fb10542334a013c0052a26399c7b68f4f050e0024000801f19a600167b68e670006030400280271f563db47d887390012000400f8e670886362423483f91b36000c47681c1080a282c68392450df23692002c005211609ec7b680091cce000400f8f4f00a6341c014802d1eb100a60298001003e000c182826f116a22c42fc85fd208a229c967946b1e5a0bb474a4027800a002454186d2800b3db40048e670002007c0018eb9025a00147d880271f561ce42218b4503da3622013c0051f623db475c827b0006009c07b8fb6804f009c7b68e671d7204b4028827b0002007c00180470cce000c3618f6d025a014413d80bf01b9009e0028fb11eda399c75c812d04f6000400f80031e9e29dc14e8faa800b3ae413d8f6d0012399c000801f000a3edc01382a900523eac3988d468053000c24b8f2d00523db40968001003e1ae474a40279eda3ae47db8e67025a0144000801f1e9e195413740059eda399c75c812d00a209ec0048001003e000c0028f4f0552009c7d58057250e0e240b58b4320025afa02bcf2d1eda04b4000801f1eb2525c18285fb0289009e0018f6d0002007c0138047a50e0e242568118804f3cb47b68001003e5e7424883051f465fec45a40058cb6000c36186391eda399c75c812d00a209ec7058e07000a038c0138253005a188c51c87e90b9a0b42013cf6d0002007c7ac826f0bfa525a002cf6d0cb6000c36186391cce04b4028827b0012000400f80470d52009c129802d1472173424b848f000a01dc09089b0805b000400f800305ba0b6c13783051d2a3cb42fc96c31169009e7b6827b03a100260168009063e0c64668802d000600243a98fb11516399a004c02d004e399c7058e070006021402b8f5900b2524485480091f6e3ec479690990d7e022c19482e901c1022e18b8cd080b3399c0018eb9017a000c7038e0b004e00b404280571eb2022c733805915163ec202cc0852a26009a02bc6c905ae015c37d85cd00b1022e7338027005a021475c80e51f6e09f47d8805101163eac221877d11e20a7a045c02d1cce009c13e8fb10006125c74a80250115039604294f9004d021601680271cce000c13d82ad054a3ec4796808529023d641018fb7058a1afc070ce95120a426c29340859cce000c75c8085017b04bc09380bc8117399c75c80510006123c7d197310371021675c802d004e0ab47d882a51e5a18ac18e827b1cce02141578faa810b00a400184971d2a51f444c885701c900b67338001003e000c7b680850e4a022c070829305423cb47d889fb0e8a1d4474a8fb71f5600b40a98eb9039e3d6435f8a5728d5054e392801f00a202ec257810910b622c41854147885e1aba070c08b010a3db40138e670006038475c80c107d65244bb0876102a22c3a070c08b010a1c947b68e670002007c09680e11f6e0c3445a88b11096216c0a38fb12dfa29520a3c05100061d447d584af053e042421d80bb0f6d038609680510e4a000400f80030e8e1d147d582e71f61022e7b68e670006022c060c133027202f674a84971f55022e05e8fb7004e022c033827b010a1c947b68e670002007c00181531f621d8432781730002007c35f947b061a3a5445880c7028e24ac544811c817b022c13d80850e4a3db40138e670002007c00187470e8a3eac9e6813905860fac0e780e11eb23a5401280bd02ad022e13d80851eda009c73380031d7204b40458fb101823edc3b080f7891e2952060ceb91eda04b40458fb104f61c94000801f00061d1c7d5844301823d641c48e9528a6213445b830c81833ae47b6812d0006014413d87250002007c060830d1162216c08484ad2b0e40b2045c27b00061d1407b8fb6810b3db473380851f62009c00081e904063edc0c88fab088604e439782a1003e0c346b88d53116a11a449c884b296e022c31387df080a12ea0c8c003004e07a41018fb71eda399c0428fb1054206447b682031f6e1cbc10e41739eb2073c0b98f2c843b2a0c59b41e99eda399c0428fb10542000400f8eb9025a07a47db864f0e5e295418688b5116224e4495821d1f56110c2579059296d0876247800283d3399c75c808503d2009a0f6c16b093a11a20f4c66700061b0c7b6812d00a23ec41508001003e1c7425680dd0712046674a80bb20c6420a06ecf6d0002007c7ac80c10212216c83e40859eda) (q (ReplayFast.packedGroup 6 0x9be00791628287007c0a142598a0660c2124cc2f118e2ffa102c2052fb108960c0819d141231f425d420d86fa3e620e0c19f032b15e420641918af2102a0abc37506f230320a9d00909750386070892500fe2da20a1c3ad181d040e0ca8e2281c306fc03d8924817f007c596405782a6015cc0e8c170b8a015cc0e97410da602fc02b8583286a240c0708c47060606bc1dd8863111a0832070c157017e03842e280570b0617bc2678903303a3fe40818143119a0c0c1dd83d48207040c3f981c118761ebc0d7882b0b364c420abc057303a305c02b85c52e822bc405f80570b0650d4481981d183605544888c2681c303840a9c01f00ae6074b374145820610642b885d5035e1e9c2cb92dc81c3038402b981d182d050e94d94012f1903861d783ad0b8a015cba080bf0b06240c7fc81570322054c57f9403187d02fe02b85c511822fda02bc05724a608ec05f802116c902fe1d780571a6e16042809009017e038450d8c5081c334dc2c0854b24a608c411d80e126260ee40458c3312de3282070cd370b02494c118823b01c230cc6d48adb1941038669b8581011502fe02b8d370a92494c28085c501c2050c07080bf00ae34dc2c0854b24a608ec28090091ff24c4c1dc8145143630720a2c77b00e605146158c290ba24a74894414587061e9c3ff40e1817e015c69b858124a608c411d8501201205140298a1b01c231520a2c77b044a25a412481451869092607080e4844b01cc5fc80e1180902fe02b8d370b02494c11d80bf18c6007c6d3414381d611dc6358715203a050cb1883ad2cc102fe02b9253047608c469b85810a02402411280bf04b2152c12442599946007c6014249a6260ee44b78c24844b286c62940bf817e05146d5420b80fa15cc1c1822483ef450c1e841738fba167202bc3a70b8a015c2c085f3047a5f1402b923f00ae2c9c0b9802116ce2dd45bb8ad70a462dc20b9c173003e59ba0b9caf11ff2015c2c094350b8a30942f784cf041607dc61a8173188107de3ee81f72eda13dc615420b80ae2c9c61041f798520fa461b408983ce069c12c4085883213542e88575034e040c99483d125ba1eec2cb4057874e0ebc2e280850112082c02b80850b8a3fe40fb823d280a17cc029854b262653cc1dc8249175e25bc1378ca083ef02143f9820b00ae17147fc85d7262a07d40de83a50a9615443d187b50b6603e42f788ff08e2133c08f824903ee014c13e8bc5178e2f045e48bc32d4a23dc965427d8a1e15a41378d8b1b26174420c92cb03564fca137c073169236546538d8c849330a45b38af318664ee46184057810a171402b808989ce50d404485f4844b1384af389730cf22f6446840578416007c7fc8057187a070457e8b7302e70c0c1bb817280af0214105801f1ff209bc5fe805715f6092456b822515ee0e9437e88e880af3fe400f805716e22da442283030ae2432202bcff904de007c13e8057180109f61c1801f0b8a3fe40de83a5262a03e437e854b0f461ed42f788ff023e09f40fb829484fb0e0c2ba801f0ef62e7c412896b0606485462384b9187509be00f8c3f16ea2bfc62f807d04f9082e0428a5d1206022611e854b26290216b3785c51ff2007c042808901d6139ca1a85f5201215142a4823d203a045ca21821b112a208484f881d0386082c1c58f711eb60d8c7a04089810a3fe404484cf04de007c6208b7718ca2c046258c6117be0e0c47a88d72bcd09be7fc801f010a0a4a044cff9010a402400f8089053a0a7a044c01f011201c414e8c4116ee31945808c551896318413783832af90a7600f82938526022214acc4f12e630e2149c7dd29fa0a4a044cc5f18c6319c61f8b7515fe287c624408594ba240c2a48295047a407408b9443010a13fc23e847701124024c3e801f0b8a3fe414e8a0118ca2c0462a8ff72bca1dec45c86471ce50a7614e8084852b022427f801f1ff20a5414fcc4116ee2c042c88c4a852b3fe400f84ff01120a5414ec7dd09fe402414e829312fe00b214acc3f16ea2bfc2c88c488113240c2a484ff201217147fc808908ee407402e931b263a4b92149c01f2eda2dca044c08900e2007c1d6921105260a7c36a829516ee31948948c54852b0a5414e429f894e4c0c252847928ba10544008758853b007c628880916d90a563ee85bd1d5a46044be4293803e318c61f8b7515fe31241c184d51f2d02be057805f00c6408a070c7dd003e0a4c0708b6085270efc88b802c8243007c0904291a636213a13ec383003e2bfcaf3920b0a2509be269919084b315a4b82818b2295092e2e197b884932c1c00f8aea844b2cfc00f8af4843b15c48ef41ed8e3e38da0f4c6351a99074696f8224839f069c0f385bf031645348d1415386f21e9c1ec88d1123246645cf801f02a60d246084153803e304a02bc7f9003e0f345fe805715d60c0c00f83cd037e0e0c11e8bfd07b2499c4688bfb243e45dc0a941b98f4e49da02bc01f079a015c5b94191803e0c0c5774173835658ac8d24157803e30820a9c3830cf201f427091d88247427c09141459a9603dc0c58c16824325fc60e4119803e2fda07bc5670ef616f429240e5803e309a070c01f0fba016488b40bf8706007c63380bf1805037609881371c39030609a8e74817f069c99c40bd86fa1f82045c01f1845021600f8c2480b30efc5fb4057803e) (ReplayFast.packedGroup 6 0x22d41858f6c837b177c00381bb00421f1449091770286007c0de83271b5106f63e2892112322474892801f06da162c9788d470dfa18d4af081132b9634fa0ddc1770042001c0dd801f097e29840de41bb84021f144909177123e1a2448e856f0b9e007c6a187df03161dcc8fd81bb19a508060d587c5124245dc2b7801f1b321f7c0c5877323f6071c679807104be0c4c33a944706a906f62bd87990a2a07d42ee820126d61e542e48257037a4784069842b10dd0aa6122829182863be2135c1432cbd097625f89b0845f007c99b8d4883a31dcc3ce87df141506ee00f8d4303561eac0c586ef058a071c1fc96e51a7d00860038020832b007c6834177803e001c6834027801e4782003c3c3004e163c0034027804e007c68a956103d6271205bc8bf106e05da013c007004e0f0c05b40278376001c18383190f8a247c3448027239a12ec4909177064616ecbef851303921dcc43e8181032a06441358354804f06ec0a18007060e0c8c1e1839b001e009c0e88cdf05be0aa20e8c1ab0bbe1f1449091770ade0dec0e680710011009e2ef84bb03161f7c8fd877319be050c01341bb8bba001c0fa83c3060e0c7c1878143063210740dd8b8d06fa3e420ddcbbf02860e6c00781bb0ac2158c25d8bbb302a06f61b1854c8377050c9d082e71f21041616f935c816f0c7c0ad40278fa21a841c54007816e009c08281d1177206ac2b787f3078e050c1cd90f9000e1f14490917707560c44bc781bb076e01c456481c7030206f20e8cbb90f8a24848bb980119b9041605b8027020a0ecc59b4105816e009c0a183c703a208bc59b40b7804e0f1c00380b7075a0b1c082825d06220a4212ec1250b760972148c29117790b46974867485230edc6bf425d85a2078a082c2c7075a02dc0928027078e001c0a18105073607d44c087f3031a06ec16782cd2f1e0cdc0078695052206f64c082cf0286063419b869504be0d541a4879f28a20d920cfc79f033e0d52082c105016e138c16383ad004e0f1c0a18981061e09741699797037a3fec4018f9706fe337a12ec4e32dfe24848bb891f0d1209748e68a0b0356144c3d3837f2d56568a12ec25d0602337a12ec14304b9041605b82c7075a009c08284e32dfe097c4908919024a0f1c0a1800f13962eec2b687a703ea26043f9818d03760b3c166978f066e0e9a082c3770b7604121bbcbbb058f0ddc01340b7875a009c05b83c7289902de01382c7075a0ecc3e2892122ee24641e381430b760efc59c839b1302063416782cd066a50dc99b81c927ba57844ce8a0b03021dcc5898515032206542bc91b1016d0efe1e387af2ec60b7c3e988290d961f4490085850b4a16b42d887d90cb641b4113871d0c7a12f425043b78f8a15bc3d393dd0ee60d5a1d7c1ab11790eb601383ab828610721d3c6950cde1efc3b98355052300ec14842c7804e0ddc56e82c717750e2e05a800883a30eac0e897ac86ef0f1cbea4357924224641bf87690cde0d5a013c5df004d07a639281e886eb015c7d840e381c611fa12cc31b04b106e61bf81b886e7161c29041ff828607fa1b3c1431fad0d8e3d6878686ab050c1aa434f82860d3a1a6c14306990d860a1958086bf050c705435782864e621a9c5d906e502361f8808c81a71544069435182860d421a4c143096d0cfe0a195ce867b050c9d741fd828607f2197c51b06a50cae2aa8dec8653050cae94325828640c2184c1432a950b7618d853682af007c0ab41e397e650dc5cc4027804e0c241928edd0f8a24848bb856f02860f0c0078a81166e0b74bff92492a8a271c0fa81e319ba1a4c362862285bb1f1449091771af22cdc8bc81c9266e0b746a9432597720c2601383092ac212ec48787de86130c242dd83c3286e2e34a268b9c86130c24013814307862eec56e92492a8a138c46a83e30cde1b5449182fb2aa10c2676e802685bb060483984ba858f0f0c2dd81430cee0416a1b8b8c804f0c24013810517721f1449091770ade0f0c59b8d112ffe513466e4105845e3bc418b831d3051009e0138d15020a62ac16e4105845e0c5c7784027858e041419285bb02860f0c194832b065e5134013432f8f8a24848bb85bb02865b7c66f8327864e144a195cb1d167251343d2933f161d0c9616f83248653345c59e944d2dbe338a192c3c324024bac07c87c51252219c0a1832509c604f4193c07100010416163810483770f0c12f831103750c961e187c5124245dc2b78143163a06ac1928b0f04be0c441aa8181038e01c40ddc6752b7e06ea192c60523f504161e18b9d15ba2efc27188d50f561f7448e8929224a219c50b881717661bf423b810501f2045c09e832500e2097c1888674864b04f4b5195a2861f53d413981bb83764baa186c0f505290c2617d830782862ea2013cf6d06523be40138f9114e20aac173c3591e9d0b7e3b987990fbe12ea16ec5bb177a0b4659d96df19c109762ee8df71c3253d412e806a8593050c7b642c7828660d2162c50f03161bbc4868435038d0abe601818b17110ab637880f30a06063a07bc18b01ed0aa62bd851503ea17742e4879501a61dc43ea868b0a990a9e602801f1949098e04e8262854b169c8ed42a19b56007c633429f84823bea14ec38523ed09f62b78b648287050c13e411f84aa094c08f429584a634bc2374293801e437a13ec3a72cdd))) (q (ReplayFast.packedGroup 6 0x1fccaba81f5003e047c2ee807700660aa44a7891d242a011c139804d009e145467280bf2f8d013601a8007055206742be804c809f001cb368034809b253c49089190ada291493440478afa24f463f942e806706f401a80070a5e04542ef978b148603e43f981f5003e00cc2ee8b471682253c48e9215033659b459f4035835a04540238195037a007c6a181bd0bbe001c08a978b1486050cbd6882300ba0aa453f81b5008e007c01a83cf1306152c6a597d703bd00d60de85df000e0454bc58a4300ba013c06681b50552253c4908919123a485448f856d02865eb4068818d066255d40d880f90fe60f24019801f055a39441878cf119d228cc5189245309e0c343df803507f6061c339804c861f253c490921f123215b400f81bd022a047c0238007036a48241868d8d248e161c195430db09e2e7c0c090112bf90ab66ca964919cd033600381150552253c49089190ada06c4bc58047037a007c26c82ad019a36543bd9245309e49a41fc81812daa339a154c033055106c60de85df000e0454bc58a4301f2011c01985cf003e2d1c4d589af16662d242b6894f0a1e050c3bd9245309e247448f8921031a0fe401a8181030e485448c83310f4e49a43df8b110c525b5459f84330ce624340d8804d16820656389969d0ab24582026d4670b3211cc23a8916808f011c18587f303ea050cbd681771499011e185800706b6007c2ef81bd0066047cbc58a431416011c0da85bb0ac617944908919009a050cbd69575061a0652026cda30f4e050cbd69575154606d46d29315074a2e7c2a587b52bf6406463f941e808f007c0de830b0bbe001cbc58a430066341c08f81432aea2604023830f0842045c2c382cf0fe60f240da9315074a12f4ae28461052a46c42078466808f0c2c1e487f3003e06f42ef80072f16290c0da804709c600cc50585630b76178c68381f5278a2604aba892112320d6c0268363061b045c1e481f50b9a1be4c2c830d2e490d8e1e49315074a1e8c25e8fbd1ea20d8c1ac919686c736341ac8b9e809b06f418585df000e5e2c521803314160d6c08b8143031a0cdc00f80f9036a011c27185630b76178c49488671a0e26043f99575079207d455287f71b160a5409d813d00fe066413280db00e233bcbb4853b009a5fa492e435b803e06f41858d07061f29344c0419b8a2a519c05fc4712cb9011e003830b2f1602fa019c19b037a001c00f80472f8a2aac2c68032808f011c1858007024a06f42ef8a43023e1ebc8b081b52a8e050caba818d2f5a260c19b830f283e4e3c0cc82650f2e0d52187c5892032208c32d805d0faa0d149a3430b83360c3a023c19b037a007c02397a31a99011ebe2804683fb095412781fc84bb185430d871b2065066e0cd81ad837a5f6c0ca419b902a04560de801f14c200ca023c1bd003e298412e4033837a00cc0de801f1a96011c12e81ad022a59b4003411585520c2c0de85df024a4b341dc8819022a045c0039575001e066c011430b837a007cb0f891d224a4bc431a86fd000e15f40ce8125003e0ab4b0f8921243e24646a08d3f2412334c2e493710a5a19bc1858d06865719bc27d9094808f06b40de801f1a9606f43ee82a92c3e247c88680470b25097600f81bd04ba001c1958b2d036a08a44bd432b837a001c0da801f04ba0cac5a581f5045244d49689575237658dc011432b837a007c6a5801f037a001c19593c901990cae59697c107724d2a193c00f28c109ce0de86f4835b0cac003832704e606b4187c1bd006506b6003945b037a007c6a587dd03ea001caba81430b1206f40da85df003e003c6a1856327921eac9d0881707721bf440c80f9035a350408b81150046066463f9347061e00f41a683551a0e0cdc3cb86190f621a2c33641ad837a007c6a18fdf123e44342dd87050e06434c0de801f1a863f7c48f887f123a158c9d087ab14c6297c0038589035a007cb788d3e835b48541dc850f003e46ccbe381b1035a0d6c1b4859b08ea040441e8d0712261bcc1878f4884e7001c0de945b003e09cc2b18d4284e7001c19385890b7606f400f85e5123a449400395750bbe06d46a3800f1a9a352c3d593a11a0e4c2c1dc81e91032045c08a802318fe09941968273211e334a195c007037a1b4c193c589097e4272185c3152df90c1e0c083492b050b1e0a186ec855b5b046c242a9837a0db2135c57d26e102fe0de80be845f0954127834e8403178426e867d2cf9074635885872d2d07363938f7883930954307824f0c421e841a741bdaa9e001a0ddce391de204cc74041b9875e09b40dc41778a2a3b2206fc4dd0cf234b205bc31b13ea050c37880f32eba140c3b18fe32b5a09acba2840707921eca010c57b0a2a0ab412c87950b920cac366949c800f05dc0a181f5004202dc3f68547000e0f24bd1845103a25e22003c0070286177c53780b700421f144909177000e06ecab0822f143502de00381430bbe02dcbd681bd0392091406f41c98bbe02dc00381bd13c25f140bb81432f5a0b3c0c683370fe607d41e493c5003e047c01087c5124245dc48c856f088e27d466981ab06f6073403880810e4219bcb6792471b1506f605b80070bbe27040bb83b1016f177c00382a9037a001c0dd802102ee050c18d8725024a1f14490917712322474461801f1a9206ac3d3837f27ba1da40e48513016e) (q (ReplayFast.packedGroup 6 0x138c9e18921243e3554ad08477022a337cbc7822506910456271830102dd041600384308137001c64a84bb0ac616ec003807721f217944908919006a041408a809a810f613c3bd92450f4e06041fc80870f7d04562b18c97309e5a540c0833d18d1026e2b185bb0bca248448c800701363214c27877b248a1e9c0c083f90229041625d85630b76001c87c85e5124224646468c9701bf1e9cb5240878cde4f8203bc08700ee35f42dd84bb0ac6005c2f2891d2072079c06f81af257a4e6c07c90011ac9037e25d85630b761794490891901be013c3d396a51ab1037e00b81e70976158c2dd85e5123a40e406f84e31a2e248490f81430a1e001c2e781af27be4af46ac80f908ee066c08286fd02b62afcb6886c70d263e2485f82f28337138c17d831119c605be03f867d0402517c225415b86020802082c47701f2487caca84cd2b8e105c475836b06ba3cec7a3872f089d037e0d796dc80ef01dc043409b8b7617944908919000e3214b4a8cd0810f12ec2b185bb002e179449488671242487c48e9125000e326c64a809b0fba4e842718c8d18f2285c1dc8c8f289a11dc0438c688137158c2dd85e5123a44940038c9b192a1f743d58a17102e323c37e96a2810f01fc999404d89de09c201ac035002e177c0038125047e60ec25d8563002e3f7c5ce892122ee247c43f891d2072079c0c581a72582595cbe440358066001c00b85df024a08fcc1d4033800e31e2004c3e507c6058400440178066005c04381430976158c2dd8035078a5e449e690f70f461794490891916722cec0268b0e806b12ec0198035277e2cf201ac0350067005c04383230286561c25d80331fbe247481c81e70646050c04d823507c20ee4944409b813600cc25d8fdf124245dc9df9337177d026e01984bb0ac6013eab38d8080670c8c0a19587174a0c8c0a184bb000e16ec019804f013608d4aba81c907c20ee406f8a2b199e1dec3d38105014a5f740c08e0f13b6133c3378b8102de4e1c1604105800e1dec2b18c77278e49a206fc007259a3262027c0330976001c027877b0fbe2df2026c37d173d005e08284bb1fbe248448c8087002e013406f8b3d2f2216ec3d38b37167650dcb52984f161e2cbc0c0833d1639047e1a4978e820b021c00b8b3881bf3f7c490917716724cdc56e404d802e066c25d4017802e021c0268143046a12ec08f80de809b021c00b8105063a12ec06f8fdf123a40e40f3804d25120edc3d383b92a9a2efcbc88bbd0fe612ec7ef89211232158c00f877b0f7e19bcbc781ea809b021c00b810504f612ec06f8fdf124245dc48f868910fe247481c81e70ac6173c0d79289257a2eec0c587df2f921bbc5d381c7006218cc1ae804d2e42514a082c4bb01be3f7c49091771232056c0d781050f4e4cdc5f88b952f220df45cf8bee820b340c0828bec82b712ec7ef892122ee16ec0ad9437266e2e320adc0df097606bc5dd8cdf020b0dec5d340df800e325406f8235020a249caa6410581be00cc11a81430b760fac18b943719a1037e25d800701be33146648b852f2249c466340df8976037c18e8563000e16ec13181050f4e0edc5c5979117121dec92285e52e3e0fe44908b7f123202a43df866f27c5041625d8007003e33345c383c50fe61f7caa680550ee60684acd835481bf001c2dd80df020a013cbc8943718ed041600385bb0ef61f7c08240df800e056a00bc01700ef4efc25d40558286408200bc0870976001c2dd80552aea325404d8c970f56037c00b8a05014a0c74b954017846a026c40a8c69014a0c74aa683b9002e158c03b8c8d2ede008cb418b81191e133c380900c80ef158c26e900d0e02323c9af81a8802f005c30a807704ba13c481a40df8f5620542b1969506fa19ec4b680df1a5a1a2426784d703fa097464789f319190416a1b8b7880ab12ec2b185bb020a17944909177000e2df499b8054809f001c0274105810e12ec9df81430ac6041411a83e507724e820adcc73285a2e1a082c00716fa49c464b408789760834043814321f212ec1918ba52372056c1dc810484e344ac350886a820b04140f393de820b001c1388b8b031604148fd8c7684e3001c64c85630b761794111c91d224a4d2a043c4bb010e083687c8b3d03374efc01a4087810e066c25d8143046a047e0f3811f27bd066e0cd808683634f4c6be419b89763f7c48f887f21f24efcb468bbe810f12ec0038087033606c45138793045d06c62c48c99001e0ed20cdc2350b125e7c87c80071936001c64a82350446026c2b187ab0fba001c2dd8a0f001e008c0d883b9130e3c2426b819b191906c60a1800707c20c5c63c419bad06323a043c19b21f21ee425d800716fa326c02ac7c5123e1a24377892122ee062c2b181ab038e00ac8fd87df0c662474892850f000e173c3d582c5121a01540438847109224c43c085ff0eca107c50b8c94833712ec2b185bb0bca24848bb891f0d12247487c800716fa062c16f91fb033631dc1318c8904e2097c0d6c2ef06a9066e0d586ef07f2158c00385cf27421eac55f82c51dd232320cac23f0521047e1dc83e4822b1efc33796d6819b19ec10640bf800e3262027c2af1712332c1bf9326809b069c1624035800e2c12019cc97000f00d40fa80070a5e04543f98177037a00d4003852f022a177cbc58a4302865eb406880f9036a) (ReplayFast.packedGroup 6 0x37ec7b1806b1e82423cc39828d1cae3e040ea81d30c7e4fe479f401d8ada00720c8c37d248e37f4144806b1e950456c1d823f007a5ab417781911ae6045464b4191b0760bbc87b87b50f460f143f995cd2d5a064411f803d06fa55d41b282ad06c632521b2cf4b14fa35c433d8f990d623b2c230895886c7061c1568d7a85df0f143f995cd2d5a60ec11f803d05de00d412e8d7306fa5ab41e287f32b9a29f4aba8f3b1ae219ec7b08f1d0d62099c2308f1b0502397a0c8d83b047e00f41e287f32b9a2cd400b82ef03225e5a177c57d0a2a0f141cd96ad0fe6176c175819d0f3e03fc390897104ca294c1a182cf23a20e7ca96908d236237c2139c27f1c8909365b283851845071e72f8ff9016901360c08308807b00f4026983b046608e45788c2716ca30941bd81ab0fba2fdc97b92c510e203e443991a51ffa3062026d83b009a307c0e3823f044b0f0cac7404db07608ac01e8225049a0c64139958f07722bc45fb8c1f184e003c97b9037123a306c02696f5183109366138af117ee0c3c612422598460bbc5fb41c19e6a3e6414b8e6e807b60ec0e096ad0472459c2ed822506c616043d7825b0fae16acbea83df1ec637e483c98731cae00f4200824c86c72bc41b187a718450d8e6118c2116ca17ac5fb41c1ad5a43e40e08c2286bb35dc0828c9a86b70df45dd433d816a21f43588e5a86572efc9198b7c864735dc1e08c92863b324c0f391731aed0c3e60f918f18410c3602b83ea85df307c6418c268323064417542ed87b60faa0e0cc1f03823082173ceb31d5209fc75242df87520f143f9800a858b1c8467042c1ab4e0d3a157c1cf16190ab62b6867b249a5b12154c57704ad09ce127825304e31bc4179426b8b5e169c25182ed0941098e26384c9084e42fa04fc09f0126056a12ecb35060235c2112cc2106022bc20f5c18b0ad207aa106cff909fe1bc42e2853883ff123c1b741eba44621c481c938b1679078e8d8931283932fdc613839d16c9071e61285b915e23084b6f8b64832b48cc65f409b99261ddc6bb401d8b7605bc04d4019992e06546bf400b803a0044005801902b50706a1b85bb0b7230920d8cb7517d22fbc2dd81e28353376c5f9419f8ffa28620cdc3a9078a50f20c8c2d314a5041600b8009020a05be00b800903220c64a2d81432b0e079c0cd83b902dd066e2c78190832b48cc6c041918012005c0c38105a8b604120c3c009030e064418882fb002e1fcc1e29575033a15f40a181152c3e248c4ab8195262656442ae86fd03be003c66e846121aa33520cac1152c3e248448c856d002e06741e287f32aea050cb4a935724d2003c6a987731e0a07040ad41158622005ca2d8cdf078a1fcc00b8317062206bcae6945b0fe655d40a180070b76003c59c8d7911aa138c4908a6d243e03e4ad0819b08c235542b584770229064600b8009030e1fcc1e2945b29fe06742be81430a2a0fac0c881010a76097cbc78fe90f3e074cae0419182860f1411a80170fe6516caba819d03ce57340c8856d2c3e247449090391232487c07f81af2e4e003c07c819519ba2c3c72a939b19ae066c2308cd50cf209aa0cdc7f3033a0d84aba857d02864d340ef95730aba056c41681ff04ca067c19b938e832b003cb4a93570e4211846a940ff8d623c7430380fe8323050c00b945b19be0f143f995cd167235e41808e18830f005c004945b000e16ec0c383b9289a2afc9198d81286e35f20c3c1e702df16eca678d812c3e247481c92888013177c00380090329056e1cd878e81ff3c7485a819080ef15bc0d3887b27d500260f3800907720f148bf9233177d013e3c6955c8013177c0a180088043140c0a180f329fe56b44ea86f12eba5504010825f0ec63f8c2029744802f00d45d2801680670df47c94017806a5e4425d85630b7600cc0d884bb0ac616ec00b8077006a5e442f28033123a013c0f3903927a606bc3d38d17257a4e6cbc480f91aca1dcc800971f1ab100ce25d803312be1dcc01a978901fd040612f8311017d03fe0038077086100ce25d818b030216ec003856300ee00d42f2891f0d12248448c8b7d2aea07f401997890df21dccb5983f901fe331451287a724d21efc638866f06222ca4a6982c701de50ba07fc0070b7617945be89211232325cb4a87a70f7e5c7c3378c8d2dae31a205fcf05174501de7368035802e001c03b80ff006a564437e8713193214d46b140358976158c00b807701fe43e405f81010b7606bc95e8d7f1af603e4a1b8ce1006a40046ab40358b761e9c03b80352e3e1dcc68a82250a75040609296150a2102fe03b80be81ff12ec2b1807701f7001c2dd8c9901374f4c6c14077828601dc04d83c50fe65624ac393cd2b9a0bec043409b8b7612ec03b809b03ce158c9e993df07ce345a04dc0770976158c00380330b1e0ee49d08c9a810f3e441738a7080ef01dc87c87f3078a021c25d85630b76179449089191af2613c3bd92691a22060408f8cdc810f026c01a807721f21fcc1e295750286005c25d8563000e177c27193c3124224640d792bd001e5c5407d8461010e03e4bd540fb802e12ec2b181af257a03ec07f84e32786247481c81e72736247c43f81011242246428785cf02b6613c3bd92450f4e037c0c383ef0f7e243453388330ce221a20adc4bb0ac606bc95e80f9000e177c00b85bb2e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x15b4ab3401d803229cc18b801d013e00f41db8cc2813f49d41a88888810f00645398087036202bc6ba408786ba4b3404d407b984600640c4807b0012006418b8c5b18b229cc1f187dd16de0ee4043407b8012006418b83e3077200645398c2517ee4b340b78b76801300240c8812d00f606446b9407b9afe061c64b407797ce2fcc0c38b86801300240c8812d00320c5c1e2839b05be1fcc02a807700f63304511837f035646a425d809f197a1fcc1e28c6f0cf642ec03895cd01f501ee00783c50fe6015400c831705be0e6c03d809f84be4fbca6982b90cde09b43b48de512ea0cc485c8ecf17c501ee0c88d750fe60f14ae681a700aa00640c8837f235212ec6b8807b022a027c07dc7a700320c5c07d872112ea03fc85c8ece822b0dfc00c83170d6233d47b08f4521760a1c03d40778322006418b83eb046a2eda004c191025a006418b85bb129e067c00480770ada2894a1b8115140d01de00c8317076e00241e287f300aa253c49087f3078a00d400c807712321acc3b440778af2027c936400980320c5c1f582350012006418b83b7129e24848bb87f3078a16ec01a856d00320c5c1bf95cd244601dc0c0807101fe0b120cfc191025a006418b83eb046a2df40048bbc832300640c4c23b2a6d04b66118c1f025a30920b7c56d06a222244909611251104b60968c212c3e16e42b68019062e50dc5b28115180d04b63c580188207006418b81b880335f6c00c40fb8aea0a7205fd5f7020604b40998e7c81333d2c72782971e3100ce0d48cca803300cc00c825f062243e405f858101f605ba019c1890066006412f8311013106260c4803380320c440cf8033037206f46ba416f8322513207dc05704664f9205fc019062203ec1d480bf047e0faa07dc16f006607146ba819f003200cc00b81a50dbe03ea0e2c0331aea00ccaa7816f2a0e06f607d856d1afd06e61d49586833f00cc61240afa44e3262019c03300ae00641889587015e0c342c0823307c6097c0c8c19b0dc6067c2c0819b032221820cdc6932ddd06462e280570bae560c34e819105f20bc428b848309e506462e280570bae125c24282f304a60b3c1c99194815f00cc00c83110322097c04cc09907ae3fe48df819b0611026600c825f06223fe404c85770b860aa44ef83330cba198405782b88133006412f83110372534c04c868525d20ca459441b984be0d240cdd44705a10656809908d00460e7c19c8618832300cc0c4c05700320c4411c83ea820302545c8404d83564a02019c019062202fc080804d21f20c7401941018752013401980190622005c003851529fe097ca2d8799047e4a641f0838d071e0e440de82c0809b006418880bf02de050c01980190622013411f83e1077204040ca8d77246600f45c14101801204045c39837199904062b6894f022a2df2026c16f003200cc0c481c5032a0064019816f031206e40e283b904be050c188810107ae01340ce834d071a09c2026c04d0321040600c825f29fe0c440cd85150afa067429d81010f3e3fa404a81d327f6570425a419b8032097c0198311033606443038306838b097ca7f81430622005c28a819d069a0e341c7839105e606f624582f0837300640a195b883370c240c08191032b06546ea41918976440c6bb4189a89a00620b7c19b003100f69a5898d123245dc46281b880670064188803d04be00cc35194d30576018494983110d461bc43ad4033983e00cc00c85b90622308ca13856d022a2d92019c033183e553c6138c23259a0f045fb4033806600f208fc35502fa0d3a08ac7a712424f5c1ab403d807a62ac00c40bf87522ea201ecbf7007a309c1878af0807b43e400c8311242e08fc611803d183e14543f983c50bb60064188856d2c3e248448c978f04be0bac0ce866f017e1dcc3df93771fd21e8c455403d8032308c3f983c5183e12ec3bd895f0302047a00cc01919c200f400c983b022a08cc603803302dd021e96b8351131900f600c8ce1022a60ec00c803d010e08cc0b7cc692466338a043c115010e006487c8b0f19ba337c9dc8ff919a9045600c8087037e60ec11f803d037a336a043c0193076021c11c8b8c810f0064c1d803d022a00640438c68822b08ac0de8b92810f006403dc16f19b500f600c8c0680670ea4b564019875260ec00c8233047200f401990f92f320072019d83b003208cc11c803d010e0074019807b04720dec0e3403380662cea043d83b007a00640438319047243dc2a587b5022a08e40d5837b031201ec0e3418996762cdc59c867b23523e6425d85c3038904561ad8bbb177219ec7fc833c810f08cc11c9587003a04540c4808700f60dec72f80b52ea256ec2828eb302623e5a0c4cb0506f607ac8df84ba822b08e4119801d022a2cec78a8086822b08e4119801d006601ec04383011af232546918d7c810f0dec7b14033960a48cc59e401d86562ef200cc03d003260ec11281bd04ba06f459a801d00f60dec72f94e7010d00660198019007a35d487c831c813748cc6494033b07600f400c823f28b6005a00cc03d003200cc0de8d72806700f400c983b031200760de822b176d006608a803d3076026c1ef80190dae0c8c019401981360c6408a803d003216eca1b801d1929026e08a803d013600f408a8019307608fc00b857d0a2a253c2b689211232064400b857d0a2a) (q (ReplayFast.packedGroup 6 0x17ba04fc01f013e2bc4a348b64818303c47124059803e0164613409f803e2fdc6138c251846027c00f8c23184a309c60e970f17ed00d601a80c084f30a742524263800e302212cc0c700ce1c4210cc1cd0745037606e8f231cd507ee61980071b39037679180dc811b196c046405b8c7a016a0f7c7e7060d065e00f9082829b176c366934e827304e439887371fb104e67e6872b1f9d04c66a68c8b2466352a059c42f016504be0de970281e304c40958e1e806b04bc01a40c19cf604e406040eda9aa3f6a036c06d04f101de249917a806b3c8c73d81271d150086010803500ee13ac08984771b724f648af842704c61c6c07686c30d9603c42e4905501e6129203bc03500421c7a01ac009310a008400b8035003e0c2c6d08077016f050c7db40778dfa1c046dd8d90806b008400b80350dfa36ec4434035984e002460b81970fba008400b9885049e07d401a855b036a36e460f85b916ca306c2b784d71a7900d600b82590b7207bc48e85e100ee08a49688221226a03e4089871f03f600d405b8c391f9e053410c403589fa439c01a8fce80ef005c0f7891d00ed07be3ee912510360ee411380f9022607bc60d4259b10a307a0fdd773311e30da0cbd88503f600240cb8c2483f7050c14e80f305f2202c2d685cd100e1e74254980520a907ce0a18e06816f137426b8c36807b1d0c39f85e8806b135c6214033807a00cc39a803480430bac17980b70042415205bc0f305d60bcc05b850302d6101416e40ed81da07ccb6540b785a202da0cbc01f000e367a05bc10b021e093c179804b0e22065c2e490550c9603cc175811302860c5c07f81fb016e0bac28182591fc6403a0fdd27d03f61b3c11d419786320c4c2d680550676086c0cb82dd061d0c66127810f02161c4402582f2862f0d2c1a1929481e31774995824f0e2203c402584a2862b0fe40aad1072d65005e0048154801f003c00b4195832a005a135c26b002d0a5e14b8016858f0b1c00b420d841a005a189c697002d0086010801683ff07fc00b400b8016005a0adc15b002d02de05b801684b3096400b43118ed6005a187c47b002d0c3629d801683f707ec00b43079b8a005a17cd36d002d0b7616e801685ef187c00b42f5aaf2005a179d75d002d0bc6bed801685df4c0400b42ed8dce005a171c2e3002d0996132801685b30b6400b42e185c2005a174c2e9002d03d607a801685b70b6c00b42d385a6005a16bc2d7002d0b5616a8016859f0b3c00b40ef81de005a12fc25f002d0bae18d801685bf0c5400b42d18de2005a166c2f9002d0b1637b801684c3098400b426984d2005a133c267002d0b061788016855b0c4c00b42a9859a005a14ec6f9002d03ce0798016834f5e54388418384761f52046c6cf0351021e0f381a70aea1e942e9837f07821c2c97b93b3276a49ec2ca87e50fc625ac0c188eb0f861f1c313808c801f003c0434195801e065214bc00f2ecd0a56007941e83c7003c0f14047801e011a0adc00f02b50a2600782948187003c061427d801e5082139c00f10dd09c6007884e8347003c0d1426d801e13b210cc00f043105e6007817881a7003c069425d801e0d4a078c00f01e108fe00786e08477003c8ba4239801e4eea11ac00f26bd08ae00792ac8193003c0644225801e4d9a111c00f232907ae0078804839b003c84641c9801e50720e3c00f271d071600788788383003c87441bd801e46c20dcc00f202506c6007846e8357003c80a41a9801e188a004c009002d06960e081a505320a6c72f41a5a43a3c9a0cfc42f0d59008e00785570aa60194846902f004506462c487d4813302644ac828b04e5062600f89e4830f1d5407d416fab5a005a09bc2f3002d04b6bc48016822b181ca094105801e094c69741039c9a3d1c14b8f1681ff0bd400b40fb85ee005a057c56d139a587a00bc507181e001c63c8c0f03ce007c68380af002e4eb468a90f922e6345a057cc0f015e303cc0c801f2e2a341a057c0070a0d027eaf1903b131a1dcc8bb96b5214100ce17d80330069026e54f801f13f1021e1298b2480f75c747c38fd50e723f3a002c00519a500f601e8f751efa1ca47bf403d807a1ccc3968f82807b07347bb40359f8a1cc439b8fd080671cbc39c8fca8033006409481311d1d006675881371ced00260198009174a06446ba801900123bb401a80330322026c0a18019062e561c01981911aed00d603d8033806600640048ba5062e00f4010803480f7064460f403d807a040c0e44033875200ca004d7db001100cebe88018803b423ca73906a80130ea400c97d1003a0064176823b1aea002487c82ed003a01ec00c823b0639007603d801901e60bb411a8009006a43e428a857b2f961e6419085c90f2a456441c8181010e00746c18bbd0ade559c0194087a9fe006418b95ad04be2ca494c96ed05e2121c1cb401d803208d4082823b003a2afc8fd8b7c80f70064176823b183e01ec00c82ed046a072203dd0f9001101de13e960e806747ec63a401d8b7604141ae87dd003a088c3e2401d970a54fc5bf4009807a007403d800900320c5c04384bb315201dc36b83e30ade0ee401993a1244e3332043c01d00f6002428e803503221b5a01eca73003100760c88019062e00241f183b900f600645398317010e007401e809f076e330204fd2271ae900f65f48bf51712) (ReplayFast.packedGroup 6 0x50c10c42ef82860bba0b7c14302dd06560a1819483ff050c0ff400b8286002a0adc14302b503160a180c48623050c18842f782860bda07fc14301fd06360a1818c86ef050cbd6436f82863e9a166c14305990db60a194d086d7050c1cd43698286151a1b2c14327f90b060a182c08357050c0d5436382863a4a1aec1431e990d6e0a18f2a86af050c7b3435382863e8207dc14301f504de0a1813686a3050c7014349828638021a2c1431bd50cf60a183a08677050c7d2433982863992199c1431ed50cc60a18f68865f050c748432b82863ca2191c1431cc50c860a18ea6863f050c772431d82863bca18dc1431ca50c660a18eb6862f050c7514313828639e2187c14307450c1e0a18f5685ff050c7d842f982863ae2179c1431eda60f474a42dd88ee5b8a159c1430582125c09b42af941616fc4ed42a7adf606a20fdc45f28ba5f2c358405782ae07ec1be805684e30f2413842a382860b3c04f818c830755d40c142a18e9e5eba04fc63b013d0a660a18faa852f050c7194293836e106c0ef41878286399a021c043030d0a3e16f82c2830f39040c38e491c7d061e14d899682a7054c60340c784564a9a01cc039018e061a140c2811faa3f4c3958f8081db00bc076402184820084122428d8d9e078a0e3c531038e4a1a140d72d1f0a1c9c39a8f8684db17142fa426386fa302212dc3350e21010e72082990085096620882f284ab00241c38cd2847b35140038c1684730a0472e4083804a020a119c1431d2908360a18fb4827304e47c28f870e523dea0cdc589033508263b9830c83fb0be414e86d083ef093c129813683cb1b0c0de41a39d2e3a0c1418e84827706f44134121851e3b6204dd3470aba0642037c58904d9015e1318cea80870a341518e3a808343e42c0943500821ebc0148d4f00860cb42c0809b02424d3c08a861323ea0ee417d80572f8a1f5c0cd82b3011a279c07d80db13ae1b4c0728bf70276217c81c974680831ebc0148d4f00860cb42c0809b02424d3c08a86130346015c2ed801f2f8a08f4bc187d703360cbc159808d13ce03ec02081b7052d010602b85810136353c0218029065a04849a797c5047a066c4f387af0fae0acc3098115011a03ec06d96f729e647d430686fd0772032417d825b268e0d1402081ab005a08640f285ef00de133c20b86d30276347442f92e11939068e2c085f7273a264a090c7af0fde1fc414987d681930adc3eb40438b8a07dc2c080570bde07cc0218137059a176cbea848509e5010e2c087af0fae096c04d86490f12015c2c08d4f21f207dc80f85ef03e60d2c021883b0351010e11c86110fe204840d182150ff6023407f8043047a03240ef41cf80ae073a0fbced30fe616043d787d700524d3c87689e6839f171cac9409b9ff25f1468680290f5e1604004809b03ee06244f48a930b82353c4d684e1286a073c0fe945b153107f65498565135a28543d78a97126624040fe41f793fa007c55341cf935a2a5c50a89cf03ee2a4a0e5d4f3003e21ca0c3c05d0e21060e04a87108003050c000415398420bfc60b40f78c22181c07b402b8882552401597f081ef15ec07b414d830e0b020a2c7570ea20b32090c7f1029903de117818281cb0494332405980b2305a069c4d5028902d61288258811b094c046409f84aa1db40d440898aaa034a039c887002d00b62d2907a8053027c01681bf016a171459384ff00ae03940398b4715fa46b40a98233161225bc04483b900524f3458c407381ca01cc04f802d016a13fc09087dd01ee2bcc0a982330ef6447457540f7816a039427f802d013e01cc09080f702a62cb2090c0e500e6027c01680b5196e26dc57f8b490466021c58540e58b8a470465b809f1a960c1c039809f005a06fc59391bf00a603dc2e291c1013e305a039c09f016a01cc2e28b27024203945ae91c11b51048605a80730b8a32dc5af91c10541039604f802d037e01cc2e28b2701ca04848e08c3519e617041c281cf194a409cb198d8f0396014a0e7c385186a15d40df85c530b6073c0c0805327f215dc2958d8e8243039404f802d016a01cc27f8b4b16022c6c0a98233070a0aba072c09f005a02d403984ff00ae03945a58b0102a608cc18f877b0a122c32072c02d013e06fc03985c5164e470461a80e5054e079c8e491bf00a503962e2919c813f01cc0728b27011632dc5938073016a027c65b801f184a0824b1981210059082600f80b515e100b6104802d0419082605a80730b8a2c9c27f8cb700ae2874b9b8903235a054c5748ad715ce2b942b08ae10b7a1dec3ee87a524b2082433f83b9279a2b62106c0b5175e51a436940dd86fe478a05ac20d1ff20b74119960b024a015c16f80b501b902f605e8791061e1f82106c90300e615dc10640dd81ba399a070c385236d037609280dd003e0382187c37b178d08ce1198a5c861715c481542dd824a171427f85ef0b06297408cc009047900b64818583005901ce48184ff00e6152c2e290f7262a0b72039c5c52382046460b8cb70b8a240c2a585832382467427f900902322c9c029830700e62f24651960d12dd01ce0398bae860f2c9c08c85c52382352208ccb27003e308c00f85c5233a240c2c1811907a62d9206ec66b1109006600c8e871d5604ac7af40c180ba041201ac0351cd6037406042dd8bde180c2fa40f18b06))) (q (ReplayFast.packedGroup 6 0x97c0ec81df048606dc156867484cb0d7c2b1827b03ce007c2c493472ed20e1c0db956727be01ac1e083b901321fcc132815a850b090c14841d784f60d44191834903a605840eb8f0f0509011e0238bdc800f0e1400381bf06f9115e210845688eb005c225c4cf09c2112c26d81e888e74d34001447189be0f3a237c4e1053111b632d819e88d70adc1964469833e197c32d929e88cf0ab421c441f826e1274160405b80b607ea070c41f002d014e045837f00a603841e341b3832606cc0ee446581e60bac221824102e1107620e801688c7100c21b442d87c210b49e0446185a21c3a0cbc3ff032d117e1ee83ff0be1111e23b844684f303cc13c445da17223cc8ec406180c202c222dc029002d11660f7895e851f0a3c00b4235887a08d40b5445781e605c222ac23708821e0a172c0f305c9114e16880168217042c38844518c8e1052227c2590abd113616f8016886f083c21b444b87c2132a223c3e1098d049609297ec81630494058443b824a10ea056c1250159046e092811a823b049408e4397824a28ba121c12504850cb6092832c848b04941224119824a04620b8c171072d05a60b4839682db05b41cb442188420e5a054c0a9072d024e0498396814f029c1cb40f381e60e5a221c503072d11062808396887b13ac1cb442f89ea0e5a0a8c151072d05760ae839682cf059c1cb414f829e0e5a0b0c161072d058e0b1839682cb05941cb415982b20e5a04ec09d072d08c61188396855b0ab41cb409181220e5a087c10f072d044608883968227044c1cb410b82160e5a047c08f072d08a61148396821b04341cb414982920e5a0a5c14b072d0bae1758396824301c4090427183ea09c2151c2a306ed0fb62b183ec838f094c0e341e386d6078a023c007008d0b9614e82e4816310bc058443b885e143220ac42f082910e621786b0800711b4001443788ca000a219c467000510c62728002885b13bc001442588ae000a211c45900051016202800288131024001442189fa000a20fc6a5000510763508002815302a4001440f8d1a000a203c4070005103634c800288171a7c00144038d22000a1e9c45f00050f462318002873b1154001437388ba000a049c0930005025e04b80028147028c0014259884a000a107c423000508162c2800283cb0f4400f8b6a831306241e9401d84f600720e5d4bb2521011e00f83c5008e0f6c29783c7073a489c10281e50781011e00f83c503ce06bc1e987f902621fcc02784032aea102c045856d2c3e5c9c48e89212072246494483b900161034023882d0e2614c412c81ca808f03e42ae8559008e00149ab9247000619bc107837303951036045801f07a616ec00b9437262600142ae80a11279102ea2d8402840b177c10244038bbe0df213fc07304fd0a2e00f83c484ff1c7c05b42398d4e000a081c1030472390c1458f24847309fc11c44019ff23f3c2698002814b02941cb41ef8ee61dec0f783da87670ecc38843ff89f2000a142cf7b1f2e0a147a840338eba00ca01ac03502d705ac1cb407380e6005a1fdc5db0f6a157a1fbc06106f506b60d6834e842b012c0e690708423084410a43f5a0aa123c8284215842608540d843f389a607a21f8c763002d0fbe3d781c514925224127907900090f6e1ed8c24846f08dc1cb43a78b0e000a0cac36b03290af615e8e6885773bc478087391e0d060e15d83a6806700cc00b40a18142060a1f6c5b7256d009601280e710aa212c1f68f390b963d521f6c2870cb107a660d801f076101ce039801f03d10fae2358002879f0f3c00f8c4487d33fe400143e789f6000a1abca5b052d0c6e18d8357066508d611a839682bf06d40af435788820d5a0d3c331066610e41ab402188d200820afc15f034d0f96828800287c70b8c25243e18842000a1efc04101150f762bf8002832f5d0c001412980ba00fc0ca40ed8252091c31b889301da22cc0cb41e587724a1404541cf839e5c6432091a703ca4a3a0ccc01727ea022a0a1c1990e2100860a180028013002401040578012015a131c00904c50f6e004858a839700240e540bd801202f202cc00900b10a7e004829e849300241244205801208120f4c00903d10f660048a9c87af0024560436d80120db219fc009067d090e004824287ab002452f43d380122982196c00906590906004824087a300245e143cf801236421e6c0091b310f2e0048d44878f00245d743c58012322a1e1c00907950f060048d4c877f268426342bd9f7610ec7de429b92920af400241219c6a0a6c09043b785be0ed60d28004876706dc02343b180123502053c0a700050ebe23480028263002409840ab8156000a045c08b073d0eb652683768757499c00143a988ee4dd400143a792e200121d2d23700090e8e33c84d306750e86021800486e324641b8439f801235221cdc4e12b55054e0048152872f002436940038006002469f428f8d46097c1474245801209121c9c4170dd100160048004847b002411e439180fe061a0ddc009024a09140dd4133859204cc119437d80120df218ac77306290e3e0048d4a87170b7482f96b6870f06cc0c981de870b002448a437f8012305a146c3a507920a341bb4175841a0bfc39380b68287050c0ba414d828605321bec1431a6107de0a181f683fb050c0fe437b8286234a0a2c143028900b60a1802c8433) (q (ReplayFast.packedGroup 6 0x98a0a9c00702a5039600380e480b3001c02c4209800e0922103c0072e6503a600380e881cf001c07341e7800e2d920ebc007184d073e0038c1c8393001c5fb41359d1a04d472b41c585be098416641c18c7e05120dfc06501a906b61ee85770829062e14c84d508e1028e00380a282ab13741e741438012115a096c32d059903f61d3857d0829037621083e70659034e003837e81470c0c1bf40978052021a042c0850115021e1228290810b19e417f4053888e07a200fc0a3012d001e003801f07d10136001823b03a1007e0428053000e007c04385c3035a013413d80dd05f6095427083c704963f1c861808b07f21dcc33c936f12aa3b0c37e87a701a60c2c1c981e881bb021c042801f028603740438007227215dc026825f2aea0d8412b841f05520eca026c053000e021c026812d0522046412580fc828706741e3412d800e00a4196805281fb022c002867f000e00a400b84392461021e026801f078a001c043808b01fa001433f812d08720dd2096c029000d03f6003802905e2021c02983db025a0604505825f065203f2096c08b14161dec00b867909c217040f395a5055e2404483890b0a8214f481c90291106081c891821c81fb022c0f380fd00a6034c0f440fd8b7e001c01480170cf2014c270857109ce11dc930826f07f20604104920481bb02140964087800e010400f83c1000e48cc91f83da810b014c02681bf0232001c1d5800708b6021c0458053035a021402681bf0232001c2708f0109ce07a2043c053009a06fc08c8007003e160404380292c32005c0f483c5000e014c02681bf023243cc1ed8041003e079c28f80fd0302062cc0f83cc810f014c02681bf02320eac003405380a60014156808680a7050c00381c106220f6c02080dd046e007c0294143800e0704020808b0286171406e8237003e15dc04382ad02aa0f1a043c007038201040458029002e021c0a184d301e6110400f8331065e0e8c21c827b04be0c14a6f832a8383001c04380290286005c2698441095a1c7c0398fce81f31c7c0194087800e037411b801f078e03e400381e9085e001c00f804d078a0f041ea81c107b6558c043808a8383007c02683c503ce45cc1e040f9800e037411b8041011603e41ed81ad03ce07048e48a1a8383001c0f4842f201106b6026828a81f3001c06e8237009a007c3f3955f078a001c02085c705de282cb8c87731452240481c927507720d9c0e740dd800e11040268007207e00a42e285f10b02282c0458549002e117c22a801f078a0f1c78084d303d211dc80e82e501f20f6c96090f52399013602680dc82e7062438840dd800e08c4220826c809b03741ed8143000e075c0b985c1038a06b4c0f801f078e2f740c5804c835b071406e83db0b82050c0b981810392013600f83c717ba01f402641738382071406e814304ca1dcc0e4825d09c2001c00f825f035a00ec1e3817300fa139c73542658ee60c3412ec005072e0e420e4c1c1000e075c2c0814301ba071428a8257082607d400385810b8a06240b984e708ee072412e41d783ae050a0f7c295088d050e1f48006825b007c1e340dd838a001c00f8e6d01161e9c0f78265143616fc09683c702861dcc06e426f800e171425086ab094d0996202924e83df39b40ebc08b0382071400f93b9078d05ce1ed8007003e0f1c0f4817300824ee40454173803e05cc1e041c5ac16001a04bc0970e21070622d8006835f1c9419641558a5600120a1c007003e06040c5967b17b904c603996728137029c22b4047874e02ac0ef400b836e113a003c01f0796011c00f823d078a0f2c2e78007078e143c2b18fdf123a248448c8155003e0f2c11e83c5001601c400383c70312026c3fc8131035e022c0e280170286090c0b180a7014a13740eb80048287158c0f393df035e022c0a1818126fd050e3f98142835f3f7c4908919123a158c28785cf03de592c9228005035e02aa0a1c34507720d7c3d78293063a50441ac831e8137007c1e5823d078a0f6c2b1801f0381002e00f823d07963f7c48e8007078e0f1404d824304de09940f3818904f2022c9ef83b92d263fbc3f9800b03b206dc0a1426f803e08f404d82430796001c1e3858904de0e7c13cd66908b1026e00f823d07963f7c4908919123a158c28785cf000e0f1c1e2809b02ab0e9c2c4839f04de07bc0aa81af835e1e9c976890c84df007c1e5823d078a3f7c48e8265a5ee0f0204dc01f079608f400383c7013609bc098801f079608f47ef89211232001c1e38265073e11640c0832326ae0012132c01f0796158c11e83c526fe001c00f83c7047a0f2c1e2818106460994002426f803e0f2c11e8563078a0706ab383110781026e210809b053a173413c80f30e1e0c549a9409b8842007c1e281c11fbe248c4ab856301e6026c1d78433094a1bac337855907c2083c36a82d113ce005c01e873b05f601cc0b5882f01f20ee41fe409b803e0e3c1e281e703120fe4204840707da055492281810ee6022c04d93470262100c1c381b727be09bc38883b90015070616383a703810b1e28e84dd09a2005c0f482eb01e60b44c0b82cd058e192c20a41c1899e0d241fc83ed038206042394349899e10cc1f081e901e6135c22984a48383133c2b18189003e05543b981af2ace4af41e080f903de5574223808b03d2070426b80168647) (ReplayFast.packedGroup 6 0x1fac0fa85ef048500d600c825f000a0044127804b2aea07cc1af802700aa1c440db864b01fa001c07f82ed091e015c01a804f214e01a40264057802e0c041af801f00b6138433e8f7480ab07e407782a920e203fa00cc0112aea0b4400c802301de0aa407f40238c96012c07e824f0e2206dc0f0801f23a6105200cc02904be012c16880112aea192c07e8007004e0d7c0f9824f048607d43f580ff059e0aa43888019091a586a00cd57506be093c011841b018208ec02b80188047008c10d8034804706d40fa834703bd0046003809700460044003802704be0d7c025864b03e6093c0278055010e17141d581ad244204640fa822b23ba16cc23c8489006a0474853806904765a5c001405589220ffc0dd404f802e0014180923c8047001c12f80228023001c12f80110047025c196401184be001c1cb8423009602b402e84470022093c0118017000a0c04027827100e61c7c23a8f78809f013c08c83aa809f536c90c80048047093c014802329b60a42011c245018d001e0278089004603cc025804f000e0b4417580ff0552110c0148027049e05c4031871107b20152031c023009e001c014810f08c9008e12f802701e6013c003802905d6110c02582d101fe008c167818f06be192c0f9824f014e03f4aba809b020a08a403490a7000606f420781a90ede0db2011c04b0c96093c20a85c900c603f4aba819d0182008c0ef406380c605c41ec824100aa085c087828880c70174059404f804e097c1af804b0c9607cc1278005009e108424684810882033420a85b303ea07340318241052e02040f340638096192c07e81b72005013e079804b049e01940b6816b009e0b44014818f01fe018c154824104e20022032c0f3004e097c1af804b0c96093c17582e305a6013c0c7833d00be05a403285c50b92105412c807904820f2400440798096192c0f9807880cb063c1878337049e012c02f835f0c9607cc0bc842b00ca01e607e972880cb063c0b48065001208c419f40658096192c1bb808e800f013c079802706be012c32581f3049e01e407e95750126035c0a7823500ca169c0e6818f0046019c85382db05da06f440880730476097c1af81d10332001a032c027009e024c06b814f2aea192c02580fd01e60d7c0f9824f20e203fc167810500ca06f485340d781e605c417182d3031e0c3c1a081d8812755d4325804b01fa093c210848d02a21054011819d03b501e603c8151052101e602780f30096192c03c85a703ea063c1718171011f09040d685ee80f3013c013835f009607cc127907100f20194047833d04320cd408583c2811f03cc16982a9020a05c402a80090436048a032c25f06be012c32581f3049e043c0328111067e0b4c16780f9088a089203cc04f01e6009c1af804b0c9607cc1278079021e0194034808f05a60b3c0b881bd048206b42af408f86be07cc838808e80f30d7c0f9802720e2013c079804b00f2023e07f814f052101e607982d3055204140b8833500aa063409183d8809f0224066807901ee013c031c0f3004e0d7c025864b03e6093c0539575011e10540ad871100be172406b84f2809f009c03c825f01e6033407b804b0c96093c02780b300be6104154816d04e20fa4120405f84325b2c12d404f86be07cc025864b049e0044049805f00c609c420a85c9009e05e41fd81ad06f903de079804b0c96093c0fa81cd031e024c02f8063011e0b8c176841502da06f4811824080f301e4066c163052101e6066804b049e01e40e6805d011e050a03cc25f01e60d7c02d824f03e6012c01380cd0b9203dc838807901f1050e079818f05c605b4804800881ef10f48ee847722120732066c02706be012c32581f3049e1054a2e84210126073410a807901f2111c044c149052101e6079824f02c2052c169833f2d96031a013c5a5004e065c0138079084203cc38782e3049a0b6c325824f0372083c3fa87f30b5a02240f5866107a6131403980079f0e39c40038e9881131fcc03c824d004e1084079870f05c6005c325824f0372083c202808907ea050a044c421014e002415d40798c96093c0dc8027011201e4168840f08c20b843b14079804e16940cb80270c96033403c83730001033600b80890c96093c0dc8027041e1fd42d681eb098a0a6405ec4e309b60f3a03cc01704be01e406680048113009c1f383ff0846000203cc5b10b4a093c04487d6804f097c002802700f20e441264079804e097c325804b082a093c0dc80790cba431c21c407984be001400b867d017a093c0dc825f000a39bc7c6807f00f202040798e9701ce215443682071daa0d2c0ce8f9901ee092205ec5a506860d048eb936b017a10e47cc402784be192c0258415000a093c0dc85a503e6055c00b867d004e0d0c1a091d726d607ec05e8f98804f097c2d8864b0096105400281f30fe6093c0dc8157002e19f41af817f30820aa41ca8153004e017c02e8227088a01647b7415784be055c126c0f3088611820abc00506be0e5c058945b0afa06dc0458ff10cfe3e640ab821c82ff097c325804b082a001400b817f072e516c21c80cd819a022a0bfc0f302fe059424780fe82ff03cc12f8005002e19f41af870f00b60b8c0a98f80804f02cc388802702fd092e17e80d280f7028c079402580f6005a003c00700490926003824c846f001c98c421d800e)))) (q (q (ReplayFast.packedGroup 6 0x6494f85490ab6153c15680051bc2017a024c00504020e12019c019029e0b7423b809b000e0ab402b402588ee00642e2826d029e0efa00cc0f3011a033c02c80190b8a17d404b80250e3e070c7c4838b000e052414d402580b203cc00c80970c8603b4430900901d600940d6945d0165006602c808d01e6033c00b816f000601e409c8033003202e406080250932121cb5b809b253e04341be80070ab6153c21382c109e604a4773819500924d1a03cc0cf011a01640798097000e03da02cc08d01e6033c00184a505da02a406680790e3e3e2438d82dd034e044c0a98059053e029415e4079819e023406680a9002e030402c8078819b02a404680f3019e171407684a300b211dc38f80731f7d02a607980cd011a033c00b80a90582035c2eb85c509e611dc38f8073080207a206bc0f301521294162808d019e000c06b837d01ee009405c929f084e067c052800081ef070c7c4818281af033c04680f301821c7c17b811305b90306067808d000602e408996b68173005c03980c11f9d02a607984a5058a033c375808d00060b6c13580d71f120cfc05482b502a6067c7c3865f253e01ca046c08d079203cc05c40ed846209b205cc097058a0bb40f1408d81e6033c05c808d0582001c13586eb0679023606780f3012e0b6c0b782c505da06f405c827d10521fbc04681c70305033e07980c385a2025a05cc00301e6005c04b80cf01720b6c1be80c3004a03b40528153074903b60b582030535030e1be80f3012e02e416d816f058a0bb40de800301ee029407680c281ef11b4b8140ed82d6080c15c40b981e6025c16282ed02de000c16080070dd604ec06b80b90001035e06b8016819f03cc04b82c505da005c0b7800310c201042a2808b0cf2033c160800704d61bac84f80ed0275033e00180170082022c33c88610a8a03cc2e280cf02f611dc076c0c701d30fcc7e440cf81e605bc04b82c505da04ba059cde302d5000e05987f3016603cc074809700060b14176816f027502ce00183a901e603a404b82d104fd02a60b5821b02e1029e0398f86800703cc074809705a2029c2e283dd0006033425185af08ee072c0638436800703cc074809705a2001c20f8003018e4a1c0c1400381e603a404b84870812029c1ee83ab0b8a0b44a5d82c505da05bc22383e10222052400181cd0cb6088a053c0f301d2025c16882c502de02a4223847707c20444089810d06fa0e9c05380cf0006001c20f84090932196c4fb8f8902f60652054c0e901e6031c05980a9075e001ca6b841e816703cc063801701d2054c00280ed000e12944f380b32472022a076c0f3018e03a4160928712e103a60748161052103a61f4800a81b3001c1f140c7822a184c32d808d13ce031c25240d785920bfc39c8298819f0e9c0538432819b16842d484a2812f025c25240c7800e03ea060c4d302a902e632d82b5033d02ce1028462815b02ec076409b885204442634097800e0b32049c05d0161023e1d483ce81133cc47a882831f9102062078016804b1d8401240799f7e3dc43988fbc8067190c31e8032805b0be40938232802300b400883fe805b00440168079070a022412181b508460e740ef83f9010102261c2842307f20764040c18107da10140e74079810e00b2032c22b037d013e1c68136808b033c00981f101a900b6008802d084a108c00383b4805b00442118007084a0ab41614011800e0a44008815d02ce123c1664011805a001c0088065008a1054027863d076e0002022c00703fe0114008802d000205141db4065802200b41488245048606d42be80650092077a032c48f009e0044148802d000e12442468481082203ec28a8245048606d403280698bba13cc975406584a609142be8515048606d42ee80d1042616cc16791b504461fcc3b386691fe20a84388806505be0e82008c291005a090c1228007007e0754247836106aa114429484910a2a03ec24080690182017494a8399002101a601f8007005a0a4412281d506aa1204247849101f61144294804f048601a428a81d506c200fc0da85dd065a025427981b080d3001c01f804f05be1d5c00283f70161019621d81172b29018e039810280bf048414b4057800a09dc021405582ca0002027c00703fd013674b8ebd024e39ba016c02d08b5012e068803580ba0472016c0d3005a1102017c725059a04dc1408159250e0a6a016c725000e07fc1968007091e124407d81ff09ce1c9401681e70416022c020827e805b094c2c18023020258e40d981050e2203140af80b9056e0aac072831906420c4c18b92bf005e009e8a480e8804708b407294bd05f1007e03e81e68033384c6fd87311c35004612185dd042216ca005c2eb0001001e12f804b0c9607cc1278027000e004407e800b05c20b4c00c85a30b4e00b42e4836506821054196957506be01ac01180d900be007c3cd8292804718340ee81b5067e10b4a5e401980160b4c00895750c96012c07e8007004e0d7c0f9824f24421c4401181b7003200a412181f5061e0d0c1a091d703be105400f401984be002c196800680170044127804b2aea07cc1af802700aa1c440db825f0046192c07e8007000a006400b8301009a00d41678057009e002c11d808b03a248e202bc005002e0c0412781d5003e07ec91b404daaea008c025864b01fa0d7c0f984910936) (q (ReplayFast.packedGroup 6 0x4401282c5059a000c196827b1dfe0034740402584ce0022006c0311dbe3a8400c824680130a4401280090006005c05182c88013000c01280170146003400484cf065a09ec015802d00661b5424182ed086200fc04585710cf200f41c2403f865a00ac122819b05ee00fc024c46b000100fea449305047613341eb836a805b004415286d1004a000c196827b03fa005c0068009048a00ac019800102ee0754016830903360bdc0ba40338022000c039843b0e3e3f0c4da8f3680570ac400040258012000c122801109d20f9c16886d1156a009c012814d01fe093c16f874f000a5bec015806f0115009601282df05e604cc0258186804b090c2ee8245000a00943ab82d3005f00ac045858900d60dea015c7570cfe0e047cc4027847a090a012c2fd059100360018009048600341eb836b051900360018009048a00343378025004e0f9ca98808b0cfe001416f82f2804f10ec013832d05e5009e12280ab00010096337843109d2005c33c953101150036001800d09d2009c01282fe804f003427480090001009623582f2801b000c0048011048a00341f382d10da20bfc3ab90ed017e0fbc0168146801b091400b843b014600347c0804d01560cb2006c3d10001002600884cf000600a41ff84e7002e002400680210082022c33c8025009a3b9c30886170cb604ba012c02907fe000c267801109ce00240068021075a52f2010c017014601cc38f8e992f5239c47e181270cde01f421a8ec1108652f411681e4801b003401083ff000601d403e827b0052005c2738011099e034c01280730e3e009c0158efc804f034c0518027011643cc1ed874112a262bc0eb402781a6028c2b886791d860dc44aa4025862201041ed808b118e079cb0581c88043002427380211cbe034c020808b0706000c06294bd2c16079a010c02909ce01cc0f6400d800600a400b800506020ffc03f8009065a395a004c029002e139c1ff85c5099e000c03880090daa003400283970cfa0c04460874312b62194072813c801b002414e82ed0daa01c4014801709ce0ffc2e28011099e000c0518021001a009404585710cf223bc3a183b103ca256c1c1845c8043005c051948d1182075407294bd30a20d84757802505c60c22004c0030052005c010800506020ffc33e80270b06171400884a90b52175ca4681d300120cb47c04021804e00442e293810052139c1ff8003005a0254460811b01ca0082013c3ff00060e5c01685c5002212a423c802909ce009a016c2b5056e0b32013c00d072e005c0518085004b01042c0823b00e61c7c0648f868043005c75e80210cf20f7c38f40219d7e3af43938ec0801b00540068124803302ec013400b805a061a004cff1033d000e0048003088610f4098802100061084221800b0012006421e8017055a0acc017848f06ae094c2ed87f30552000c048809d039a1c4428d80768043002c0018443002e1084002867d05fd006600580030886005c210825f02a6001433e80f300220ccc1b1835305c60b4c018820d046e0c1a004c00b0006110c00b8441087a1084267815d02c6059c0b780110032008433c867d0116001413082f107b6009436a82ed05b608ec019872f001207a41c2841928aa16e448e891f242a44341bb84b30482166487881908013006400184210886005c010867d000a098433c808b02ba059c0b784410016058c008802505da08eca4480088067000c210800b02c6059c008831a804b0c6c00b87350419008600c8003002205740b3815102c6002c221843d0842133c00b831b06720d8c18c8353087e10d407380bb00a2215442888572096212c453885b116e008407f83070daa42ac08482cb0d824ac2010c85b00a200c405d801705b60a041069287129a0d741438ab101060c140838185077621d200cc0030022059c0a8816302ba002c2218017087a108414d82b3250e006418d8f1f06c60c641ad80ad06a5006618d872f2f51002e33780030886110421e8421099e002c14e83db03d20e14a068921243e495403880008017000c221844100aa000c00880f30da210f42218421059a03fc45d825f02a610e49a780a68007000c00c82eb002e008400584dd09a600cc1e7400b80320bac00b800b053a0f6c012866f0daa0bec001874312b6453ca06838500670094005863900320bac00182ad033e198400280f30042031c01982e30b8a01042fa807302c2040a019c2eb08cd0096010801905d6005c00183f300320bac00182ad002e001433e833a8017000c00c82eb0042002c1568017000a19f4074400b80320ab407984a50c7a008400c82eb0006001421c846d033e0364330835f00b6002c02080628017002c00c402180420064175800301e600cc252863d004900ce010801905d6000c31c8025855a11a2010c033004203cc23b80330946169c012801902c2052c263855b04420df407984770066128c00c814b2d6e1bf417585b5004a005c17d8003014a0122019c02508ee0b941ed801905d6005c17d800301e600cc0b0814b007e5adc26386fd0a92156c2ac82ad000a015c0c7927f1aba08842da8451040208243ea808a80af000c00c82eb002e00cc15680050cfa11dc0a596b7098e105c37e807107f2009417d86d50e7a256c47984490ad60e12019c033000e006423b809b00ae0ab400294c500bd015e07981690bb2) (ReplayFast.packedGroup 6 0xba4003836f0002116c2e280070012000c0089492801b0034007800108b60b840778007000606bc01a82be801b00042e282e901de03d4004800324c200343038617084e06b4009929f0be2146c33182730231003600080f5001a146c28a801303420d82006c2e90002498422d85d701de001c0048003001a004c00a80d504da084c3f5801b06dd004e2e280f50012000c14a81190be90036000800305d249842eb80f50012004c02287eb00360ea4092800c8037116c2e280070012000c02480118082022c1cd8196801b0024000845b00060ea4270800c801f000417480ef01ea00240018251043e02d403292610a3601b42eb8607035a19a2000c001089a001417482e1000e002400c81a529920dea000c009000611bc00181af000202f41f08087000e002405583e4800300247808003035e09140558000801b007c735400b8006138c27083e90709001e005800708b60a14001400b800e0024001800d001e002c01683a9253e00dc21490a9002211340028099260602c2008c00913fe0362007c00708a6001c004802103ea0034007824f000e002402a863f037200a40d48011077a0cdc18740118012005a007c0070012003402a81f50006114c0fb8137059a00f4065800f005203d4008809f069a01b400e800501c20ae40509447024900460fb834f023e013c14a80e2801f001c008400d800e003422d80090316000a006c00700061074070800d01160014007802d04963d8c1bc821c801f07d42d28369000e0134040801b007e003a00dc00701c200140fa83690102002413a80110016006c16982d501320f4c252400d800e0034003804d0102008c0c481b88047001c070804d010207d400483690022002c007827500360b4c16a84a5080a5174017401b800e013404081f5066e06aa007c00f054d0046004845300410036026808103ea1774016802b03ee0a340188722800f000c00684e109b600240298011000e000c00d949306ee52f200dc0030022006c003800d09c6008c00185a7001a138427181970709006e32d80150036187411780d505460092011d4950cb6008c0128027006307cc36640278b8a0e12011c47700060ddc3f987150046171414240238cb600242d9822313ee377a008c00d0006138427184db00120042003c003001a138426d84e30012001c008c3e9011d001e01180110012001c16d84a48023000c00684e10cb600cc1f08477059e009401182a904a6002401381f505460044b7583550812171401d84a508660b5c1d381ba804f000c05182f107b61384004844709c6035402e802705ae06bc6f48239048608240454027826a000a011c2a9059e094c001800d09c2002407a82d507120b6401180270cb6009401984470022035403382b9005f02640024011800600342708009002207ba013c0090271008e001800d09c2002401183a90282112a011c2d9059e094c001800d09c2002432d80250066111c01c8a3700230634151817d06a9003614c800980060034002800904960b22004c00905c2003400280f5000600440118061004e00bc1bd4027801a06bc0014023801a0372008c00905c200340018005035e00bc0d2400d800600341ff845b0022008c04580d30416079a011c00d08b6139c020949300a202da008c00d0022139c011800280230024006858301ea03bc0d9810102e500361488011004e00340ea80008023003400482f107b6125406d8011099e000c1488245048661440da8031268e01c41c285b90bce24a443380a3027d00c604581b507b600c41c28bdd0b72179c490891901be011a018c30d0ee60e14057808a804f021c001400d8006021c2268009092e07dc07780a1001203d424b844d03ee03bc0018031048608ac24a80111f8e097c15982f1090a0b0c17a828f001a009c1928193016a003c28c806880631134004849703ee00c407a80ef0006015ca5e941b001203bc24b844d03ee028202bc44d00ae050408e806705e9015e0af80952835005e061801680ab3e5400b40518e4a01ca026c40d002d012639288fc80031c94000403f847e005a01ec327002d00de9e8801680671c9480c403189d2005a017c757002d00b63a6801680571d1400b40298e1a005a013c68f002d0096392871a80431d7c00b40198eb2005a006c69b002d002e3a980168013000c00683e700120b140e2800500fe0704274800b0c0e419400c82690126061a00cc0fb0096010a006c009004218ec00582c5001a098407d860711fe0062010c00900160b14006826101f60b3430388ff0022000c326846b08160a443068ffb0042139c0004021899e008421d400d802e002416286090c0e000c002812d0c7e192417f867d0cf610c404582050f9e1ebc38c81748017004400482c5156a0a940018025059a009c00685c509ce181c0e5801908d6002a00cc175002d003600482c5004a0b340138003009200241628025059a009c001800d048a0044196827b0da2006421880ab074e0454019962107d50066008802500120b14166802700060034122832d04f6005c21d847700324c14a4484cd0f5e208200cc08b0cf23cd474b8ebd1f82523c01b8018804f003400482c5004a0b340088ab5000600a41f381c1038a091412185dd004e00bc002400d80120b1400882a50006003427483e7038207141ab8ea1072e48d4072400d8012))) (q (ReplayFast.packedGroup 2 0x2240d1812b05cd003e00584530002002400b80d901f60034129844d094a001c001949101a21834021812900aa012a006c00b08a600240038018801700240058298800300240038001001a114c1f8400d8002002403d800b1ef5000600480010b8a03c400085c50012003400789a12039003e004800108b6) (q (ReplayFast.packedGroup 1 0x69498180b100c20174008400d801200040058453094a101c00b800d089a036400380050522003c00894c90349004600480010016005c06c80070006) (ReplayFast.packedGroup 0 0x680090002002c00b844d01b2114c0038003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39051 : (runProg 6 (evenMask 217) (s39051,get4 s39051 0) p39051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h64 h78 h87 h90 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39051 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3181 u30 30) u64 64),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R Z4186 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1755,(R Z5069 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2497 49),(R Z6578 u30 30),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z161,Z3454,Z161,Z161⟩,⟨Z992,(R (R Z4406 u23 23) u87 87),Z992,Z992⟩,⟨(R u102 Z1970 102),(R Z5217 u22 22),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2650,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨Z307,Z3707,Z307,Z307⟩,⟨Z1220,(R Z4767 u78 78),Z1220,Z1220⟩,⟨(R u102 Z2090 102),Z5411,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2795,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z459,Z3875,Z459,Z459⟩,⟨Z1431,Z4931,Z1431,Z1431⟩,⟨(R u107 Z2274 107),(R (R Z5585 u23 23) u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z2968 u26 26),(R (R Z7681 u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z772,Z4232,Z772,Z772⟩,⟨(R u107 Z1815 107),(R (R (R Z5111 u23 23) u78 78) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R Z6722 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3501,Z181,Z181⟩,⟨Z1008,Z4575,Z1008,Z1008⟩,⟨(R u102 Z1990 102),Z5274,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2671,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z351 u87 87),Z3760,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1246,(R Z4806 u22 22),Z1246,Z1246⟩,⟨Z2176,(R Z5480 u22 22),Z2176,Z2176⟩,⟨(R Z2838 u87 87),(R (R Z7444 u30 30) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z507 u78 78),(R Z3992 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1516 93),(R Z4959 u22 22),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 Z2314 109),Z5782,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2993,(R Z7777 u30 30),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3328,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z826 u78 78),Z4302,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1853,(R Z5164 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6788,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3559,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1040 u92 92),Z4704,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2038,Z5305,Z2038,Z2038⟩,⟨(R u49 Z2700 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z380,Z3811,Z380,Z380⟩,⟨(R u90 Z1341 90),Z4861,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2224 43),(R (R Z5544 u23 23) u87 87),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2865 u64 64),(R (R Z7511 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z579,Z4054,Z579,Z579⟩,⟨(R u27 Z1591 27),Z5012,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2339 45),Z5854,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3074 u64 64),(R (R Z7826 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3394,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z922,(R (R Z4382 u23 23) u87 87),Z922,Z922⟩,⟨Z1880,(R Z5189 u78 78),Z1880,Z1880⟩,⟨(R u113 Z2605 113),(R Z6849 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3637,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1133,Z4742,Z1133,Z1133⟩,⟨Z2068,(R (R Z5338 u23 23) u87 87),Z2068,Z2068⟩,⟨(R u102 Z2763 102),(R Z7308 u16 16),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z396,Z3837,Z396,Z396⟩,⟨(R u27 Z1369 27),(R Z4904 u78 78),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2242,(R (R Z5569 u23 23) u87 87),Z2242,Z2242⟩,⟨(R Z2891 u128 128),(R Z7647 u92 92),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4128 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1672 u92 92),Z5045,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R Z2456 u64 64),(R (R Z6028 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3205 u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),(R Z4194 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1770 102),(R Z5078 u78 78),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2507 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z165,Z3463,Z165,Z165⟩,⟨Z996,(R (R Z4412 u23 23) u87 87),Z996,Z996⟩,⟨(R u102 Z1976 102),(R Z5221 u22 22),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2654,(R Z6973 u30 30),Z2654,Z2654⟩⟩,⟨⟨(R Z323 u23 23),Z3713,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R Z1224 u22 22) u23 23),Z4781,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2094,(R (R (R Z5422 u22 22) u23 23) u87 87),Z2094,Z2094⟩,⟨(R Z2810 u23 23),(R Z7392 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z470,Z3881,Z470,Z470⟩,⟨(R u93 Z1494 93),Z4935,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2278 107),Z5757,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u90 Z2976 90),(R (R Z7687 u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3260 u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z4248,Z808,Z808⟩,⟨(R u107 Z1828 107),(R Z5148 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z6745,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z3519,Z186,Z186⟩,⟨Z1019,Z4584,Z1019,Z1019⟩,⟨(R u102 Z1994 102),Z5281,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2675,(R (R Z7094 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z356,Z3764,Z356,Z356⟩,⟨(R Z1250 u87 87),(R Z4811 u22 22),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2198,(R Z5495 u22 22),Z2198,Z2198⟩,⟨Z2843,(R Z7455 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z3996 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1547 93),(R Z4963 u22 22),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2322 109),Z5787,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u43 (R u27 Z3015 27) 43),(R Z7784 u30 30),(R u43 (R u27 Z3015 27) 43),(R u43 (R u27 Z3015 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4315 u22 22) u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1861,(R Z5176 u78 78),Z1861,Z1861⟩,⟨(R u113 Z2557 113),(R Z6796 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3585,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4712,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2046,Z5309,Z2046,Z2046⟩,⟨(R u113 Z2714 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z384,Z3818,Z384,Z384⟩,⟨(R u90 Z1352 90),Z4866,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2228 107),(R (R Z5548 u23 23) u87 87),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2870,(R Z7529 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R Z588 u16 16),(R Z4063 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1614 93),Z5019,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5859,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3078 u64 64),(R (R Z7836 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3403,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z928,(R (R Z4387 u23 23) u87 87),Z928,Z928⟩,⟨Z1886,(R (R Z5194 u23 23) u87 87),Z1886,Z1886⟩,⟨(R u113 Z2616 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3644,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1137,Z4750,Z1137,Z1137⟩,⟨(R u102 Z2078 102),Z5376,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2771,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z401,Z3854,Z401,Z401⟩,⟨(R u27 Z1377 27),(R Z4912 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u43 Z2246 43),(R (R Z5573 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2916,(R Z7654 u30 30),Z2916,Z2916⟩⟩,⟨⟨(R u45 Z625 45),(R Z4150 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5049,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6253 u16 16) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3209,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z751,(R (R Z4199 u23 23) u87 87),Z751,Z751⟩,⟨(R u102 Z1774 102),(R (R Z5093 u22 22) u78 78),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2511 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z173,Z3488,Z173,Z173⟩,⟨Z1000,(R (R Z4420 u23 23) u87 87),Z1000,Z1000⟩,⟨(R u102 Z1982 102),(R (R Z5229 u23 23) u87 87),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2662,(R Z7003 u30 30),Z2662,Z2662⟩⟩,⟨⟨Z333,Z3719,Z333,Z333⟩,⟨Z1238,Z4789,Z1238,Z1238⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5427 u22 22) u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2819,(R Z7401 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R Z484 u26 26),Z3885,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 Z1505 93),Z4946,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u45 Z2301 45),Z5769,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2984,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3317,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z812,Z4273,Z812,Z812⟩,⟨Z1838,(R Z5153 u78 78),Z1838,Z1838⟩,⟨(R u49 Z2529 49),(R Z6767 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z190,Z3545,Z190,Z190⟩,⟨Z1027,Z4608,Z1027,Z1027⟩,⟨Z2009,Z5296,Z2009,Z2009⟩,⟨Z2679,(R Z7131 u92 92),Z2679,Z2679⟩⟩,⟨⟨Z363,Z3773,Z363,Z363⟩,⟨Z1254,(R (R Z4819 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2205,(R Z5501 u22 22),Z2205,Z2205⟩,⟨Z2850,(R (R Z7478 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4012,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 Z1554 93),(R (R Z4970 u23 23) u87 87),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2327 109),Z5806,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3033 107),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4352 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1869,(R Z5180 u78 78),Z1869,Z1869⟩,⟨(R u49 Z2578 49),(R Z6819 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3616,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1091 u87 87),Z4716,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2054,(R (R (R Z5313 u22 22) u23 23) u87 87),Z2054,Z2054⟩,⟨(R u113 Z2726 113),Z7276,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z388,Z3826,Z388,Z388⟩,⟨(R (R u90 Z1356 90) u92 92),Z4872,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2233 107),(R (R Z5554 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2878,(R (R Z7556 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z593,Z4084,Z593,Z593⟩,⟨(R (R Z1647 u30 30) u64 64),Z5025,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5865,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7843,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨Z972,(R (R Z4398 u23 23) u87 87),Z972,Z972⟩,⟨Z1890,Z5204,Z1890,Z1890⟩,⟨Z2633,(R (R Z6882 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R u102 Z286 102),Z3656,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1142,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1142,Z1142⟩,⟨Z2082,Z5380,Z2082,Z2082⟩,⟨(R u102 Z2776 102),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z405,Z3861,Z405,Z405⟩,⟨(R u27 Z1385 27),(R Z4917 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u43 Z2250 43),(R (R Z5577 u23 23) u87 87),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2942,(R (R Z7666 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z657 109),(R Z4166 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5053,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2483,(R (R Z6348 u64 64) u128 128),Z2483,Z2483⟩,(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3234 u64 64),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z756,Z4220,Z756,Z756⟩,⟨(R u43 Z1789 43),(R (R (R Z5106 u23 23) u78 78) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R (R Z6705 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z177,Z3495,Z177,Z177⟩,⟨Z1004,Z4566,Z1004,Z1004⟩,⟨(R u102 Z1986 102),(R (R Z5233 u23 23) u87 87),(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2666,(R (R Z7035 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R Z347 u87 87),Z3737,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1242,Z4796,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5475 u22 22),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2834,(R (R Z7410 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u90 Z499 90),Z3976,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u93 Z1510 93),Z4950,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2309 45),Z5778,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u90 Z2988 90),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3323,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z822,Z4292,Z822,Z822⟩,⟨Z1849,(R Z5159 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,Z3551,Z194,Z194⟩,⟨(R Z1036 u92 92),Z4680,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2021,Z5301,Z2021,Z2021⟩,⟨(R u49 Z2687 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z372,Z3795,Z372,Z372⟩,⟨(R u93 Z1299 93),(R (R Z4823 u23 23) u87 87),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2214 43),(R Z5505 u22 22),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2859,(R (R Z7500 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z551 107),Z4042,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1572,(R (R Z4975 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u45 Z2332 45),Z5840,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3052,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3380,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z905 u22 22) u26 26),(R Z4360 u22 22),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1876,(R Z5185 u78 78),Z1876,Z1876⟩,⟨(R u49 Z2591 49),(R (R Z6839 u30 30) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,Z3620,Z244,Z244⟩,⟨Z1127,Z4735,Z1127,Z1127⟩,⟨Z2058,(R (R Z5334 u23 23) u87 87),Z2058,Z2058⟩,⟨(R (R Z2757 u22 22) u38 38),(R Z7293 u16 16),(R (R Z2757 u22 22) u38 38),(R (R Z2757 u22 22) u38 38)⟩⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨(R u27 Z1365 27),Z4897,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2238 107),(R (R Z5558 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2887 u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z612 u92 92),Z4108,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5036,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5871,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7850 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z157,Z3437,Z157,Z157⟩,⟨(R (R Z988 u87 87) u91 91),(R (R Z4402 u23 23) u87 87),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z5208 u22 22) u23 23) u87 87),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2645,(R Z6892 u30 30),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3683,Z300,Z300⟩,⟨Z1147,(R Z4763 u78 78),Z1147,Z1147⟩,⟨(R u102 Z2086 102),Z5399,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R u102 Z2780 102),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u1 Z423 1),Z3866,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u27 Z1420 27),Z4921,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2270 107),(R (R Z5581 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2952,Z7675,Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4174 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1731,(R Z5063 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R (R Z6490 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3182 u30 30) u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4188 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1756 u38 38),(R Z5071 u78 78),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2503 49),(R Z6580 u30 30),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z162,Z3458,Z162,Z162⟩,⟨Z993,(R (R Z4407 u23 23) u87 87),Z993,Z993⟩,⟨(R u102 Z1972 102),(R Z5218 u22 22),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2651,(R (R Z6945 u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z309,Z3708,Z309,Z309⟩,⟨Z1221,(R Z4769 u22 22),Z1221,Z1221⟩,⟨(R u102 Z2091 102),Z5412,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨Z2801,(R Z7388 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z460,Z3876,Z460,Z460⟩,⟨Z1432,Z4932,Z1432,Z1432⟩,⟨(R u107 Z2275 107),(R (R Z5586 u23 23) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2972 u26 26),Z7682,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3252,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z773,Z4236,Z773,Z773⟩,⟨(R u107 Z1818 107),(R (R (R Z5112 u23 23) u78 78) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3505,Z182,Z182⟩,⟨Z1009,Z4576,Z1009,Z1009⟩,⟨(R u102 Z1991 102),Z5275,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨Z2672,(R Z7073 u30 30),Z2672,Z2672⟩⟩,⟨⟨(R Z352 u87 87),Z3761,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1247,(R Z4808 u22 22),Z1247,Z1247⟩,⟨Z2177,(R Z5491 u22 22),Z2177,Z2177⟩,⟨(R Z2839 u87 87),(R Z7448 u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z512,(R (R Z3993 u23 23) u87 87),Z512,Z512⟩,⟨(R u93 Z1517 93),(R Z4960 u22 22),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 Z2315 109),Z5783,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z827 u78 78),Z4312,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1856,(R Z5172 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6790,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3572,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1041 u92 92),Z4705,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2041,Z5306,Z2041,Z2041⟩,⟨(R u113 Z2708 113),(R Z7183 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z381,Z3813,Z381,Z381⟩,⟨(R u90 Z1342 90),Z4863,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2225 43),(R (R Z5545 u23 23) u87 87),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2866 u64 64),(R (R Z7522 u30 30) u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z585,Z4056,Z585,Z585⟩,⟨(R u93 Z1601 93),Z5014,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2356 109),Z5856,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3075 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z923 90),(R (R Z4383 u23 23) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1882,(R Z5190 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2612 113),(R Z6850 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3639,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1134,Z4744,Z1134,Z1134⟩,⟨Z2069,(R (R Z5339 u23 23) u87 87),Z2069,Z2069⟩,⟨(R u102 Z2768 102),(R (R Z7310 u16 16) u92 92),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z397,Z3842,Z397,Z397⟩,⟨(R u27 Z1371 27),(R Z4905 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2243 43),(R (R Z5570 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2892 u128 128),(R (R (R Z7651 u64 64) u92 92) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4132 u22 22) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5046,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R Z2457 u16 16),(R (R Z6100 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3206 u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),(R Z4196 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,(R Z5079 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z166,Z3464,Z166,Z166⟩,⟨Z997,(R (R Z4414 u23 23) u87 87),Z997,Z997⟩,⟨(R u102 Z1979 102),(R (R Z5225 u23 23) u87 87),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2659,Z6976,Z2659,Z2659⟩⟩,⟨⟨Z328,Z3715,Z328,Z328⟩,⟨(R (R Z1225 u22 22) u23 23),Z4782,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨Z2095,(R (R (R Z5424 u22 22) u23 23) u87 87),Z2095,Z2095⟩,⟨Z2815,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,⟨(R u93 Z1499 93),Z4936,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2294,Z5758,Z2294,Z2294⟩,⟨(R u90 Z2979 90),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3261 u128 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,Z4252,Z809,Z809⟩,⟨(R u107 Z1830 107),(R Z5150 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z187,Z3521,Z187,Z187⟩,⟨Z1021,Z4586,Z1021,Z1021⟩,⟨(R u102 Z1995 102),Z5282,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2676,(R Z7108 u92 92),Z2676,Z2676⟩⟩,⟨⟨Z357,Z3765,Z357,Z357⟩,⟨(R Z1251 u87 87),(R Z4812 u22 22),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2202,(R Z5498 u22 22),Z2202,Z2202⟩,⟨Z2844,(R Z7456 u30 30),Z2844,Z2844⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4009,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u93 Z1549 93),(R Z4964 u22 22),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2323 109),Z5788,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3353,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4316 u22 22) u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1862,(R Z5177 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4713,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2047,Z5310,Z2047,Z2047⟩,⟨(R u113 Z2718 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z385,Z3821,Z385,Z385⟩,⟨(R u90 Z1353 90),Z4867,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2229 107),(R (R Z5549 u23 23) u87 87),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2872,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z589,(R (R Z4066 u23 23) u87 87),Z589,Z589⟩,⟨(R (R Z1623 u87 87) u91 91),Z5022,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u109 Z2361 109),Z5860,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3080,Z7837,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,(R (R Z4388 u23 23) u87 87),Z932,Z932⟩,⟨Z1887,Z5199,Z1887,Z1887⟩,⟨(R u113 Z2617 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3651,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1139,(R Z4751 u78 78),Z1139,Z1139⟩,⟨(R u102 Z2079 102),Z5377,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u102 Z2772 102),(R Z7338 u16 16),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z402,Z3858,Z402,Z402⟩,⟨(R u27 Z1378 27),(R Z4914 u78 78),(R u27 Z1378 27),(R u27 Z1378 27)⟩,⟨(R u43 Z2247 43),(R (R Z5574 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2921 113),(R Z7655 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4152 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5050,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2476,(R (R Z6258 u16 16) u30 30),Z2476,Z2476⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3210 u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R (R Z4200 u23 23) u87 87),Z752,Z752⟩,⟨(R u102 Z1775 102),(R (R Z5096 u22 22) u78 78),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2512 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z174,Z3489,Z174,Z174⟩,⟨Z1001,Z4554,Z1001,Z1001⟩,⟨(R u102 Z1983 102),(R (R Z5230 u23 23) u87 87),(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2663,(R Z7004 u30 30),Z2663,Z2663⟩⟩,⟨⟨Z335,Z3721,Z335,Z335⟩,⟨Z1239,Z4790,Z1239,Z1239⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5428 u22 22) u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2821,(R Z7402 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u90 Z488 90),Z3886,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1506 93),Z4947,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u45 Z2306 45),Z5771,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2985 90),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z813,Z4275,Z813,Z813⟩,⟨Z1840,(R Z5154 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,Z3546,Z191,Z191⟩,⟨Z1028,Z4616,Z1028,Z1028⟩,⟨Z2017,Z5298,Z2017,Z2017⟩,⟨Z2680,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z365,Z3774,Z365,Z365⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z4820 u23 23) u87 87),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2206,(R Z5502 u22 22),Z2206,Z2206⟩,⟨Z2852,Z7480,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z542 107),Z4016,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1556 90),(R (R Z4972 u23 23) u87 87),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2328 109),Z5810,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3037 107),(R Z7791 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4356 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,(R Z5181 u78 78),Z1873,Z1873⟩,⟨(R u49 Z2579 49),(R Z6820 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3617,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1122,Z4720,Z1122,Z1122⟩,⟨Z2055,(R (R Z5330 u23 23) u87 87),Z2055,Z2055⟩,⟨Z2731,Z7285,Z2731,Z2731⟩⟩,⟨⟨Z389,Z3827,Z389,Z389⟩,⟨(R (R u90 Z1357 90) u92 92),Z4873,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2234 107),(R (R Z5555 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2879,Z7558,Z2879,Z2879⟩⟩,⟨⟨Z596,Z4088,Z596,Z596⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5026,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5866,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z7845 u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3433,Z146,Z146⟩,⟨(R (R Z983 u87 87) u91 91),(R (R Z4399 u23 23) u87 87),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u45 Z1904 45),Z5205,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2636,(R (R Z6883 u64 64) u128 128),Z2636,Z2636⟩⟩,⟨⟨(R u102 Z289 102),Z3658,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1143,(R Z4758 u78 78),Z1143,Z1143⟩,⟨Z2083,Z5381,Z2083,Z2083⟩,⟨(R u102 Z2777 102),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z406,Z3862,Z406,Z406⟩,⟨(R u27 Z1386 27),(R Z4918 u78 78),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u43 Z2251 43),(R (R Z5578 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2946,(R (R Z7672 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z659 109),(R Z4167 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5054,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2484 u128 128),(R (R Z6446 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3235 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,Z4229,Z758,Z758⟩,⟨(R u43 Z1793 43),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2516 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z178,Z3496,Z178,Z178⟩,⟨Z1005,Z4568,Z1005,Z1005⟩,⟨(R u102 Z1987 102),(R (R Z5234 u23 23) u87 87),(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2667,Z7050,Z2667,Z2667⟩⟩,⟨⟨Z348,Z3756,Z348,Z348⟩,⟨Z1243,Z4798,Z1243,Z1243⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5477 u22 22),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2835 u87 87),(R Z7424 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z500,(R Z3980 u78 78),Z500,Z500⟩,⟨(R u93 Z1513 93),Z4951,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2310 45),Z5779,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u90 Z2990 90),(R (R (R Z7767 u64 64) u92 92) u128 128),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z823,Z4298,Z823,Z823⟩,⟨Z1850,(R Z5161 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z6779,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3553,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1037 u92 92),Z4688,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2022,Z5302,Z2022,Z2022⟩,⟨(R u49 Z2688 49),Z7165,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3799,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1338 90),(R (R Z4824 u23 23) u87 87),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2221 43),(R Z5506 u22 22),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2861 u64 64),(R Z7502 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4044,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1578 27),(R (R Z4976 u23 23) u87 87),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2333 45),Z5841,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3061,(R (R Z7802 u64 64) u128 128),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3382,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z906 u22 22),(R Z4366 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1877,(R Z5186 u78 78),Z1877,Z1877⟩,⟨(R u113 Z2602 113),(R Z6843 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3632,Z247,Z247⟩,⟨Z1128,(R Z4736 u22 22),Z1128,Z1128⟩,⟨Z2059,(R (R Z5335 u23 23) u87 87),Z2059,Z2059⟩,⟨(R (R Z2759 u22 22) u38 38),(R Z7295 u16 16),(R (R Z2759 u22 22) u38 38),(R (R Z2759 u22 22) u38 38)⟩⟩,⟨⟨Z393,Z3831,Z393,Z393⟩,⟨(R u27 Z1366 27),Z4899,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2239 107),(R (R Z5566 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2888 u128 128),(R (R Z7642 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z613,Z4116,Z613,Z613⟩,⟨Z1653,Z5042,Z1653,Z1653⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5872,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3105⟩⟩,⟨⟨⟨Z158,Z3439,Z158,Z158⟩,⟨Z989,(R (R Z4403 u23 23) u87 87),Z989,Z989⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z5213 u22 22),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2646,Z6895,Z2646,Z2646⟩⟩,⟨⟨Z302,Z3684,Z302,Z302⟩,⟨Z1201,(R Z4764 u78 78),Z1201,Z1201⟩,⟨(R u102 Z2087 102),Z5401,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2782,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z429,Z3868,Z429,Z429⟩,⟨(R u27 Z1421 27),(R Z4922 u22 22),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2271 107),(R (R Z5582 u23 23) u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2958,(R (R Z7677 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4176 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1745,(R Z5064 u78 78),Z1745,Z1745⟩,⟨(R u49 Z2491 49),(R (R Z6492 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3163⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3184 u30 30) u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z724,Z4190,Z724,Z724⟩,⟨(R u102 Z1768 102),(R Z5072 u78 78),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2505 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z163,Z3460,Z163,Z163⟩,⟨Z994,(R (R Z4408 u23 23) u87 87),Z994,Z994⟩,⟨(R u102 Z1973 102),(R Z5219 u22 22),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2652,(R (R Z6958 u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨Z315,Z3710,Z315,Z315⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z4770 u23 23) u87 87),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2092,Z5413,Z2092,Z2092⟩,⟨Z2804,(R Z7389 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z463,Z3878,Z463,Z463⟩,⟨Z1433,Z4933,Z1433,Z1433⟩,⟨(R u107 Z2276 107),Z5754,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2973,(R (R Z7684 u64 64) u128 128),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3255,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,Z4240,Z774,Z774⟩,⟨(R u107 Z1819 107),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z6736,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z184,Z3506,Z184,Z184⟩,⟨Z1016,Z4580,Z1016,Z1016⟩,⟨(R u102 Z1992 102),Z5276,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2673,(R (R Z7081 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨(R Z1248 u87 87),(R Z4809 u22 22),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2178,(R Z5493 u22 22),Z2178,Z2178⟩,⟨Z2840,(R Z7450 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z3994 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1518 93),(R Z4961 u22 22),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2316 109),Z5784,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3005 43),(R Z7782 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z829 u78 78),(R (R (R Z4313 u22 22) u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1858,(R Z5173 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3575,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4707,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2043,Z5307,Z2043,Z2043⟩,⟨(R u113 Z2712 113),(R Z7185 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z382,Z3816,Z382,Z382⟩,⟨(R u90 Z1343 90),Z4864,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2226 107),(R (R Z5546 u23 23) u87 87),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2867,(R Z7526 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),Z4060,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1602 93),Z5017,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5857,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3076,Z7833,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3397,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u90 Z926 90),(R (R Z4384 u23 23) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1884,(R Z5191 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2613 113),(R Z6851 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3641,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1135,Z4748,Z1135,Z1135⟩,⟨(R u102 Z2076 102),Z5373,(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2769,(R (R Z7311 u16 16) u30 30),Z2769,Z2769⟩⟩,⟨⟨Z398,Z3843,Z398,Z398⟩,⟨(R u27 Z1372 27),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2244 43),(R (R Z5571 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u49 Z2898 49),(R Z7652 u30 30),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z618,(R (R (R Z4134 u23 23) u78 78) u87 87),Z618,Z618⟩,⟨(R (R Z1674 u92 92) u128 128),Z5047,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6168 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3207 u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z749 u16 16),(R (R Z4197 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,(R Z5085 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z167,Z3465,Z167,Z167⟩,⟨Z998,(R (R Z4416 u23 23) u87 87),Z998,Z998⟩,⟨(R u102 Z1980 102),(R (R Z5226 u23 23) u87 87),(R u102 Z1980 102),(R u102 Z1980 102)⟩,⟨Z2660,(R (R Z6981 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z330,Z3716,Z330,Z330⟩,⟨(R Z1226 u23 23),Z4783,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2100,(R (R (R Z5425 u22 22) u23 23) u87 87),Z2100,Z2100⟩,⟨Z2816,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z477,Z3883,Z477,Z477⟩,⟨(R u93 Z1503 93),(R (R Z4938 u23 23) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2299 45),Z5759,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2982 90),(R (R Z7726 u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3262 u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,(R (R Z4258 u23 23) u87 87),Z810,Z810⟩,⟨Z1833,(R Z5151 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z6748 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z188,Z3524,Z188,Z188⟩,⟨Z1022,Z4588,Z1022,Z1022⟩,⟨Z1996,Z5283,Z1996,Z1996⟩,⟨Z2677,Z7112,Z2677,Z2677⟩⟩,⟨⟨Z359,Z3767,Z359,Z359⟩,⟨(R Z1252 u87 87),(R (R Z4816 u23 23) u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2203,(R Z5499 u22 22),Z2203,Z2203⟩,⟨Z2846,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4010,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 (R u90 Z1550 90) 93),(R Z4965 u22 22),(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u109 Z2325 109),Z5804,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3028 107),(R Z7787 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z87,Z3357,Z87,Z87⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4333 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1863,(R Z5178 u78 78),Z1863,Z1863⟩,⟨Z2574,Z6803,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3614,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4714,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2048,Z5311,Z2048,Z2048⟩,⟨(R u113 Z2719 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,Z3823,Z386,Z386⟩,⟨(R (R u90 Z1354 90) u92 92),Z4869,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2230 107),(R (R Z5550 u23 23) u87 87),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2873,(R Z7534 u30 30),Z2873,Z2873⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4068 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,Z5023,Z1625,Z1625⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5861,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3092,(R (R Z7839 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,(R (R Z4396 u23 23) u87 87),Z936,Z936⟩,⟨Z1888,Z5202,Z1888,Z1888⟩,⟨Z2626,Z6875,Z2626,Z2626⟩⟩,⟨⟨(R u102 Z277 102),Z3652,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1140,(R Z4752 u78 78),Z1140,Z1140⟩,⟨Z2080,Z5378,Z2080,Z2080⟩,⟨(R u102 Z2774 102),(R Z7339 u16 16),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z403,Z3859,Z403,Z403⟩,⟨(R u27 Z1383 27),(R Z4915 u78 78),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2248 43),(R (R Z5575 u23 23) u87 87),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2928 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4156 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1678,Z5051,Z1678,Z1678⟩,⟨Z2479,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2479,Z2479⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3211,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z753,Z4214,Z753,Z753⟩,⟨Z1781,(R (R Z5098 u22 22) u78 78),Z1781,Z1781⟩,⟨(R u113 Z2513 113),(R (R Z6688 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3491,Z175,Z175⟩,⟨Z1002,Z4556,Z1002,Z1002⟩,⟨(R u102 Z1984 102),(R (R Z5231 u23 23) u87 87),(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨Z2664,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2664,Z2664⟩⟩,⟨⟨Z341,Z3722,Z341,Z341⟩,⟨Z1240,Z4794,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5429 u22 22) u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2827,Z7406,Z2827,Z2827⟩⟩,⟨⟨Z489,Z3934,Z489,Z489⟩,⟨(R u93 Z1507 93),Z4948,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2307 45),Z5772,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2986,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z820,Z4276,Z820,Z820⟩,⟨Z1841,(R Z5156 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2531 49),(R Z6774 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z192,Z3547,Z192,Z192⟩,⟨Z1031,Z4620,Z1031,Z1031⟩,⟨Z2018,Z5299,Z2018,Z2018⟩,⟨(R u49 Z2682 49),(R Z7139 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z4821 u23 23) u87 87),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u43 Z2212 43),(R Z5503 u22 22),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2853,(R (R Z7482 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z545 107),Z4036,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1558 90),(R (R Z4973 u23 23) u87 87),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨Z2329,Z5813,Z2329,Z2329⟩,⟨(R u107 Z3042 107),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3375,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4357 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1874,(R Z5182 u78 78),Z1874,Z1874⟩,⟨(R u49 Z2588 49),Z6824,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1124,Z4732,Z1124,Z1124⟩,⟨Z2056,(R (R Z5331 u23 23) u87 87),Z2056,Z2056⟩,⟨Z2734,(R (R Z7286 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z390,Z3828,Z390,Z390⟩,⟨(R (R u90 Z1359 90) u92 92),Z4874,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u107 Z2236 107),(R (R Z5556 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2882,(R (R Z7565 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z602,Z4100,Z602,Z602⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5027,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5867,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3102 u92 92),(R (R Z7847 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z148,Z3434,Z148,Z148⟩,⟨(R (R Z984 u87 87) u91 91),(R (R Z4400 u23 23) u87 87),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u45 Z1905 45),Z5206,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2639,Z6889,Z2639,Z2639⟩⟩,⟨⟨(R u102 Z292 102),Z3660,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1145,(R Z4759 u78 78),Z1145,Z1145⟩,⟨Z2084,Z5385,Z2084,Z2084⟩,⟨Z2778,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z411 1),Z3863,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1418 27),(R Z4919 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u43 Z2252 43),(R (R Z5579 u23 23) u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2947,Z7673,Z2947,Z2947⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4168 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5056,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2485 u128 128),(R (R Z6448 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3236 u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z764,Z4230,Z764,Z764⟩,⟨(R u43 Z1801 43),(R (R (R Z5109 u23 23) u78 78) u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2517 113),Z6713,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z179,Z3498,Z179,Z179⟩,⟨Z1006,Z4572,Z1006,Z1006⟩,⟨(R u102 Z1988 102),Z5270,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2669,(R (R Z7052 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z349 u87 87),Z3758,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1244,(R (R (R Z4799 u22 22) u23 23) u87 87),Z1244,Z1244⟩,⟨Z2155,(R Z5478 u22 22),Z2155,Z2155⟩,⟨(R Z2836 u87 87),Z7429,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u90 Z501 90),Z3988,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u93 Z1514 93),(R (R (R Z4952 u22 22) u23 23) u87 87),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2311 45),Z5780,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u90 Z2991 90),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z824 u78 78),Z4299,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1851,(R Z5162 u78 78),Z1851,Z1851⟩,⟨(R u113 Z2551 113),Z6781,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3555,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1038,Z4692,Z1038,Z1038⟩,⟨Z2032,Z5303,Z2032,Z2032⟩,⟨(R u49 Z2693 49),(R (R Z7166 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3800,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1339 90),(R (R Z4825 u23 23) u87 87),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2222 43),(R Z5507 u22 22),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2862 u64 64),(R Z7503 u30 30),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4048,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1579 27),(R (R Z4977 u23 23) u87 87),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2335 45),Z5842,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,(R (R Z7807 u64 64) u128 128),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3388,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z4368 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1878,(R Z5187 u78 78),Z1878,Z1878⟩,⟨(R u113 Z2603 113),(R Z6845 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z249,Z3633,Z249,Z249⟩,⟨Z1131,(R (R Z4737 u23 23) u87 87),Z1131,Z1131⟩,⟨Z2066,(R (R Z5336 u23 23) u87 87),Z2066,Z2066⟩,⟨(R (R Z2760 u22 22) u38 38),(R Z7302 u16 16),(R (R Z2760 u22 22) u38 38),(R (R Z2760 u22 22) u38 38)⟩⟩,⟨⟨Z394,Z3833,Z394,Z394⟩,⟨(R u27 Z1367 27),Z4902,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u107 Z2240 107),(R (R Z5567 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2889,(R (R Z7643 u30 30) u92 92),Z2889,Z2889⟩⟩,⟨⟨(R Z614 u92 92),Z4120,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1654,Z5043,Z1654,Z1654⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5997,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨Z159,Z3451,Z159,Z159⟩,⟨Z990,(R (R Z4404 u23 23) u87 87),Z990,Z990⟩,⟨(R u109 Z1930 109),(R Z5215 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2647,(R (R Z6900 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨Z304,Z3686,Z304,Z304⟩,⟨Z1218,(R Z4765 u78 78),Z1218,Z1218⟩,⟨(R u102 Z2088 102),Z5407,(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2787,(R Z7380 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u27 Z1422 27),(R (R Z4923 u23 23) u87 87),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 Z2272 107),(R (R Z5583 u23 23) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2960,Z7678,Z2960,Z2960⟩⟩,⟨⟨(R Z693 u16 16),(R Z4182 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1746,(R Z5067 u78 78),Z1746,Z1746⟩,⟨(R u49 Z2495 49),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3189,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4192,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1769 102),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2506 113),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z164,Z3462,Z164,Z164⟩,⟨Z995,(R (R Z4410 u23 23) u87 87),Z995,Z995⟩,⟨(R u102 Z1975 102),(R Z5220 u22 22),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2653,(R Z6972 u92 92),Z2653,Z2653⟩⟩,⟨⟨(R Z321 u23 23),Z3712,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1223 u22 22) u23 23),Z4774,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2093,(R (R (R Z5421 u22 22) u23 23) u87 87),Z2093,Z2093⟩,⟨(R Z2809 u23 23),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z466,Z3880,Z466,Z466⟩,⟨(R Z1439 u26 26),Z4934,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2277 107),Z5756,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2975,(R (R Z7686 u64 64) u128 128),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3258 u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,Z4246,Z776,Z776⟩,⟨(R u107 Z1827 107),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),(R Z6739 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,Z3517,Z185,Z185⟩,⟨Z1018,Z4582,Z1018,Z1018⟩,⟨(R u102 Z1993 102),Z5279,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2674,(R Z7086 u30 30),Z2674,Z2674⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨(R Z1249 u87 87),(R Z4810 u22 22),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2195,(R Z5494 u22 22),Z2195,Z2195⟩,⟨Z2841,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z3995 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 (R u90 Z1546 90) 93),(R Z4962 u22 22),(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 Z2317 109),Z5786,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7783 u30 30),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4314 u22 22) u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,(R Z5174 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6794,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3578,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4708,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2044,Z5308,Z2044,Z2044⟩,⟨(R u113 Z2713 113),(R Z7186 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z3817,Z383,Z383⟩,⟨(R u90 Z1350 90),Z4865,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2227 107),(R (R Z5547 u23 23) u87 87),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2869,(R Z7528 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R Z587 u16 16),(R Z4061 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1608,Z5018,Z1608,Z1608⟩,⟨(R u109 Z2358 109),Z5858,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3077 u64 64),Z7834,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z927 90),(R (R Z4385 u23 23) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1885,(R Z5192 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2614 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3642,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1136,Z4749,Z1136,Z1136⟩,⟨(R u102 Z2077 102),Z5375,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u102 Z2770 102),(R Z7315 u16 16),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z399,Z3847,Z399,Z399⟩,⟨(R u27 Z1374 27),(R Z4911 u78 78),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u43 Z2245 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u49 Z2902 49),(R Z7653 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1675 u128 128),Z5048,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6172 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3208 u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z750,(R (R Z4198 u23 23) u87 87),Z750,Z750⟩,⟨Z1773,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),Z1773,Z1773⟩,⟨(R u113 Z2510 113),Z6648,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z172,Z3467,Z172,Z172⟩,⟨Z999,(R (R Z4418 u23 23) u87 87),Z999,Z999⟩,⟨(R u102 Z1981 102),(R (R Z5228 u23 23) u87 87),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2661,(R Z6995 u92 92),Z2661,Z2661⟩⟩,⟨⟨Z331,Z3718,Z331,Z331⟩,⟨(R Z1227 u22 22),(R (R Z4785 u23 23) u87 87),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5426 u22 22) u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2818,Z7399,Z2818,Z2818⟩⟩,⟨⟨(R Z480 u26 26),Z3884,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 Z1504 93),Z4942,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u45 Z2300 45),Z5760,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2983,(R (R Z7736 u30 30) u92 92),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3263,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R (R Z4260 u23 23) u87 87),Z811,Z811⟩,⟨Z1837,(R Z5152 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6761,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z189,Z3525,Z189,Z189⟩,⟨Z1025,Z4600,Z1025,Z1025⟩,⟨Z2006,Z5292,Z2006,Z2006⟩,⟨Z2678,(R (R Z7117 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z360,Z3771,Z360,Z360⟩,⟨Z1253,(R (R Z4817 u23 23) u87 87),Z1253,Z1253⟩,⟨Z2204,(R Z5500 u22 22),Z2204,Z2204⟩,⟨Z2847,(R (R Z7467 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4011,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R (R Z4969 u23 23) u87 87),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u109 Z2326 109),Z5805,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3031 107),(R Z7788 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4348 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R Z5179 u78 78),Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3615,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u93 Z1077 93),Z4715,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2049,Z5312,Z2049,Z2049⟩,⟨(R u113 Z2720 113),Z7275,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z387,Z3825,Z387,Z387⟩,⟨(R (R u90 Z1355 90) u92 92),Z4871,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z5553 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2876,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R Z591 u16 16),Z4082,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,Z5024,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5862,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3099 u128 128),(R (R Z7841 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3417,Z139,Z139⟩,⟨(R Z959 u23 23),(R (R Z4397 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1889,Z5203,Z1889,Z1889⟩,⟨Z2628,(R (R Z6877 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u102 Z283 102),Z3654,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1141,(R (R Z4753 u22 22) u78 78),Z1141,Z1141⟩,⟨Z2081,Z5379,Z2081,Z2081⟩,⟨Z2775,(R Z7340 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z404,Z3860,Z404,Z404⟩,⟨(R u27 Z1384 27),(R Z4916 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u43 Z2249 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u113 Z2934 113),Z7662,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4165 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5052,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2482 u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3232 u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z755,Z4216,Z755,Z755⟩,⟨Z1784,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z6696,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3493,Z176,Z176⟩,⟨Z1003,Z4562,Z1003,Z1003⟩,⟨(R u102 Z1985 102),(R (R Z5232 u23 23) u87 87),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2665,(R (R Z7030 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z344,Z3733,Z344,Z344⟩,⟨Z1241,Z4795,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5430 u22 22) u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2830,Z7408,Z2830,Z2830⟩⟩,⟨⟨(R u90 Z495 90),Z3970,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u93 Z1509 93),Z4949,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2308 45),Z5776,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u90 Z2987 90),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3322,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,Z4280,Z821,Z821⟩,⟨Z1847,(R Z5158 u78 78),Z1847,Z1847⟩,⟨(R u49 Z2532 49),(R Z6776 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z193,Z3550,Z193,Z193⟩,⟨Z1034,Z4676,Z1034,Z1034⟩,⟨Z2020,Z5300,Z2020,Z2020⟩,⟨(R u49 Z2686 49),(R Z7140 u30 30),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z369,Z3794,Z369,Z369⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z4822 u23 23) u87 87),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u43 Z2213 43),(R Z5504 u22 22),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2856,(R (R Z7487 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z547 107),Z4041,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1563 90),(R (R Z4974 u23 23) u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2330 45),Z5839,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3047 u91 91),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z904 u22 22) u26 26),(R Z4359 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1875,(R Z5183 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2590 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1125,(R Z4733 u78 78),Z1125,Z1125⟩,⟨Z2057,(R (R Z5333 u23 23) u87 87),Z2057,Z2057⟩,⟨Z2736,(R (R Z7291 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z391,Z3829,Z391,Z391⟩,⟨(R u27 Z1362 27),Z4887,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2237 107),(R (R Z5557 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2885,(R Z7600 u30 30),Z2885,Z2885⟩⟩,⟨⟨Z609,Z4104,Z609,Z609⟩,⟨(R (R Z1650 u16 16) u64 64),Z5028,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5868,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7848 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z152,Z3436,Z152,Z152⟩,⟨(R Z985 u87 87),(R (R Z4401 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5207,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2640,(R Z6891 u92 92),Z2640,Z2640⟩⟩,⟨⟨(R Z294 u78 78),Z3680,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1146,(R Z4761 u78 78),Z1146,Z1146⟩,⟨Z2085,Z5388,Z2085,Z2085⟩,⟨(R u102 Z2779 102),(R (R Z7362 u16 16) u30 30),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3864,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1419 27),(R Z4920 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2269 107),(R (R Z5580 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2949,Z7674,Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4172 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2486 u128 128),(R Z6458 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3237,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z767,Z4231,Z767,Z767⟩,⟨Z1807,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1807,Z1807⟩,⟨(R u113 Z2518 113),Z6719,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z180,Z3500,Z180,Z180⟩,⟨Z1007,Z4574,Z1007,Z1007⟩,⟨(R u102 Z1989 102),Z5271,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2670,(R (R Z7059 u16 16) u30 30),Z2670,Z2670⟩⟩,⟨⟨(R Z350 u87 87),Z3759,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1245,(R Z4804 u22 22),Z1245,Z1245⟩,⟨Z2175,(R Z5479 u22 22),Z2175,Z2175⟩,⟨(R Z2837 u87 87),(R (R Z7433 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u90 Z505 90),(R Z3990 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1515 93),(R Z4957 u22 22),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2312 45),Z5781,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u90 Z2992 90),(R Z7776 u30 30),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3327,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z825 u78 78),Z4300,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1852,(R Z5163 u78 78),Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z6783 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3557,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1039 u92 92),Z4696,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2035,Z5304,Z2035,Z2035⟩,⟨(R u49 Z2694 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3810,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1340 90),Z4859,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2223 43),(R (R Z5542 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2864 u64 64),Z7507,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z565,(R Z4052 u78 78),Z565,Z565⟩,⟨Z1582,(R (R Z4978 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2336 45),Z5849,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3073 u64 64),(R (R Z7816 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3392,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z920 90),(R (R Z4381 u23 23) u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1879,(R Z5188 u78 78),Z1879,Z1879⟩,⟨(R u113 Z2604 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z258,Z3635,Z258,Z258⟩,⟨Z1132,Z4741,Z1132,Z1132⟩,⟨Z2067,(R (R Z5337 u23 23) u87 87),Z2067,Z2067⟩,⟨Z2762,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z395,Z3835,Z395,Z395⟩,⟨(R u27 Z1368 27),Z4903,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u107 Z2241 107),(R (R Z5568 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2890 u128 128),(R Z7646 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4124 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1659,Z5044,Z1659,Z1659⟩,⟨Z2435,(R (R Z6025 u64 64) u128 128),Z2435,Z2435⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨Z160,Z3452,Z160,Z160⟩,⟨Z991,(R (R Z4405 u23 23) u87 87),Z991,Z991⟩,⟨(R u109 Z1931 109),(R Z5216 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2648,(R (R Z6923 u16 16) u30 30),Z2648,Z2648⟩⟩,⟨⟨Z305,Z3688,Z305,Z305⟩,⟨Z1219,(R Z4766 u78 78),Z1219,Z1219⟩,⟨(R u102 Z2089 102),Z5408,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2792,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨Z455,Z3874,Z455,Z455⟩,⟨(R u27 Z1423 27),Z4928,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u107 Z2273 107),(R (R Z5584 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2963,Z7679,Z2963,Z2963⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4184 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1754 u38 38),(R Z5068 u78 78),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2496 49),(R Z6577 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39051 ok39051)
