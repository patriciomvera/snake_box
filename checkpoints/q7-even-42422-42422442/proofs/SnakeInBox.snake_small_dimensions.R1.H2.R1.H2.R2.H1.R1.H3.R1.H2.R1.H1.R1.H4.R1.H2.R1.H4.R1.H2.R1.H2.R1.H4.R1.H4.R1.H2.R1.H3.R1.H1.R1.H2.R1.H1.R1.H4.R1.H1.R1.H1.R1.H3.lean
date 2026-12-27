import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36538 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522881) (lf 9003083054849314373668) (lf 90119)) (node (lf 128104984289417) (lf 7527136356769936703512) (lf 128104984289417) (lf 128104984289417)) (node (lf 7047028807) (lf 131953878499386) (lf 7047028807) (lf 7047028807)) (node (lf 9150666052578913616040) (lf 14966620196) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 110512261243017) (lf 3473791) (lf 1044938479454978108) (lf 110512261243017)) (node (lf 1360147564766478350) (lf 15033171998) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 925775) (lf 8855337975369133785142) (lf 925775) (lf 925775)) (node (lf 1080995317913796814) (lf 8781397851398063046664) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 117108257235091) (lf 15033983072) (lf 117108257235091) (lf 117108257235091)) (node (lf 1116998273120780456) (lf 94569274638376) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15101272277) (lf 9372062984415078187066) (lf 15101272277) (lf 15101272277)) (node (lf 66528306077753) (lf 846773496364630028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1581209) (lf 756688302966554648) (lf 1581209) (lf 1581209)) (node (lf 69823216672799) (lf 8264961094718503436332) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852597349) (lf 9298113888429124780108) (lf 7852597349) (lf 7852597349)) (node (lf 1148553160883421374) (lf 8781478919489890746382) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1089541) (lf 3490135) (lf 7010591501604692099110) (lf 1089541)) (node (lf 1053944578930204834) (lf 9150503878454858579992) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1044945627757707400) (lf 123158724870216) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 127558315540584) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 1135014318682636312) (lf 15839133804) (lf 11476787339)) (node (lf 1089973376620322978) (lf 918836583665713182) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728659) (lf 9298113876334496874550) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 8560117987306438590472) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 12282159251) (lf 12282159251)) (node (lf 103916399583387) (lf 8264961092519480180776) (lf 103916399583387) (lf 103916399583387)) (node (lf 1007643) (lf 7822347334334842257472) (lf 1007643) (lf 1007643)) (node (lf 1121531562716496056) (lf 8707718963693170966540) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10773348921001831055364) (lf 6715371531134182948888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 175926223028284) (lf 8855337969871575646252) (lf 175926223028284) (lf 175926223028284)) (node (lf 15369543845) (lf 8855446074954330406990) (lf 15369543845) (lf 15369543845)) (node (lf 3457297) (lf 792727002838024212) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 1062946280492073002) (lf 11074117765)) (node (lf 103915728511147) (lf 9298239960631389061144) (lf 103915728511147) (lf 103915728511147)) (node (lf 7315497029) (lf 138552290541646) (lf 7315497029) (lf 7315497029)) (node (lf 132507057823949) (lf 14161510460) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 1008898686447255592) (lf 104465953177656) (lf 1171471)) (node (lf 135802102669479) (lf 918844280247222302) (lf 135802102669479) (lf 135802102669479)) (node (lf 679959) (lf 9298023806540972556346) (lf 679959) (lf 679959)) (node (lf 68727597867093) (lf 8707502790911056789516) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12416393365) (lf 1144024264971190307) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311917) (lf 9150503887250951602216) (lf 68723839311917) (lf 68723839311917)) (node (lf 8389369941) (lf 9372026958916594040896) (lf 8389369941) (lf 8389369941)) (node (lf 16846315707) (lf 7010501416418004992014) (lf 16846315707) (lf 16846315707))) (node (node (lf 819747502366670982) (lf 8855211858086892765208) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 9150666047623862812768) (lf 1908841) (lf 1908841)) (node (lf 3522847) (lf 792727003911766052) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 8707718980185845383210) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 900814488306286622) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532717199) (lf 139654889193596) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211051) (lf 8707493781512778776584) (lf 7584211051) (lf 7584211051))) (node (node (lf 149534520999944) (lf 12214362166) (lf 129754989428796) (lf 149534520999944)) (node (lf 66524279136281) (lf 1117005965339246622) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826967) (lf 7822347331036307374138) (lf 1826967) (lf 1826967)) (node (lf 8523817079) (lf 8781388846397831544844) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 1080980469741125716) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 102266124582956) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925349) (lf 9150539933640156676168) (lf 1925349) (lf 1925349)) (node (lf 139105000128700) (lf 8707628892800135020558) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 97318121824421) (lf 7379517368183718068248) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 105565330604086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108608430249) (lf 1062972117002059788) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309875) (lf 11812503588) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 6936741474914936373286) (lf 1204357)) (node (lf 8560118005452542083208) (lf 9298023787849274884120) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 109964048269376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 14161330214) (lf 7449960523) (lf 7449960523))) (node (node (lf 900812294652502150) (lf 107212584501272) (lf 1044939578966605886) (lf 900812294652502150)) (node (lf 132504104607913) (lf 17046683678) (lf 132504104607913) (lf 132504104607913)) (node (lf 7584096333) (lf 8265060179407863906358) (lf 7584096333) (lf 7584096333)) (node (lf 1974385) (lf 7010528434717234380808) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 16644595832) (lf 117108257235077) (lf 117108257235077)) (node (lf 1116998273120665752) (lf 105564391079976) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 15101272265) (lf 7822320312737077985344) (lf 15101272265) (lf 15101272265)) (node (lf 113643491687329514818043960) (lf 1062946278478807052) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1335331) (lf 837753097467183128) (lf 1335331) (lf 1335331)) (node (lf 140200686117047) (lf 7379535393577343860780) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315693605) (lf 9371954907919625748556) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 103363622961166) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 7010609516003201613862) (lf 4630585349)) (node (lf 1417261) (lf 8855364980474223640600) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 139651399532616) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 130856850423918) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7453250302387237781643) (lf 94562496643102) (lf 8560136024794692288562) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 1116994970222805022) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 9298167919530025418806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 103363220307976) (lf 7852679219) (lf 7852679219))) (node (node (lf 31337759301653) (lf 1116998271643877440) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015911211163) (lf 8264979106917989695528) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826971) (lf 9298086860234290741312) (lf 1826971) (lf 1826971)) (node (lf 8389615723) (lf 107761535320076) (lf 8389615723) (lf 8389615723))) (node (node (lf 774711505958748292) (lf 7527028270378879615000) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691421873) (lf 7600977387255553949740) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274535) (lf 9150666037728258162766) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 101165002326036) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3178861) (lf 7010564482205951082538) (lf 13221798021)) (node (lf 130303739125925) (lf 9372080980121890029592) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 136353669906516) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 14161576004) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5301854223) (lf 819749701120606252) (lf 130854232637496) (lf 5301854223)) (node (lf 7010591510958326464662) (lf 1080973869248479262) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 7822320309438543102010) (lf 974871) (lf 974871)) (node (lf 139104933028069) (lf 7231790286609372577804) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416393353) (lf 927853684363739212) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472891) (lf 9150512894450206359592) (lf 139101174472891) (lf 139101174472891)) (node (lf 1040479) (lf 7822338331533634011208) (lf 1040479) (lf 1040479)) (node (lf 68727732084797) (lf 6272640660667535507470) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1035927981061849222) (lf 100065759117336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 9371900847131911159852) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 9372063005305799114848) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260709) (lf 7231889378995314442276) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1677795335) (lf 3539321) (lf 8781695107665167712298) (lf 1677795335)) (node (lf 4228210727) (lf 1008900880973791262) (lf 4228210727) (lf 4228210727)) (node (lf 1071978770998050958) (lf 8264979114614571089974) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826438324303) (lf 6272532570977943535624) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 12886237248) (lf 127556100358206) (lf 12013707411)) (node (lf 66524279021593) (lf 1117009263874179102) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076798002143725928598) (lf 9371873833230728282170) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523800631) (lf 8560036924712169029644) (lf 8523800631) (lf 8523800631))) (node (node (lf 1548443) (lf 1135023667417153620) (lf 1548443) (lf 1548443)) (node (lf 69823350956087) (lf 113261241024556) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 9298167929425630068808) (lf 1925351) (lf 1925351)) (node (lf 2089087) (lf 828759097989333006) (lf 2089087) (lf 2089087))) (node (node (lf 97318121824393) (lf 9150404799263056248856) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 116560447045686) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835899593) (lf 14966439950) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506487) (lf 101166076067876) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 855780697364217894) (lf 1204359)) (node (lf 3959791659) (lf 8265042148516679974936) (lf 3959791659) (lf 3959791659)) (node (lf 110514274869385) (lf 123158187999296) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 14966669354) (lf 15906726091) (lf 15906726091))) (node (node (lf 2885787659) (lf 10939990040) (lf 12752126014) (lf 2885787659)) (node (lf 131954281685160) (lf 918834384642424862) (lf 131954281685160) (lf 131954281685160)) (node (lf 794697) (lf 9371864823832450269238) (lf 794697) (lf 794697)) (node (lf 7584194665) (lf 855780695350951944) (lf 7584194665) (lf 7584194665))) (node (node (lf 2080579607) (lf 16913031292) (lf 2080579607) (lf 2080579607)) (node (lf 33539064487979) (lf 116559507521576) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 9298059838636526469184) (lf 14564270233) (lf 14564270233)) (node (lf 136905775554745) (lf 7010564465713276665868) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 417827) (lf 927825091356770328) (lf 417827) (lf 417827)) (node (lf 1144019871287689398) (lf 8264979109117012951084) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16443580645) (lf 9298276018015710412876) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 8781695092272004923406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 8707908129171172032550) (lf 2483200005)) (node (lf 33538124898317) (lf 8265096191712208519192) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772262603) (lf 131955086458956) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 14966734898) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9887797121270128132100) (lf 116561319460894) (lf 8707718984583891894322) (lf 9887797121270128132100)) (node (lf 93696104730989123407757334) (lf 918839882200645662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 9372080996614564446262) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 1144021520621748288) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9224227824150620029098) (lf 7527172394363048755240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056395) (lf 9150539929242110165056) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 8781713105571002810380) (lf 8523833403) (lf 8523833403))) (node (node (lf 1026915284114751620) (lf 9297915701458217795608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575601) (lf 9298077842039919706156) (lf 12953575601) (lf 12953575601)) (node (lf 15638257863) (lf 9372081009808703979598) (lf 15638257863) (lf 15638257863)) (node (lf 3473689) (lf 127553281785876) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2617319431) (lf 3162479) (lf 6936804527508742930474) (lf 2617319431)) (node (lf 130304007577765) (lf 900812289282998302) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131049668) (lf 136354475212896) (lf 129756131049668) (lf 129756131049668)) (node (lf 139104127393965) (lf 15973638254) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113259295359110) (lf 918828892922937388) (lf 9002866895261339729980) (lf 113259295359110)) (node (lf 9076653869361651826838) (lf 927853678659469342) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777863) (lf 9298059835337991585850) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513108) (lf 6272631652368769122316) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7969822186296669536392) (lf 1008918479804039244) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 9150593959243499175976) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 9371864833728054919240) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675216444) (lf 8560036925811680657422) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 9371954890327439704108) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751488355205487820840) (lf 9372081032898448162936) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 93469494558756) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4899282953) (lf 3391869) (lf 134151828045866) (lf 4899282953)) (node (lf 7449600043) (lf 1144008871808172062) (lf 7449600043) (lf 7449600043)) (node (lf 6510207053) (lf 9371783759039157452854) (lf 6510207053) (lf 6510207053)) (node (lf 132507192090831) (lf 8707502788712033533960) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220629) (lf 13691543628) (lf 129755526299716) (lf 1220629)) (node (lf 101717107875993) (lf 1135030259721961502) (lf 101717107875993) (lf 101717107875993)) (node (lf 8120901717) (lf 9371900854828492554298) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 6567806579146423091212) (lf 16712130743) (lf 16712130743))) (node (node (lf 1548429) (lf 1117015863829921888) (lf 1548429) (lf 1548429)) (node (lf 4228341815) (lf 136350985551916) (lf 4228341815) (lf 4228341815)) (node (lf 1990891) (lf 9372062992111659581512) (lf 1990891) (lf 1990891)) (node (lf 14093884494345342271550) (lf 1044931880103510030) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101716705222821) (lf 7600896311467144855576) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503794375) (lf 138550679928886) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803241) (lf 1004393987374891044) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522875) (lf 103365099356196) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 11812519974) (lf 1335435)) (node (lf 102815948431499) (lf 9371846792941266337816) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 139650862661696) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 116011228856382) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 927831143637172248) (lf 1062977067220303976) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 1135007169977434142) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942163) (lf 9150512902146787754038) (lf 942163) (lf 942163)) (node (lf 132507192074417) (lf 1071953477465128968) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3691241495) (lf 864791194952532022) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559979) (lf 138549740404776) (lf 105016045559979) (lf 105016045559979)) (node (lf 761883) (lf 8855355995265201438784) (lf 761883) (lf 761883)) (node (lf 1121531563521933528) (lf 7010609501709550452748) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1466531) (lf 1116976278524903448) (lf 1466531) (lf 1466531)) (node (lf 1581121) (lf 7527172396562072010796) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 8855392031758801862734) (lf 15906676933) (lf 15906676933)) (node (lf 3391755) (lf 134149948997646) (lf 3391755) (lf 3391755)))) (node (node (node (lf 10000343173) (lf 3260771) (lf 828759099868381226) (lf 10000343173)) (node (lf 59927477723173) (lf 8855446045267516456984) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 116562057658446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639757) (lf 14966784056) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11610988677) (lf 138551552344094) (lf 7010609525898806263864) (lf 11610988677)) (node (lf 105015777091751) (lf 1080969471201902622) (lf 105015777091751) (lf 105015777091751)) (node (lf 9002984002601856041108) (lf 7822284280641524072506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 6124958620587021942796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10268893321) (lf 1117002669690388552) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 9150485872852442087464) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 9150593972437638709312) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 8781316789903305113614) (lf 16980598971) (lf 16980598971))) (node (node (lf 88859811120682653817520134) (lf 7379472332187444281368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 869299194305118384) (lf 8855364991469339918380) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040911015) (lf 9298239993616737894484) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 792724804888477732) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3391859) (lf 7010609518202224869418) (lf 13355786375)) (node (lf 103915460010125) (lf 1144006672784883742) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131000460) (lf 138554572243056) (lf 129756131000460) (lf 129756131000460)) (node (lf 9298240007368015970476) (lf 6124949611188743929864) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1006739465) (lf 1116987276527599660) (lf 8707908141265799938108) (lf 1006739465)) (node (lf 35737953558553) (lf 1135019264605519902) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 8855355991966666555450) (lf 2023635) (lf 2023635)) (node (lf 1135041812513980628) (lf 7010501415318493364236) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959676955) (lf 1144026468625399884) (lf 3959676955) (lf 3959676955)) (node (lf 1135012671898730668) (lf 9298275998224501112872) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 942183) (lf 9150512912042392404040) (lf 942183) (lf 942183)) (node (lf 139105067245757) (lf 6789167509130851991566) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 31338833158153) (lf 131951596797976) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111478853765) (lf 9298276000423524368428) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404873) (lf 1004392886252634124) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 855780697230000164) (lf 3359023) (lf 3359023)))) (node (node (node (lf 110511187370119) (lf 3359103) (lf 1071957878195994680) (lf 110511187370119)) (node (lf 7449403407) (lf 13422362654) (lf 7449403407) (lf 7449403407)) (node (lf 7583948873) (lf 8855301946572114755638) (lf 7583948873) (lf 7583948873)) (node (lf 140203773485263) (lf 90169080578056) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1243039678253408274) (lf 14228676692) (lf 134156391448686) (lf 1243039678253408274)) (node (lf 136902151184553) (lf 1144046255204073502) (lf 136902151184553) (lf 136902151184553)) (node (lf 6510288921) (lf 9371954898024021098554) (lf 6510288921) (lf 6510288921)) (node (lf 17114783927) (lf 8707628891700623392780) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960965571011592206) (lf 1144050655733727352) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341883) (lf 7379517379178834346028) (lf 8523341883) (lf 8523341883)) (node (lf 1990819) (lf 8855365009061525962828) (lf 1990819) (lf 1990819)) (node (lf 140204310388927) (lf 11812323342) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128105521160357) (lf 9150422813661565763608) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503777927) (lf 112162668904506) (lf 15503777927) (lf 15503777927)) (node (lf 9150666052579048063144) (lf 1004407181514620964) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408193) (lf 107763145932836) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 134151425392676) (lf 77978150488493595035746308)) (node (lf 6789194545579406164104) (lf 7600923333064909127704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 136351925076026) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 122607359016998) (lf 7449976939) (lf 7449976939))) (node (node (lf 756688309476966532) (lf 3506559) (lf 1062952877964492860) (lf 756688309476966532)) (node (lf 106114751766697) (lf 16107044894) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510190665) (lf 9150485880549023481910) (lf 6510190665) (lf 6510190665)) (node (lf 1144046262788374734) (lf 91268592222216) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 14295408787) (lf 16107462768) (lf 14295408787) (lf 14295408787)) (node (lf 1116998273120780440) (lf 9150359772062875484200) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14564368585) (lf 9372080998813587701818) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164312) (lf 855780695619387404) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1843353) (lf 774702701744472088) (lf 1843353) (lf 1843353)) (node (lf 8523341855) (lf 8855256905078282829868) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 8855446073854818779212) (lf 7047258181) (lf 7047258181)) (node (lf 9408965512754617893054) (lf 9002839848374808018958) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3359067) (lf 8560118003799113007142) (lf 872488965)) (node (lf 1053936882281627786) (lf 9298077831044803428376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560262138234951729288) (lf 131954818023496) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930667) (lf 129756533489772) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 1144003925751349272) (lf 15973351534) (lf 13624270987)) (node (lf 1089971177395601554) (lf 954865381221548062) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 9371900852629469298742) (lf 1744981) (lf 1744981)) (node (lf 132507124990128) (lf 8707691939896383438856) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12282159239) (lf 954868685058244672) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 9150404808059149271080) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 8265069192104676802624) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1121530463204868280) (lf 8781505939988143390732) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10773348923200854310916) (lf 6862945483724127797272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 175926223028280) (lf 9150485875051465343020) (lf 175926223028280) (lf 175926223028280)) (node (lf 9003074085041038983332) (lf 9150593980134220103758) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522833) (lf 7010528441314304147476) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 1071953479746830378) (lf 13221601413)) (node (lf 97318390292621) (lf 9372026936926361485336) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167947789) (lf 139651802185806) (lf 5167947789) (lf 5167947789)) (node (lf 132507057823917) (lf 14966816828) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080497675) (lf 1008913530189774888) (lf 107764488110136) (lf 2080497675)) (node (lf 105015642841255) (lf 927851479636181022) (lf 105015642841255) (lf 105015642841255)) (node (lf 778263) (lf 9371810782835944980538) (lf 778263) (lf 778263)) (node (lf 139104933028083) (lf 8781289767206029213708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14563877013) (lf 1144024267454660680) (lf 14563877013) (lf 14563877013)) (node (lf 1423172670715281452) (lf 9298077839840896450600) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 8389369933) (lf 9298276011418640646208) (lf 8389369933) (lf 8389369933)) (node (lf 16846250171) (lf 8707601871202370748430) (lf 16846250171) (lf 16846250171))) (node (node (lf 1035927981128999074) (lf 9150359763266782461976) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 8855392013067104190508) (lf 1630403) (lf 1630403)) (node (lf 66528037642343) (lf 9298240000213807661152) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178789) (lf 6567806592340562624548) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 104465013653546) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 918828887084204062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 7084387493895012302902) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 8781280757807751200776) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 13087719478) (lf 130854501072956) (lf 1204243)) (node (lf 35737953443865) (lf 1135020364117164062) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 8855364999165921312826) (lf 2023623) (lf 2023623)) (node (lf 8121147495) (lf 90169349013516) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 1117009266760155220) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956091) (lf 105564659515436) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990885) (lf 9298113886230101524552) (lf 1990885) (lf 1990885)) (node (lf 139105000063164) (lf 8781415869095107444750) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 101716168335525) (lf 7527091320773662916632) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 109963377180726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803301) (lf 14161117196) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326259) (lf 6936777502612443775012) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 7010528451209908797478) (lf 1335429)) (node (lf 8560118009301034123400) (lf 7527172385566955733016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7047028745) (lf 112163071557696) (lf 7047028745) (lf 7047028745)) (node (lf 109412288176133265261412394) (lf 122607359049770) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 900812294652502148) (lf 774708756306296856) (lf 1062953977476120638) (lf 900812294652502148)) (node (lf 105564995944616) (lf 837769590141796382) (lf 105564995944616) (lf 105564995944616)) (node (lf 794701) (lf 8855355989767643299894) (lf 794701) (lf 794701)) (node (lf 62129856946281) (lf 8781415865796572561416) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 16912449571) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 109962437656616) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 8265042170506912530496) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543862660726840) (lf 1071953477733564428) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 303139) (lf 864774695634059288) (lf 303139) (lf 303139)) (node (lf 140200551866551) (lf 7527109346167288709164) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852564549) (lf 9150666036628746534988) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 8781505941087655018510) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3408225) (lf 103365233573926) (lf 1409392645)) (node (lf 33538124898341) (lf 9150512885654113337368) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167996939) (lf 113263388508236) (lf 5167996939) (lf 5167996939)) (node (lf 62129722466349) (lf 134154580000884) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1155085) (lf 1335326) (lf 103366038880306) (lf 1155085)) (node (lf 34638441930791) (lf 1135009369000722462) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771141) (lf 9371954895824997842998) (lf 134704738771141) (lf 134704738771141)) (node (lf 111830139851395719213236274) (lf 104462731952136) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 31337759285257) (lf 1135012670153392192) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528610987) (lf 9371783751342576058408) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 9371873836529263165504) (lf 1728715) (lf 1728715)) (node (lf 8389615675) (lf 8707908114877520871436) (lf 8389615675) (lf 8389615675))) (node (node (lf 1026915284316102818) (lf 7822176175558769311768) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575613) (lf 8265060173910305767468) (lf 12953575613) (lf 12953575613)) (node (lf 6912794663) (lf 9298239990318203011150) (lf 6912794663) (lf 6912794663)) (node (lf 3375385) (lf 7010609506107596963860) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 8560090984400371990570) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 11274616862) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 138552693194836) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 15570985064) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 647183) (lf 837764099630121004) (lf 134152767569976) (lf 647183)) (node (lf 9076653869361651925158) (lf 1117002666804314142) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038938879508502) (lf 8265042167208377647162) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104933028053) (lf 8781316788803793485836) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14563877001) (lf 927853678659469379) (lf 14563877001) (lf 14563877001)) (node (lf 12685107373) (lf 9371873823335123632168) (lf 12685107373) (lf 12685107373)) (node (lf 778271) (lf 8265060189303468556360) (lf 778271) (lf 778271)) (node (lf 68727329366077) (lf 792724803412082702) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1384489) (lf 102264782405656) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 8855446056262632734764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 9372081019704308629600) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309861) (lf 8560054952304818077732) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1677795333) (lf 3187075) (lf 127554758180906) (lf 1677795333)) (node (lf 2886000655) (lf 1080958476085461022) (lf 2886000655) (lf 2886000655)) (node (lf 1071978770998018190) (lf 8855274924974350483510) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8523735119) (lf 792711608869699592) (lf 8523735119) (lf 8523735119))) (node (node (lf 12013723795) (lf 13087801408) (lf 129755123646526) (lf 12013723795)) (node (lf 106115288719529) (lf 1144030862041055262) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 8265096210403906191418) (lf 1777753) (lf 1777753)) (node (lf 16712130803) (lf 8781397853597086302220) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094669) (lf 1144030864524427348) (lf 10403094669) (lf 10403094669)) (node (lf 4362592287) (lf 116559775957036) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 9150666034429723279432) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 846773496498847758) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104984289447) (lf 9297978751853001097240) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 116010289102868) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522871) (lf 7010609514903689986084) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1044931881714122790) (lf 1335431)) (node (lf 3020251147) (lf 8855337958876459368472) (lf 3020251147) (lf 3020251147)) (node (lf 128106595147913) (lf 131954281152576) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 122607895969848) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885804043) (lf 13087473688) (lf 1044942877501489220) (lf 2885804043)) (node (lf 1080969475564863656) (lf 954863182198259742) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 925769) (lf 7822347328837284118582) (lf 925769) (lf 925769)) (node (lf 1657386792662171752) (lf 882802293115224072) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3691192343) (lf 17046683683) (lf 3691192343) (lf 3691192343)) (node (lf 34638576115755) (lf 123156577386536) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711884953) (lf 9371846814931498893376) (lf 16711884953) (lf 16711884953)) (node (lf 136905775456441) (lf 7010591487311040937996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351843) (lf 954846689523646488) (lf 1351843) (lf 1351843)) (node (lf 139650863194298) (lf 8855274919476792344620) (lf 139650863194298) (lf 139650863194298)) (node (lf 15638241477) (lf 9372062994310682837068) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 8781713106670514438158) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 8781695105466144456742) (lf 4630683653)) (node (lf 59927477723179) (lf 9150539907251877609496) (lf 59927477723179) (lf 59927477723179)) (node (lf 13758980235) (lf 136353133035596) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 1004407182856798264) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11610988683) (lf 123156241842206) (lf 104465550524466) (lf 11610988683)) (node (lf 105015777091763) (lf 927847081589604382) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098997070630109380) (lf 7379562422871689527354) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16846348531) (lf 8781713103371979554824) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573028832560988168) (lf 954873083104755784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9224227824150620029082) (lf 7822320299542938452008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1663131) (lf 9298113881832055013440) (lf 1663131) (lf 1663131)) (node (lf 17114833147) (lf 129751768203276) (lf 17114833147) (lf 17114833147))) (node (node (lf 1368103) (lf 94568200896536) (lf 1368103) (lf 1368103)) (node (lf 12953559225) (lf 9371864818334892130348) (lf 12953559225) (lf 12953559225)) (node (lf 15638257831) (lf 8855446078252865290324) (lf 15638257831) (lf 15638257831)) (node (lf 3490073) (lf 129752305074196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 7010591503803715354666) (lf 9597689991)) (node (lf 103915728511117) (lf 954855485616750622) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713499443340) (lf 138553498501216) (lf 112713499443340) (lf 112713499443340)) (node (lf 9298240007368016167116) (lf 15973736558) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113259295359110) (lf 918841537910636588) (lf 104466221613116) (lf 113259295359110)) (node (lf 9076653868811560468630) (lf 1008918473160097822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 9371846811632964010042) (lf 2023641) (lf 2023641)) (node (lf 1135043461982863588) (lf 792723703766220812) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 1135019267223158860) (lf 1269787) (lf 1269787)) (node (lf 139101174472877) (lf 9298167911833444024360) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 7822347338732888768584) (lf 1843297) (lf 1843297)) (node (lf 14020088513050138345532) (lf 8707610878401625505806) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 31338833174537) (lf 113259898847256) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840344261) (lf 9150666019036560490540) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807456308923179341512744) (lf 122607358771208) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326247) (lf 801737501701455908) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 1044932981896839218) (lf 40134926082057)) (node (lf 7449436175) (lf 12214255646) (lf 7449436175) (lf 7449436175)) (node (lf 7583948877) (lf 7379562420672666271798) (lf 7583948877) (lf 7583948877)) (node (lf 140203907735783) (lf 8781289765007005958152) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46730922074131) (lf 13825761358) (lf 130855037943876) (lf 46730922074131)) (node (lf 136901614297257) (lf 1144037459110920222) (lf 136901614297257) (lf 136901614297257)) (node (lf 5973385241) (lf 8855446063959214129210) (lf 5973385241) (lf 5973385241)) (node (lf 17114783987) (lf 6936741460621285212172) (lf 17114783987) (lf 17114783987))) (node (node (lf 12684796045) (lf 1117015865977405536) (lf 12684796045) (lf 12684796045)) (node (lf 34638576148511) (lf 138550008840236) (lf 34638576148511) (lf 34638576148511)) (node (lf 1925315) (lf 9372081006510169096264) (lf 1925315) (lf 1925315)) (node (lf 115457101795695841518534718) (lf 1062946278613024782) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 97318121808009) (lf 7822257240352062128152) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512007) (lf 139650191573046) (lf 13490512007) (lf 13490512007)) (node (lf 132506789159081) (lf 1004396186398179364) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244349) (lf 8707718976887310499876) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 6936777503711955402790) (lf 1597579)) (node (lf 129205167038635) (lf 7600977376260437671960) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906121) (lf 112163608428616) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846250155) (lf 122608298623038) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 927848735823216664) (lf 1071984266475061352) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 1144014369366392862) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1745107) (lf 9371873831031705026614) (lf 1745107) (lf 1745107)) (node (lf 132507057856689) (lf 11812274184) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268893331) (lf 954863187500105782) (lf 10268893331) (lf 10268893331)) (node (lf 138001528627387) (lf 139649252048936) (lf 138001528627387) (lf 138001528627387)) (node (lf 679963) (lf 9150503900445091135552) (lf 679963) (lf 679963)) (node (lf 1121531563521933496) (lf 8560136003903971360780) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1351717) (lf 1134990677302820888) (lf 1351717) (lf 1351717)) (node (lf 35738356260921) (lf 7600959372857044434988) (lf 35738356260921) (lf 35738356260921)) (node (lf 15906676901) (lf 9150539936938691559502) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 792723704303091732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3309923) (lf 846773498377895978) (lf 11074084997)) (node (lf 59926403915789) (lf 9150593950447406153752) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 123159127523406) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 950363987596787772) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758472325) (lf 11275624488) (lf 8781496956978144444472) (lf 13758472325)) (node (lf 105015777091735) (lf 1116998268757737502) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098995421161226388) (lf 8265006138411358617658) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007157) (lf 6272532573176966791180) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 1117002671837872200) (lf 12416393367) (lf 12416393367)) (node (lf 35738222026797) (lf 9371846801737359360040) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510321741) (lf 9298167925027583557696) (lf 6510321741) (lf 6510321741)) (node (lf 17114816755) (lf 6125057700878335901710) (lf 17114816755) (lf 17114816755))) (node (node (lf 100616656707719) (lf 7600833261072361553944) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 9150512896649229615148) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9372026969911710318676) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 6567788577942053109796) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134610055) (lf 3506547) (lf 8560136020396645777450) (lf 10134610055)) (node (lf 130303739076749) (lf 11543085086) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 139654083887216) (lf 1695823) (lf 1695823)) (node (lf 9298226494919463764140) (lf 6272523563778688778248) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 122893) (lf 1144008871808172067) (lf 8781695117560772362300) (lf 122893)) (node (lf 66524816023607) (lf 1144026463994478622) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 9150503897146556252218) (lf 1728663) (lf 1728663)) (node (lf 1135043461982748884) (lf 7231862344203410636812) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1269907) (lf 954876381639639118) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 9372062974519473537064) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 9298086864632337252424) (lf 942187) (lf 942187)) (node (lf 139105067180221) (lf 6936741461720796839950) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57728185999397) (lf 136349643374616) (lf 57728185999397) (lf 57728185999397)) (node (lf 125908377247941) (lf 9372062976718496792620) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404841) (lf 1004396184787566604) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457327) (lf 1044931881579905060) (lf 3457327) (lf 3457327)))) (node (node (node (lf 110512261111943) (lf 3383707) (lf 1098979475960266808) (lf 110512261111943)) (node (lf 7449600015) (lf 13690830878) (lf 7449600015) (lf 7449600015)) (node (lf 647241) (lf 9150449851752004452406) (lf 647241) (lf 647241)) (node (lf 140203773452495) (lf 6272640657369000624136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10182981044251920580612) (lf 15033172003) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184537) (lf 1135043453861691422) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120901705) (lf 9298239979323086733370) (lf 8120901705) (lf 8120901705)) (node (lf 16577781943) (lf 8781415867995595816972) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399830) (lf 1144050657881211000) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216705567) (lf 7527091331768779194412) (lf 69823216705567) (lf 69823216705567)) (node (lf 8929278100447367282850) (lf 9150512914241415659596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555360443678942) (lf 8781451897892126474254) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 128104447385737) (lf 9297996766251510611992) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 113262180548666) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855486620552901755048) (lf 1062972118612672548) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440961) (lf 8707908128071660404772) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1106053) (lf 3178821) (lf 792727004045983782) (lf 1106053)) (node (lf 8560118009301034123428) (lf 7822284261949826400280) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047028805) (lf 138550948364346) (lf 7047028805) (lf 7047028805)) (node (lf 7315742795) (lf 1004407181648838694) (lf 7315742795) (lf 7315742795))) (node (node (lf 900803497552822404) (lf 3539327) (lf 1071960077219250236) (lf 900803497552822404)) (node (lf 132503030833321) (lf 16643981342) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583932489) (lf 9298059833138968330294) (lf 7583932489) (lf 7583932489)) (node (lf 1144046262788341966) (lf 792727002032717832) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10268876933) (lf 16107724912) (lf 10268876933) (lf 10268876933)) (node (lf 1116994424628641944) (lf 100066832859176) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16711885013) (lf 7527172407557188288576) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164280) (lf 882802293383659532) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1843393) (lf 10200793112) (lf 1843393) (lf 1843393)) (node (lf 106115691405495) (lf 9150404810258172526636) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047258149) (lf 9150593979034708475980) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 101164599672846) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 8707691956389057855526) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 9371864807339775852568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1044953874296258696) (lf 136352864600136) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 68726792478797) (lf 129757338796140) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476885643) (lf 1144021517937393688) (lf 16376004724) (lf 11476885643)) (node (lf 1089973376418857106) (lf 1008908577555300382) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135043605) (lf 8855446061760190873654) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124957360) (lf 9002839845076273135624) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 819738705199775878) (lf 954870336271843392) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911276699) (lf 9371765736944066543656) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827019) (lf 8855365002464456196160) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 104463000387596) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 7084306412609045069848) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223011896) (lf 9298059827641410191404) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449944167) (lf 9298167932724164952142) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 93468420816916) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3342697) (lf 11812552746) (lf 11074183301)) (node (lf 130304007577771) (lf 9298275989428408090648) (lf 130304007577771) (lf 130304007577771)) (node (lf 7315496973) (lf 123159530176596) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091597) (lf 14161526846) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080497671) (lf 11544059948) (lf 127555697705016) (lf 2080497671)) (node (lf 105015642841239) (lf 954873077803057182) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 7527172404258653405242) (lf 974919) (lf 974919)) (node (lf 136905641320661) (lf 6051198665889813790732) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 101715094446217) (lf 1144024269602144328) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557187757) (lf 9371864816135868874792) (lf 106115557187757) (lf 106115557187757)) (node (lf 794719) (lf 9372081002112122585152) (lf 794719) (lf 794719)) (node (lf 9372081034555501134010) (lf 8781388847497343172622) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1035920284480454790) (lf 9297933715856727310360) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 9150539918246993887276) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 9372026976508780085344) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195173) (lf 6936741473815424745508) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 107763548586026) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 927836086473162782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770998051014) (lf 7379535399074901999670) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523751535) (lf 76974940848136) (lf 8523751535) (lf 8523751535))) (node (node (lf 3422724115) (lf 12483584058) (lf 134153036005436) (lf 3422724115)) (node (lf 66524816023593) (lf 1144027563506122782) (lf 66524816023593) (lf 66524816023593)) (node (lf 1630359) (lf 9150512904345811009594) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 792724803277864972) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269909) (lf 1117009268907638868) (lf 1269909) (lf 1269909)) (node (lf 4362592311) (lf 109962706092076) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 9371900862525073948744) (lf 1876163) (lf 1876163)) (node (lf 1139548161054703804) (lf 93468018163726) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 128104447402149) (lf 7600878297068635340824) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 112162400469046) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388489) (lf 116010289053710) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 7010564478907416199204) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 93469628776486) (lf 1597573)) (node (lf 8560118009301034107016) (lf 7600959361861928157208) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527523827993837576) (lf 113262583201856) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040960235) (lf 1062972119015325738) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 878296495538143256) (lf 1071961176730878014) (lf 1138699)) (node (lf 131953275011240) (lf 864791188308672542) (lf 131953275011240) (lf 131953275011240)) (node (lf 925773) (lf 9150503894947532996662) (lf 925773) (lf 925773)) (node (lf 7584211053) (lf 93467615510536) (lf 7584211053) (lf 7584211053))) (node (node (lf 954846693886673028) (lf 16912769148) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638710399027) (lf 112161460944936) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272217) (lf 8855337980866691924032) (lf 15101272217) (lf 15101272217)) (node (lf 13872496542763149099064) (lf 11812306956) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 319523) (lf 900803493189894168) (lf 319523) (lf 319523)) (node (lf 105565935583414) (lf 7600896322462261133356) (lf 105565935583414) (lf 105565935583414)) (node (lf 6778560549) (lf 9298239989218691383372) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 104463134605326) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3440993) (lf 8560145025396877279270) (lf 2483134469)) (node (lf 24741897609229) (lf 9298086838244058185752) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291179273090748661770) (lf 116561923440716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 1728688) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167489035) (lf 1597470) (lf 7231979458684443410482) (lf 5167489035)) (node (lf 93696104730989123407855638) (lf 1144016568389681182) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 9298276005921082507318) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 107761266884616) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330428896601853558792) (lf 1135014321366990912) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 7379562412976084877352) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056403) (lf 8265096213702441074752) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 8781695091172493295628) (lf 8523833459) (lf 8523833459))) (node (node (lf 8412490009117514285188) (lf 8264898033328603856920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691389105) (lf 8855355984270085161004) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040927463) (lf 9298276019115222040654) (lf 16040927463) (lf 16040927463)) (node (lf 3408153) (lf 103364025614356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3309933) (lf 8707664936990316838954) (lf 1105927)) (node (lf 103915728511141) (lf 819747494782369822) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 139652204838996) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 15839420524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301854223) (lf 878304193461829676) (lf 7231979464182001549372) (lf 5301854223)) (node (lf 9076653869361651925142) (lf 1135017065582231582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 8855337977568157040698) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 9002677717688710758412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14564139161) (lf 927853686511222860) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021037) (lf 8265096200508301541416) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843423) (lf 8855355999663247949896) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347548) (lf 6789149494732342476814) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31338833174565) (lf 105563317338136) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 9150593961442522431532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 9298276037806919712880) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326245) (lf 8707628904894762926116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2751668233) (lf 3219847) (lf 8781713122063677227050) (lf 2751668233)) (node (lf 7449436199) (lf 1116987273641295902) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092016033906830) (lf 9150422830154240180278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110621361578709332567834702) (lf 6789041405042750504968) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12013756563) (lf 13423108168) (lf 134153170223166) (lf 12013756563)) (node (lf 106115288719513) (lf 1080987063388209182) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 8855392020763685584954) (lf 6510288981) (lf 6510288981)) (node (lf 17114800375) (lf 91268860657676) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220749) (lf 1144030866671910996) (lf 1220749) (lf 1220749)) (node (lf 8523358271) (lf 123156845821996) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 9298239987019668127816) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902398014) (lf 855780695753605134) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101716168335497) (lf 7379535382582227583000) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217785703672605851654) (lf 131953610063926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474212521) (lf 122607358869524) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359035) (lf 8560136017098110894116) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1062946280223637542) (lf 1597575)) (node (lf 3959775243) (lf 9150485864056349065240) (lf 3959775243) (lf 3959775243)) (node (lf 128107668906181) (lf 136352327729216) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 116011094638652) (lf 16846282987) (lf 16846282987))) (node (node (lf 80396297311661228071944203) (lf 900809545872900120) (lf 1071964475265761348) (lf 80396297311661228071944203)) (node (lf 1466419) (lf 1008906378532012062) (lf 1466419) (lf 1466419)) (node (lf 925793) (lf 8265069186607118663734) (lf 925793) (lf 925793)) (node (lf 132507192107241) (lf 1044931879700856840) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080563219) (lf 17046986878) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124558541550600218) (lf 131952670539816) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761939) (lf 7600977398250670227520) (lf 761939) (lf 761939)) (node (lf 136905641238745) (lf 8781478918390379118604) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1368227) (lf 1008889885857398808) (lf 1368227) (lf 1368227)) (node (lf 139650863194294) (lf 9150422824656682041388) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638241445) (lf 9372081008709192351820) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 129751902421006) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 8781713119864653971494) (lf 4630814725)) (node (lf 59926403964941) (lf 9298113859841822457880) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772278987) (lf 138552156323916) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873101) (lf 1071979319209607224) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758472331) (lf 123158389325854) (lf 9003074055346641010738) (lf 13758472331)) (node (lf 101717107957927) (lf 954868679756480542) (lf 101717107957927) (lf 101717107957927)) (node (lf 972894631594852500) (lf 7527136375461634375738) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577880243) (lf 129751499767816) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560971784) (lf 954873085252239432) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227824150619963546) (lf 8265042157312772997160) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 9371900858127027437632) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 134149814779916) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691323431) (lf 6715389545532692463640) (lf 3691323431) (lf 3691323431)) (node (lf 12953559217) (lf 7822347323339725979692) (lf 12953559217) (lf 12953559217)) (node (lf 16577847527) (lf 9150593983432754987092) (lf 16577847527) (lf 16577847527)) (node (lf 3522841) (lf 130851816718356) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 8560118005998136262698) (lf 10134560903)) (node (lf 130304812916909) (lf 1008898681950502942) (lf 130304812916909) (lf 130304812916909)) (node (lf 129756131049612) (lf 139653010145376) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298240007368016167084) (lf 16376291444) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13825597578) (lf 1008900885470511148) (lf 9002893916859104002108) (lf 13825597578)) (node (lf 1515577) (lf 1080976068271767582) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 7600977394952135344186) (lf 1777815) (lf 1777815)) (node (lf 1135043461982863572) (lf 6567779557548658819084) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 2080595987) (lf 1135019269370642508) (lf 2080595987) (lf 2080595987)) (node (lf 16980123837) (lf 9371954888128416448552) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348696) (lf 8265069196502723313736) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088509751603462204) (lf 8781397854696597929998) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 57728185999399) (lf 116558433779736) (lf 57728185999399) (lf 57728185999399)) (node (lf 112713432342661) (lf 9298239971626505338924) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751456828358694338600) (lf 1044957718224109576) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162411) (lf 828759099465728036) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605869319544422404) (lf 3506557) (lf 855785096081817656) (lf 79791760605869319544422404)) (node (lf 4228177935) (lf 12482723870) (lf 4228177935) (lf 4228177935)) (node (lf 647245) (lf 7600923349557583544374) (lf 647245) (lf 647245)) (node (lf 132507192058063) (lf 78074452492296) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46730922074117) (lf 13826023502) (lf 129757942218856) (lf 46730922074117)) (node (lf 136901614297241) (lf 1117024657037197342) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510288969) (lf 9150593969139103825978) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 7010528436916257636364) (lf 16577880247) (lf 16577880247))) (node (node (lf 103364428988556) (lf 1144037461594194016) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823216705591) (lf 139649520484396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925283) (lf 7822347340931912024140) (lf 1925283) (lf 1925283)) (node (lf 140204578889919) (lf 1071953477867782158) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 128104984289445) (lf 8264979098121896673304) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503843527) (lf 105565599039546) (lf 15503843527) (lf 15503843527)) (node (lf 136904835670185) (lf 116010289233956) (lf 136904835670185) (lf 136904835670185)) (node (lf 3350935) (lf 8781505953182282924068) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597587) (lf 3359063) (lf 7010564480006927826982) (lf 1597587)) (node (lf 129204227498123) (lf 8265060162915189489688) (lf 129204227498123) (lf 129204227498123)) (node (lf 1044953874296258756) (lf 113263120072776) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15772246187) (lf 116011631509572) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 1008895936929988632) (lf 15570698344) (lf 13624254603)) (node (lf 102816619585683) (lf 864793387331960862) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 8265096208204882935862) (lf 1728707) (lf 1728707)) (node (lf 132507124990184) (lf 6936804508817045258248) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10268893319) (lf 1008906383028650038) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 6863008542915004121128) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007691) (lf 9298077853035035983936) (lf 1007691) (lf 1007691)) (node (lf 1121531563521802424) (lf 8707709956493916209164) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10773348923201055662114) (lf 1143997876691779608) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1441187619047702584) (lf 7822320301741961707564) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 9298113889528636407886) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 7231862348601457147924) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 855780697632653354) (lf 13221568645)) (node (lf 59927477723149) (lf 9298167903037351002136) (lf 59927477723149) (lf 59927477723149)) (node (lf 5167996997) (lf 131955220676686) (lf 5167996997) (lf 5167996997)) (node (lf 130307900154029) (lf 1098994320172548156) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758734477) (lf 819747502097350696) (lf 103366441533496) (lf 13758734477)) (node (lf 135802505339063) (lf 1135012667535654942) (lf 135802505339063) (lf 135802505339063)) (node (lf 974937) (lf 8855301948771138011194) (lf 974937) (lf 974937)) (node (lf 68727597867123) (lf 792711609138135052) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101715094462601) (lf 1135017068199903304) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 8265060171711282511912) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389402717) (lf 9371954901322555981888) (lf 8389402717) (lf 8389402717)) (node (lf 17114816747) (lf 6272631653468280750094) (lf 17114816747) (lf 17114816747))) (node (node (lf 127005875314855) (lf 7822194189957278826520) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 9298086849239174463532) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 9298276022413756923988) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 7010510435711887654948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3252619) (lf 8707709972986590625834) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 819749693805658142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644899552838074382) (lf 138555109113976) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007367613317292) (lf 792710509358055432) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 122889) (lf 12214255651) (lf 127555966140476) (lf 122889)) (node (lf 31339772715033) (lf 954876376337989662) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 9298077849736501100602) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 8560027917512914272268) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 954876383787122766) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 9372080988917983051816) (lf 35738356244535) (lf 35738356244535)) (node (lf 106994141370981130044981282) (lf 9371873840927309676616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 7010528438015769264142) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727112224777) (lf 138548666662936) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747289221) (lf 9372080991117006307372) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915977) (lf 116010289037324) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162419) (lf 1062946280089419812) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001325701) (lf 3408255) (lf 12349472824) (lf 92919001325701)) (node (lf 1360147564766511142) (lf 13825064990) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 7584096335) (lf 9298023804341949300790) (lf 7584096335) (lf 7584096335)) (node (lf 9372026984762366017742) (lf 792724803009429512) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1243039678052057092) (lf 15033720928) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 136901614182553) (lf 1144050653250650142) (lf 136901614182553) (lf 136901614182553)) (node (lf 5973286937) (lf 9372026955618059157562) (lf 5973286937) (lf 5973286937)) (node (lf 9372063017957968363702) (lf 93467883945996) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960982613777399822) (lf 1144052854756982908) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309023) (lf 7600878308063751618604) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 9298086866831360507980) (lf 1876069) (lf 1876069)) (node (lf 1148555360443547838) (lf 7231952417295469838350) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 101716705222793) (lf 9371783742546483036184) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 116560715481146) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 1071979317867429924) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473729) (lf 127554355527716) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 1138821) (lf 3195205) (lf 6567806593440074252326) (lf 1138821)) (node (lf 8560081976655523119240) (lf 9150449835259330035736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4899512329) (lf 139650460008506) (lf 4899512329) (lf 4899512329)) (node (lf 7315742763) (lf 1071979318001647654) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812293645844612) (lf 89620398456856) (lf 12617908284) (lf 900812293645844612)) (node (lf 132504104607917) (lf 16912449566) (lf 132504104607917) (lf 132504104607917)) (node (lf 630857) (lf 7600977392753112088630) (lf 630857) (lf 630857)) (node (lf 1144045712696983758) (lf 6936741458422261956616) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295441557) (lf 16644333688) (lf 14295441557) (lf 14295441557)) (node (lf 9150449853405433495704) (lf 102265856147496) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 14564368537) (lf 7600959383852160712768) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 1044931879969292300) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15033958552) (lf 819738698689265688) (lf 15033958552) (lf 15033958552)) (node (lf 140200686117051) (lf 9371765739143089799212) (lf 140200686117051) (lf 140200686117051)) (node (lf 7315693637) (lf 9298167931624653324364) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 8707709957593427836942) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 101166210285606) (lf 2483101701)) (node (lf 1053944578863022218) (lf 7822347312344609701912) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1044953874296242312) (lf 138551887888456) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930637) (lf 130856045117550) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 94560953065502) (lf 7010609522600271380530) (lf 13624500363)) (node (lf 1499191) (lf 1080966172666970142) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 9150593966940080570422) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506990739632) (lf 101164197019656) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 7527109343968265453608) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056415) (lf 9150512907644345892928) (lf 2056415) (lf 2056415)) (node (lf 8523849851) (lf 9002893890470824935436) (lf 8523849851) (lf 8523849851))) (node (node (lf 125905692598437) (lf 7379454317788934766616) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421881) (lf 9371846803936382615596) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274567) (lf 9371954909019137376334) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 11812372500) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 6936777505910978658346) (lf 13221666949)) (node (lf 95119232770189) (lf 9372062965723380514840) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 131955623329876) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091565) (lf 14966833214) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 253967) (lf 13087637548) (lf 129754720993336) (lf 253967)) (node (lf 135802505322675) (lf 1008916274136809502) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 7600959380553625829434) (lf 581655) (lf 581655)) (node (lf 139104664576213) (lf 792714907673067532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119309428007061) (lf 927853678659469347) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559227) (lf 8855364989270316662824) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 7600977402648716738632) (lf 778319) (lf 778319)) (node (lf 2072701) (lf 90169483231246) (lf 2072701) (lf 2072701))) (node (node (lf 8486322021408760414342) (lf 9371720692151699734552) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 9298276029010826690656) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227941) (lf 7010528450110397169700) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3506553) (lf 8707908131370195288106) (lf 1122313)) (node (lf 8707709976289488437388) (lf 954857684640038942) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999912930287337614) (lf 7822257256844736544822) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211023) (lf 6124958618387998687240) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 13087752250) (lf 107764890763326) (lf 10134659219)) (node (lf 66524816023577) (lf 1008922871206674462) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023575) (lf 9298086856935755857978) (lf 2023575) (lf 2023575)) (node (lf 8523800691) (lf 7010510422517748121612) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269901) (lf 1135023665269669972) (lf 1269901) (lf 1269901)) (node (lf 35738356211743) (lf 112161729380396) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876131) (lf 8855446071655795523656) (lf 1876131) (lf 1876131)) (node (lf 139104597409980) (lf 801737500225060878) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 101716705222823) (lf 8264961083723387158552) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670170696942895236) (lf 113261912113206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388457) (lf 122607358820366) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424567) (lf 8560090981101837107236) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 828759099599945766) (lf 1138823)) (node (lf 1400875) (lf 7822320290746845429784) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 116561118134336) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 14161362986) (lf 16846266603) (lf 16846266603))) (node (node (lf 1006739467) (lf 10200834072) (lf 1098982774495150142) (lf 1006739467)) (node (lf 131954281685164) (lf 900819985864507422) (lf 131954281685164) (lf 131954281685164)) (node (lf 7584096329) (lf 9298077847537477845046) (lf 7584096329) (lf 7584096329)) (node (lf 7584211049) (lf 801737499822407688) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 16912449603) (lf 1237015) (lf 1237015)) (node (lf 34638710399019) (lf 113260972589096) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 9150485886046581620800) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554793) (lf 6936777489418304241676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 352291) (lf 918817891967811608) (lf 352291) (lf 352291)) (node (lf 1144019871287689398) (lf 7822257251347178405932) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15906709733) (lf 9372026965513663807564) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 8707908115977032499214) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 104464745218086) (lf 4630618117)) (node (lf 59926403964965) (lf 9371873814539030609944) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 123158993305676) (lf 13893214411) (lf 13893214411)) (node (lf 110016824881924623630630956) (lf 1826992) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5167751181) (lf 112161125400606) (lf 8560145031993947045938) (lf 5167751181)) (node (lf 93696104703966975552176150) (lf 900825483422728222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771093) (lf 9372062982216054931510) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 8781695088973470040072) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573011789929414664) (lf 1144019869408149568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7010609527555859234970) (lf 9150449844055423057960) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728667) (lf 8855392024062220468288) (lf 1728667) (lf 1728667)) (node (lf 8523833451) (lf 127552744914956) (lf 8523833451) (lf 8523833451))) (node (node (lf 1026913085091496068) (lf 9150341748868272947224) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575609) (lf 9150503889449974857772) (lf 12953575609) (lf 12953575609)) (node (lf 16577798375) (lf 9372062995410194464846) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 104463537258516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 97867943788586) (lf 1006706695)) (node (lf 97318390243469) (lf 837761893560287262) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 131956428636256) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 15839518828) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597698182) (lf 900814494413422636) (lf 8707718990081450033212) (lf 9597698182)) (node (lf 9076626847213796245654) (lf 1144024264971190302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827033) (lf 9150485882748046737466) (lf 1827033) (lf 1827033)) (node (lf 139104664461525) (lf 81373255860236) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119309428007049) (lf 1008918477656555596) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091067) (lf 8855446054063609479208) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 9298077857433082495048) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675347516) (lf 6936723447322287325198) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 22542605918217) (lf 109961363914776) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 9298167914032467279916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820872) (lf 9372081028500401651824) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162407) (lf 8781415881189735350308) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4899151881) (lf 3375485) (lf 129753781469226) (lf 4899151881)) (node (lf 4228210703) (lf 1135001672419213342) (lf 4228210703) (lf 4228210703)) (node (lf 5302231113) (lf 9297996782744185028662) (lf 5302231113) (lf 5302231113)) (node (lf 140203907735787) (lf 8559928836122088685576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 9003074065242245660740) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 1117015860944044062) (lf 136902151184567) (lf 136902151184567)) (node (lf 5973385289) (lf 9298113878533520130106) (lf 5973385289) (lf 5973385289)) (node (lf 16712130791) (lf 792727002301153292) (lf 16712130791) (lf 16712130791))) (node (node (lf 1548437) (lf 1080987068958376032) (lf 1548437) (lf 1548437)) (node (lf 69823350956063) (lf 131952938975276) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892515) (lf 9298276015816687157320) (lf 1892515) (lf 1892515)) (node (lf 14093884496544365527102) (lf 882802293517877262) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 128104447402121) (lf 7527109335172172431384) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 136351656640566) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803273) (lf 14966489108) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391803) (lf 8707709969688055742500) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1071953479478394918) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 9298059816646293913624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119310502109321) (lf 138551351017536) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 122608164405308) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 918841536568459288) (lf 13154779204) (lf 9597722763)) (node (lf 11289668611578869858322) (lf 1116992771199516702) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 696403) (lf 8855364996966898057270) (lf 696403) (lf 696403)) (node (lf 132507192107185) (lf 1062946278210371592) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080563207) (lf 837769597188259894) (lf 2080563207) (lf 2080563207)) (node (lf 105016045559987) (lf 136350717116456) (lf 105016045559987) (lf 105016045559987)) (node (lf 1007709) (lf 8265060184905422045248) (lf 1007709) (lf 1007709)) (node (lf 136905641238713) (lf 101164465455116) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1400995) (lf 1080947480969068568) (lf 1400995) (lf 1400995)) (node (lf 139650796044470) (lf 9371783753541599313964) (lf 139650796044470) (lf 139650796044470)) (node (lf 16443613413) (lf 8265096221399022469198) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 130851414065166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 129753513033766) (lf 9463472261)) (node (lf 33538124849165) (lf 9371900836136794882072) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 139651667968076) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 14161477688) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112711552835723) (lf 138549404860446) (lf 134152364916786) (lf 112711552835723)) (node (lf 101717107957911) (lf 1008911876090232862) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070630109332) (lf 7600923351756606799930) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846315699) (lf 134149546344456) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893333) (lf 1080973872671359048) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 8855337967672552390696) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126021966727823514) (lf 8855446067257749012544) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16980599019) (lf 6789068429939049660430) (lf 16980599019) (lf 16980599019))) (node (node (lf 6912663591) (lf 6862963498122637312024) (lf 6912663591) (lf 6912663591)) (node (lf 12953526449) (lf 8265069181109560524844) (lf 12953526449) (lf 12953526449)) (node (lf 16040911047) (lf 9150666041026793046100) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 134150351650836) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 101166478721066) (lf 11208302727)) (node (lf 130304007577741) (lf 1134999473395925022) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 136355548954736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8855504637150434525356) (lf 16376389748) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13825597574) (lf 1080958479508570156) (lf 107764756545596) (lf 13825597574)) (node (lf 35737953558569) (lf 1117004865827602462) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 8265060181606887161914) (lf 1728711) (lf 1728711)) (node (lf 1117027414004498644) (lf 6936714439023520940044) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 2080595979) (lf 1144026466477916236) (lf 2080595979) (lf 2080595979)) (node (lf 16980091053) (lf 9372026945722454507560) (lf 16980091053) (lf 16980091053)) (node (lf 15101313240) (lf 8855365006862502707272) (lf 15101313240) (lf 15101313240)) (node (lf 139105067245805) (lf 792727002435371022) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112241161) (lf 123155503644696) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 9372026947921477763116) (lf 125908377215173) (lf 125908377215173)) (node (lf 136905372803303) (lf 14161084424) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244331) (lf 846773497975242788) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001325703) (lf 3539325) (lf 1044936280431722552) (lf 92919001325703)) (node (lf 7449600039) (lf 12885426206) (lf 7449600039) (lf 7449600039)) (node (lf 6510207049) (lf 7822284278442500816950) (lf 6510207049) (lf 6510207049)) (node (lf 140203907735759) (lf 792723703497785352) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243006692703223812) (lf 14228414548) (lf 134156257230956) (lf 1243006692703223812)) (node (lf 106115288604825) (lf 1135039055815114782) (lf 106115288604825) (lf 106115288604825)) (node (lf 8120967257) (lf 9298167921729048674362) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 8560054939110678544396) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636696870935) (lf 1144037463741677664) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 6863008545114027376684) (lf 4228341791) (lf 4228341791)) (node (lf 1990851) (lf 8265069198701746569292) (lf 1990851) (lf 1990851)) (node (lf 140204578824383) (lf 1098975075632054286) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 101716168319113) (lf 8855274908481676066840) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893165191) (lf 109963645616186) (lf 13893165191) (lf 13893165191)) (node (lf 9150666052579048063176) (lf 122607359000612) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375425) (lf 104464611000356) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 8560090982201348735014) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 8855355973274968883224) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 972888033719779464) (lf 116561655005256) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9224444023324234301610) (lf 127557510234216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403045515) (lf 1080953530968047640) (lf 1071986465498316908) (lf 10403045515)) (node (lf 133603213631667) (lf 900822184887795742) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 8855392018564662329398) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587504) (lf 7010591485112017682440) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12282175639) (lf 1008913531129298998) (lf 12282175639) (lf 12282175639)) (node (lf 103916399648923) (lf 7084369471799921393704) (lf 103916399648923) (lf 103916399648923)) (node (lf 614427) (lf 9371864829330008408128) (lf 614427) (lf 614427)) (node (lf 9187586568371679461560) (lf 103363488743436) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88255274378863047984037892) (lf 92369177608216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 8265042159511796252716) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 9371900865823608832078) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 792724803814735892) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 1044931881982558250) (lf 10000375941)) (node (lf 97318390292645) (lf 9371954879332323426328) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 136353267253326) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091621) (lf 12617146428) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891447050372) (lf 837761900606865448) (lf 9002866893062316474424) (lf 918828891447050372)) (node (lf 101717107859607) (lf 1144019866924613662) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 9150449853951027707962) (lf 729111) (lf 729111)) (node (lf 68727597867109) (lf 8559928838321111941132) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268876937) (lf 1135017070347386952) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860077) (lf 8855355982071061905448) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241820749) (lf 9150666030031676768320) (lf 6241820749) (lf 6241820749)) (node (lf 17114816699) (lf 792723703900438542) (lf 17114816699) (lf 17114816699))) (node (node (lf 127005875298439) (lf 8264916047727113371672) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 9371873825534146887724) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 9372081013107238862932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490079) (lf 91270471270436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 103365502009386) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 837764092583575582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 139654620758136) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999))) (node (node (lf 106505) (lf 12215148598) (lf 8781713131959281877052) (lf 106505)) (node (lf 66524279136297) (lf 1008919572671741982) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023647) (lf 9371864826031473524794) (lf 2023647) (lf 2023647)) (node (lf 8121147507) (lf 8707601870102859120652) (lf 8121147507) (lf 8121147507))) (node (node (lf 1532059) (lf 1135020368882270286) (lf 1532059) (lf 1532059)) (node (lf 4362592315) (lf 100067101294636) (lf 4362592315) (lf 4362592315)) (node (lf 1892581) (lf 8855392028460266979400) (lf 1892581) (lf 1892581)) (node (lf 139105000128748) (lf 8560054940210190172174) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 57728185999369) (lf 139648178307096) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377182341) (lf 102266795671606) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915945) (lf 122607358803980) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277107) (lf 1071953479344177188) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110511187370117) (lf 3441023) (lf 855787295105073212) (lf 110511187370117)) (node (lf 1360147564766511118) (lf 14227767326) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 794703) (lf 9371810780636921724982) (lf 794703) (lf 794703)) (node (lf 1144046262788374758) (lf 8707610875103090622472) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268876947) (lf 15033172035) (lf 10268876947) (lf 10268876947)) (node (lf 864792845495894168) (lf 1144052852273938462) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 8120901657) (lf 9298276008120105762874) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 828759097855115276) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777367054) (lf 1144052856904466556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341879) (lf 7822239236948668891180) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 9371873843126332932172) (lf 7315726437) (lf 7315726437)) (node (lf 1148555359906676926) (lf 8560117990604973473806) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 128105521225897) (lf 7379562404179991855128) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259987013) (lf 123157785346106) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150666052579047833768) (lf 14161313828) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3506497) (lf 129753378816036) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p36538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec2bd5289893e1cec35c525f8f7e497c1d05287893612da942c3d109654a0e08c923aa5031ffc90d817ca4ff163c32a527d893612ca93dc831105d49e68928130a4ef044491d408b87e613a2044c089000a022a93ac73f0e660d62910c5e3244149ce16c83a2a38716b42c791c2a4e312fc2aa526b8dda154436186c90e6649aa937c7210b221b62936c72b067a1d42935c77b24d319bc339857aa4cf19943b7522d8a9248b2932c87b105148b62aa882910f61edc43c922ca48b1524922523189e6125c91847eb90061faa931d105073e4986417925f90621ffa919c50f0bde1c8240cd233103149763939105249e496e414925990f621e292bc73924ab19143b152538a921ba41b4876ca4a320a4882524f8a921ba41c0876ca49b13e42aa524b8eda21e4924c87b0fee0e7a923c36f0a96491629e9211246a21c425e887310561552921c10501fe007a920c3ef084948fe89c8750a47b21cc438523b8a960d840ac817aa47344e4882481b90ca206a91bc49709da12a489e9104a46b152439392110eda21c4919c87310f948c62548131245f206443987aca45b05ec264876ca4571cfc37692298aa20e1c3be5227903221cc3dc52258b5a1dea911c7510aaa44e689c8870a4431bb42a885d70af61cf4337877aa43f126c36691450af5487636186c90af5486e41887bea43320bc4188866a42f0e7c90ac7b7242721ec3fb52118e4e1d42907c5050e39067e01a819ea41b140c25a520b87a212d2904c2e709fe04ca903c09b22dd16f62de85bb09d1481630c867ea4071cfc37c877c90bb06542de885ca40315d42b48057038947fe43391fd90621eca8fdc58f0bf147e62c78656a3ef184c04d824b044902960528536a3eb001405f51f38a1e13a28f8c60f23a947be3098220a3db1a6c2c785b303d617e2427c199109d47ae3068264a3d316cc0f591aaa3cf016c274515989a2134c8ac51e58b5a19fa8f1c7a710a61f228f0c0a10445477e0a0810ca3bb066435882a2a3b7066435b82a29017209c40551d98f9e1f0a0d1c18b0345475e0cc8563054547562268536a3a7112c29b51d197ea0dec53b51cf8b5e15ea8e6c3ad052118be345862e90931a2c42451cb87e6007a8e4c0910161471e0cc8011054518be301862ea38b140c27451c38d2a17ea8e0c02d2297062c2c281a290bb018c0e34723808e452a38dc71b09a61c8a420c85d108146fe3068654a37b058c0b0801ea3771ddc33f47858f0a000a8dcc85d10950fa61e0844f07d1162e1dd858b094a0f3a87fc19321fd46de22485368fbb21ac3ee47b582661e463c887b4a36b14c422a48498c06169442441af832606ba424c62f0aba21244358834835f16540d751b38b3646c60c981aea35f0f041f451ad80c613a28d5c05d038946a60e081c3001e15a411351a78b3e06ae0c981aaa2e3064c8b8484f81d245e23c7c78f109d1f3e43587ce8cbb0244223865d042d46960c980490b4206ba8d1c6532343183c8cfc6110a6d46762bd801f037e15ec00f86fb2337048c168519987f2007a0d8c1930b3e1ac40d88009054546360f08193233206b42af8561231946660028007038a15a411151978c26088a14bc0e5052d1f7e0c9800703611e1e3c387dea32b057c1995193832606c28c8c3c1009216841f247a9878201242d083e68f171e2c3d4518f832616540d547d590d61f528c6c1c5001e088a8c5c4d505a146261e083e9003e461e2198454a30b00441f9810d0a2210928c1d13f02e94606058884d0f3b209c3ce517f8a0612da8bec79b22f7217440451798d620a928bbc091046a02c20d4c193035145d60c980490b4206b23e3c85d0f8d45ce30e80a7044945c62cf86b1054a00240d8516f8c32088a32ec6310faa21ac42446598cb2158432e516d90f61eda06bc5990ebd035606a800f01ad45ae35886d696072c0c8b58d4d08ea355a8b5c48d0902351a4d0c2e505b60b9c4d051698332056c0af82a49607124c243847b1af1172e58185cb1745459e2fb81f50b1e09928b2c15d22c7029c29b51618af619d432b515f899e133404f80a30a6d4576370870b22b70e8c43188650ff545662a6877b0a6211928abca79150a171c5414601802a00142ce83e68bff18042af85fea2ab153424d850109d144ce2a69132a263153c89851538c321a028a8c61b0445453e8a2867ca29b0cdc213c7430e8215ea210c42709a210828a5c3c1096216741f45149832616840d85147818e45028a2c6170c2a14da8a1c51102a145060658990a27f056c0ae801ea27b20ac89dc873103144e6439882a994b32943138ca8a26f14242ab44c38992130c3b651358a9e0fbc899c42f08cd44c61f7846aa25f1cfc3bf45578a9a155a896c42f08a144ae39f86b705491a1630c82268d071a142b48682a253152c27f811105ce05fc893c133224b1edc43d87aaa2471be41c951218a960564398817d223f1db488ec7bf1062220a198c21f0446057c30d861d0a6d0c8619080a504490cbe1988535065d446e2c885f6a23318e4325857aa22f18ec326857aa22b138c26991138102108a888c909120e15ea887c6cf11c6443646f857aa21713fc1708706a2130d9c88051078d1e1a3486c51058a8a13b429c8554a207276c60a82d917dd440608c817a8133026404e8536a1ff01140d850fd81d20a8a87dc18b033d) (ReplayFast.packedGroup 6 0x152c0bc417f8a9605fa3b7c5490edd1dae2a4876a8a8f15243b9445d8a8e11720d0c18b03411fc640187f08f1b20c43c6480f90da203a403c86d100d1f1643687c48f43215c3d044cb90ca132a410c86510c51fd643988208f3321cc3cc409590e60252305c87b0c15148e43d85228fdb21ec3f647d990f61f62216c7f508590fb63fa83ec904b1fd4422480d8fea20323cac8270f291e9e42987a6903f21ac40f478590d61e12411c86b10a11aae42d86aa90432164355460b908e182a2aec8390ab9207e41a855c902720ec2ae480f906e1572291c8230a451e6641285228997207c265478d9042132a216c81308590fb640783ec812b1e6404a40038f1a000a9b2c6e125c71cc40ac92e2a6c716a40dcc18d03714d8608c817b8a9605ea15bc017054903ae35880eb056e0a8a942c50325091dc62a48770a2171b9488551098a964422912c55124494c9e2899326a41b126c906458b8066162a8f0c19723c146ae0ca91aaa40f065c903535f8b3e45aa8bcc19922f14d762dc9152a2a3065c8a8512f8aa244ba895c19922551a160cb868487c30f041f043e787820f9a35cc49f0d710c860cb832081df128407741ad832606b20e3c195038d07260ca81c8843f065c10f41c5832a07120e1c195038507060ca81c08977126c25d44b5893612d225cc49b097110e61e2843887c70f041f143e587820f92233c54f08cd0fee1e183fa844f065c1134221832e0882112c1970449088e0cb822288d3153c23444658a9e1192235c54f08d511b62a7846c8f0715443c1477b8aa21dea3bfc5510efd0a960cc82a48547066415142a183320a8287ec19921f91df62a8877c8f0315443c0535b8e664bda9acc38925c14a263799288a3ef065c8fb51e9832a47a28b9c19722e5463611f918ca5571c7438d90050dd64aaa9abc5050d961c729aac3f109d14d4e008810ca6a313e43da9104a69f4cd497d83e4a69b10bc22a47b58f6a20ca946c11125194d2e28793498bde1c629a3d2cd0e0d4d1601b8082a687044c15852f989361b3c97c52258dee4892990c6cf0d8e49a2926c633259546e62a783ef09d120be3f787b89013129471547afa37220222e6c1b5205501ce2a2924d105e20b4418886510ce1ebc27f82e900e6173499045558a8a155216fc2df0dca1c1a165c2cb0ea14bbe08892eea68313fc17480730b9a04cc8ff870aa67f152c088817aa67b4a7c099533ba4260e8a99cc0f1250d4cde3fb83a0a66b1cdc39a857a90231fec4328810825b4a8409653318c7e4cc2999c7af10ca1fec1cf5321a64204ca998c6330af54b6e2a492daa65f11bc5d552db8e624b6a996c70b10be21e643d854910f21db2995c2d50e394ca6398854906ea1ba43b6522da45a12fc25e911ea64f1bc417a8720a64b13dc398837b24594c8e372870a896712cc94283d70cad4b662a592d8a6431324385531f8c1a4b2a98ec2e507454c6e2e485cd174112de28284b6a6331a5432b53178d962daa98ac7210b6213a2989c6ed0e391e2600188270f114a962a592a4a6230cbc0b1916f832e45ba987c11102614b1e24d92c6a61b01b409951018a960e0488052038aa2480a985c1df1cf14a462a5837d2201465e1f792908f47200c3d14135832e465a096c135097e04b2984c37f25e14c1e3f287f6a60b11fc5da44b7893612da981c4bf097a0ac2942c49b2509482e24d920aa60320cc97fc8010749215642b8854a5fb1354273871ca5f719143af52a78a6e1d7c95386450871401637785d70e313d2e8028f4b04e6405a97cc3d709654bde2a886ed0ef94bd61b683a2896f1b2c25b52f38fee0e8a978c1b505611f6e42b87daa5df1cac37092e2a42f152c90b48718e0e0b2e1658870a5db0d84088839f242a48ea940c54b018e4a041d052eba47a1fe2971c37b223f152488f52d389fe4b8a925d2d30e0d1efe2a4924a8f6f15141c180c70f6e05fc43d87bf105220c42aa88830a2e1db2974c42f0a6d4b9e080801ea5cb02ec0ba52bb8a8a14f439392ba8f6f1edc43c817b0a421db2971c13123fe1c1a165c87310c10b2616484e70595447e88f817aa5c31be4960c55125814b7e24b86c109514b7619e839ea4070e2c90152db8dc20d8c92552d982f64b5e90a83a2a5ab484c1d052d3a276218291ac6e12469488e2a284f70a7a488a8bfc49b22fd1fbe43987eea5a3125c1e484a68fcb21ec3f252cf90c21c1a3d9c54510be219c43d88310f6e1ecc0bf80dd02654b3692c885e903b21ec40e84caa5971bcc37b857aa4930d9c9249282a593148492752c78a0e12da962c6bb0e0d49263db833d249120064018800a587220440ac85710294b06399877ca57f01bc09952bd8a8a1b94398837525771db492d8554a4cf15241c19266a573127c29b52b78b6617ea95ac099003d4ace250849b02194ac639a8760a55f1bc438e52ad8e4e493a955c5e3254e15ea94ac34925294aa6037812ea54f18cc39b875ea4e31fdc3ff887b10621edc417927102f54a969268111106605ec3e0c8030f811f9e43287e6a54704c4950c82d253f21943d7529d8dde4a6e375857aa5331ce41a78760a42f485c0bd529790e621c43a952958e721d82949c7f70ffe21ec41887b7105e05ec28c8554a427484c43c52918cee1192947c11306e64a32932d2650f6d4a3627c854502b249e40bd528b8e7a)) (q (ReplayFast.packedGroup 6 0x4cf6374837f257521b6937942b10da44f65e38bc116fe2f243748381257521b6287926f16c650aca13913d17962f3c5e885ef0a8221b4a468b9124661c6c9e984e30d761ee489d84a7078e1072436cbcf0a820444a15886ca27b0444287942716c614e499e85ef10da5234919871b09c61aec20e83c7227921b62f7850f068e057c43692330e36136426f84e30dde1aec20e84250782167401e8067235e48bc0788175089e112c35385370512526c213486d8bde143c1d783b705f21a94353860d10da196ca4b8719200a138c375841d084a0f041ea857b2937004c04154978db21abc3588332a67b2f5c5ea925d170549be5b19427267a0e2493786ed0f022db4248847f174219dc5cd526f8dda0e243be873b0a1e49ba99ecb63284e4cf4a4b549989222e72a4bcb6d292b12445b254938cee1192a48cb8909222e42a46d48d16bd4cf6376942b267a29a45359233075e11fc3c0867714c94c16982948f8cee1e0299ecb5f0222143c91586ed291a48cc3908b930bea4f7458087bb00da0b7499e548d82220b5417c8b0100da04cc3d5916d27ba2d82a45d2652209509e5b18185284d522635d9294a90f44743b854778e6251daa42c82928e30464a38526f85de1be49379312a90729845bc8ba524ba2e9aa40c5ad251547fe03785c723fd51fe446888b0dda48ac4db93dd136a0e24a3ec2ef28f71df43c093130e421cf439d94798b5a16442bd547786f24ef2a3ac73b0db151ce4149471a2da51be1be944ca8db4a2c3bd546ba20a51a61b98159105245b49b05467a5c62e42a32d44f1791518e29b833528c318740538222a8bf1fa43f3921b28bb21fc880545b82b20dec398922ca8b301048c954578dc21c1aa2acbdb14da4f4c5ca545386f21db2a28c5e10bda15eaa27c6e10f6d5136063817ea897511c1aa94498e664c7e3b1859725824c7c3bf54478e660d543b054458b2e1b5aa21cb7116c22d7c41a8b74a883165ca1fc60d0af550f6409880b079550d60039434a8771cfc199543980da50c41748867286f47f40995435816a460aa19d105105a208438384c926a150c617485c90e1950be2fa8720a85b0e24945877ca7a705649e951f18862114c228816723e150aea1589bd09f22f02a15c4f309da26faa14c62716cd509e24a8b6ca84b068ca11c80d0f9950862f8871aa83f19ec33c857aa83b16641f2541b87f613a29e3c119278d50663958522a82f164488d88778ad61b4a3f8c7f110ed50560638f78a82710cc22b54118f8221a2a07d27b0aa9503635786d2a8171cfc3c1540987de1192a03d119266a1d7aa02c077023a4f82a01c6770ef5493631f924ca803010c1f153ff8a6611529fec04327f716741f353f98a2617c417e8720a7ef17c417e871aa6d74dac25453f587ce166422a53f387161e0a9f8c6ed0e414fbe39993ed8dda1dea9f5c29f0d714fa626884e502a14f9e3749366885b10b400153e58bd615ea9f1c6bb25314f8628982fd02a14f7e2d091aea30f191405a9186a7bb0dcc0ac9360a7b7183432b53d989c611b29ebc3d122414f5606488308f13492c25445c38f12170c40953d386f64cfa9e8c04307c948be91784a8a79f06f437d85bea79b00f404253cb8a061b341eb927ca7934b1494353bf82be0d3c39c93bea78f056499253c580a602129e1c73f0ef9022e02d808aa7834cd429b53bf8ec61d8429b85970c22195a9dec6650edd4eee393876aa773132438353b789c61c829dac03d006e11629d9c53108aa4ec6228804307cd4ebe218857aa75b14843b653ab813202fa964d16d24b244069649100a75314042ab53a78af64e9621a867108c94e8e063838302fe44743b653a1a49e4b3488551ffa70647fc991539f807202129cec0b527094e6e050916ea7334e0c8ff910aa72f0e049bc924ea72b4b2c3bd5393806e02fc0078084a7231cc49c7c6e10ed94ce635d9338a71b45142308438a6470b84991538b87de119a9c4d005266a1d829c3c3c926dd4e162198452a707044c1708132a7031b8495d480f901e20fa9bfc5970ca94df6218853690d7048c435537b8ee24de64419377a43605fa9bac50b0aad4dce8b688290aa94dc6393874ca6df14e4360913da20a44f4253475b8eb614da9b6d25b0aa94dae89d882b0aa94da637093678e4e1db2967c59d07c91b6e21784648dab1b6c2b186d4a46313cc3608541095248c489d84c9259d4c963988373223d4c268a28680a5df1ccc3bf52bd8df21df2201c403103948be917812ea33706ec8cd52938d76442a938c7850f4948de360910aa29301248a4521f8cee47be399877aa3534c843bd5189808e0f928c2c66506fe1dc28b3c72724cd45862c983e0a2430fbc20e510f807200f425a487b80b213a2439c3db24f921b62cb85990e32138c20e486b8242007a432c0472311218e362921e90b7459c2ff44b3893612ca42cc60d22c119762c3865c90af151494948538a8a49c2428c0052309211e363910e8663065c198484582b24bba41dc159264920e63749308906f14e491b483589ee4af2418c37b2241067e2c6819e904f06548f74803832e46a2317c57f0c5d1dce0cb91ee852f064414b417d8a9605f214cc19105310a6e0c8829a842f063c10b43cb87760f2a1e6c3bb07990f3e1dd83ce833b062c0ce44a9892e12a2253c497094d1db62a4876c82f3) (q (ReplayFast.packedGroup 6 0x4b043b186ad28894c9654081592649526627b9498a943191c12f549f822249e499f549d8a2e1552a4dc11902262662a4cc4f109fe28c2a4bc53f095116c62d885af09d1525629c84a89b6b28cc27c8db4914f16444535325950231545ff8c5117d6275c08886e1264952461159044a90f166c12d9192a90715441cb547f822604c2a39c28322a14d1e39393470ed9519e37086e51955519639f930d0efa1ad487e54558d6243f2a29c33322a20cbaa26c0070445510e39c8763066e50ce1258134a857146428b911ea84f086c2bd47eb8fd622123c4c4f10d8215043c453b382264b4a9d0c4a521cd4c7e1b3811910ae0e7a986c15f28754c161ec810b24194abe1a48982a4df44dc32293b324a948be322912ca2d7197c34f4b8181aa031c5c0502181aa0df40638f8c97bb0bbc378923297b719142284bd58d821c1a5e8c50f0bde10725e6c5b303912f161c18665290e4cfa5c7c73306920e1c98f929494db48f43dc4a69853e1b62533c0070109271e17792ae938748f43a849bf901a000a4dec6650ee126de050801e93070e141dc48a78b1e1d9a1a1cb63030a0d0a436c72727410d0ea138b63068650ac4369359114e260c4df8a6917a22f3408886e117aa519a4c1d35914ce26f44c189c7138614e441d8bd5136d299e9ac8a6d14ce2f245e2811117aa4d945c74a6da6b22f545ed8a6d14e2297c3708731220a20a492c945297b72f6ca45811126b2513ca2a4bdba9164d645cb8bd982b20ddc99f4bd586aa057c39c8385178f4a643b183330b2e45aa453c8a716d92f064148b91a2da26d6063817c914f21b45b782ef0de248cca4a486da856229c5b6886d137a260c4da8b85138d21b65b5886d172214e4a214bbd85d24c325c8cb9114da29748829299105a1aec410910a97231ce40af83551722495494c9105105245b45de83330d6222a25dec35b101d2ee604d822297232f5c5c18b85a20a26ee964882890db21b452d48db8fca1eaa436c8db072e236c4dd81110a720d5443685350e6a2e1435d875717220ee41448b0100da48bc078817516be2dd41c181b505ba3a7c8108ba580ae4d125c8c3b70e2e1a9a5c2c7670c8a2e145c883b917271a6c38d4b91876e122c24886a50bde2e625c2c7670c7e1914245847f11a2234c42c8ba890db0d544364a6f891612445cc49bb822214e424b854517ae2e0c5c986e90e620e049e981590f721eec90d87990996220c21483eb0a8e11fc32f84651771236e5b792990d860d5439c876302be495431988a9066e088c0038017013604340ba48a9a1fa0a8c0ba8017001202fa453cb6d06aa1ccc436c48b16de49545b3480f822251323fad44706aa1ccc3b185970aa2057c1c3912f066a4b04306819709b24b2c21fc3c50a6d0d0ea15942710da10fc4d98343179e29a45e88bcd0fe70444384c6e1085b1c9c9d143438a8a0d0c5338a6f114e22a45368a71092e14e4360936f0dc21c9c8829223257620a4415882d24b244ec91e88210ed612a43a687070e06161c30182e902521694384881d14be0ffc18685d30fea203a1a1c111068651945e2434382220d0c5ee944f17b10d0e29c8497022215148828829105620b48b6913b247a20843f986c126de12a407a80f30e1210b49b28342885b0eec8b688db085a2e5a384c30b16ea0d0e3709211103a1c1c381834305d2160c2d387088fe70444a468bda8e130ffc2e988410fe510fe4368b632856509c38483890df210fc4e0898324061e044db8677170a26ea21fc6f916c60e2421f8bcb14d2480c3c08b910cee2edc5c2c0d501922e061bb8f8c887f1be41c4843f260a2f0a21fc6f9071210fc5ea87810cee11fc5de443f8df20e245b7877d0f021c9433b843f0d82488c19c8b79160201b4174943296f30bac302c289077110fe23f8bba885b056439581790a461d3406180c9018a181421f842c8e131c244de89bf130626d43d6c11928e64412384c70914d2299c5378a6d227a2972384d42b0a9604445c28b7917822f3c5c08b9f179a125c2a082e10dca01bc36081330f561eb48fe881d2276219c25383ff0e112de65c2942b293249bc5e38b7909222e925bcc111292212445d1948316f12f1e2a8834702be0e1c39f912f0efa0cd433784d922c6088a5c2d42b16da2e145e38b7f178614f4a3f8b8f176351a42aa4b858aa249bca3f8b85091611fc5d88bbd171b10bc8cb4b85822211fc5c28b01051217cc3528677171a2eec5be948386e60b843d99236970b01b49a882e905ba2e12a3fc34702be0e1c39f912f0efa0cd4199866f0de6088c00b82a2a4df2f545c18bd3227b48dc4e2d219220921b65b1942710da26f44df89c51382260c89e89c724ba26d417786f1246649ba89ed22b136e0564395913d28fe143c937c491137144f62a885390a8a125c3dc87990852124423f89b9232e26ea436ca5b284e50ac937886d227a2d8ca4b8bc717822f245e1853d2906516c5c7549796c6509ca15926f10da44f45b6853916de520ca4b849128b62e22a41c2ef068e0e141dc8289160202240369483292f12445d3548387063aaa89eca5b227a2db4248948290db49bc5b1942710da0bbc378923317862f2c53586f105de14e4a4b923317ae516c5c954978de20bbc2878347070a1c8491983b90bea0a32a46c383289921b6937942b10da29a45378a5d14e2) (ReplayFast.packedGroup 6 0x19a6372811910521f940c6882d253e45b427b8545094619a207ec0fd030a025446e8491184d26ee414882d22da4a7c33448dd81fa0b542008185012a4f5c1d382f713ba237462c8289171e31842f982af103e30d42388c4091bb123c61382af091230d207ec0fd11ba061404a93d7074e26ec5c78c37030a02549eb83a7171e100416a82af176312446144b8f82321b9427b83812856238a4ddc3a702324f5c3728185012a13dc17b82d513be0e044dd942b0aa923761d38185012a4f5c27b82f70a76237447189de93771b94414882d24b2208499487072912272a471c9bb0aa923760c280950a764f5c27b8555030a025420083a702324f5c37284f70a8a128c16a883d905220b48b687e5253e0634334d4f502660df402740fd874e04640c2809527ae13dc200883d0a7623742aa86691059013e012933f02fe146c0ab8155009e132c07e83bd24e123760c280950a760e9c9eb84f705ee22444498b8f1762272a41ec401074e4f5c0c2809505ee0b5441e8891112627445c795011396276437284f727ba123c3dd89cf10424b14942483d874e04649eb8185012a13dc20086690f7620b42aa8519252119a616a88212416442c26986bb299512e63b191a90ec10e9e9eb8185012a100417b82eb03962724a7c8be3074e4ecc5f243a797c6140ca6788e111ba13dc16a853b074e2fc42aa8829105a4964410929f29ea04cc03383af09722fcc37087270e0e1c2c3b586bf0d7a17042d284890ba6490441e866917cd12e6078853b09ee15544168821105245b45f1850311be238ca818bdf0e7e44bc3be86dd0de61c1c35d84b907ae49a4a83550382b20ddc0bd43a78a76140c46f88e305aa4be4a828bf30e66540c1d387610ec646a4a83550391be238ca81950789122fb2a82c4f70dc2516c2aa8bdf105a4a5441092c4aa071ccc960877f0cde4b2aa80c73325f6495499083a70efd53e60c2849101294ece46f88e329f14ce629e853b1869482e410929f26710abe281928524161aec07893b2831b06340c882aea85354043149428aa0330d4a7fc62b16e553f637094fb87064aea9ebc185012a0be49eb8400a9f34c1428183d124164e74081801f00f60fcc20f53d789161254248847f1866315c6128c3f0be6140c9eb54f78332065c19788e4a9eb13fc09851ff89fe47fa99cc4ff22164ce409853b38dca4ecaa78c5970da551be88b8762a7931b4c2ce84b488571b9427f93dd02b21eec93c882101e24f22056d335281902561d794f105ee275c1758beb02260be462886e509fe23fc47d840109460b541d98a81018e51bc3dc87bb253e1f9c0988133055a03c4072806f00d601a414a8c2101fa140c90587a5185e1e140568157085602541078215065e2ffaa79c503241553c617594ef97d60df454054ed8a061092a75c0ef003d53a6a1181a0807f00fc02184b4a3531ccc92691a8a9cf4b2c3c054878082521a200c185080231141758beb05f2314441a8c530daa0ebc54086c106fa43b25c6c72b0ea1271604b80d28803271441a82f905d613e42008bef18ba2e3462f86e925760bac17c837f17dd440633b842f0d4a11942ed85e709c651b25c6c55108020be424a8491091611fc62b8c2518662e3461f481f8cee1a92200c4950801189627c85548803100431246698cd2207a312c835189614f44e284f90aaa20a48b682eb17d2044ca378a7e8803271427c82eb05aa072c29c9105105620b489d923d1042100436092370e0e129c254870d11ba238436f86e301ea10142c185d3107a20fc40f88070e520f2c312874c880344144168821105249648b68497138a13e42a2883505d60b545f886e502264c8c40e840109a62a1c9ee9101180a3184914c73f245110061f585c129ce100461354e7884a019c9a854e38ba6528e41287cc938b0be441a818505ee0bac16a89db13ae27544e489dd29321b9436089c50e0d4c96238848313a6273c33b8bc78be61a9241ac2f7030a0be441a82eb1392275c5e389cb130a51ac4ea4835830a0be417b82eb106a2f1c5ff83af29464c9241ac2f905d620d45f78c49178e300ca358a84a917522c9b0483585f20bac41a8be929c61aec53f910b10be45b45e393dd17f9538e41a8a7f106a0bac5f482f902262f1ca238bfd26ca313241ac2f905d614e4a7186bb106a2f1ca238bdf14e620ec5f94835a9c61aec17c944729ce14e441a9105105245b492c9101178e29d2a73cbc7180e51ac54454e3a9c6271488554e594f611c453e54e38a720be41758bc717be29cc41d815917e6528c1ad948b267d53862b886d6a9bf1ba495d536b8a724daaa6ed42307952f1e1a383af02be1ce45e354db8ca21d8aa6cc6bb25a5535e3238762a9ab0464a3754d38a621dfaa68c1610545533e089811114e5533627884fb141d532e39994caa2d718848b5524b8d82492aa65c761074e4b02a64c6270e561d4aa63c067083d492e92584a6a98b15c432b54c3a4361fa2a60c15906e649e608c927926c152fe1b8821120c552f639e8782a977087ca5854b98f8e1e6aa5bc62d0ea552d63608c44a9670dd41c08a74a96352c4a59903b046e3bbaa59c22b045a3c02a58cfd71da608c47e054af845608bc84154ad914e17dc2b586d6a6a700149a954ab808a52a62cf9192a94f0e0c1bc8a8aa94b001c00b810ca9470d54a22d4470e66)))) (q (q (ReplayFast.packedGroup 6 0x380ca898dd29bab070c0e085b300ae3752a8ac0570381544e02b950f8b660712a85c52729ad2d2e2a7855116952d5e2a7855116ae19ac5a34b4b8cce2d2a526ca4d14b20df45924a4d87060dfc52653c78dd24f1aa81c53d28b5538e1b7836906c62a2a5a5c6651695533e2a88394a89713d44715445838a00542bd5399837e0b3a98dc53928b50dd61c0837515394c661b98cc2a623158411352c183d2015c2dc81c4a22b15441c950af8aa20db41b5835f155942b602881b88d07153c2a88682a15316942e950a78c7a15ea823c619208d41760508684a09b11fc24a8b46a0970d6c19a50478b721a1a80fc5b92355406e80d8e12a03b144c390501b9c42076c6fb500786f20e0c52f4fef804e43ea7f3c06300ba119a7f2c613048a47827f1c5a50b0a538c7e6c02d21f53f0e335876e9f773eec6a684771af112262448fc288e711cc23c8d4a9f8711f42478d469f7711c42418d569e3b18343294f118a0a1b2c93e4f0f8cea0fd42324ed5885e19041ed845091af10642c9803d07cd23562c785970e3121262bf8848919f02f40ba48c99e023f5c11d9082917f0884113809b04cd22f601e859308320f92445c6130b36092432b48478b92171c59a4835850e19fa0c4c1070969035e1aa935b01ae51120b5c22704b9035e2a880d728960f1496084d90e6614dc1e084d32621035e06b83550e6606640c9819702d6062441a8ed5117d20d60058019017e113c3b1418983120d5496086f726b60a0c143950f117906261aa935b26b2544a0b5c35525821bdc399877f26b6211c0b591fb0ec505ae423819706aa06641978575032606242b380d725821bdc399877f26b6072c41a816b1daa232c4458fe5215a429c78880350b1a067c3e5880b1192234422393192099232621d925507960ff42fb416b801600640b580be917f066406b90b311170d540cb8199065e232c9ac83711191211e0cb835503320cbc0c980d7117a211c41a888b1fce42a4857904b04560c3c4654835832e064c1aa92c109a60a0c12e83b9106a05b425a48478aea00641aa92c109b2134c399877f0aa2495433b88470872540a445c5750ace0d54399888b0cae1d8a445c8bd032e064c0cc80d706aa4b0427184d30e664d6c9ac87610d7605ac76a88d91192235c2e388cf226e108c88a88d500ce222c27b9398917b0d5406b81970332064c0ca88bd1e1e3f0c7f282691f7522f60cb835503320cbc9ac88bd117e0dc40cc80d721653c3e7878197032a06640e89007203a406c18794f69e1f065c0cc8195203e42bc134904a9cfb16642ce87669cef39dc0ee81d11cf93be677c90869cef533c73b4ef99fc208dc7864ef18c961d8a2e5cb012636172c5e94ed59daa3be482382371de13be6115822d1e1d3b567e18fe304623b52779cef31fa23bf411b905e9de73bcc118822b1dc53bcea8a8ff09daf3be478e8ef3045e3b5a78ec2352a153be678e8fef045a417276fcedf046208dc7e64edf9df208ac76f50b183a20672826d0b1061e4132a92c0d500c9548e86e906b04563ff28fdc69523f5548604f80ceaa3f1ccc3b1551daa3a547c83082311e41547e119823d1de954768679059046a3c62a8dc13f0105546600980152595545e81e8fd9045641faa86cfd9211608e483f502d8b3606b2764c031006a00b476443118622418a423c355051220d41dc40d78e661dfc1aa87630c1a1d849ad944501ae4b0437b84d909a64d642a8950d2896211c46294f71156191c1b9902d2a270ee4a88c1812a0d40b64818907032a0a0c8fd88bb036a1724816550d878a0f04a81c5372623059425a40d7a5821ccc3bf83552a2608a426c829526221d8c269935b288a035ca81860d27ae54440b595172a1a417c399877f06aa1d8c3068197044a006ca25551784520c341889517046e53e477a5517845253e47e3551384520a549889512aa2b3c7c116905eaa270d54a7b88e7289505ae1aa87330ec64d6ca2292c109b2134c2a8844f23aa05ac25a55118c1a08a42a886570d2e53e49d594b0aa1f229c2fc550d84520c4c78c8235045a433ca818feaaa1708ec7e2550988020c12988c3550e661dfc9888332aa0f013c182550586e64242a81c60d0b364f5c8c940d78d9e035c93e550184222ffaa7cc6190441533e0eb8fb8a99707cc0d454898b3643faa15c59b03554f5e005800d25950bde2458495143d025627b8554809f0bdc04a804f13094ece8d48762a64b03c4a79529186aa1d9a938c77f0f021bdc94549bb8be6490204ac04f05d629cc02782f9150a061404a804f08020b542488a79055e244e2458a7a8cd3011425d43a7808a012425a40fd8ac21a02027c185012a151420084a305aa4f5c27b83a70dca046407e853d009e19a45c78555122626ea334c04f030a02549eb83a705ee06365c789de809f19a417b804f13b2061404a80fd0a7a4f5c1d386e509ee100416a8555091e20b44e788210e0e1aec942848913a1013e20084a3030a02542a293d709ee0e9c372811905aa03f429e8555105a4a7c099882922da1f940c694f5009e0d6c33493dd2416134c281877d0e7e20f6600848f17ed19a60c2809501fa14f49eb83a70802128c17b82d5051219a441e5101819a05fa41ec83d264a274241ec1190dca13dc2a2883d0aa919a627b91010cd21552880c8911126440446ec47f13a5) (ReplayFast.packedGroup 6 0x58660888bff26ca31525e7c6e12b891fbe1a8833906aa0d1c5e78dcb19ee1cc40ac837b271e21f43f795d0a41b48345f556178a9e0fbc8e25615890e3082aedcc55108a2ffa906d20d2bb61fca9e4d3c9250d576e1c486f90f0219dcaed561386ee434aaedcc3b08f63082906d61317fe211462a87470dfe0e24b0a850322fe48341eb95752bb558563a386ff0daa52d41bb90ecac27480c3f9c7f318a9584608893a28fe345fc90683d70fe1583e0dd801eac1b124453c53958a7652142aa481f833e207c29884350bca4e52b05c387225d58262418a78ac0f0d545bc560588fe30e2642c06f1909576e9ac95db0da5580e3608bfcac030e0c9b455ff97b2301aaedc6f50af215aca1647f1868e057c1c281752bb61ce43f855fd870a057c1a392990e721d8c199863f053e1b5aafdc287077157e65ec8bdeabef0e241dc431584220c52af8c72b2be157d631b857aa317134c8c5553b8aa20e1c39f912f2bca14dc337867708711fc6a9d8762862b1fc418a55f386f64e42af8c33f296d4dc6360862d26e14b1616a92c4abdf14c43bd55ed8cee1ccc3bd924d0ec557ae1c383b8abd3140c90555e78b3e1b4aa5ecf1d297a194aaf2c5510e7e458c19a55e38c5a1d3aaf0c6c1188d577e0888bbcabbb015c0e455dba81a1b4c14f8332abb3464425d55d78a0e5322aeac1591369574e12b80beaba3084418a44b38a0612caae7c521136957362458c4eab9727641708becab934c3c950d2a10c49571e17389ceab8b044497154e386ce0d846384a9ba9c62a6c55655c382b20cf494055c1867a4bb2adfc36d26764da2adec6e10cca54ce1b69532ab7710dc04580cea5d74bac1d055b9800a001c06752d7818e0dac96b817ea60f0e8c98382acab6345b492c95b0ab6f04441738878a4f30dbc90b85210f7d493e089813124f21eac2909259249d56d60ac836125b156ce081810b003d21e6370836f07464b643fb852110f156c61b795afa71e148499f55ad86c64cecac755ab867a0cec5b955a9a2da49640be8521271d1c2e27f82e70e15569e0ac83610676562aad2c5db0bce4a2aad1cfdd295e41027c3cc170d82303a7a1cf871e8608ac7b055a187861274274559f8312141c96794c8ab3b046c077559b8a5e44fc274856f07f5566675590e903ba3fda868c199032a0b3a866c4d9093e0a941674fab9f56433425290d0ab2f432c7d484a52185553e1f98064aa370dbc1b18a7495370d8454d4787884a107c2c991ae8e1b014c01b80868abb1e1c2ae47058e0a12f4386541982b25062a70c8b71172007aa64c107250d4a9e29b83c508724a9c2b094e0a9671be437982a295370d741b18a9aa88b0654a2254a78a8653225dec4ff17794e1e27a9386a86313fca18539782324e5a940c36b25012d5e309954e86eb0da41ba4b4b96962d5a7ddc4891f7511ce23e8472a70700e4a8d51858dd24612858c585216136d6a4c8db4a6df52cca53532389da4dba355c4ff2645126627f938287db126435543bd877a0fb2ac1c5512b0556563939252ab2707a45d251fb8b5a47eaa65c03b2995533627f94cca32f028410f419f8aa2465a0c5c18b033d209e12288268d6b1ad42b8856b0d021adc3c155918a0212d297cc50325f1563e3988363271d5636393836f2459562e92f817cab131bdc379928b24d21dfa8e2c49b2389561e29b938d81464e32438c6e110e24842ac2c05908220feaabac3c10aee1594aba5583893a0f0c28986ed09d1560619e94c8aaff23e43608910aafb141493e543b868e057c1c3943aaaf721f491e874caaf3140493e5577878215dc2b285072aeb1b4c93e55738a9e557a888c5650aee15cc2b69110aae319fc236556f83e606b2ab6c0cf08d955ae29a8762aad30decab3c76d2acb13240bd419b83363b5c11c8ede86530ca429b55638a220f041e185f3222555862a8849d0786554637c9550aabf0f1424e955d82be1ce429b4bdb87820f145ed41898a0e0622aadc3c1078a191422b5559878a0f0ca494e779cee3a547ed81cf20252f461e083c317a1555e0fa8de0aaab141425a55538a2612741e186f12aa3047c274554f848a195aaa6d193050646c2aa5c2e729e9552678e86530c1e1deaaa3c6cb25314f962ef93e4a8f716b430a857a8eab142c376947a8e9f1d3c28b875488570dcc170842aaa8b153c2a69545176e11ec5cf554588fe12445cd55438a2e148495254339bee54b404d94331c4937de70b8df70456382a712ce171bee08e471243e9808616641f44e119c2208ac721554186ee29c2a9fc0cb15c554f67278e4304723802a9dd537066954e60cc8197066d54de04d9432aa6b15a411155338746484c3b8502d8a76516a706ce431c2208cc7274dfb808240b23cac795034137ce04d821e9bc3165402081ac9bb737cc6ed822f1bc137ce116823b1c1937666ec8df3046a37eaa98c5b303851aa6354829aaa5f0e54199552d9bbe37dc11b8e16aa57056499f55298b2a07ec01d81ac9c6707bc719552786c62a823cac7950f954c662b48656a15f1a6c1494e35a6322afa709c37b18c5380e7098df7039a380a719c5b300ae071a6fcd0af23a2154455f8377198537560e58e331bf207340ed81d91ba9381e2dc81c29bfb381c71a81cd1bf9381602e81c08c07180c3184dd59baa38126e9cdf71c2607340ec81cb2036)) (q (ReplayFast.packedGroup 6 0x369c25f96f52dfa21e462a56f589e212fc6228c55020e5b5c58982e510f1369e6d39497891a313a6d3d6930a22587ca4b94672d365bd404085f32482369cb7e87069b4f217c8b696ff1956369c880c11922015bfe410885f254e56a40648c94adfb0b6c5f556f5adea5be617282db16415bd6b4d946722b5525eb4996f9020e3114b4996f901e21444b0f9497102e3154b7a836f010217ccad492412df7032461d56f9ac3e5a4cb6b96f4adef091cb1056f598aa2c4c370836f05ca456ab79c22927555bc606383832b515bbe28381072b3e00fcb6056ed8a0e567cb75d10f02a15ba61a58174adcf1be41c5940aadcb16641f056e3823e0bc40a856e1a40e0cd2b6fc35723515b7639996db871a1df2b6ccc450d82314ab6bc11f01020bc48a156c182be0d3c0ba561fac3e3042a5bc543068252dab49d61f2d825a4ab6ac5190a2e05f4b69d11d271d5b461b780c7074656a43fb56cf8b921c128add15b0e0d5b0689b96c0ad9b187421c56cb884e14dab5fc6c10a865afcb62887d2276110425340c5818a1e12b64c2db2d8f046496b56c586de4da2b61c82127715b06b568487139d5afe1b7957aad7b20041d056bb8abe1a02b5cc501250d5786af08c58a3970f0c8e555e38682578ab5bd29f0ff60e923a7c6210e9d5ad61708be0ad671b8460c568fa66a5a3ab56d6a52d595ac63709278ad5f1aecb2556ada26e121c60456ab85ce0444ada56a98ff60e8ab34c2e709fe1b841b79668ad4f02cc43556a585ce5a52b51c6772d4345642ab569f8df21dea350c5f30d415a7619f8bf499871c9c3958cc2a2c7458c19845f78dca0b6c38345c58b1e17da2e1c5c50b855a6e1b7836719555a663608750a52f1fe429092968f071bdc3c156978a6605d2b4ac11125ad4ece39c834f27664a62b49d61f030d56be8b692592b5d5a46367863f0ec95a3e3b187610d8e445ab46c6852cb2057429b568b8a6a05d2b44c0412be121de2af8876acaf21acb2b568785ce5702b42c5650aee1b4ab41c5bd038d58de2af9636ad03159c2b785f6acff15942b685f6acfb3184b3dc6c1189955c62b683c30ae60f14ab851f5812e47d4067561f8302587ab3cc0972cdd59de1be8caaaceb0e0c62a5673848a1962b38c24f299559be02980ce935701c44d553df80924f7ab36ce7d07c159ae02291b096af165c5ab537b8706031c332937aacd31c1c42f916d24b24eb499f56678ac2158c3a25665808605d2b31c0e90549598637d86f5222d597e0e081c300c216f2b2ec1c500c20b32b2dc3af01ad59660538226acaf0fcc8e254c58ac65312b2ad1730a6d2d2e5a58e52aca7184c11256518326065c12e564f8782557c26784b4ac9b59341bd83731955593667c838118d1592e885941127b9592626984d5059d591e0638f6cac7f58fc2cc85370e86194ab22c4ff022250e2b21c4f125bd59060af873f066958fe2cc86110ca558f639f83352bca0cc2b1dc485184158e639d8536ac6f15a43295635808a0432b07c4d509a60b3c868960eac670fcc03d8422ac6315842b886d28d5f1abc3a28561281958be0298082aaf71c9cabd562d87124af2b15c2510cb1423e1418b4d969a275a090c2c905a2048415247ef8fde423aaeec2052bba0832b14c2432c41587e0c2961eac4f0b1c16284e8ac4b1be43c0557baaf64da2b11c2570cb1587e2468314abb7133c29b54f5abb6275aa60c6b12bcd51962cb8599097550662b185710ca54b4e2a59418a49f122c54047f38a0626ea18ac48b13ae573418a87f32982046437280f109fe0b849699465249e53d2a32c2a728c953d6b0f8dcaa8cb0d1c1c39464a5a71fcc17084ff2b9a0c54a6080f125a6493cb1152d385c2046437294f525a61eac35d916d288e4f7467b562385c2046467c93dd224a53d2a9dc59b232553064eb80f108765304b11815f068e0b8427f94b5093654ec62a924f8702493ab11c6e505c2046496954c181e20b8427f94c117fd1fce24587f2ac43026c05f561da406277a816d02d139557fe10c8334abb34d945ef545d905245b4aff47f393ae573421d95d9068e057ca2e95cd062a57643f98c552c3a2faab0fd3e325a55876078961d05aa0ba46298b1305124abab0ec11109fe04c4b0dc7ab2bfb45b4a4655d9abb25864629935917d557c62cf91b0abb3576c5f587ef07121be40638f8d0f0219dc06a502187060ddc67c4b4d85d22c4a3f7c37717fd0c562458a810fde122cae69021062916ae8bf95d88abb2ef45a6429b855a0ac414d85ab0ab940864eb95f1070e582c33b9020abe357c462a92a71042442c35d929918a557c60af834708761fcca2ed22909b254ea953c7bb28b9207e33b881e9c731eec94f8bbc862b275c5ff83152be238e45e78c5318aa46a6323951e9c730b84af882a708761bfc48088fd18a6541c5b68e371c722f3c62a80af288e1cccaf68f170ec602640b391a9254d0c565ff82e1054e1bfca838315050e41f218ac747062a0cfc5b655f186720d541a8831593ae57f46298bff0a860d6c0ac872b16da0c54af855fd85c22ffc15386ff06e6541c86047ef89161fbc5405341a9963fc23f7c48b0fde275a906c6e11703031c41847ef891657349068beb0fde0e249ac86f924061e0467b87f18cee2e023f7c1110dfe1fbcb0c838518a63154afe86e116f21fc458993411841) (q (ReplayFast.packedGroup 6 0x170c3814d758aa606043d98495062a33623d9c4950f653196a6a8c64990f02f432782670b42115a3d9c7b3030211fc2488c0109ee321c217894922da20a4b6891051ada5e146dc4c8782b236ac5148c6b86ee4a925e3c829174345b44a44b45885e50224a6c94929aa31aa4a4c3772ba91ece24a873306aa1d8c32880d70ee60d6ca2386bb26b2060427b847f09222534217894913ee31ac088910b05c21eca4a4c73306aa1d8c32880d707620ebc1ad94470d764d640c095d522da20a488289d92c962524bc28c9e929b28a4671964b192d252e21786512df9251e3de87db0f7244ec2a7913507de251c25384a9078e02d40b391d52cde133420f494999022e8417082112071251e2179785281233b41a1865f2f052166322842f225a3c3c22a817124aa39f499a43bd8a9e557c1aa87390ec618cc31f864702be54e492a92990222122c2488d51106a14ac42c8947168a2ef43d5916d0779251e1448bc690b3153c0af953910b2458c3588336906b153c78792b8877b057c0639163209605fa10acd5d29e6367a079c2150e6e14c41aa848b092235fc512895912ae354478780f328124cd45d9863f114e20d4353421586aa49543b18647091612445128bb31aa203ce063811102b205e43dd87bd253e1f6c5de8b45051217cc352865f06ee5e0a035c0d70e661d8c8d4877319aa01aca0140038916035c39992550ec64d6403594030ef6286c6438947129625344a4865f2642031c0018d7480d718cc31f91a90e66154426c84e30ef24f5ca8c93ab00d6493400d83c52ada2532035c19329622342034d7151811000e088815902f21ef43ed87bb0fce4a7c1bb8497092213dc2a586e505c21264265928f056201a403580f3036e09fc1de821500053b5676a96caaf1f10bc787854f07de4e9495c864107a644b295cc57b084e4ae2bc6c6f907121e02a47c6f90712523abc5c677103e067c1d894d2af1311fc2488db11ae65e1e217978587a253cc0b68452af07084413f5781a926138ca0185310cee11a4a498f0f033e55643c0805f0762033c35186a500321904ad285fca92710bca49577f885e067abbed2992abe54e48d487632ef618fc2b5849f0d62458c8a6577b8ec61d8431f86d68953129c25483c701e25a5eb4b8452aef3136c08e92b4aeef0fd42745289a51249a2bbac73126595dce3999254ab1356243be51af8b3246babb8c15f2a715dbe6a08bcf19795db64e682e91611446e0d491a5021612ea2e2d2250b8a446c3af53f38df24fcabb5cc0118b64c6c623572d86760e82433c85f2e5a219aa4fc483186d4a86a4f930f0a324a82bb4c33b180d5d9e25a92cf250d2cf643c8b3ca81f503c3ff532d8dc24cb2bb2c0450351478e8f181a2aec70b94173899eaebf13dcbaf576182320d9c0bf404b8a220424025575f8fee1ffcb96d25924f65cb2baec199032a0b4abadc879185d5d6616d8be2a9c70dbca71575786c20dbc6694a0b90f2282abaad16d24755d4e0dd954eaea3030489a574f8332065c197574d9cfa46baba5c0452be15d265fe94f317f14bee39992faad675acc381574780ba071a978c11906fa4bc2ba2c5990ca95d0e1bb8cc0ae830e0c689573f86e64a92b9ec5690ca93336666848f08ee338a666ccc708fa3332b9dd2cb09d120669b488192e2d5ce618a8c30ae6f15d432a57358a6644fc1ee8452ae6704448938178ae630cfc3a951e780be479a952c53d2549572629e95c8a6cb32d49b28d1e97ab13c45ea572f822204644f5572da93a4e3a9fad3f508a542c685891d926c54b661b3811925b15cae19d9280ae531504360926cae4f13dcb6887e19066200414bc2db06ce0e8a07cc29701ca1f843c580f901ee00cc99152098f564822b92c4f72da220cc4008361067a0e82b91c219066d5c861a083a0ae3f03040be571d8b1a068aad3c0c92b4d5c6e04c843887b30174067404b87b2443c01f83a70095497e92f817aab6313dc1b786e1022256c4aa1970390525c0c88f571989ee5b42b8bc5412c855c561e88188ae27135c29b571187a21082b87c3d129e64e74b2b570d8a8249b2976c2e725d95c2e42983a0ae130cf439592eb0ea1498693096d0ae0f032461c5657a60a595cad956c3873e1fecb618856ae0b17dc42f886722da49ec88497038a321552b7ac531281a0f6cb7a570186b25bfe32496fd817a1152b7ac59708a15b4629e8554a5ff4bfc43453b9897e4ee2b63c36f25755b0e25f96c2ad7f0dac1d1569b93ba49dc602569385b60b9c4e45665ad8a59ea98fc4f705b64c7a43cd693030621e2b0fc36106ce2f7a709c3811c2555ee1e4957aa993480c5f54879ac3e21e4b7e94c8aaf713c429f84a6a99321e4b0f96c717d521e643c961f2992031c5ff81592b86569c940833918a62db48d49496a993480c43c4da78312567c083966490f321e4b0a4ca59e1a3a6c06c8f7890f33154370887917022ffa64ac081137521e6b4985111b4e21e435d94c92db121e6b0f8879192a5b246554c95ac3e21e4b4d8da72d261444b5f82e505b632a459085432af611d40408ca513763252b5fd6d12c3d21e66d396930a2221e435d94c92d7e315243ccc552c3e21e417296931b4e5afc08396d716255afeb0f969318a65bd4b5f8c4490f33154b0f86e106de456c25f88789b4f4f8c6d353558df64d526d3d61f2d26) (ReplayFast.packedGroup 6 0x12a629c923d227613dc360932309520f1c19c874f08b10b7e27b8d7f0232223c16f51398ca21d9216fc49505be000c60947b385b613dc08c87b2a21b057cb74507b8222552a825c33f0c523b56395853d2da21d4e89c87529aff0b7c64bc49517d931c629c84a690bf1cac3149730877f1ce41df91d48ed7125423f8c96877f0a3c71642df800613dc2a982df0c8a1dac1df8b8f263e5c1419c86bb2ee61d9439c81872bae3134a358c06877f217c16f876b0aa6000c0c383bf0c8a1bfc638955b1afe2fcc97d96dd0de61b5c2ce84589aff126c0c495d707b61b1c5f985510e665dccb6e81690dee14dc218910c98e305c405e9773170e31c46bec33b16ff0564940485f8ed60dbcbaf82df0aa6000c0c383bf0c8a217c9ff8b7f17d214e4a2d8bde96ff0dbc083817512570ce41d0485f8dc20b7c3b585530006061c1df84f702da05c449595d729e61aecb78885f0e0e1244bac492b8c8a24ac05e93ff119d24aebb994e32ebe0fb4633972d16fd0efe16f834f2ee62fcc16f85530006061c3228739069e1d94bb9815f077e5b0407f91dd2a5d0efe0b6892b077e44145f4492ba9e612445f1476b80061dac5c782df12563064b6e84e3292628d623f8c0c92572e3c1a7977318310b7e00184f705be305c451cbf10232223e16d87b386ce215c1d142df85be5c9c16f87b32e4a2f7a3d9c4f72da20b7c4198801105644ec29e85530006061c0af888f06961ecc467488f96be1ede1a0878a8f6703c4083964317d11e2e1b583a085bf000c16f86e517c10b7e2a98003030e1a2421d854b0ed6046416f8c0f020e53cc2488c088ed7000c5f046098936474c0c4452386820e92260c127030d0c56b938bde82ef24ac68887a308ee34a2001c55303021ecc34483151146000c0c089d080071ecc0bb83550c8a1d9c92a87350a621bfc83d87b302ee0d5492a8645236a1ce40b688a300061b840c094f3018e20c424889ec82ef228c001818102ee1b845c089ca82ef06043d98003114635f43db8d7f02ee28d41f6d105077f5bc44144177822a130418588a300062e3c370818109ee152c29e96d10e4e4aec414817724b2148c3b583bf0c1213dcb68882d104220ac89d927b0a7a223c4ea92df26461b0407c80330e060fb407b85a50b061e2a6bfc347070a5d3c0af86e109ee0e0c95d88a10f4611fc51647b78f6e000a6becb8f0dc213dca7d89ea91bb17cc20e48a3adfa000a3dbc6e10f6d03ce060806b885e11a2001c55303021ecc344831500d603cc0018a25114a228c42c847f145d000e079835500d6154c0c087b30d120c5439987f5288e035c3b19773235227bc1d88773000503ce035855303021ecc344831509ee03cc5128a232da220a48b6904b240625244f747a38936153c2178f0f1da90b7e27b96d1105a2084415913b10521b0416f40f380d6060407989de87ff153c97443bd87ba12d216fc2df07fe1c0a079c1810f661bfcbc088dc80d7154c0c087b30d120c5403587a31afa03cc1de847f1afd03ce66f847f01e535f63d187b306aa191492a91b502da01ac6be92550e6a14c432287670dfe41ee36b8e7d08a131ae85e90c70466415a3d1c06b0f46044491b8c608f4701ac2a981810f661a2418a8c3700d631843d183b502de35f437f86d52cf642923d1c06b18c21ecc3d18c6b01e235f6a798bb098d7044427b96d1105a4a7c5de812f00ce01bc58d8c290be65c423d1c7b300d63184635815f022213dcb68882d253e2ef441987a3105644ec29e86ff0daa59ec6328b1b01e20a241758175015641ec09580c701c131ae08884f72da220b494f8bbd105245b49498b7927ad319696f8c4c92a7535463846358a9e10bc787912d0c8218d495c47f1a20a5e246df406b8aa606043d98689062a1fc41aa87330fea511c06b87632ee646a41d88773000611fc03547f18fe21ecc2a981810d120c5427b86ff12a631ac632815f068e1cfc1c392292c164c3419a84d30de619bc15195c9002e57ac143822298cb13dc3d9855303021a2418a87f112a631acb68882922da203c1ad87b30fe2154c0c08689062a254c27b8c6b2da220a48b68111105a4a7c5de96d512aa05bc5ef8491227a5d246324c6b980a057c1a3873f070e48a4b05930d066a1bcc33b866f054643f423f80171afa233c111495382b231ac37f89532f025e2e23f8c40ab930b54a8495c901e24f22bc1c2872bd5000e23f8002adab535458e4955809e18124a9c49112aa254c6a7978b08fe35f23f8c7b324061be41c487810cee1fc4af4c47f17f51fc61c486f90fe21e023d9c18109ee1ecc24a95e91486031c1c196f110525b542aa55e9adfa12543d98c5a84ff031c1c1866504fd48de27b96d1105a20845f9923709220b8462695e918515ce6a6a8bf2adfb1b8408887b789ee1edaa6cd4f3250a03c4a6c56cb8c2654dc11194a52d8157565c78a48aadb113423253d792922caa949c35b103b45b440745a78a66059c22b43ff8a7a13dc24b92df2646207401985830b4e0ffc947c5d30796204e403883e8f171e2c409504ba9aa278a3d9c7b30302154c24a97389aeb5214b6847b38f66057c39f8387068e0cd42a8877f0efa136437b92e922a5322e24a8c588f6706043d982f71aea1ecc82589490f76208424584951b1a4d64a2392931915412e6ba815918d5170e2648117022a))))) (q (q (q (ReplayFast.packedGroup 6 0x124498f4de982b202f4677d5ab25011e2e2a98003030e05ec16f84f70f165b44882920319de1244b8a8cd08f1720ac89d82df0aa6000c0c3817b0f1603c4083920317fa5c5c60249b58c92115422c84312cb20994131828523491e2e419880102f601a416f8de9136a05d419c878aa30f480c1ac49b5905245b40a9836b136937a605e8dbb06d62d841d08341180936ee37c838b0e7e28d4a054bc18a0e4f224a5c65104c9243e0ac972b1785242e0ac8361178123b624a8cec887f127421f4851846241123a7c67700d512a6324845482f701a437f88ed02f612a43a785c30e5e44144198801180e0d8423f8c432e5a252c5ba474f91da12a46269105105245b44a488ed095205ec603834f0c8a1ce43b286bb09ee3134882882b227631c41e3912d2b911cbe24a8dba895305ec47686ff0952170c24a976a8b87057c39c834f25321d8c77886390ca21b5c24f86b1066e088c8b180a1018e37a2254c06911da12a437085c3105244145fe849108fe20c460f97511871170e1b786e124b256a4ac787710182197c23f806b17f512a616f80691afe23b40bd864506de1b8427b86ff0e720d3c3b286bb27ae170c2aa91050a2e1db443f88210e0e1c0c16a85c10952124460f45c38dfe0d3c32287390eca4f5c35d836f0dc213dc414882b105a4964ad4913b10421dc406087070cbe0b9403585c30e5e03c4a4a97068e5f057c1a787392a72395cb6080b50176510c00f45c381922c3a254c15f069e1ce4a9c9187095204fc42892428953057c1a787392a72047c72b96c1228602ec3a7417b91da35fc03482df09ee12a40bd8c65105220ac41692592276208463096650a7a316c2e1848f18511cb605e910c8b87313462d96430b8603c4b6b8b1a8b870b94b67417b89ee1b841b792bb1b7220a492c95a9271e563c3b880c10e4a197c0bd95e10cc631042a7842f08da135c29b815f180905ee1b784f70dc24aec6dc882922da49649c7852102f61cbc396882d104220ac89d95a918b2243c4858c4b018620dc63880330b8536e6882897d892a36e2254c49109ee23b403484a918ca59f44be4c65ada244146df497d85be01a46bf88ed095220ac416882112fa3184b928c0692fb1bfc36a913b023e13dc0af8c290a2225f429e954b2dae03c4632497d92fe25f423f978f1b61552e72a84f72a961b748dc95c988fe310aaa5c70705ca2c6a254c49109ee1b841b792bb2a96155488285190a2e358c23f876d1b3a220c21784a92715552e1b784f70dc24aec41492592b521dc4060865f00d654960648c40a63f11fc6ad48ed9afe23b485b52939852123c62d50b789225c5424a8c2296171824b604943892212546b648ed85be01a46bf894311da19140c483c12bae1674b8a849b185211dc621854f085e3c3c22a8167122a4f02476d5d70d765c5427b86e106de4c7c2aa85190a2e1db443f88831042486c383817d05ca12440c483dd0782575c2ce9715020e141c24d88ed161642dc949854f085e3c3c89f93c0a63f0dbc370882924b256a43b880c10cbe01ac24890b7819230724a1c0691afe5c540c483c1216e12446b989432e4a334c0af87a3241b11fc6ae50b7892213dc370836f25765c5461344a9a4365c7a0bbc9150f46310a034c00309ee01a4b68910502ee35fc69990b72ee619140b884a882ef13dc03491052da2000c0bb8d7f1a6612a432290b79f6e5c5469744a988b2115421784910d5e0f442544d339a6612440c483d11a2105de27b8069220a5b4416f80030aa605b40b38171030e05dc7db94f31a5f12546974fb78922125468641778dfe05dc248931f241a3edc441921b216d4836a798d13241a32ca98fcbdb017a2d8c98f8d0912465e3c357c47f1a4105de05e8b63125a34cc35794f302ed53ee399877b0cee19cc2a8849b0a0e4c84274801307f551ae26684a12526007a706cfd11ffe08d477146af817a02d4aeb81892c621abc22782251c1a1822a21c11f252601dc0dd84d12a494f5e2b285770dad4c7e0af8e57017602f405a834f0e721914a9c85072c9e5a44304801f23263894145929380ee5b8a034c4911052000c034916d246f25245fa50b7929232e27dbcd352be632e271ec49f0dad01a616f920300d1330e2dc935d223215ec21787650b3a115a034c15f00d20d3c39c9539000620a48b68d7f198620b441084f70dfe3edcb60813f020a03fc0a18e3d0ec64a6477886512a761b5c5b1856b093e15dc358914d051e54b48b14e3d82be0d3c39c95390c8a1d9435d8e3d230e472c21285c12d653ede0af8069069e1ce4001882922da35fc66186ff016a4a6477886d70d62510a72bc29d2b3938f6b788d12998706241e88cc3129232ca661c18907a2041c0af96c10e7218242a784a988fe341a034c00300d2305a07cc5a702e901a600182df105635fc0348f870dfe1b5407c8551240612a4001816702e202f45b1969d244638f4392872b0a6e10bc23f8cb6946b057c0b880bd2dc103e6001882b1afe01a47c380f91986488cb4e8b63017a12a207cc6ff000614f416f882b247a35fc0348f870daa049c153815f146a1c94298874d0c4211543929223061605b405e8fb716c603e411990b7065a41c251ac6ff000635fc03486d51f0e28d2254c4a9181d28d672a8e570a6e10bc51a4d7f8006154c0c3488f80f2450a3a7c079003d) (ReplayFast.packedGroup 6 0x6c471784a123aa52c29d9c49518ad4b7e28292868fe31fc496f9373892a276296fc11125be20a48b68495291a316a96fc4f9092a5b4462c4db9ada236e2962c2dd02651fc62a9818700061fc41a383852e9e057c96f910508fe1244962842f205a1e8cbc78c1ea5bf0d1c1c2974f02be20a48b692df05de1bc49199339263b11fc98e53398a9e10bc787907b205a4ae42f186410e364c7e2ce8450a63b124460e52df98be2f944ed47f1a5be20a498e81190fe227744ef86e908591fc608c84f90c4a5b443f885170dd24e8a98ecbf107da272296fd16d29aa2724407838317e54b1662083ed13a548de1c18fc29ac35e3c3d18d60a0f71d0c3388068a05b005400d83c3019e119a6c0c5e30e352f961c1880e8fc304440bf43ed89f25b42034c54f085e5c4c36d4003800605ec1f6806909ee36043f08be5205a14ec2aa882922da2524974502d892a30c25f2c6f90e661dec33b8be50a761554414916d08e225245fd4be588fe30aa3f0c4f717ca14ec2aa88290fc245b44a48bde97cb5b245f24d8180060fb4034920309161ecc5f24b8f82be0d3c39995390aa2557c9d9977c921720a48b6920312151766b5a89cc87db17641f6806909ee30dc6778c068bb30fb4001806906de5d7c2ec902d0746122c5c7907b17f2041ca2d88ed8a7230b22ecc00306de219c37083ed00d213dc47687070d7640b4aeb8d810bb140b6ad8902d13a123b6001836f10ce1b841f6806909ee48dc96288ed091617665fc931b0bb123b608388eca58b2e3c087811f2bb148dead8902d1a9135fe24a8c5a87db01a41f68d1d891630da1f6c069000635fc68e923709160fb291bc36f10ce2e3c37084f72bae041c35d8707091641ea433c4f710cd41ee1728be52dae2c326a4c2e713a134760bd80691afe34746a44d8189ee14ec2aa883310020dbc1d14d1d89ee14ec2aa88292de234726a4c34f02be369c1f6cc3707da30b268ed49f1851000e00188a380d2122c60545e5aa86044427b86e12b5e5c0a2ecc4911a910f762da86fc862b17942ec42df80825bda0bdc06909ee0c54078907b05be228c0bd8107246e36020bdc4f702f64ce42aa417b82f60f72451d07b0006305a16fd07b062a03c40348003182e0b7c08388a3240613dc68e8d818aaa441429d8d8085bf277427b82dea0f70c5407884f70a7a5b44415913b25be41ec962972507ba041c5fe507b89ee0c5407896d1105a4a7c4149259258a5c9cb62907b263a58744e4531d862a4b14b93853d09ee03c4b68882b22764b7c4149259020e2fa490196c518994b1600183150a7a13dc07896d1105644ec96f8553030e041c60752a186d605fa631c4d505a52d0e1bb8c628f171cfc0af8551066a458c90384d928150c5603480030aa6061c3c584f7062a228c5a19203186a14ec2aa9237978e30125a1c4f7168614ec2aa8d1d90525bc46304b4386d63654baf931d16865b5c2488d4e99df14ec9b98948862b1e2c27b96d12e4a20cc4008cef062a047c1b5931d07462fe458382d52dae5bb45fb938717f90c56b92831499df1e2c6779203023e13dcb68882924b25b14419880106d64c741d18c3716360b54b6b8c292dda4e1c6264cef8f165c9c487c48b17c91e2e27b878b105245b491b890f240613dc3c588292de23062487c4f70f1620a48b6890ba9aa2f82451c4f7114523b6aeb92c52dd917662ec857a8f175b442aa853b1a39182608e815087bb13dc4e582df85ce0dac950417b861620a48b6969a80d30b7c0bd86f90aa2000c2a98187023e1e2c39988ed19de01a40b68107020a05040b2814321a255845e3910527ae10bc29b845527ea127c325941f168901a647680692792242c8828cef11da0c2c3c582df0aa6000c0c3817b0df201a430481750a66115422986510ee60a3c98f890f0782194432587332bae0f7436394a929621dec462941ea63f05d429984550ca218e4229811f0df24c7c48753d7987211f4623531f878214bc39985510a0e5c541ee84e92b361dec1fc86808c13242c8828cef11da05ec3c587330aa6000c0c3855100d2059c05e8609121f1254487490b80d2242c4764cef80d223b41b0817b0f161ccc16f85530006061c08f86f909ee5dcc97d833902e21aec3bd955b2d8619dc16a90d1264233348829604999b5af441948ed8f160b7c2a98003030e047c0bd931f220a33340b6810702de05040b281432ee6558466188ec999b0b7c034817b0aa6000c0c3878b263e441427b85550a321be46f48cef27ae4a040ba853308aa114c3288773051e23b41e086510c961cccaeb971507ba1b1ca548ccd0ef652c4465941ea7af0b7c034817b0aa6000c0c3878b263e441427b85550a3237a467787330aa2059c30488ec99df1ccc37c8cef0efa1fdc1ad8b90a63f05ec3c582df0aa6000c0c3811f00d220cc4008cef263e05b40b7814102ca050cab092e919871be4868873307164fcc1998335053e0b4430c8cc2a63f0b7c034817b0f1620cc4008cef1bd24ba624a8c009bd336ecb604cef8e661be4bb983390efa0d6c1d0478b85be154c0018187023e05ec37c855100d21bfc3c5972519de2f1c6dc8de90936575c083931f27ae5bd49744cef80d21e2c0ac830b1bd24f244da8ceea7af14cc22983c10a5e1bfc2838bc1263e13a42bc83f72e694f260ac928186724a0298fd7252e2a)) (q (ReplayFast.packedGroup 6 0x5ad2479c0d505165052431d5d711e6218a498c15f01e61cfc3db8923800611fc61f47b78cee01a2397c73f02be126c1ff8c3e81e71fc4001818101e6248c28987b702be1cbc08f86f105ea4c9c38e8591127e29a436c82cf093e1d041ff8215126124feb8a92928e5f1fc485b872f105245b4b9c472fa20a1cba494c4950922308a491cc5f0f6f057c23f87b70a26248c494811f0de20bd4993895f0e3a164449f8a690db20b3c2b5849f0ae21d0410a867f07fe428c3328daa927f047c868815f09360624083872d02a20a3c71784e90b62561421383fe925324a45f8892fa59220a48828c4a92535c544a149238a26057c491811f0de20bd499390d10e3a164435d8929248e0d044978a69059e16cc10a8e2f2aa6109c36c849f07fe24c606a9414925f041c396849516dd24a628989230de20bd438e93270b22047c4948a69059e16cc10a85130de20bd438e93270b22047c868872702be5c0c6908925084e38b41ff4929823e43440af849b03125c541e08c770a9e0ffc2d884269247248c0af89290e4e5c0c393892f092a124464f8d5f2ea24e5a497c4951b3124a6aeb81072e2a1aecaa5492392461c9cb818d2e92475c547db47b798ba11fc60a87b7189244144148c5724b258723dbd5d7020e1edc35d872d1a12491a3dbc15f0936575c0c483ff07b6503210ac1eb052103ce10a80f30c03000c62e42158fe2144c079818102be24fc4b3811f0de20bd499393f90e3a434491985d70bc629a416781c5001e005402b80630c02109c0a8816d02de0cdc36c849f0ae213a4111852502ef192422b40f38fe206040af800302ee047c079847f18be144c37882f5042a48cc38e90d10d7644b4276910526d620cc078880126721edc63b40f38fe205dc08f818102be11fc07985130de20bd4993821527f248cc868871d0bae178c35d8a69059e071499c80572dba31dc0a896d1289603c441b40f380061fc40c0847f0e4e057c4948c7d105245b492c892306de1dbc261865f02fe03cc61f4923830230520bbc7f10302057c001892308fe25e40bb892f12f620a4498834b0e5a0e540a0974f267251c464d497b82be4414b688ca31b3e12fc1b3842f20f62f22498c829106645b4400836b2e4253545c3492f9a5624c4497978f0922344a4bcc97b12f232bc6d787a3290a31f2491c7f10302057c001959b1ab6144c0bb892316fa0d2c39683952dea0504b3e4b7d86de1c9c5be91052da212fc25e84f50eda220c442921b100205fc0608b9c96fb0dbc3938829289645b492c92c909da1dbc261932b0cbe05fc1a080c100d62df2491c7271245356eacd815f125231f441492c917dd31f688296d112ca258c6cd84f51ac124a60af84a32bae041cabb86bb0e5a24a49238341177623643d149698bc61c7a4afd5a10a9e257a4b3c2f50de2047c868815f03120f043d1978a927f057c49f89671b7e1eb4658496788fe31f4414910512ce25a46ce978f0922358a63ed16d24b24b2463e80c706de05f40bf8521098524fe0af971508fe2ed4248893e976b12446ad47b785ea1bc408f90d10a26057c39687b7085e41ec8168bb48f6f1edc5df512d92da49746cf4bb5906a178c320871f0b3a44b25cecbb5085e2e72a25c36f0e4e20a48b6925909861dbcb3d817f0cbe03ca92ec54f085e41ec78792b90bc6190498f871e842b0bd4378811f21a2057c25195d70312041cb8a86bb07821cb43d1847f18ee34249238491042934261a08b6898ef12446834bc982be25ac4b68d9f2f1e359441a84f50c82215c22a9721017a2f225cecbb527165c845ce4bb5ae422ed2491c53d289631dc92e8923124a5e3c6844c77ae0631da0bbc15f2bae062408397150d760f0423f96912a9605dab48c15f2d8e5a4429e88e309ea3022b63c9190f4631d2aa5d54b017a491cb7083412d8e13d45b256f58e4e5bd4b81d1052d8620a2b7acc932de3031c9cb544ba8963482b76c38306fa31fab74d1050d5d5b861b784c9097a1ba442b972116bd5b7627a84ed1aa5512e92e8c749a1331dca258d08927f24f449f87a2a41b124490656d58bae1bbc39083b70d4d1ad635a90fca42f485c1cf89c38a42270c3fc56cf8be21c82ab2d16d24b21dbc3b885212ac94cae92386bb06de4aeca4e86dd26560e7ab65c59f0db152761b787f70ffe215c92c927b293a130a8d9c26323660972b61d25922da0e0c261948cad7b1bbc39056b587ce1162b1ac0e92c695ace39c94da966701bc599569d8bba1c82b4dd105092a36dab48c92f0f4634aa494c9291a621e8c693567dae9e4ce2b3dd48d1b3d566e1c1959a995b374488f8cacaccb01bc59c564f8942127c15156438aa21cfc21f845508a6166495c561da2ce317aaf9c2d707451fc62a987f12bb30e640c355a9819a30fa950c0cd2541566e3938fc326ee220c25f955ba4f65b429bbd3771f85552e0ba92df06721aec9235377910603349bb53c98f564a7c8b6882d2791550e3d5813298e30f1c638549f85ba20e23f8c7f10006154c0c387f5245631744ed853d0c4a20a48b694d5292b480c5f74dbd8a7a14e46de52c580da4b12a21c3830cca550c3b78883281749ec90d93c98c4a146499f511f89f204441c086e911c6550c28c911e8fe31fc439c834f0aa6061c92a815f00064eccaa392950ec61944b658343066a0cdc1c283b123ba) (q (ReplayFast.packedGroup 6 0x482a454d16911512e76a569416970f13fca1c49f38a7a5632157c2e1055d24e637c942c8cbb063c32e476b8a8656023a7c6ed29261d3c33b940309a20f0c1fb87810e76033c1d7801924421c822fac0f302f21bb42a9818709f204444f989390f764a7c5c3850f173a0e241d787210bea4134962876a973b143c37684f90f021df439d873d0d02157c2ee87210e320b5498793250db12e1e4f9847f170524e64f98069129224e25c1c4950922355a585d74508a527ce0798553030e05e498e895f8dda143c919895f0bde0edc1d787190d4e1df42cb947482f313e408880f30aa6061c4f981591616248cbc391352f0203040bc8b7da2da20a46dc4b0b81e6154c0c3800316165e0451b4b0b88fe12446ac4a37892a12446b549f380d225ee0018c0292d74f643c049678bba1c6249fc65f0a8d20f61e8930529e6140c9ce80f10206472ca63812e877f143c92a86450a5a149c29885350ece5b5436493c081e703cc1df883d127e35fca2d873106f614f429c847f12ce2754bc383d11e2228b24b3d40b092a220c3b7865f168a36646d589638d964a1249fc553030e03cc1df883d25264f1ca2d853d0a72124449f8a0f13c2285c499c505126524fe248945b0a7214f49e38111092a4b8c6408d5f1ada1b741779356907b0efc034883d180e24fc034849519da24d4882493f80d25e1c49cc49508fe338a41ec069077e20f249ac829018b0e0c4b340c381860312499c6cb138d0efe0798553030e0efc4149105127e24cc5e8895f17ba24d425f84bd09f24b8c51b4935a20a5b4423f891b278e25ac63288591b3d246e650891b10b2324a499c93f077e20a424891050aa6061c0798939141e24cc49a84f92da211fc6b188591aa524e6248893912c6516c29e8c26927f0efc414910501e6154c0c38069127e257c5ee8cf113e6447c633493f892225ec4f6893909f25b4466843bfa2da25241df80f30aa6061c034893f0bde2f442878b0b085e3c3c89a8b452242490433883d307aa58bcb3782f900324a6c9194b0b9616441423f8ce09617154c0c38b0b08fe27c2585d16d0222535427c882d253e20ac89d8b0b05aa0be4177813300da2c72585c50f0bde48cc38d84e30de21aec20e8c7118cd25ee8828491199124fe034893e92f312445fb493f892224fa4b2c4d1276d0efe8b68949077d258e2488a1907da35ca4afc5050bde0f44a798421083a138c02c872105f24e0a1dfc553030e03cc49c8069077d24fe8b689ed17ca334a1dfc93f13f60efc4fe493f980e0444afe493986aa191436587668fe311fc2488cc681e7000c07987f1127220a4882896312ca5a6c23f88591b351fc600187f1092224fcbc38943892a11fc6d4493f892a35aa49cd16d129224e249dc15924b245b439895689273000c034916d13f22f9468047f18aa6061c07983550006495432291b502da53cc248893b1272216423f8d5881e701a400180f31b7a1fc441491050c4a28ca3f8d16d129233fc68083bf8e4e5b0a079c0f300d2000cbc384911ade35c4a818cce81e701a4001847f19ca36bca818dac80d303cc03485512abe0d3cbb987f102be0efc49f811f1bd236ec0a08cc2877f1544aaf834f2ee6057c39c953903021bb494c87630d86194488c9225203a05041df96c0927f03cc03485512abe057c39c834f2a721fc4001893f07fe127c4a18ef1283d250e0af80f300061fc40348943127f15442e18c49220a11fc41494711931170e39c815f020e2c2a034c0f300d2197c3f8893f069e1ce42e1925511e61bc417a815f023e25e41ad8d7f2aca20a48828495188d24fe0af80f30e720d3c3f88181000624fc92a88f312bd218e21787392a72218a4bcc33505a216e490248638c8a41ec31a87650b3a20d2034c0f30e721fc40af88630b8601a4479834f0e7249544bc882908fe310c1b58967a2da573cb61495f92be259c4bcd10527ad259e414847f28e22f9a2e1c0f30e72057c49183ff0936170a49fc34f0e72057c49f895f92be0ffa49fc93f10524414248847f1ab25c546cd493f88fe36bc9648c9890c703cc1a787390fe20604001886324aa24fc5a28fb692c302841ec495fac9e54ba49fc8f3069e1ce492a893f10525ba249fd16d24b211fc6958d250706573c93348f3820e12da431c73902be01a423f8d26820b34c4b8a8d0e81e704140798c8a8e5f2ed4b8a8d9c81e703cc00187f10e5e1bb40af873f10c6047c1c593f305ea5d7416885b9127e23ca490c36b018e0a02431c49501e623cc0af873f10c624841b380690cf619e41ff849b085e0414a6a916d0fee20a4b90910512c2259c5e1492182be03cc39f88f307fe126c2178863020a257c33c867b092a057c4908c9f06d6441441988012e422e0c4b3c0bd2c85257e0af89438e7e01a2479c105092a11fc61e486381e6000c3f88181020a1cbc376815f0e7e218c08f838b27e60bd4bae82d10b7223cc49fc42f0cf236ecb2148f38b721cfc2a8815f26ba031c19a80d50d020d2c8a2828f1bc9218e07987f10302041439f815f11e60ffc24d886322da24c641491051a5d218ea6a886291e711fc24a8d2490c71fc40c08105092a31e23d6c4951b991cbe23f872f292a1eb4624410581e624c43f8815f0aa21cfc21f86ed27da19cc9fc85130f6e060423f886311e602f4324872d020a05049f892330bc6) (ReplayFast.packedGroup 6 0x50f6136902aa46b15043609234a8731c9c1a092d5271d50b6b2790fd0d6e14daa0dc0bd2369500ea58825d16c54fce1af972c825b04b42aa53eba2e6184c0528224a7b30564ac553d7950e0cf453a53c1823256d29dec49f05494edeb8b8a7ea75b4d745435397ac3e0d941af8a8aa2fb45f4058538d8aa255429c1c11d10f54e0611a8fc0a6fb157cb9e4f879f0e30529aec6c114fd4ce6af08c56a657047c1c651f382365de2883c15f0656458a86fd20318ee53e43bd45f98bf617e437891f2a1b7441c86d869121bd3f5e7eb94af20754c9685e8ff1039a40aa98fc6992525449e03684f3224e54aa98ed0e50e024372982c1f5231d4bae00f91bd2bfd4b8e3389408879b00942c08409094a0f3440985d4a3b3053409d84e8a15b009c85691d921f54b7612694caa5b3162411d8fcca05f0bbc37882cc8f1b047c16646bfaab621d235ec3532bf5198600891788c47493434b91ee8c173914b2f902e8a971cac19f95d08a3f1c9c9de451b89ee4e02262d40f07411176262845c85370cf41af839e82ab044427f82e70a960d9c372829725b2456c3fb87ff0a36147c29081550d7e1af48b687e50f1a0a6c0bf82b10cc2188c135860aa5874df42bd52bf80c6071294dc365073a48548805293a4421cec9f649198a7a13e4a078918a4df0d7c1d0525d893e507a928d26b253148363fb949d10a64964905c4bd2759472e1b1975f2e5946e63b0871b0e3a16bc99a47bf8dc20b9c3df51b1a1c23fc4117905e81cf04dc073810ca25b02f413150b78e6647bc3bf86f9071942be96591eea09b19143b1876724de14c498f4f9d85ce4b6a778c739069a1d8a76fc36f2aca4cda76dd2eb0ed53b5e2c7871a9da30de4bba4ec9877650f2762c6ed0f012ccea3284bb250e113c28193d0935726ac0368b32935726ac5074e578b260f9a6f4c441080e0f2a15fc2290cad071e26a82bf038d085e303821690bb0c34603951b17e9071e42e81c700c213a26dfc255215d36ee0078007010536e676b8edf047a08cc7684db78d1a180a0d0c5850341354e1548d5292330b6448c4daf85b251fa6d5c677259651b26d4c4fd257d367e28891cb003e01e420f4d9d86de03149794d9b81ca03da6ccc1cf203135b6754840921ad358600d800d017d357e00c800b017d1c3e2ce93d08da7164438786d281a7004400b80d29ab7001c05091b29aaf46948d885950845354e3e787dd215a156414c4d3589e213dc6224d33836a40ba698c1b5162534be347909c9a571ac41504d21885e5bfa684c57f0b52102c34885d299e307f40a480829937028411348c99192326a676c61b0449338e27f82e70e0d33861c486f90a0a51f2140c1b50501332637786eb0af648746c04cc78cee4fba661c6130c1e0cd265cc46508d20fdc0674ca38a261c72650c6d92aaa1b4a64fc03b035d00ce7648c9f1d8a00cc76d4c9f805600bc7ce48c9993e3c2411b88c8993f08e411d8f0099373f74769823d1191324e2de941a99031ccc3b04c7d87325a4c8814c798dd20ac263bc61b044131c639c834f0ec5319eb458762978f1ccc3af4b7d89362df25c1d1b92c2e2df624f86d8946f0db44de49f786ca0e8a4afd50706052576335953292b705fc0be84c70992147c290845d2586151a4a6c73f0ef5251e011857f088e24de20483ca92630c8c3424923849254ea48dc36925aa565248cc35d25b9216637693f88fe30d3c39c94628e9f015c0f481c48e5f0b242b586f52cb917d60af80b5017a514a082c15906c205f2079c00302f217d40798105030201a424891050fe2216449d945b278e14f4397891911e61d3c4984919a20a34ca42ccd132e2a34d23f8ccb32e2a32e2082c1810922441408245f5905245b44a485f48e9f2f6c42c472f92321abe08f86f1126d17d603485f503022fd22fac82922da25240798553030e05e40458069000627e43a7849513ed05e6034892302f211fc24884950bea1abc3f891051236570c4a3872e92371abc8828069124605e423f8491092a17d43f88159129a1cbc479895d1b3e36646a993c70bde4c9c48d494da20a11fc4f9920d2e2a367a3f8c47f0fe25c548828ce08d5f2f1c03495e88beb06040348cb71a0e3494b8a85ef0d5e4944289916d27ba31d417a93f10be9251e479895d12b6226c6cc493785ea434244dd26b25f522662f485dd251517d649d8d2a877f0efc1bd83611a550efe65b836f19d105e6491808b0aa6061c079847f0922125444c889b141a28a44af8355077d022e2a98127030e03cc0bc86ed01161ccc9ad83550ec249549f68763075e183423f85f5085e19ec4a38491092a40b449b921c928f10bc89a902d243a24a60098019019d17d634085ad0e42143c5c1408b824e03cc2a9818702f21bb408884f90bea10bc3a78929226a2d14bc3850f018219ec816808b0efa0d6c5be817e81171544296808b019e00649ce83d3251524a62a98127030e03cc0bc85f50e9e24a24a1c82922da2f6242fc53d10bd21ce366850510e505e62a98127030e0e6407984f900d2000c0bc873326b2035c1aa876106b61d8c92a86bb0ca2250c2178495146e5e146db894d0a72031c4a349438006049c0bc80f30e66154c0c3835524aa250a632d50906052a6ea718a9a97a314cc9c64bc98692495a0b0c1611cad2f0e37a93ea8c3b1874b2c4bb585c2)))) (q (q (ReplayFast.packedGroup 6 0x25147c18509083e33c47bb466392fe56dc450401d8696057c006801d2afe043446789592cd2225a2b9c2e50e725c7c2b982e5115a2424abb834f10f2495c4a8457385ca25b4abb82e50e7215ccb8f896e8ae715cc2b6867d2aee1d1c17288f511de198c4bb854d1209394e87c8e5321e54446335836d0ee1394e2528fb492db1544aaf491f830a5c92484c90926ea5c92482d55f12fd23be729955e91d71bb44a648e789ea537a172c2e511cd224e39f85512e250b96172889291bb044489348c3838a0b4a172c8c305ca2402461c003115922d64b686c112fd0b960c282e511ea120448242e591ea11fc47788dd116a224c47788eb093a0f0c28881832ac64e34461897705ca56b245ac89311de23acabb88dd0306558c48f96f9278222d246ec901078200341e180150a122374a70435d86ba2442449c8932221573e7ff8f33045a41ba477d5cf11dd3e660648f98ab9f11ec47a55ab906620049f9559186be573aa70c083083d50be27f82e92b553e2eac894ab2af13dee280957482ef0f041e280bd02ed23761e083c30a1223726dcc50f05f250ba449c8932e4923e67c588f9075a3dd247ccf7b1f020aa47aa419b833636e2458c3c1001a007400d801511623c44a7044e589ca3d62449c893030a23aa449c8f91126060cb92c9012aef11fc47a48f991f222b408883612aed522e06c8ea892230564a4548f9878224447889375120223e4882882922da49dc45652a3a5465b42b8fc54d2e27057c21f486197aa1b04430923d2e194dae27b936a993f07ec64f57118a5a149c2745707868e0cba67ec36119f95c161b58afcabeb190cafa56e9a34249faa63c23f2add4e3e1289304a4b71cc49c7925b01294e269c483c11e214f8eb6884bd26cd4e262829388979b514c11185710545080e1018bcd0419441e16c89f697131cc43df4a65a20e0cda27ec11309f917160c28a5b0b8a2992535c6cb0ec129960c18b6316be26cc4e0c2d92d2913f603784fd05b2531c09949b982224b2416c945e8b8b2dcc9f18b7525c20d6c399969f26b22d8c90196e90b8a5a8c4dc86970ec60ce41d087f722da296c063810516c126e606a8a648b8b060c5b1828f0b8a2704b528a6a8b8b060c2e29137137129965328f78937329844dc96ab1711171639986ff07fa171c2e2909cae070b9c5b85077839a41da9f1d3e32de95bfe88e9506adeb060c4d953e396e65b841b696e909fe1b8417395b72b5a456c9f18a5eadd34dd45b856e1830a2d8ab5dc6f105e65aeab6ec6f10be20bcc390489985ce56f2355c3890df20bbc44c877c8807044c37286ab08061262b67c2950dca0ab2a2fc7ab1b5131e608c945f18f14bce1b492c905b24bcab5dc50b2d9d4cde49d9336a5534b543b751ad89fa4aa282ac60d2d764f6a811c3a729513dfe8118f7f04d64152649d1ad19255b5619b86b12ef55b1e22a809719715b0e37785d70e41510637786eb0d4e5104352549f8226527ab12c2a505994aae01c962ea4a3141436592aa926f00a449b4b8fa4a22e3a49cc3892c4a19cc49c55a1802a007409295a0ad6b141439056a985b24ccc6d448998dda143c44c8720a2030df488054818dda3b14a40877ca5271bb4949901c94cb031c0658a64aab71544703955b2cbd4d3e02383e28e4705143918422a697141478886cb096e401438c85932696042c9a7569b89f24b1608992c4a7133c443658e7d2711530e089949f29865232978d2f129865352b49d42b234e1d9aad5c06d265f0564b99511ba34e446a5cfd5ab16c112e639984b897332e6423b932e97332e7c2388b98ad23163c34a86548b9f160c202868f0796204c2e746578c1a1a5c32b409f813e5a0e65c80d4acfb119c343514f8a6e1ccc8a7567b8b264f428e9c04323a64eaab2ec50724f9596641285d2ac3f0104b0ec229035157fe11491489aa703946a941b980a216a40eb81b8ab3b08a4a65413d80aa04f4041414f83fa00dc0ca80572b2604f40a79683056a0b04ace95a1003d4ade0f592b68d5303943544797901a1e5c03a479380ea1e4c3cb8807104a0f2c31585d28343202c3e581a0a3f31a6c8fc556f807655baafec03d283943fe2cd90ff0b5532862b8865a895743fca5486d9194212ac1d355e983fa0222ae8c2e7074505ee3a3817a976b044c5da55cf86765742adad59f07c5499ea83911d24cd566e43e87b90e62130c91d558d8a1e1bc4179942ea847508c0c54669809219a2265c35329ad0fae37487e7099631e41f581b30b7d56161b79438ab030dbc49d833d266d55de0ac833d24bd55a637693130e664fbc36187210ec618349f25565820e141c0a8555b8a5a4fb228ec3570515117628e845caaa314e429e8c4aaa970b6ca9cd75f0745498619e9261074154ce27893478d821b849a34e2b9c2a1d2c71555098ca23bc29b5c6c126d5534e37693c292d7534c4b55507818e0e0c0be54e3852208fc104519f82be467c63854c7a53e5aa2a57c11105c6449a417c4bf2da1152e417854aa95b056495243a987524112a4ed49d06ee0de452c549d949e0e0c59554958332065416449378b0624da272c1cb039a076c0ec8f491ebe544c73444dd89ba134427284d70b62080420985faa90b1b843b847838386381c3c1547f8c8e3bc2a3ec00310f1194e2c78652a8eb0f442285463a5261a72a25d0e320be) (q (ReplayFast.packedGroup 6 0x45642be81a309165b646284299988a31240018a7e834700cc114871712da29a46cd80e50f4a1e9c3ee88230f920a640d1855b0ab219b48004a69888242d24b6c4431d99240621796c68e2f43bc86a844504a63c9a2bcc0d5076210fc34d8653128a164436a86d90af24c7c1c984e707291b4eadc854f09364ea40c3959f2bae1444a0486d32b75194e638839321e6487a273c43f0d321a6c8f483b101aa178c2eb90c926ea139c0c38a690e2e047c167461b928a17c42ed85e70daa139c1c683932d3e14c4ad280191971139e4a2861b019e32e4009843509cd186e00c80a10146109c30f84e79b5615ec45a8394887f0ec4147843f0696139a2f5cc31090e308a2d7c011002e033a273c3b1087e0a440ff820123d2035427385af10b603541d891e9052208040ff843f09ce16bc1c9854f02d214dc3bb96a08b5f0e4c1c6854f030e05a40b793e912da14dc3bb846489cf0ec41c9838d01aa14c4230969e887f0ec414881f503fe0a3c8f480d509ce05b4480843f071a0e4c2d782650bd614c4b4f45eb8b1e43cc1c9838d0a9e17acb5081868bd705940a1813712da558486885370b624a2a2d7c1650a9e0284113861d0c3625b429b443f89ce05941d8829103fe0a3c8f495b901aa153c32983951c12065c12280a106560c8c10d80cf087e004402d960f059e13642d790770a6e155c2f54e098762194c1ca890109ce05940b6829103ea07fc14791e92b7203542a782650b1e3c748918187026e382429b832708ca138c1674e099ca2383c1368e08a24705940b6818325660ec414881f5051e09942c7854f0a6e11944a28cb907ea00642134f1d87620e540b295b901aa153c29583c50a6210dc21a845f2ee20cdc435907701d2589c0a1818722aa0432329c4e702ca05b41d8829103ea0a3c06a838b0e7e3c74132833728aa448c21784352532194a891c1650a9e50b278ec73f244a0284067805b00be0ec4147821b048a1cfcbb880d50a9e139c0b2843f12020a44891852b2d42061c0a1973b0bd710bc2b185eb0bda467478e51238a9e1cfc29b84d912992406273816502da0ec414881f5051e03542a784610b5a25144808b9d0eee19e429b97712c864ae426685eb0bda229c2ab8f1c973b19fc90291ea9203251406a846109ce05940b683b1052207d40ff828f0a9e0e341c990f320ba449c3bb826521a214dc2c7925c89cf139c1d884cd052207fc10084db02a2061c42dc4cd0aad139e1d88291051e56e4480818710b6139c1c983950e5a5b5cacf8b9d25323c76891915890b70ec414881ff0402061c9f481f5051e03542f5940527c25484067932b119e025c05080a32d82099478e846489cf0ec44808187052207d40ff8201051e216c2f6914309ce4cac02d872d019e025c05096c12a9209928acca7b186a30bc0bd8c32a247122cb1d8c4e90b7216c39f83b1051e1cb40af890101aa153cac383b1051e56e40c3873f2d0259fc14881ff040203542a7910d23e60544866c4d31299216e42d95b9076243cc06a91bb2bde32e242dc3b1051e03542a785ad20ba1ddc42d80bd02ce561a480c3b1052207fc14791e92b7203548dd80cf00b6155c269850b0a1224041c68393059e456449884610b5a448c42d49018aae1424280850b09a656e48dd81830aa60ec414785c101aa0d6c0af872d221a433412b853108c21d8c4a691cf24964b8c906890128fa1c9c54352e3a39e492c61b8c0b2b6e29ea925cc250926315a906c183299a2404a3e932d05ce29da8e7c9d1130a21e44ed51bb801e006400d80972305467600a80130a6210d42bd85910ec9449e26a811f0aae061a891c167219943e61c6969f072543ce891838ca1bf153c230832920b943362a78cb90b5a14dc8a291baa1931bc4376839486530cac19450778dea473a816c40511494056360957aa02755cc00e4fdb86de48320e3c4e7038d356e04b8d5a92ef15044bb48a5806a22927eac0a12cdd3ee637c90de91372f6c44d4de98b0e37a24b6c4a112d9256600d89588cbb08d432e43cf8b1a0f3a7ccc60d2d213e0e21a92e28da71ab43694945878a2512493c123124d3deeab8801c97a314ac5e84f77849e555a6fdc25b1bf5029e05396cc9dcb556400e4e13a92a46725e1c6192d1928e624e946a90c72f6c431497f8a864dc24bbc4f124950d261a496b292df058caf2496d89b643324acc01928691976303865c928b40b400e492daec65db2493c07b2ea524961b78e12879f00d41e7491f8abe15ac37785df12135ad436c490582b225242a5c3770a9524062a988f590f22a22477c1590a7a0cf4b8548b58e822f0a456c1f92be122962c694dd0315228602183e9089e53b4a0e431f8b1243ea076c31f01da45e244bc68d2191223644b888d1faa07547ed48979f72403c0ed9012911b074483b46d19d4e073c7f4467d85ee28e42468a1c8cc716247f745779dca3c2c13c8ebc8ae7405484f82791ee515965738af10d822bba28fcabd156a1b0455d42e586da147a068c38326ed007648f8573115a242437f88f50aee006c2b280152aee007449689271ef61b4449286c101a23e6200ed577120255dc456890910f2060c45682e52e3e1cfc48486ff0ae63dec00e8573115a242447a801b002a0344331867d114a5614446467d85ce15dc37f85650da20f0400683c3002a032423d95b7116a) (ReplayFast.packedGroup 6 0x6bc55f8ab70a362af439c929909ce31c4329829f058e165c36b85c3238a5bba0d7c1830762027c02f814107260e54993817d000630420becabb030634e4034848b1a35050602f809f01aa0ec40c181410cee0a441e68fb71821050606a814109a2134caf7846482830ec404f817d0306017c4a295b901aa05040d782990146119465c91ef0ef625341fa8019012e4a2c22d84632b3e117c0018ab1156a4e1c55e445f99762adc69d8949244e117a231c45307b64fd222fd59f1a2e4054696445b892234e214cc3b100be060c04f817d01aa05040d7852b085e117c9c6829908b613d468d8abb272a31ea22dc00314ed0a662438d16835f342c6878003155d050614c940880bf027c1d880d500be0504b508187035e50242888299a48210dcb3741af8762027c02f814102fa16bcadc80d508c6138c87986f90eea52cc05186db02be139c21b84352b3e56d406795190daa06bc14782910696069c22d85a2835f035402f8463014610dc0678013076243cc2d794b309ce027c0a095b909c61b6cacf84352a320f64b37815f0eea1bcc37b8183128a1a747f295f50b360cdc145833904120b541ad817d0532456493181ae88c7060c1d8809f00be05040be89450b5e56e406a91ef0ef62534298873b22560e34995846519720fd400c80972516118c34e95f50c8216642cb828b06b20bc4b45813f0af1118e0c1829105e20b3c0f495650c3505f68649375129a061c993838c8283017c04f83b101aa19dc3bc829102fa061c1e6814105fa40721e6c511010249020a0c3b102fa061c06a805f0cee0a3c23195b90282126cacf81070a0e1cb49c6838c82830ec406a805f0cee0a3c23095b9028202f49fa414180be05041c583b101aa19dc147817d030e0a4433c87770cf611844a2809f2b72153cada83cc88b73f94a0c82a3066d0f361a5977102be14dc95c964f034e139c19b86d51fca168a0a0c3b102fa061c06a805f0cee0a443bc877708c256e42a7838d26560bc486883cd27ea03542a795b908c2017c3bb83b10cee0a440be8187071a0bc4995877921a205041e6c09702da059c51c853682830ec40be81872b7256d402f80d508c60e3433b809f079a116c7258f2f271a052c0a0445b881610147248ead02964e321e6c2bd1ace35ac0018ac8857b123424a8d4a82fb0ec406a805f0cee0a440e5828f0eee118432f8945013e16bcadc854f01824ea40c19375021a155c8af84cd0a1259bc1ec853721be054c0b4816702be4fd41c683e302fa0824b07935f04a21d7c1e6855b08b60af46a48141080a30921e6d0c7218a430c81390cb1f521a442d495e1079a3a9a0bec35b05aa07c413286210bd60e8c3fb87fd22da21540be91570d25028e271877908c9017e4a2809f076203541c9839500be028c0c393a926ea155c284831b89aa134c86884d1099a057c2d795b90a9e04340a686d5116a0aec8af853707fe561c1ec843507c616fc167857b062e05d49d58257049e168a15dd5b9064e0c6c16791bb07b10536266815f0e7231c4b60915f07fe574a0a1c2bb1e521114878414181be3ac2051c3b1072a0e4c06a854f02be028c0cc8317064e05040a6816d0286194cb138de301be375a329c54f09ae117c29b414d87620e5408f805f01aa0e4c04f80a303320c5c0a083270586057cadc854f02a213348dd817507fe561c05f8257049e1a743294141928a56e40299679027e460a051c3b10726057c1ca811f00be027c06a854f02820534336966f2cf204fc051910d0a6e0a2c26c81e9059d19b60af811f0a9e05440b7833701423f941ec82cf09b20ffcac383310d3a538a329c209052105361d88393072a017c0a084e70306047c04f93272b720354298831b029a05b4083813f2482186e9fa86d52b6a15e62ad845b22b1156e79480df1d59116e1e3842108860af678b8f2f1e6a3994204870118490aee22084431e650536adc8151237659ba0a0c11f2b72134c0a182cf07b2457c18d91ba80bf0ec41ca839305660aec15e845b030e0534178814105160d2c396815f2b7244348dd9629019e0cdc02f971088b70ec41ca82b30726155c273850908b5139e0af873918e20d3c7f2833688b70ec40c1855709a24dd41c9815f27520e5415982d50b5e56e406a835b08b60a3c1a5810d02ea1cb4b14833707461c9429887f708ca496432f876f09ce317a22dc3b10306155c2689375013e116c06a45598746484c3b7445b85aa0d6c184828508b61a7432f84e7150a5a544ed44e789ce2a24b4a89de89cf4ceca42445b8d2e1b6c21f845b090e2d9c61a8a7b2b0a30da22dcb65185250e4613443f984a068e2438c32813f035421f8699013e155c27595b907621a6c48093a9226e0f8cb5193750306194c2e085af06b6030430d8579021a116c0d18c0b186e30cc4e882e722b9116e4ea8c4914fe303c4d5912883470c24acb892d090e309204fc3b1087e1a6404f853121f2035434d8653120210dcb3780cf00b61b4c30d81a309ce456424581af950251f462841a3830e0e54475894d22b20a6418084d30dba0544078848b18a631443c48c112df2314204fc0d5087e1a6423284d70a9e027c1d881870a6e32e4050809700321a6c48095b9281256d4acf8f0f024e194c4a286890b5e116c30d8579035e0a2c1328339069605bc1c68393054e1da498f928b2256))) (q (ReplayFast.packedGroup 6 0x2b2a952c3652be5179e2af85e72bb916061428580a47f097cb4482628b9f16942e74f67a47e5b42154c2a91ecd4a2646a86c90ebd1f8e2b587e2a4fb4a2c9f6515b85ae2c4a6d7c6bb194534c625f97549a1734c45f547e588ee284a3f1c5710d011c2e1b283a08d530b649998dae8b03190c2f386a685631d1ca3f85c4836f13fc173836502261b9427e83a31a16456c3fb87fb0fca208494f82b10e1636bc96281b70b021aa4b2c87e293ef0b6c4fb49bd870626f230fc4350c3d49a6376926791aa5522302c4010c09497694f92c4a4b714c42998332a3cb14c43b048dba58a236ca4f4f27a45e39f470b4ba997521a8c793842f23c9492e2d68720937b5bfc4de455da53e1572913c68f21013c9e35384511e4e1152446c88d2b11483684383b121a5481663b93eca3d70dec9524ca385ea1bc465151e588621a1a8edc37924b546ee1a991af8ca2547a8cec4f729f9378e1a68de2a2bf0d940da82d72be61fdc3ff87e524f64c0c2aa515d9df24566a9b8fd6a2af510438d514b8a2e503a76fc6651dbd450e062882927c65b4444184bf2436523289cd25305b24cea591cdf31191164628094170b222c8a333c6650cce36c21e7d423079d44ae0cb94b104ba2312893cea91fe2077486e51239e3e438411a905ea15f48743b3500f9ed209ac807412d89f204b2496c92d22050b1e49689db058e30523bcd289215d1c3e38781888dfb1de435686fca1f354eca5487669dff134426985be9d8f3b1c72e812b1dfd43ce39c833690a3421c4288f0c9fbb40fc783823121013f5e84394911fc10f0e1e183c508ca00727e0cfd721e63f741198fc0a1e73f5c11c95a2a1df07e46f050df813647dc86acced0ec5434639c8c76a193119485ad39b28c2119a29fd44d0359027e29f809ea157001caf84bb78ee631dc3b14ba98d4616b43534b9b8e6a1b1c3b04b9997322edc5d48483173541de1c18a3ea04341dc810837915e5385e2988f0f2669382e70b8ddf0462382a2f2cb1b133e2c4c52585e5162d420e2ca859b0d4d332628996c3243a33246515077a0422a92820c5070fbd40be94e871ca047447c58d500796ea2d849e38a5a8fbf452480342218442087c2b087dea02b463c38d5007a04649f27d4d0151f520b248b89006a02b1bc438d872122e2135481750078de24bf41684eefa00e3f8234ac60d0d2a47925eacbd51dde08ec9c04eef9da608bc77745fd8b6217f2803d045045a3c32800d0a104763c32076c6f301d93f8e2eb921c856f0adc1124fb78b3e51627d4c1e5231d03b607685369e4f010c72b4f1d82be0cd2780c06f14a13b3688e948c9ca34a142ff4dab82b236aa704c32f23b60cd26f1c739227136d652a838316a92cfe24a848b167d36ae398926684ff083c13f412182424af26b5d22b0609223e08e888e9a9b49ac5b24bd59fba41041168f088597150439382e70dc21b041658bd49a5b0e843fb87ff24b249ec9f14d0b86ca4c1a63dc36d06434b549b441638446518411081630a6d0c6618c83212ca92d0e9cb8b4306e20df454e4b4396862a32564cac918f63f1c11a8ed898f708ec1178ef495933c847f9822d20c1268656489a118f5324e110896f044531ee17182d713d12d9628786ed26912cbe17c93e50e352c8eabc91892d712c7eb5b81328c071a2c3014b0b8b0e00bc1e54ac9959226944d089ae95932b2458f82e1165d2b2616c89a116452aee1b6836b159d2ad62cd82512ade09443d4917503ea1092534c58503ba43ea51cc79b0f8e452a504c55f26311ae636186b8940b14141f349ab8a0a13a22fdc59503ea17ea4b6cdb5293213b42798a3a929b0dc41bb8a7282431cec39f86f902425e342dc81c50022048cb124313a1a60c4c85549018d22431a446c73b0e7a49a4a7343138626417a42ac1bd05a1208e08f8c9305a51ff628287fc90330fc48ec47fd8b221b3438c47dd82b25cfa3bac2ef0eea271a2c8c5930b2249f23e4c009010d1e9e17389dc8f130dac1af8a748eeb1644390471796161962379c4a127791b4e21793b126991a4e8039541172d127624f849d28f119e63a58e548cdb08144468b008ca7204c2e9461b807a46ba2f5c58503a216a42e9455b8b5a156a2d1c05719e115e65b886c116d5156e24f849d0b1e50fa28fc69709df183434044e783d2544a231c20105210aa615488de88c31334aed445f88be118477782331e01118611e82352075117e78490410462420a22dc40b1fc50c6e088842c858f0b8c58b42bb8abe158433f417d82fa345a14cc491092a35320d7c49b0a6d005600a801b019d05f65698d872b86335a0a6c94d071905062769394813f13bc968405f8762017c0a0818726ea30541d88141030e155c28484cd2752017cadc80d50a9e027cb5196a108c21ddc29b816727ea302424985ea813f0ec40a081870aae142427593752752017c2d795b901aa0d6c1c9814d013e2afc55e851f156a2abc37093690a8221f443f913b1042129c2028702829b04340a6409f87620e541c98141030e155c28484eb09aa134c26693752752017c4a2809f01aa30640be8a091a220444a4687bb253e36a416a831a82fb0ec41c9815f072a03541ad80c126d2220ca3e921b02fe04445028a0110324d1c1ff80f105aa0aea0a0c35b01aa0ec404f805f02820e4c1ca932702fa047c2a7818302be) (q (ReplayFast.packedGroup 6 0x2a54a8a85cc82fb05f45588ba1030e281c21e8d3b171235026a5c1111a8935061b595589a772fd421e8d3b0726584a69dc43d196a4d6a21eca7717122a2421e8a749713142c39986ed26b64fbca8f9289197e4f6a57ac0cb1f11281e5588ba1030e281c57a8b891a76350462b81111a8a3b7c6804d4582b24e626a0cd3b13f24cb45234d3b90f230dc3708d3b02220b9c93c4d3ba65a27ba5c4ca010222305457cc87926c92bd61bc8d3b197a2be44cb8aa717122bd269dcd3b15fa4cdcaac4d3b9a6e0b9c54492db092644dc54f4d379312267467ec36325aa563a574cad725662ba254ed2d115450de655f8a9d07260de48694a0782fa2e8467e4a01940221e45034cfd8e661d8c640859716fe4b84b4f8cfd27b5347e7c48d1984d640aa67ec7330ec632fe843805f04ae3e2465dc0db1e3d2f2e66b887919e928765e58a1c974306145d04aeb95b62bac1e48ace97432e84a764baba58240aa5d0c17d01ae2e761ad920c9563060c558818129c12ac6558850d0aad2dfe5a1946a956306040be8ab10a264fbc9ad86ed0e66390472187630ec2235436193db26560e34ac184e90d5e16dc88b4ab183022e74355c6ab28fa345c5bf8cd68d5734e45bf8cf482fb05f40c086aa82fb1aac0be8183150110f61b1955882fb2ac4355818302fa21e421e8d3719e6570c6e1443d887a2e848708bab1b8e33d41b08eda9757144c9344ba18c4e2dfc67b443d9a7632ec21e8d3895631aac0c194e08d571aac5588185173b2bb42468ad28d572ac43558b9c92a319645d590e0887b38fc2a18627294e4384437843d25a51aae0c286ab1b8612346c346ab8d5633cc1bb920c8d571aac2468cd68d571aaca538ba110dd10f637695490b3210f486b46ab943a32fc3558d8512a231e663c8c8892a30e24b09494f890235da355c951129e1aac6448cdf86e6483265fc4931a9531e61b982e129cd29b64c78993079226323b5c76b14da49da558cb9d156232fc541848d15420d7c4c7818719be2b5c249913718f1337e8699087071a061c28586ed05220bccac6872119be08047544cbf86d6434c65ad08700be2e460638f8895632e4455c848d15612e460c38cb510f22e449ba8d3e97232e44ba1835b0c4e438467e8377197d33f628586ed11aa52f25c8d1371722124c6884b918c4e43845c88cbf0dda142c9334b9182b2529c5c8886e996b34640c39137092634125ced557210e32d487086592c6e095cb15967320be0e4c5ce90d304e2438a660d52715b532d665a9559197b557c65e8cfd1a8132d61c990d3196a3304a078abc9983189c55892bd15b532d665a8627281e33046a24cdf958201bc4c74cb5996a347c1b08cdeaabf2ae457c8363154d32f61b7837b197955661c990d299830dec1b78cc0996b0dbc1bd8cb4aaaf0614a7694e0aa9742f47f8932503b24b0475454ff95da189c5694bab9756370ca7f8d86a9fb28744ca8bcb90f228ea5d5d4fd1796189c5d554e187265382aa0c5630ae21952a90cbcf15015466114828ea9fb18a43168d829ba7374c95f4ca18ac63282a76d0212419539e85e83af21a52f062838bc1250d538e9e38c04a9c340848694b2d80de01b45965475885e51d2a0dc427283520e643f87e71071260e1a28982a74f4e9cb0b54dd9a7e189c68d48558df62152a68c36d14e153361b5836d151152be1b5836d15e552a60d385e6a933069c13354918432086c709547995e21594b84541da83a099a97fc00725fd394635d8e50a8d70e348695463848a0cd2a13c34d1de25d3c88b52ff88664fd2383d2ff0e0d506ea13833498f333149768ac091df0d844774381870231e29d6c649283542b60e790aca2574eb454246fd8b6a1bf2684c1932255180e2bf860293430e644d047758de21dd20e3c4db038d2c2e0eb8d0894d3009c5344447888e2c2a35cc6eb0d7137a60148de892b3003c4ac43bd8a0e0ef25e8c52517a119ce339866f0cee00742bd5441a7de19bc3398cc7003a48721f5c54907d5100e27f840282ab5a1c0aa460b9c8e182a3f8c15f0fe11c8e1b69704828f051c391543f8786518aa1cc36d2a9547ce27091f29aa7074c6a944ab8b3e12aa8cfc743233d50d61bd959aa85b0d84a57542385ce26125e0c6b11781506652492db13f513ee27d8706a81f0db41af8d02a74f138c37a93a690230b6c539440d881a20441d04f8ba2923e2a9f4d5a92783032c57053bd85c62d020b0c10102c1367e3228d9f28e9187e338821b0c3d4ec62a786fb2eed367e21994f307a204046cf53af8cbe1a8a311cee50c454c261ff9308a7330d8492f427d836609f29c6c3d108b149ae65186af0a26558493549698a0a1b344b443bd82120ef29c3c32f29a20cd29c0c36b2e1544e61b49138a6ef0db4696537180da0b8c099535f8cee4fb2961c42725854d261ff8743084e4a74bbb416b8c7a05aa9a3c3c921ad4cee10d82190af6007c37d9398a66f0d8c1b78aa8a6670dac2624c958a223252996c36f266d456e8ad8beaa6330db41d052f585c64bd27e1c483185111761b6866b222211747e1530784f23d2a981d3c719e51e36378878ca5c74afc16752d1953e0f2455043d3a14e116422a83d3275d4afe27485bd257d46f6091886b237a5c8a95ec66506da1c9c954492183662482898c67722614ae6b2f9010a14f193c85352b38792) (ReplayFast.packedGroup 6 0x163c95b902a81970ff410081e921ba40ac34885ea81270aac9b1404d82fa01340499087030a0a2a049c17d009a032c10a90870452060c89b80891d521a2404986970d36095c12890e321ba3c7c7f8912708b5024e1438183226e0224344830b21c2024c14e905f042e3aa40c18ff103b242f49ba8308853b3aa4121827581be3c7a049d0e1030644dc0448ea90d120c2c13a905f0126085e12791911e3e197486b4093a1c2417c1148183226e0224754830b1fe2099433180b30f861f5410b80931f12017c1ec90d304d240aa13ad0e1045244dc0af823f04863fc478f81750b12198c3e587cd10161e3c13a90dd128e435c9d4934e84eb438434c8593028636dc8714215a10e0614148404d82fa032c0269087226e057c1858e411c860a1414482a7053a1fc410a90e11986196c9d493750b2e09d210acb63078a417c10a82351f1247d478f43c596c6390472183310136028478f8f8904760f144a842a7850a44dc0af8e411c860a7486987f1054e438434b869b1986196c89790dd0b322aec20290d6854f434c0af83f720be0cd439f8abb054e08bc1e243f7a1a63904721833112de026c55d8f1f054e08ec1e2cff123220fda153c36b29a10a7614291370306017c3558f88842b085411785651fe1085604981cb042e09ac3eb902b0f8e07ac0f081e921ba3fc4754857f1fdd079ea118a84809b421c0be9137042a032c0be8185051e08a42a182a703ce480c0c1815f1c82390c4c590d32e9e0a7429b87390e821d0c0268f89002a56e49e283c521ba11cc6b69741155d11ce85e92cf0e364c7460a43c5a7ca1644a0b82759f0e4392026cb03051e08a415381e7217a480c0af8e411c8603044a88f7b009a09d48c88593279a58fc7f890dd1d5208248708a69037a1f3433f857b0f1e438c2ce862f0e364c74a6e427584ea11ca14ec1852e9e0a3c0c1815f0a62496c19a829d048605d41e28f892b724ea408643c5960610dc1e2828f045203044a8804d0f0656cc9a7498b830a32d453b4951818e2aba10ac0cb02fa06142a1913724060854a6690d2842b06140af82148acb078468c421580be3e241478229054e079c85e818312a206ec28586f10e4208542b2902a92a30a3c1148b0300be01347c481830f06164c86e93cd08163aa22c9c5932cf646240ba4783851e1594239d02b042a07a423943f783e607d423941bbab8e3092026c2a70396013409181bb07ee40ac032820103e643748588ff08a8705f42a18951226e1e0a4a8c39521a65bb4546837f157d1e0e065817d0a86060c3c19375060642f488195cb196a2abc4c591ff15191e0e9e184d30aad150e0c185428b9b28044c6456584d6417c1218cba8a874dd41cc830318fa42f20f3c1fd03e207fc0f38ea91fe2437481585850b5242b221ec9d705b22faa137cfe51f1105f6065826f02f90d9604f8c2084f700dc0ba426fa10e0d9413d805f1f12031c1b2827b00be09bc9018f8906b6061c0af8e411c862b4c55b8af307421fe491e843d15e21ce4638947f22c61a5c82f827321c510f62a18c7b242236bc577426f9f12031c13d83951dca1cfcbb88b8f06b6061c0af8ad3140e2adc1379131074221646d38ac70ff22b9c2b2913b013d0d961448181076e48342e690bd06ca480c5ee8db5087a0e0c50e443d932a0ba4577436586ca0e0c1be8cab24562cd21b2c43d132909be52a8e411c860e5454a81b52056381c866965e82fb032c843817d04f6017c1378f8884f7434c13d836b07062bd4a698d3c84f72adca57836524062a52137c0c712a232fc8708c7129fe2bc20bed087030205f44a88e4305060edc90685cd217a0fbc13795b92c5e3aa45088db503a6077c81591e921b909be1d883b7241a25441418f890f0636d4137827b20be438c11f954a8f07480c39f878304ea40aa508c15f2452582c39f84d317a206bc3c349519c82390c9df8950934b08a405f45cd8b9a0224754894f80da2b7a355c0db01ba3c7c9c98ea88b9b02244d68a111d5111ce6b690dc86f311cc6aa84851aed05f60be8d8308ea36820bec48d129d032e0be85cd0d562dfc06583791a822692505c11110f20b9cb588c369403282c50a49a5a26e060c50096bb01122cb475489ff00e22692500d137030628040888af91a36121c6874981958626340388980953f2b3c5658f9d153d263e4c7848713190de61bc839321a6330489b84871575032e5bf86ab226e060cb5180d51f122d4406380d51f12450406596bb01123aa4561c06d1e01032e06a8f8922824f0417390bd019603547c49141158601bc84395e91d512d4606380cb15652cb60448b2d1d511aae35594e1030e390c5bf86af2aa64c9c98f90868d571aaca704b3d967a2d4250ecd8910f23722355c6ab14392cd66448879194d2bd668b88791a7128760c38ab7154a2b4c5bf86f9140e0d7c33b921f21a6421cb4f8af100be14c429a85432716369ca3c45cd830a53b40c2817d0b9a287457a8677173a3b1256fc06f16692ac61db9086942301c45084a1d82fa17345588181132a2b4c376843d0be20be46dc828927e21a9c56385052dca4d1c57345cd830a05f40c085cd143a2f2c5c48adf19be329a5c4d78d0cee2bd606a8b9095bf21e463c45cd8302265457785cd15635e3433b8a0795be035457a45cd952a0b8485e804f087b29540368ea914aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54dc09a8f1f011a00b451c80b081973fc40488057210e1a6c065823503960a3211acb0103d6512a065d08700ae1a6c7f880910196139c1008b01264a0edc14940cb9d52421c02b8fe5017f03747c4409180ae438c843804d087608a412b82450c923c7c82f83c30f361f1c139944b04e23e2486991e921ba16147e681cb03b6473485e4057a10e438402b8229012202fc82f822f268102fe11494cb045243847208e431fe208ec1538f1e8123015c11490e321c2421c026843b019602fc82f82351e3e01047bb90dd0afe0b042078090858345d40f0943c817f3aa405f8f1f088a421c7208e4308d9032e7f890e100ae08bc82f823b1e3e08a405fce431c820a9a048cea9017e435a02bd0e321c2421c026843b01964374301884b22f60b040488ea900ae512c0f994c7047e167c2d090e521ae162cbb28fac80af00ec0f98e411c86463402b905f04e63e248d5962f010e545408f85110b79024616090e3009a10ec301884d0f3a212c8bd8841126e435c0488b0b20550246843804d087607848c6917520be093c78f8091004602c2160d0e3009a10ec301884d0f3a212c3e390871fe229a475482c120be09cc7c483c31e3e0c7ca1e43c3805a472218fc1e900a627145a2870c8583013421d860310961f1c7f88a691d5221043458197058240ac0e885eb25b20c7c13c818b07fa3c7c0188f8921ae026c7d680530782490c9e642c19fe229a4754908703d2480414e91c11e3d0a761218bb88197032c84390e3053a07d411f918e8197438c843829d009a421c87190e101963aa41608f1f1faa164a160c2011fe210ec160905f0a86162438683fd0832435c6db80350f5e0f2a160ce411c86090c15340cb9fe2438c0658f1f07860b0481543c3a10e09e413b8f8900be434a160c3f7210d032e871908701960a7682f944b23d2150a065d0871c82390c121829d205609e413b8f8921a65184065429d8136421c121804d03d62c0410f953103b242f415c82b50be909be81690d6842b469486b41c7848e481a0aed1350d01032e1949196817f35b449b881304dd013602682150196390c720908704ae071c01b80bf013a025c0ae962920be159434b9623053228249c5914e838f421c12b81c71bf6166c0f0865700825bdca2541c79fe2071c86e8585224e3aa484382571c82390c6b08d5f053a1084021859911424eac1f8860f266a196a14ec40b0aa60a6410b82bd0d2e435c87185a50ba620fc403848b126d071e84382571c82390c8fc81672341053e15c90d28197085402681c7210e59c401b962920be43847208e431fe208bc065829d21ba1a440ed81d1217a40ac0ca92c12b26015c34e83c3028a44fc0a780b316dd0a767f881cb006e58a482f822f0b1222f486b803508820b041fe83cb1016213414e42c1806e58a482f82990e1a1a642b240cba1c200dcb14905f045e162416090dd0d22116c1fe80cb167e1a74960902b08e617aa065c0372c52417c1178589019611ce41f87c50339116e01b962920be29bc14c82850d3a1c34239429989160a62160c8bd21ae110424888a4838f08540e382c1210d103e0e581a88583093c0209629017e417c04b8f891a32093c02080bf001e07840d6855f0389071e10a804d210e3fc48708e411c86071c114822f20be0a9e04d833084df1a2c85441c79fe23aa47208e4304de435c02182a70396449c0e781d92cf61054207902b217a1e1c2d981c7238a0b04b2f42a78086162475486630f9a1e3c14ec48b092a58a4153863084df3fc42c48ea9004e50946f4421588b6435c10a8599053a09bc2c8908684df116c86b829d042a00f42cc83c11e3e39047218ff104de08a477c822d0cae417c87186131fca196c7c485a304f240aa2d1c19700ae209c89f873922c509be22d90d7053a22f486e8215007a013484385851e3e00b4137865d0f361f1c87d81db03a242f42d1902a8cbb122c058444581b23e2210ac45b21ae08541fe8f1f21c20a7420b803d117a111432e908703e64692015c0910c0e3eb4318802b2301197686e90e10d223c7c7f8823b0cba40ac35582670d4e2eb2355ce411c86036c7c481e923563814b17811f0b7919760e885eb29464b62236c23f01420cc222dd08708b60a7423690e10c5f166c2c8c2512add11b622d829d042a0ff478f844508da08a411a956f20be15848f0859288db111c405884d0b0e11b46db8091011e438c82f8f89047e4e6a22dd0871e3e085414e845b21c23fc42c8822d20be3f942c9c0db1f11164678f8215053a116c870826f1fe216341fe844308d91596871854384e63e22239d2c11a3d11b6017917d0795116e7f8802f07fa1114223823b101a1e7c058808d011e59bc7c443f781b247a47c44215842a421a1ecc2292a750f1620283ca854f181c82f4215853a0f14afe90d7053a3c7c15383c5042a1a6c86e826f0d2e013401784050b06036c23f83cb1f12351c4068fe507b21e7c82f8ff1045a02c21e2c2a7053a0f1478f43d983e600ec044808700b2014c2368533027e05d21e2c215009a0f1434e80db092211fc7c48d4700be19dc8698d5107062b021e2c04d0402022410a80db09223e24598805323d20524043803b26490a9e14e8f1f009a085414c426f8122023c137905e853b09d475442178b324f4210ac44508864384afe90d682fb3aa47f89127039e) (ReplayFast.packedGroup 6 0x1a06ac792cd19c5198e91e94b68cbb1c9c32e8363246a1efc4c9465d93120b2c551465391ea30da318ca8710f230d22d1c2e7246203d42a086c109fe0e942c987070ff21fec37186df227648f441084a70b46578c382858308121ca47644607a5da301a301c7a72832180c57f92ed1a05180e96d8c048bf7037c75e45f5a6d21c9c43e923d0b46303a2f5ca7710f2302a2e8d6a51491168e2a096988b3f03143fb93188b2713fc1738111163d16461b591288b1b35c42438d928b1721e45058c372d8a288a13cc27304f239ea2b2d665135d13c62a086c109e221c22a1c0dd01be3b0a29fc0df01ba3aea28fc0b3227e05b4a7544e785da020a26ec55f0ad2196a244c4d109c62352239cfbb1ace360c2378da082b7056c29b445ba43a40ba1bcc48906f1058e30981630ee5111e0078a6682c71ce40b14445ad161d82051c46501460fd4a364441a49a47ba20dc5971dad103e7f68f1b045a416a1fbcfeb20b208b478c43c5891a36221e1c23b1e3d0efe0f2859500c7018ca98431f8d5a579a137c1491749018e2d9950f00c609ba160c22904450af61d8951c8557015443d427581d613a20d4c1ab03521584a26426f80c217e2134c493057908d6598806f1351062e0c590d8842b08ec78c41c98382070c0079534834344bc63b877e833b23ac902418b9fda08bc82d417d893626aa0aec5a90ba1052e0a5813909d1053e362920e827b247c38d40d9877e2aca065d71b004502fe23f8b488163417430c861d2cf9024610285b92bb901363b396890099023e05e8de0810f1b6c02bc4d10aad01363b3974b18cd00b69d493de80571c6c9f686ed0e762422013c3fd07c9008e0b38536803b04ac6cd4001a10e0074000802304a218bc7548697017e40ac7218e41004e417c134920d051d008e00e908700021a5c026843b1c82390c7f880230396552c0168ea9258240ac0e890dd0b1e13748e191fb07fa106c20c871321ae13a401580350b1a0f2c82f880d0f3e015c78f822d0785015e01b813c805b3fc4306869700ce073c893817d205616b48f4815c80473fc4000801d210e013421d80231d5200ac82f80571e3e00b411683c30f361f1c87d818b0b0a435c86e82010832470a02bcff1089e435c2c6803504ae1a5c146820121ba53a40a7402b81220002013c60d0d2e09143b981630e721cfc15d86548047421c03380272056008c82f80dd01963e22011c001210e3f94a9b8022804f3fc4013801d000218348438697009a16e428f867f085e3f9c0e281c903d6480c86e882720be08d41168f1f0342053a011cf1f29163e22000c01d210e013421d90e1004643742bf80571e3e000404381cb011e3aa422c86910b4245d4a63966b045200ac82f408780020134843801d21c2008c86e80570afe10ec0478ea9258207cc01d902b0b52116434885a122ea531c114905f0c0e09ac3188f891096014c420808707fa174a047c04d210e0074870802321ba015c13a40018046437400e90871fe2000489381d1175500060269087003a438401190dd00ae3c7c016823b08764b643e187cb0f9e1e740588001011e3e2406f8ea92582014c9da805f205633c48699363055642f202bc0571fe2093c06c94cb1d51036602b8ff1049e10ec05f902b161620fc40389372292435a05fc1e1203e02fa02bc08d20be181c21d822f00ae3aa4960902b03a2023482f822f0c0e15fc348863110961f1c0ce40578afe10ec53487cd0f1e1a443184023a1c20074843804d0d3216b402b902b04de3c7c16080d90bf60f14843801d0396165418f905f0b5a1a642fd83fd009a10ec01191770f3645ec223821481b30b04843801d2a96072c34c80d885830134843801d00ae40ac1378f1f0b5a1a641608ff10bf6037c1e2cea90832116218fc23f0c3214fa160c04d210e007402b902b04de3c7c2d6869921c210ec11d92d90f961e741e1905f269a454a137c08d20be09bc1358f8884df0234065905e81b30edc14840cb80be09a4869408d8c320a7202bc01d0b5a421c34c804d1c82390c0f58e07038a003c03180610bf2165415d92030d0a0a3405e8264803b421c02690e300ae00743178ea9011a4374065902b03ae09bc78f80d91f123f94a25426f8b4a3aa421d844f21ae35b434785830ca624da065d08700ae00743178ea903c237ec13a408da10e015c9c7801d80ae438c843804d1fe2023400e90dd019640ac1378f891fca417c1168f1f089e053c86b880b0d1e101442185ea84df032c815827921c5053e2c2843b089e435c01a83c48197438c00e90dd0b4a3fc42c2808d00ae421c026843b0196417c1168f1f089e435c3478035080a0f2c405884304e6174c7c4831f224d02468438fe51f1254dc65d401d811a3fc40488057210e013400e944b0197421c02b8fe51f1232eca9b8056803b163c34d8e411c8647a40f585b3256e3e245a2801d0196417c1168f1f01ba3aa426e8e332b26047c2fc40cba3da16cc0f581950b1e1a6c309882724fe5114a98921d116902367f88057009a10ec06590dd0b0a023482f814f205607441378f1f054f0f0ca5c8fcc84df10ec227826e829f015c11a8ea921c6024484381e91602076c85e82731f1209c40a78e04846b013421d8a690f961e7440583c3126e08d2046cff1019602440468056846b435c2278f1e811b3fc486e804d0876)) (q (ReplayFast.packedGroup 6 0x1fdc28c85170fda5642048c0910d4910fe0ac854b17b109863a9971880d70614130806b26ea162a165c4f11a0a11ec68a426184c20b2c0358183226e2744246848714250b2e13082cb00d6060cb5189d108ea274a130c261069e0b2c0358339226e4dd40c18553087e163423785a306c249dc8b687f7090e06ec1ce45a390f2300a237ca83092629e221fd6a308de168c1b0927722da1fdc21f82e70739168e5fd847b17ed11beb51866314fa11bc53c458d94f630ccb558bf886b3060c4ec4261a6ea4ea42c68359030601ac62b8c5d182a276c130876a86b316341ac82618daa060c16592030c0601ac1a5865903060b2c901830318fa0984a1490c686b3154c03586310daa060c1ac85a310f244ac5418627214a095487b46039f0e180a34cc8431a21163689b82cb2d46060c03585530b1a0c0c3d786990d57309423d8c3e8d33198c63e86d510f244ac8654663983611ec615458da26e5a8c0c185532406168c33186990b1a11ec61c458d8f8e21e453b8a870b1a29d2331ca7917ee30246128c270cbb5a1c4e745a39866302c61a878313a10686a7c81a08b1b01bc2644549a2c25b9435344f1981211bc606401d804a0072214c6bb013d0b2e9ba818503060b2c60a82cb139a0b2c21496ad14ed0b2e1658c5f0a920b2e165806b09e10b2e165806b06720b9c2a98a0b15124b6c53a42cb859601ac2c5c5530bd510a60358c0a85970b2c0358549226e1632165c34b00d60ce4165842889e3154c3e342cb8aa60b2c32986e10aa644dc4e88879275229b44c981e712ed0b2e2a98a0b1512154c50582e705961c9c9d48c2d14b6198c2914429869e01ac2a983390f4e0e943fb92590b16204a035c183030a01aa06ccc2708f63102035c0d900d62732190c36f06410366214806b01b244dc4e7847b13a510a69ba806b0852210489b85a309e2181c23d95c313e1181e23d8a2c89e3285cae189ec885313c442081710851168e89b898d08f62642278c06b067213c43a3834f06ae03642e293750b46181c99687868c0f27e437189fc8b4734dc4cc44f1a6ea21049d4806b09e20ce42d18a2b145a28bc3e58a268b4701ac23d85a289e30ce44cc899b133a4ea44c981e709e1168e89b833914324dd450a93a90dc2283c4c6884106de283491a80c9142e20c41a789ec81b315342178557099a05c40b4875b269901ae06c806b0926168a301cc650bb2432a2d1d137181103669ba80d9092601aa06cd137067203641a785a281b30ce489b80d90696168e53c8d4b17ed036689b806b03760364344835924060c0c38340d9a26e0ce453c85a3069e0d2c06c45a39a961e3cadb8cce81b344dc61383392752180c2d1406ba26e01ac06c8d0d108211ec69245f5a26656e49fa40d9a6ea03622c9c11106ce5aa2130c34f24061b5499c830318fa432a06cc06b226e0ce4611806f18ae164c541406b80d65a8c89b87af226e01ac9ba81712d460ce4214826101b206ecb4a426180d64dd4b518171226e155c26984292752079c53c806f04c24bec32280d508b24fec9da8e6501b639d2130d70106b21b5489585310866192475b90cb0ef61a1404481fd03ee0982214d203060631f406a8f1701b63e1206cc06f1a96164c23d8ce480d74dd406c8c5b01b20ce42148727182601ac1a58cbd0f7e315a214c33918b20d3c4138c572b6e33f455340d98852036489b880d072510a642093a9226e0ce4355842918322a243038c5e88530ce42148c1523a217d2214c747067219742148a848d570d2c9d483390d5630642d1806f1512164c62f45a3974e2b3c6b28d711282168a355c6ab0e4e0ce4301854905961efc1b7847b15b9180e39381bb184a13c43df836f15890dd654d837481b344dc40680d9183205c489b833918be180c1ab86450b8a4d34389884500de11ec2c98ae481b305c442586df01b20d5c60b40d986b217143228713269a11ec06c46df82e20ce436f83570c06317236fc33906b2171432287130dbe4cda425c171226e0ce461383570c8a17143898845155e343c5e78cb2901b0ce41a78c2700de203460b4845aeae2a7a421c47b1a5121062ab84d122664ea421791372b7205c49fa46ab982a29dc19c86aa904f34fcbb78ab890270d3c543470d8e1a29123eac501221e1f52406cc5d0b262a1a3eac7d50109202e61b8a8910f2317a3f8cd3110dd1c4e22a845922e61c4a3ebc76929991a666198475187d198e33187f88cbb1c9c34c836f0cb91f5602a805922a91f2e1b79234899313fc173972910c221d426494368f8f261443c89d08f8b267443c8a248bb3176488145eb8bd630523e1c1112b8a01b449d84bd2a850dd61ba8e3518fd1ebe604847b18190dd649283748f3f316c62c89d915062114600437586ea2a323cec6e526851e6eb5f921525411e66314972124be146494b478f959e352c6694787ab4e28ba3c1cbf92d0e29ea3b5cc33150a1dac601406b8e4e2a0c5b7836f07424aa43fb87f90cbe45b492c923d26ce52dc2648c3102fe0304064806b18791dfe4ec8a8327a63002394c22906b11c4e8a48ac88e1b288c43c899a8e0f0a3c83e46e393960d8cac792132e591b7e17392db0db756dc53a43d787ae4e9a05bc433016e12a2355c3830be9152654283390b3d10a6b80842918921c9c2a484970a82300ca1a81590f311a6691a87bf13a9) (q (ReplayFast.packedGroup 6 0x22c66e497d8f5a061417d82ef00e60edc509897d17da1254654497d92fa289c4d4849515e1289e24a8cf693530dcc4d44a13876e0ebc0c282ef00e6284c5138bed092a2faa513ca2714522a0c3ee8c4e94531254a828a80944f4ba4552837d2121284e17d82ef13920bec4ec8a132a0a2612509c49513e925f657b8dc319f629041b993c92d351eb60c2897d14261eb46e34a1392fa54441758b1712fa544417682d513b6314429e8c51135e2a12506caf110f2361a503c2eb262259aa4d5c87919ad25f60c2897d2a22281c4f58a8105d627ac0888879185e2c4c62785c9135639445c34a0bab9a3362503d51105da275ca8882ed1363000c4c2497daa220bac17682d5136227744be96d915e2370cb228b5292fb2a1c088897d26a201b458c49b1aa220bac4d889eb2db22a040888b13170e313a4f5c003123d26c617582ed05aa26c417689d6936327644cf89d50b921b045059104924b122c492437186e20ddc54a48bfa47e089c85588be86230c44859487f90fe4ca2401c1cb100526b69e981111c7126a61d7909090ff497443f4803836a200a421c8432031200e80888031c0e381481e908d04e63db2421c8031c0e381482290a304e63de2257d43128ae3712075c047108501ce1d783b7135201cc39c815f068a5dc480989f1066a0ccc35880eb18e2509c326824b2d8243f417796610dae126cad984af07f238bc27449a9a53201ca46dca4b07062c6a13ad64f04e901ce0c280728f8b0d6c3f047b18f8a291a2d1ce9b1b323f82275d1370c922ea2055cd5b019d01ce1d78073009e2c4c0398a81135a13ac90182ef00e6013c1db812701560e0c03680c71d223db46dd966e815704440938dc900da2ef406387b10f420384055910d01e2281c7bc44eb935a049c039804f060a48ac2758a5516a62c844d48b5489d726b4093804f060a48ac1db807313622bcc54a88db036a0dfc2758e1b0b4526c6093804f060a48acb3a90908383070c0e0856b238d26b603989ad05da26541db920320ee42424d6c073009e26760c083b7135a265450989e691732cf452a412d825a44323f5c99d0006291a1c0c0bd119e04b68d9804504b901ce0398a8700e61fac1c082ef009e01a4901811109f204b45ac944f16b904b609687b589163642096c11109162ef46ca8383279101ce3f583810f6a013c52582ef150a0b5429e84f900da5b44039812d105a03c4410929f177a4ee435d935d22fe29e23dac7eb07020bbc02782d50f6a044429e8625105245b492c89c5117252345ad48b9ac022c6a3f5c38105da27741c082ed130a0e0417782ed00d21ed42458a25233a28823dad20307031ed41c08a9900d21fa62458c8e87030e043da804f0fd622e452b8aff293e1fa48fe969a917301a441cc4f91172447c29d8d948fd70e04093804f1ad50e063da8381030227aa1c0c7b50fd620e402782d5141a0bec4d883811491287eaea8a44907306044cd47eb809e48ac50647b5aa2248ac41c87eb009e0b5453984f92da220a429e87b500da031459247eb90725444915804f05aa044c27c8345143e1fac52696d129be20a4a388a588fd727143f54a1f89f2057c46780f125451fae3f58a109073544417d88391391284e0da837d018e40447028f6c9073544417d804f130a267c17d922b05aa20e44ef4a1189162b6a507d5cd143d28360c08304941748643824a079d364aac7d34381836a0e02500c4f929aa449496247eba93e0dfc3f593e69073046441c92ac932f12544cb49f18036003c003801712ed271629e89af80da1ed24d5c3b7213926a6374831a932703146574991891628824c5ccad1489005600a8f7a90d75d3c0d381a529820c7ca0691bd05991cbe14f872e84375d3c13182670432086c0d2857b10d621524c4c37d192125deba792ea8f6b13e408887b50c4925be228953708a5213e6778c8e8f93213c8bc87c902a1254e52387dd195d254635d858a928f1554414894712764b24636494795521d6c54b4909921229d24a0ca7514e61d6c54447c980221f22492c49515a9247e24a8a82921351dc54448f5868a57ea45cc555105245b4a6a80c5196122de45b88b9092211fc566881f15c523ae14395f691ab1554414916d018a254a450c2ef255d21ee541848f14f121d691985ef22ad21c64ce933d130d218617e8cc890bf399478b81df1e5d21367eb90df1df1212e24d83fe8fcb212c23e87e4909728a42478a0c908b2f347044843a3225072420cf2f1e2e1c0479a47a7a63a42f2130c53d04c104f62ef813c8f3b2f6c3d3478f8f1e49522ecc2e10f3911ce63e85d886f30de4239415b8942056a30fc7430c3d209e8098b8e87bf1b3c1ef478d85ea1e320a7c6eb029d2036035904c8fe301aca6b4217889e085a35cc7350d711fb60358c808f97065c99d47c78a9e4d223d7c2ef1f511e9e1de8d9e8f1f2f6c79347878dde4c52090c38902411e0e2818bb48ed73ee41c681a087bf0f7c25d46bf86de1afa331c36f0cc51d6e9b693288ea70b748134713a78e329a383c2291dde1dcc8008fe08dc716e435246df88fe12449d28d5c84773bf411d8fd08d7f0e84331c7f71fb645b492c85190a2e559a318d40b0ffe0e82313d26d0fe2152a301c2d92535168e70c92b88b1b48e442f458b8a7a3d9a2a5c53d0a950676a7c819c8a971afc5c644f1898a) (ReplayFast.packedGroup 6 0x60444e8871030206341ffc7eb17d61fac54087eb10f2060409989d702260b841a8807307fe0a1caf583b906b60f0406387bb1f0a4a7c5da80d51b52140c6908c1a87ff060409987eb13ae044c17086e507fe23042158c4f0a0623762498c20918326ac67994d90926332a1ffc87902be50ec1c383ff185d1fae3f588b9800629ca3f5c1331172000c3c184950fd62bda3c1c4f709225b44416878314f122e60c089b0916f4e8c57748b3995232ac54a831b13cd0f06a9583c102fd22c699e88afa9aa2bf244fd3951b25227650f899a90ff19249ff46b5929231b2099c133030225b435a8c51030225b409986b52db221b66298beb13ae2a044368c548d6b1ad46de85551052496462e8a8517de4ab462f41338266060443f889f29fa26ac62896d9113a2faa44fc133030225b435a8c33150a33bc601487f826606041a880bd113e26d443f489f98a25b645ff8beb13ae2276b258a8090ff4ecc35ac003150e261453f913d14e504ce0c0807302be50ec1a2838707fe0e1c36a896d0d6a53f40998c512db20b84a7790be8d6b0c142aa882d10424ecc001912b130a442c53943ffac9e1cfc39683ff0d691c4e3898aee909f262c57d48439532213c637481f8706591a401c69121011f0e2ef96bc8f5b0404077421ba932086a1f2c07313050d161a283e48eb71bbc287969c86e30dc4552837106fa31a233ec1cd1cf1168e70d8e19257d151e7fe90c503b23ac21f2c0732f050dfe1bf967715e50f060638aa485f30d141c3873f13e102fe50e8af280e7013c1a880bf05f2132c32387670e6e0a1c03988be860b14ec47642f9830202fc3a3835100e60c142d182ef05f206142a383c10cfa128c28286cb1e2212dc5cd88b10ece39f402383e5100622cc24588ae8cfb2a044b98a110cfa29cc27c875b10fe14e452943c18b460be42a380bf030a0bbc182818106a201cc16a87ad0a0a1b2c78884b717361d9c1e08e7d008e0f9407888030f86230444e891d298625d23e1c7c3103e12541bd928d113d207e2458956900718ec88b929d12cd1f0e245849519b11eb63d6964d17fe275c62288dd16251eb624a85c9891630c22d1c04f030a168c182818100e60b543d68aa515e62bbc576899514aa172427f8ed08f5b151c2d185a7892a573456a45a3830a151c182818100e6168c2d388b903020c1403985470b46169c16a87ad1b921f0c51d47ad83020c1403985470b4626b42d3c5470b4e12542458d8a8b4f125450795cd179e363a2d1c9ab092a282a2a3c0bf06a20ebe05e8651236a536a182d65b017d0bee540975b18a104ce59a8a94817f04cc03980bf05de0bec17c8185075e2c644cf8a4b060a2c4c0ac87dd23d62c92182c30516510ebe05f818505f20bec17781330f5a01cc517899f14962c4c27c83af19de2c321d7cb1d272a2c9a05fc04f017e04cc58c4305963a268c88f8b2a817f04cca8882eb1496061403981332a220bac3d680bf075e0c1445c40bf85d65e340c28a2f0cee22e45258003017d0ebe29e8b0728b62c6a099c07305aa168c17782fb030a0ebc2a38a13150e314cb9789dd00da13e409987ab22da4f4c9ee8cb08a8f0b5403985a305de0bec0c283af103e5cbc2a3815906ee2774036933f0f764a7c09984f918a5151e4d489fa875f168c0c287ad10060ebc540891303960a1c1a880bd0c92099c8d28458875f061417d82ef050e01cc16a83990b4e1cac45b8111075e25c4b26952b0f761f045f58c55253e22143748da90a8e308432f884292e3122c4b8837b186d0ebe1d7818505de0a1c039808b2c9a424245bc9d713be03cc1bd88b68b4f061417d82ef00e60b541cc85a7138a33e4a618c68908717bc35245a793ae03cc2d34803875e0614177828700e628bc7628677108603541d7818505de0b544be8803133a0dc4b23499d80da13e4063932e90070bbc17d8185075e25f40e5899d100611fc4f2480386e6200a4bec9af12fa31a24d7c47f091633524bec37d1005210e489884292e72a942458aa092e314f44d788b78a7a169c3958159245a277a2d3c48b13dd168e2d18181030a169c57d8a451b8e022c3da45a78b4601cc2d38a86903f061457887ad0fd70a1c45b45a7830a06040018cf7147228f22d1c185030225f43d682d50b46169c40f8a850fd637243e194fc8fd714f4a2d89af0fd5207e0c28181103e25ae4898a80903f000c4d645a783960c161a88649050e02f41318267030201cc18291a508ae169c2198a07119d168e0c2897d0f5a28bc52085a315ae122c57745a38f5a25f45208a2f075e06140c081cb050e28ac4b98d8512e2223423a855f1b4619dc4b5881f2f1a420cba380890b4528ae515978d0cee293e23f848b1af529065178185030229040e583052f1a19dc540847f14f9290600194fd1473031ca174a2f875e0a1c1a88073017a05dc324965104c6223430e8c869457122c6468a0114411c4e3898dc8944f14f4a2d89529087072c54a81b5108526b6a7e89ad143925f64be818500e62ffc0398a269453000c53a4a2789f25b44416929f1806577c53a497d80e625f417689ca92fb01cc4be8bde935733d44d58aa492fb0b546018a750dca4bc23d6c97d0f5a01cc17c8b1905f2061458982ef05f60be44cf8a27160a1f745254a2789f25b44414916d163a53545274a1393f62aac4d4ccf70916)))) (q (q (ReplayFast.packedGroup 6 0x5dc29e802b073215042ae945b01e6122c0c089ee8abb0e642ae8bdd030203cc51289fd143213d4677455d830212545214541805601cc1c288f5030201a417b44ff89fe03e425744ff82ee053a257c48b18650be60c0899082ef00ac1a8816580e60e241dc8283024103e607c8c5301f2000c54340f982ee03e40b28a810dfe02fc370872703025844a7e4177800603e4489416582ca2a0407c975b02cb000c1a8802b0e26169c07cc2f9150203e40b282f9030253d207cc2f9150203e4396810b00560e1417c80bd03021bfc1a880730aba12bc143864902ee099c9c684ff10d622d410d44ff969a57c44a780891d463a743a58ea4895f157427f872d01e200ac1c280f902ca0be40c0807307ca0a0c5a6930f21821e446da8869095e1aec9428541189d15760b282f9030200ac51f846f870a01cc1f2828307062d3486040f985f22a040b282f9005603e4b0c86ff0daa5b640c0807307ca423c86540f983021bfc4b680bd06a228c451f872701f221f4b004165805611bc0398389292a0d4438982f9017a1bfc0b288dd189d150637f85ff0112253c5a688471d410596942968502c9129e0c089d682cb126c37c8551250a0f44a79965702ca10cca0985370e7653c2237c2f9150200ac17c846f0222480c0c086ff12da0d441c480bd094e0a0cb1687252d1615040788bd919d62ca417492308a831ee43dd80f90ab9129e37f96d90daa1fba237d20303021bfc4b68351017a27d4518872b01f21ee44a440f98d82150489d923d01f10be605e84f700065b44414925905f2129c23786530c9234849c687488ca7000c0c089090f3d11be2538003017a00ac1a88073070a1cb4a4a846f050e1924690817704ce098c06a82192b66194c3a4ca7908f629f2329d285124e5d2a237c07300560e1405e800307ca0a0c397887b0dfe4a141e894f108b10be6001802b06a21c4c17c846e894f0d4400180bd094e13dcb68882b22761cb407893b685f301cc0158389292a1be42a880bd0dfe0be424d92850a060f44a79957502ca595c43b8433282658e485342f98056000c17c86528e2701cc475465386a202f400184a794521cac53f84f72da220ac91e913b0a7a1b0407cd717094e1d3407883c70c4203e217cc0730712525437c855109ee5b44415913b05f21cb444980f12cae4eda215c555105203146ca8cef1a050b76ae68d828057061401541338aa6194a015c2dd026600ac6548a990fd2053e1cc80f282670b745f5853d05ba00ac099835100e610ac38984f9092a2fb4afd835b25761b7491984f90aaa20a4062814e8e27325c1a880732bf60e5c0c08987091601a44f1442b85ba00ac5f942dd85ba10ac62946b5a92e30ba215c42b05ba00ac62a87270dd25844540442b88561c9c16e81812de22652215c02b18aa0b7621582dd150d10b60c08984885710b421584f9267910ae16e813306a201cc216842b050e57ec1ad8181110e537c44484f510ea2632216c02b05ba2a22215c181132d0b76015835100e60b7421583972bf610b488f84951b9d10b629e84f90fba2352215c2dd005601a441c84f91ae90b76015835100e60b741cb95fb0856538c630442b8a7a4ba4a2d8d7e86ff06044ee42dd830201a424589d0829f12445474131811630d2015c13117d604cc03981810262275c37685510056053c28295a10e4223f49108c4f092630846dc8b131a16556c3a9402b826648ac09880730302275c1b886ed17fe2a04622952b09e61eec94f92c516260a0c6dc8c210926313c2f894a9005619dc09ec47b187504c60c0807302661bb49158551026214143fe95a10e4204f44e484f9085613e4b68882922da0b744a6952b14e50b765458917018e1f14a40413d80e604cc37681310a0a1c840c085512b42053c3fe82dd027a24349108c8a827b13e4039835124565b44414882d22da4a7ca6a92c51156292c9108283027a4f941bf90a724fa186489642dd80e604cc37681310a0a1c840c085512b42053c448922126e504c60c08133245604c44e484f905ba10ae421808b15310b7627c96d1105245b4afc8a72826304cc376922b02620b7427c830500e61554414916d06fe48cca6a960914f50dfe97493dd12250b76098818113a227540a08984826306041a881330dda48ac05e837f01e210ac9b9813101162a1a098c11309f25b44416929f02620b7404591ad149636e453c442ba45626d21bfc0bd06a21544467968b02a614bc3be877b06b60ec45e182632aa219249b984f90aaa20a48b69361123d06368138e8303b23efa099c133030206341bf842a87ff1c4c67a437f831a0604099884f0a7a0dfc1ff84f9128e2bf44a98d0087ff266451389f886ff0dfc27c96d1105245b41ff84f92da220a44c984f92da220a48b6853d11c622ba215cca72936371c6e487270dd222da1ffc8b1152d0dfe4cc806913210d1605e887f119d06360998c51026631740c08133031a276c27c96d1105245b41a286b5152d0d160c08133031a276c60187dd150906361a293b282670ffc0c69467030222cc0c68a810856044c17083ff031a519c099837f141a372ca6c92c928be35a21bfc42b031a0ffc0c0811305c2519c1a8837f29ce21b462a8749274510ae1ff818d28ce060451e8995147e0464216418d917204cc0c680030f06124456682af09162b620c6c4f707fe) (q (ReplayFast.packedGroup 6 0xb766ed8dd8858b10c422a429f846e08c47e84287847a428213fcb75018a296a0b5c50702d509a65918fc082ef0054146416b82125baa0b2c7270b15048e36288b481f305ac13340bf9a564ac415040ab8dde492a039d00f1eb100ae9d4880c80372c1452593c7160d005600d828700560ec406b8015030202fc0c280f906a601cc05586c30d961b2414f821b0eb6048a055c0150e361d9c3b088a70ca20b1497e871b0e3a05dc36e891511222394ae288aa803702fc015801b01561c540b286470d4d059605f801b0056143c1a9818502470ebc08140ab817e006c287802b06a606143b386470ca2040a00dc02b017e0d4c03983b904fe03e44e380ab0c8e5b74b6184cb247e1cdc0cb8227003642ba055c0bf00560d4c03983b904fe271c36187750de21c849ac89330302061407c801504d20a7c10d875b0f8616cc04482cf024605940558ca4853f245447e88f711ca4c6c45542698d8638bc134427f830202fc0c2802b01f20d4c0398397290646ecb6f94472a3e1b0c365827f053e0b162878102853f1bb439993f12b42489488b427f91fa237c47b88f1028222aa134c199058a1bcc3c3821a82ef14b429385b1266903e613f802b0e7202fc91583492a8e0d4c039818503024a6463890132ee251fc36191170eb60a7c07c891f150103e60bb8c2d01f2122c64e40f98dd2122c51880f91b6505de0bb826917d905de9648829220a05da14fc299078109fe0158739017e0d4c450838518e2057ca3140bf830a02fa10dd33528dd02fe05f821b15de060451d811100560bdc9ac8dc9070652343e0888504fe0f1467a8dc10e620a1c3238283a75e1dba13fc02b26b2372451d8111291a1ef43ed83530e720e140af84cb066a09fc6e0421b817e2a1401582f726b202fc10d808b095d086e1cc80f305f102fe1ff818100560bdc9ac821b0506132c9d680bf29fa54844d5428398aa1b8454080c7106227d407c8cf284370ffc1f28283030200ac17b935906a601cc39c838502be132c199829f043602fca7e82dd15021b8407c421ba02602f4328821a87ff13dc1f2828300560bdc9ac835300e627ac32386bd0ece0d6c35d842b0dc2219c38185c10d4d0f961f2818100e62d341ff83b120f90ffe0c083e5169a00ac17b935900e60ffc81090c087ff00ac17b935903020f9403986bd07fe2a040c0846e87ff28fc5798dc516aa02fc08880c7170e50bc35d8de319f10f96001802b06a60f941ff83b1092a2a0c32384cb0ece1cdc45f442b80062a221ffc003005601cc35e891e87cb000c01587390996247a1a8c507234a0e9caf8965c85ef061417b835100562a541ff83e5192d0ffe54a91bb2dbe249217bc18506a22a04015835105ee0f9448f42f7830a00ac06b83b123760d440c096df05ee0ffc4928aee87ff01cc170907c85ef5b7c17b94fc86a313fc1a8842b030200ac0398541072e1af45f6818519560ffc4f3946701f115061a8842b005646ec0c28b3489ff0d44215818109fe061465344ff830a00ac3fa89e728ce044427f44a7948e4f1c4fc435188560d442538541030a0ffa2a0c185005646ec6c296df091a3702253c351085606040c2802b0e721fd408c8a3b1b921ba49d184cb0a422f146e04351885600ac03984a70a820e5c35e818506a253543e08885230a31522a0c6e50232061427fc02b0e7221e426595091b124dec6c144a78856060401591bb030a1fd4a7e94472d5e26aa215c181000610ac4f4808b09163232215c003005610ac8dd84ae8857000c1cc80f305f213e488f889e87cb01cc35e947f072d0f166d58cf486a34c0c6e24103853205da07cd6110a4226f2015c18502062a1c1f2807300560d441e28287020603e4afd835b03022f7429e95f7130a13e42aa88291056496491e842b0be2508435d8a890e4e1dbc8b5874c885702245618e9a878b0f141f2c10315010f16081891e81f303e40818a8487830f146e2421999de30da0a7d2650fc1040e081814f18a505de1348d67090e360a0b2c0b92d4d040e0bb84a70222053c015835100e60594081828717ba57ec1f2835b07821f044428c550e4e1dbc32f821918420f3e2438c2e84330a1c1a880bd1a42192406a869f04ce327c652410386a200ac0b284a70222053c081902107821f044428c5522ce313a081c14f0d6a10ac039802b070a52540af835102ee059400a86f1094e049c0a7822908761cb408182830e5e0864251850510e6042c90787212a9a506c25885b30eb602244a78e791d5a3a0c75381cd079d08660939353294a033c096c0c707063e32081c72d017a52540af86f1024e040c0939353294a033c40f410390e6040c085812d233656cc4bb8219086602a43a18741084e03549f281bd2f0e4e7c105412d817a1cbca48812c894f053c253442b829e00ac1a8816518a905de0a780f918a1053e07c802b09fe053c27c81770a82157404587690856125429d8d8d09222f746a7455d80560e1403988f500d2122ca218d8c8a83150467f945b092a14ec6e6847f1b2234846d6454180d21ed20bbc4ff02ee31820a7c4ff0a821da42ae814f0bfe516c2d345ff8a76060451145a7891633722aec0690302122c511454189fe00ac1a881650302292227fc1770a7a13fc31288290a82031429e945d0c49150629e8625105200ac0628073070a23d46bf44ff89fe) (ReplayFast.packedGroup 6 0x298a120c399024e051c1a18b750936057c2a883872c7908260a38b74837f06044d9414794b6051c5b5849b0152154c00181bf16e6082446c8241030e11fc0c481071776153c1298b9528b6125429d8bd309222ebc3ce8ba284a7057c39c91d32d8109060548003037e2dcc1048769073203cc10b4209828e2dac3b480a90aa623cc0c389332a8e401c5af41bf841202a43b480f3037d085e2458bae841302a43a3814716d6154c1cc81872bae1aec9238b9f00d206fe2458b66837b000c5b841618c8a51d20a3c0a909da14e43b4855504fe20a2054cb6d2dc202a45b8937516d9040e8e981748153051c05496a5020629c2054c14705ce2db42e280a906da54ca0a3d6f516d905163c5817482072db40c189b316da4dd408141099a96296a081cb6d02062d8cb8193a916c6060c2e2874700d615e436a90e521960c0c9018b9e820706145b641018f7a1f0440a888508b903ee91b80e5a23a256a054d3a916d5026605e894a804346c40108fff04663f42010c22b047241ba006c11f0a0e126c010809926aa149c29480a903020034178828b069a03941228ef081cb0cd415990f2801b060404c8021001a410414581bd01021784104400d8152003401080990936141c08f93550a4e05840c080e50a520fc437d856d0ad6157c1a681030586542c34185bf0bc20a42072c6fb0ada047c42a82d1037e0a2c1a689768153060404c83f10936141c08f93550df615bc2b6856b0ad202a418a879d2bae0394b318147222a0b32072c0a90132126c283811f26aa0084b6b80e50c8e0a2a072c5270a3a1d8a054c49b0a0e047c04c93550a4e00842b480a901ca1d8412a84b281cb02a404c80210eba126c283811f26aa14a408381752e2a095c50440a98936141c08f809926aa149c010876306ae041cb6b8292813315ac00680a901f6042404c82a50022039204cc10901f602a40c0810106a2008437d856f0ada003408f850709361ce40b0814506460a44323950b04ca13a404c9198828b1ce437d856d12ee0fe4274950b05210426010818102020a2a07dc1810202147401040a98302040401085070936047c9d886fb0ade15b400680fb10460b4c2928529037e03543d6828b003e042412982410151042608080210302047c37d80fb05a60a2c0df800d01c903ee0c0810100420a2c0c081010042047c37d856f0ada15a42af80fb069a0a441c994fb0ef103ee006811f0936141c37d802103020404148950b01f5040e1a687cb21e50406010811f05e221541d8800d0202040c03b835701c9040e178811f2ac904060818021051e0bc437d811f037a0b3c42a856d02020c5c96394fb0725040e010828f05e2047c42a8507001a041cbb381030a4e4952081c28f0ada15bc25c85c30725040637d856b05a20b3c18b966280430084aeb40ed9a5e428a010c11f0936141c37d8e2f09d216dc2de85b126aa03b41788351004201ac9d8875d0d3e3f848519019213a42840e8868b169e2d1c23b8b3681db008408f8507093603b42de85b9037a16cc1a8901b2bae1d7434f8b4a81db008408f86fb05a20b3c18b83ab222a008437d811f05a215ac16783172cc64b1c3ac8507096a126c2b4800d26aa16c4076976708960d5c24d904106323bbc33640218df615ac2b4800d023e141c24d80212082040c08482d1059e05149aa85b109d219b41fc810106460ada080c56f0ada141c24d94b11f82085cb2e84b50eae040495a41458df6047c24d850702120b3c1688e03028a2c0433685e12a890516a968e251bee0c8c8fb41098df616f40de8dd328662c02081c6fb023e141c24d82ed05e2040c2de82b9056a149c29483331bf2168a081ce2f05e2008482086fb0ade15b4006811f0a0e126c2d884e907f2040c08488c9160239dc0a291828213040c01082f505e2126c283811f26aa16c437d84e90b6e4104084873921be1a7c7e085cb21390426006849b0a0e047c9aa86fb09d20fe4aeb856f0ada0264387801f020212d4225815a8207003424d8507023e4d5437d84e907f2575c2b7856d0eae040c10b809925ce12d2081c00d00420bc424d8507023e16c437d84e907f241042b7856d2306051473b8ef91601008608180210a4e1d8a081c00d0936141c08f93550df603ee27483f901cb15bc2b681072b3e44fc467404b80964264346909a80971a44347909e80431944006811f0a0e126c71793552b3d003600680e500960ef40c18da70206191cab5400d81ca04241ef84b70096126c08f850702d60bc401085fd258e1b1c1d3803f221e0ef4006800b1b4e45a417b8b0101f65b0417882ed224e0a2c73b82b905f23a4442e8e8e85f30be4839885d21110be60ee8fd910ba3f4a17bc10901ca141c01f96c1023e05ac17882ed074e001c14594ba85bb317c3318a84835f0cec58340fb8d8e1ccc37c877b0ce6507c82a876281cb0424963875d0eb201ac1ef84b70096126c08f850702d60bc401085fd0d8e0ef4006800b000e05a40d782f70af6185c21a869d06f1008608492c70a0e0e9c01f804b077a0084004812709460be42b483490eba0b74114834d22f238046f78e4f1c6203942c491e301f50b762a7854d000e0d3c11282dd17310d26294804b077a369a17cc52900960ef46d3811f02d60bc408492c705da0024002834f22f2137c2a8839311850bde2b493b10871))) (q (ReplayFast.packedGroup 6 0x6d61ad82750aea06542b781990fea0e1448a867f11be199447c400b802a002c15c88e529ee2f246af83b11a11002e4868015015200640cc801300162394a7b838511be22ac06780c705e206d445d804f05120aa47b442f1832e064c0ca8f491e9e08ac79d400b802a02a40cb819300160654009833f042240247e2903b051222ec0da81cd039e237c82884e71d0d0ae600a80a9032e064c00c8013042222ac06780c706ee3d747ab8f3d05120eb427288ba84eb2a0c15c8c4f06b20bc4609827518b60bdc62b86e12cd20bcc35d8bcf18b24a6460042f785724dd462742f384ea0c6c62d42758572313c0c1818513b2304c541894504ea0ae462782f700d6240cb4a96a5220e0b541718c5717da2c54285838b2ad23004ae18c5884eb0ae462782f700d615340c182f918b60dbc13a8c592e4202a4ac08c0102be391486982f321da1d2c87583030e5a5ae47d7963f2742311a181c9d902220ae462780f1226e308c8d680c50f550bce15c8c4f0306276417c8c5b0d7659a49ba8c5684eb251417c8c5b06de0ae4627818313b20444035890304ea1d8c63887670e4a1cdc600877f0d761eec3e09669110a315c28586cb0d9248746238303092e13cca168319162909d617c8c5b06de0ae4627806b04ea193473e864b0b2e02a4abc8c312532311c0578c0106763eac0b68f1884eb251417c8c5b0572313c0c189d9022201ac4818303062e1aec3ab966918ae1b0c3658c4709e60c8c0af8333198615ecb0d82b9189e142c2a69371162a1f0c16a82f304ea36a41f88c228647251415c8c4f0306276408882f918b60c0c18b86bb2cd2315c3658c4709e6125c361850b0eae0dbc035854d120630043bf8731285a1eec3e08b15110a0c6490e91190436184461880a9015e0cec78c8e3b00450c663e185df05aa0bcc5f686e9127e0faa18bc94513b20ae4627806b12064a643b08c010efe4cd43dd87c1253e2214ac78c570a161c7438c82d50bba36a461143038dba0c0c94c95c518010c0e4a284d906de0ae4627806b0a9a240c35d86ad2cd2315c37886ef253a1c445f6821b233e0b640548c01067642e217cc9450572313c035890305f251243f642f986d6316415c8c4f0306276417c8c0129a65a9462b42f9928a0bdc15c8c4f12060cf4b438c570eaa0b541ce42f785ee0bc4609836b15050bde3fb916d15060bdc40789d885ef0ae40c18c4e85e30ae40c28c4e85db1fec94f87f724b245b499f920b261d0b0e27c9107229644e215cc2b91505095612a883285730bb417b8c4705e2304c54182b91802570c1618c5885ef4414414916d15060ae44a48c0081fb157c07e42f183022a0c176c9d90916022c61842c3950623cc0018c5682ff1fdc3ff916d24f620bc0bf42b980d2172215bc945032e26da15ac2371f950ace1a580a88527575cb8a86bb09f63082147c36724e509fe19f854a84cb0cec996426386b61df437c8b42848308e47f0420986ae02a20dec45f04c602a20cdc3411235051e843904504664282084c265033602a2081c43123421142054c0a90206042452d814716be08245b8818116c606f41a788f316c20d745b541bd96e602a429e81030212296c0c08b63067206f435d95d716d6085e2769332837b02a429e81030212051c5af818116c6296c19c870b13864e020a3ca5b015206f4081810914b6051c5b9834f16c205641aa8b63067202a44798b6b0a724e020a3c1030212051c5ba87470302461a0dfc367242d04260df8103015226cc5b084f902122d8c1aa8b732da220a48b68bd914b5042608189b302122dc40df8b6106724bb452d4109837e040c19c89b316c2042405489b309f2051c5ba81bf16c60d0c081835516e602a4b68882922da0ce437682170d76152c2c588cb119a14843928ce10efa2ddc1ad936114bd085e282810307664c4a0dfc0a902060d3c5b9853d068e2d8c19c89b314b613e499941038412040c0548a5b037e01a410b420994b6000c05441bf94b6040c05481bf16c208245b98b712e3251a45af4209837e2d8410480a9118e2d7c462849506e624445b784b916d506fe13f8b61015212540df8b7303022d8c47780a8837f0824054847f16de1be490f8b68820709044d98a5b041202a40df828f0526040c5b59105105245b4a6a8b5e854b1cfc0af855114ca4c32081c551093606240838b6102be1cfc081429381520c2c1498b6b054a575c5b98b9f0d7614f4313429386c202a44888b5e851f2d8c0c0827f848226ca0dfc209048200040df82f5136506fe0df8b630aa2480c5cf93ef2a3e106c30689b30d5e554c28980ab08b509060a38b75051e09041c596e72c82186413f83990526126c6494293824e0d0a147c241051e2d8c1498a5b16c202a427c935916e6250cb684293828e29c45cb80a905262dcc34994ac8527051c05482b3220a122c14942b3828e250c538428f851e0822149cbb316d61254248847f17ae2e9c0b08bbe851f2d84147829314b50a963998a6a852702a408894ad24765aac5b9916d16e220a4882931719010a3e1af8b6084ff02a42a984c0848302a42a98241098109564009106848309041cc80a909f2049c1a1825514b609fc5bb808b19de2dea13fc0a9011629bc05484f9272a02a40a38b8b11a62ebc5d988d10fba12545b98d4d17590956054800314ba124453082af0916) (q (ReplayFast.packedGroup 6 0x94e1148252906308a48df482f845232821abc22906ad0a9611482a48af708a488d40a98af602a21e9c3d3015103e607c80a881d703ac0544823a95202a21a2c34501510e061c080a889d713ac0544015802a02a226ec22909b91dae114876a833b08a40ce481f8452213240ac2291089068611481a0901f08a49be451f8a3e02a205bc0b7015106a611481a882c708a40b141c984520722406c22923e920268d780a88ffb08a4aa0461f8c3e02a23fac2291f1504d61148134895312a405445818b0202a23f8d4db01511fbe11490f88fd708a487747e9845242d23efc22921bd1f761148bb68f9708a486447c7845228223e2c2291f6d1ebe11487ae8f7308a43ef47b584524faa3d6c22924fd1eae1148df28e2f08a438b47a38452594a3cfc2292dd11e76114918e8f2b08a487f479184523e6232bc2290cad1e2e9d680a88f0f51fc054478384524c123bfc229234d1df611494588ef308a47dc47759de202a23b9c22924e91d7e1148cec8ebb08a463b47599a4202a23aac22928c11d4e1148d5e8e9b08a49bf47498452514a396c72d01511d0688680a88e5f1fc40544721a35202a238ac22922c51c4e11494888e2308a43b9470f84525882385c2292a511b5646780a88da308a49cd46c1845250aa35ec22929551ad611488a88d5f08a49c946938452481a33ec22922e919ce1149170836308a40d8466d845245421aec35d015118f631e80a88c7718ec054425b84b602a2128c251015106960d280a88cb708a48c9424d849a02a212cc2590151091e12380a8849f093c054425784ae02a2125c24b015102f605e80a8817302e40544249849202a211fc23f0151091612280a88487090c054421d843a02a2059c0b3015106ae11481aa835b08a40d6428b84520a2a146c2290519087e114821e8c6f18dc0544285850a02a2324c6490151196611486588cab08a432d422584520892133c2670151193e32780a8834f069c05446438c8602a212ec25d0151194e1148654866308a419846518ca202a2326d6d32a0d086e10d80a8828b057c00a83870289191e86f8c7125322824a6286130b2e08ea2fbc5f728225d8231ad16d0fee4a9217bc33b1a89026604c80a882d7144c17a811f02a21bb42a8849b2bae05ac17b93830d9a05e41bc93b1075e212a313c51d0e3d185e7078e15045637d230ad50d1e0647dca8b45cb96262c5c0018a4a8b93172476382310b9517fe7548e8d046239922fed65321a9172e81c812b1f41172672e82311d091716119903c8b6316c484c45c386aa0054b4945b1846640fa2d3c77318ee1d7a0ecc9cb067e277203ac12b03b21e5403a4223802a582c33782228b47186411d457b928a5a3a10dc94504350f4e4a283d28af3251443043d7928a0f5a28fc9450a3d028e4a280a288832514220456f928a49c22b6c9452585159e4a287c68abb2514857454b928a3f8a2a3c9451c2d15064a28cc88a3b251494e44ff928a2cba27dc9451a9913ce4a2888c89cf251499844e5928a501a265c94524a112e64a2934a896b251425c44b3928a4a4a255c9451271125e4a291f288df25148dc445f928a338218ac945062911764a2970e88b7251431a444b928a20d221cc9450f4510d64a295ec88572514ad24427928a56ca1ffc94528f502b64a280ac87d72514a2843e5928a49321efc945283d0f164a293348787251499043c1928a48721dec94524410ece4a292ca875f251494543ad928a384a1d3c94523050de64a2913e86c72514213435f928a45321aec945222d08ee4a2857a803f251400f422fab9e3834117823a86b30cfc58343578ace5cda0e7c239039e3a8c0e68e7e839f07640e7902486a70d4c7fd822b20cd0d4e11c82331f9507762a3835303b607747534353a6163fa2134c01504d202a21a6d16f02110d2e289871e869338744048dea83a741c47d284a520c906360c686d103a619f21a1c54f05e10c8e7e782371df50c6e18d8ff11dc608f47ff431b86360f0c870431b847208dc7994221802a088218cc5712c62555436c4317928a0d541d983ab0016005497b8ec50c2a1cec2558b2f20290bde28295552ece10440be42f185ee0bc423a847f1b050bde240848d092a35da178cda1091635e20dac6470151002e00588e9036a0bdc47282f1122a22ac0ac945b13e614e448688f7062e22444798003120d0c5e17b88e505e224541b181b51156198c0ac89f3121a0e8c16a945b0a7223dc5e795c5120e1b749ab4303a94202a2178c8ab05ee23940da82f111de2432178c30305ee239417896df27e602a2181c2f711ca22ac1b08945036a1ffc93d910511ee1fdc8b682f711ca0bc40ac940b24764a0c4298891021e237c29d853d2bae062437c88f1121a0f44a7d42f982fe0e8217bc1b5115601a4478848b03690bce29e8799097e1312178c1b50553125413a4019869e00620dac8fd055206d403581830572224447288ab06c249dc8b687f72ba24dd448342b98e7e5dc20dac00b036a23a2154c00b11d106d647e891511564dd448395b70369097e12f8fc1015106d60c188908017002c1da800b02e2064c00a80a9032e3bba00cc7392ee1002e00580150152065c00c80131156033c06382a905720ec40da8f570422239215cc00b04ea00540548575032e064c2b3890d0caa18a47a142a9832e53dc10883771eb9) (ReplayFast.packedGroup 6 0x8bc60a8261182e242cb8c4261869e05ca117c0c1042e05cc39f847f181a4d7c1544217868e05ce131821702e625ea10bc217002a0d540b9822f18ba24141304219abfe115a10bc263018205cc0018c14833b1d64a49872909c6487a0b9c0c1042e098c0ce8219055e303c0608c1902e6540c60b417386f6030400588f302e6273413a84f90222516c9e4853b091e302c41e8c08855f14e4060819d04323064131945b042d0866154821704c603040ce83770432305ca5689cd0a2621641ed955b16122f841c68d3284331bb4005921f113613ec165419d802a08640ce8171076a0c5c777421984c6085c00a83ab02e20ed438380150f5e42441b9837b17e5085e0608bf504c6085c0c089ca842f13e40608bf506aa301429e8625105245b40628c07042e53545ef421780160ce4177962d02421c9439d873d12a213fa060c2af04c60ce410b82190a7a23bc31883a1098a272c3fc817f10a613d4159923d0182033429089cf296e274c89a89d08433085c10c82d713b90bce077801e85af0abc13183390c61085e10b821904c60ce416b80c705e630142cf847f18c2310424a873f26be09d2179c2af04c60ce49ec42d7855e0ce466682632da213d425f91050a7a0abc10b833911de34b41d0925f0ff2148491e87510d76575c5fe8c4d183e0acc5b282f304e9085e10c822f18ba14f4131833905ae085c62442d7843208bc62e8263067214f499984f509f230944ed9715095d0866154822f001608640b982d7074a19141f2921f149d0e9610c82d700160d3c1cc8bc7078642da16bc34f045e08640b98c0304120b749f9417384120d3c005850502e5086616b82190c8a05c49a6421984c60d3c19c83050432085c5fe4219845e098c16b83a5060a516c62684ed04310e96663921f09c6524c25742d7ac0a0abc19c82d6855f0dac131422f8006098a0b9c7b90d9612dc25c85a7200a05cc37584e7045d09fe27684f913a9098e0358a8104c229dc1d4845f0d76575c53f84ed055e098c1d28729150e14f419c827e88bf0abc1d4811f093a098413183a50e52144c0af806b1502002c2458a7b08be29fc24d971510e629e42b3847714f9117e0358a81055e098413183a50e522a1c19c84ed0b161c9c22f449d84c201ac1578263074a1ca419c8a81150e2a141d4840302ca117e9018a8882cb13dc0b243a584c229dc15983a51512546c0358a8104c62a1c19c8d2c874b0acc1318a8714ea1cac1d482af00d62a0419c83a504ea0f6c542922308071aecaeb912a87b71be42a8811f0016216428982f509664fc43378ca3246612743e492e28753098453b806b1502098c5438339130a0fb4419880107520acc9378a74875309840358263150e29dc540898509f214f415783390e5209fe262920329990986157806b1502098c13f8a890302098454282ef0de2261427c834714ea0054543904b04ea48ccb06427f83020ea40358a81130a13e4157834714ea00541318a8700160ce476a827f0c5a18a435d912b14f609d425583db02de12ea1d4c06b1502261427c82af068e29d400a8263150e002c177845f2c5a29fc39d858d04fe09d435d83bd0e35098e1aa826285af13b429c84c484c729dc1a782631512546c16b898514ea08240358a812e5a472c3ff8a8524f623cc41d426394ee08243b982d7130a0d3c53a82af00d62a0419c83a924d6098c54293f309ee13c21d4c275074b01ac24a8a8085af29dc1a78a75041256ac0358a8114ee13e41a782af00160ce4882855514fe145c29d8a7b05ae2a24a8d87bf150a258c3788a790972123c13a42d7855e01ac540800b0aa21be422e960c855f01ac5408545067229cc16b898509f20abc53b82d908060ea4543834f10aa4e5c3fb87fb0ffe1aa49318821253e49ec0788a7f0aaa12dca798515074a2a121d4ca73067201ac54082d7130a0abc53b82d926020fb2157c06b15020d5416b82af150e14f44c284f910990abe1aa8a8705ae2614539806b1502100c1d48a85092244f453c82af14fd0ea69158a750ba629cc0ce8211075252fa16bc06b1502100c4278813030229dc2e98a7300d62a0453f91051066200442a8a870a460b5c4088a4b150a2164154485594ee174c1a78a75272e5cb2409c18114ee29cc0358a8115121ba41b4885514fe13b429c92bb1026250242aca73030229dc1b4806b15020ce4aeb86bb248a2a1c1a788f314ea2a1440892da909b0d1c4a045d394e601ac540801514ee08241598a8714ea24644c285d314f621344198801067249ba426c06b1502213453f884fae2a5832426c06b220a2a0241dd10514fd174e035924e880701ac4b543a5880629e2130c4f70dfe0ce43b48261109a174cb68851b10660dbc40081e7074909861a3801509ee1bfc19c8261150e29d476a827f0c5a1aec8958a7b250a5832130c3470dc2098460295c513b909861a3801509ee0ce429e87271076162c13086bb2c0618b45fc928512f1213653b96fd1399174e5438c6113ba56c462e457f8e720d3c78e41d78afe16a40eb85d2909716543c1877d0379211e2cd86528b8b41fc2e2908a9063166c418417d8a3a05f2422c6c108b1210eaff84508b4b160c20285a5251d20e68328f29045a3fe217cc36b018e0be2323c0bd0ca24d32114c2290c8d17f611485fc8b4f08a42d3434d84520d3241ac22921a1))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc06782850f5203e20b4cc7308f631d20a1d6a300d61de490180d516a205a47ad8211028506768d2961f1089033e05e864908b1023e2ab8509011214040c293750d1201ac0478759017a12a432480b7068a10c422c80470f52395c1f381090d3a157c11386870616480c18381c3031a2c2458b899f036e2c12047c5570a021424266818500d61534145808f25fe067419894b0811f061414580cf1bf6023c35340cf80d6061414580cf1fad06fe2d986e2833b19f4422417382d21a6419d8ce708f633420b4c341067e050e65b847b196504ce6fa80f19c2a08e471140b18a9a02c404d885b0661033e2a6809b0eaa25bc0218331058215849ba849b07ce06140c186932a6e1a84163830920f902c63aa8455026a155c284850125fd015e02b80a10a9a02c43ac80f117a2050c06795370d45033e078861d0a9a015c05080b10e82033c0c181328287155c9ba83990306153402b80a101620a14078824300be0c24295846d12c259bcb51918b134206740c68a4c81e3153402b80a10162060c035968320ba03c40af824302ea033c099d3a926a503c642d854d00ae0284058937503065a8c0cb89611972186482e815f0652112c29b832d0aae16040b480f081631d5419884d70f95015e058875500ae119a058c057016103c6a6681be8163155c9ba91332d4602c40a1813306da03c20a1c72301e33e3406d909104863c92058c46b08ce10dc49883992d460e541ad80b122664dd4286865f0aa6083c07887b10e1a1c9c3b7855911020b543ed827d2c9103c61ad806b2d4602c4899846708d64dd428485010cbe14cc0b9869704860a140ba80f1269e050c61b829705ce4ef214bc3a30ab20bb43938ad882e70d6c28085090a920a5cb4a8173212e0e8c57587f724b2521214bc2e7282a05ce574909681635a8c2ab817309a219d405887e9056109ee06e85fa810b4e7c13d8084846b260411a88790ac9098e59d8a51167256dc4d3422f885e1904225421787ea07362ed93ce837f0054180892d20e9067678980df1d3d05ce02b846a80bb025c02e801e82df387c710853682d3134c63141598b5a168a0abc6f10695055635b8744822f110c2e74115985a122c23a8d9681ef036c72e40c39bf2391a060c11f0de21e3417a82d10de2328c99393f90cc2543a019c03300d603040b98c1102b20b540aa822f13ae144c540833927e2085a019c06b018205cc608815905aa055411789d70a262a0419c85c1006631140c48107078e030c13a819d021e12fc263811902a22fac0b88067083207342068c2081870554060806b045e275c0b98c1100663114aeb86c51502002c19c83bd042d00ce03580c102e630440ac82d502aa08bc4eb8513094605bc078829704ea17c42f7915b1842047c131815102d205c464f88d70066030c23d8c3b037e0f3c005922f08b61ca2061c06b018205cc608822f150223fc47d8339022e045407b87a501861e140ab958a852f05bc07884a300d603040b98c1102b20b540aa822f13ae144c54088ff11f60ce40ce810f022e046408a815117d605c464f88d7006603dc3d280c30f0a055cac581cd82aa1bc464f815905aa03040358a8102e630441ad836f06c20b341688c5517fe0c742d9874f2dce4d6c0e682b2833b03040358a8102e630440df836b033907363c88bd4837f01ac060817318222a0419c82b3037d067603580c102e6304454083390f32314c1a781be82df01ac0608173182205640aa8a81067205bc5f5915b06ce04642f88275033a01ac060817318222a0419c81bf9a8a2ffa0b7c16f00d603040aa81bf0be217bc61085d70de208bc4eb811f0946056416a851302e605440b88c9f11ae07346df8459079d07360ac82d5018201ac11789d702aa144c0a88b131bda37ac7cd9383039a07147cf41bf818201ac11789d7023e128c0ac82d502aa144c13a816f02a205c446b81bf11ba056416a80c100d608bc4eb811f02aa144c0a896d70826177414b8ded1bd617e214bc173052106fe13a8155018201ac2f4858f184211642428c2e82b303040358a81037e2ffc0ac8173250230420dfc0c100d62a040b98c11067206fc90182178b3e31520dfc0c100d62a045f5811902e64b5c608419d869e0acc3cc8c5282ab03040358a8102e6304447f88fb067231440ce8275037e275c9768bff069e0acc629958502aa532462a41bf818201ac628817318222a0419c821718a606fc5f582a9064231520dfc0c100d631440b98c11150206fc14b42a982e601ac060821718a62a046088293a4060986ae18bfe842f0304035817318222a041a782091afa2ffa0cec26305261fdc92c916d018201ac1308beb042e0bec90180c100d62a040b98c1117fe0674b7d8104842f03040358c51150205cc6088c552d8a4e4410b8c52852703040358173182224ac131c0c100d62a040b9836b18210986060806b18a22a040b98c1106720d9c16d822f13ae0e7c0dfc0c100d63144372817318220b6c540811906721fdc3fd916d104248ec8848bff0a320d3c62981bf05f60a4ca5a422f824e01ac0b98186833f067c298935e842f0d3c5ff4173818201ac1a38bff150201ac060801506aa314c0c0843f13ad030613182170182098460b853d02e612442458625220a302460589cd2e2a303a0b9c0c1042e05cc49a8c1882e7030410b817304c6) (ReplayFast.packedGroup 6 0xa1441140ef901a0052072c0dd01ed024e0ea80928133082404c40d1802a533a056c00b015900d601a971c819f065c0ac40a78c6e187a051c1ed04dd006600c8826811f0b0400a4087a9620972042c00b10c901c6341930880d702e428f405f814615ba02ec0cd0cd603ea02bc675042d014e39a84e68027017c89b8a7900be060c4c2807100be017489b8183004a01ac2a6806f010e023c9d4966d00261cbc3b187610d76014c0428ea91bae0344aae8057014d02160af86af010a4d4cb60405381ca392475690970f6a1abc3178838802744dc035802500e2017403780cf275259b402f8087011e060c29a87350e72014c0da80131d523ab419d8a9c802706d422380850d5e1e8c009805910a2139c34b81cc80a71ce429a853100d659b403781830ece1aec0728ead010a0164029846708f6121c56840e595d22a74370868081c7139c1e28762819f4ea4012805f00e2021c548805d011e2a5c173806f226e01acb368a9307923ab486181fd212d023e28596dd14e5021e1b484fc80e3017c0678a8680bf033c89b8183004a154c02f93750e1a01c46b784871b2101c61738879010d017e047805f06de017489b80250aa64dd407180710e6224ec9e987f70f825cb444281b5050a0a0a071c557099a4dd49d480250a9a557405380e2811f017c088805d226e00942a9805726ea4ea404782f701c601c2047c06b0e5e0a142c083030326151a038c071199e21e4662407180de01c42438cda80e304441b795af2411017e02f805d226e060c012808f00e2015c9ba93a9090e288437080e3170227ba071c06b0e72057cb6a9298811f00942a985cd2d762782038c071004a060c2438a2114361b84044c0c9011d01c602f805d0306009428596dd13ca11d44f1405fa6ea017c953881b0ed24bccb6491370aa600940c185cd094e28849d49299085228ca02fc0cf226e060c012855326ea1c344dc8d4f10f235ba02ec05d0306267c02e91370306017c03889ce80bf038c1b78183226e02247558e9b00be031c73a40e380ba060c89b8025131d01760c19137004a4dd402e80e30ed256dc13184871681038e1718d9c81a33a34035854d0bfe08acb7980411cf101760c1913713024dd41cc80250aa60344145805c81a34ea49ba8183226e02241cc802500d603447568ae905ce0c24753405d8112017411a8e9a819f4dd406740d1adca4f7c9a783e328020f8408480070e824c42067c183004a154c06780d110f23524adf40d183ce56fa067d13700ca00940d140b79192099a043cd9d15b101969ba8c2480bb01b474d402b9c1e38541198e22804b06140329137085e15349d48557099a13443ac91332b7224a42d793f502ce008c02e842f0aae13443e580870ce2135426993a9226e0094015806b016e0e4cb3381550da60b4c34b8375212102de217844b045e116c2d0802080e70d043ac406580ca01cc012802b1b6244dc23d8d7280e701cc015806501f24dd40c28abd1a8634a4370808f870619ac072877080e700ac9ba802500ca01cc07c8183011e291457d8dad02220404a46408f81f2023c370836d0cd644444ae888305ce486c4ad899a811f2b8cb528a2c80e72bfc6e881830ba1019606a802526ea01ac89b808f00ca4fa40c280b71f120d0403940b79a1e35c456580b18682167a032c08f0aae143489b80b701620192047c5570a1a4ea401284eb050a023a058c0b1016e155c286913701aa00940358185011e2d44067806f1a262abc683872702220342067cf791eca39d40f98f4704563e2205bc5570a1a44dc9d480d500d6023c067834101c6421c06e91471d520b9c0fe90bc804b00ac03596a3226e155c9d484cd0a1a009405b808f019e035407782e702860d0407190bd210e03740fe8ea8828701ac07c81430b222b3423d8ae282870b9c1cc806f159a04441b587e10f7645b43f387f7073a05cc90182a52d9e321207cd5252a7d03be89b96a326ea00ac0778d6f08f636b2077d6a30aae1434012808f26ea4fa406a806b226e4ea406780b7068202c47ad821101de35645658ccf2406180c64140ef88f6339457092030b26326205bc5570a1a4ea489b806b016e00942ab850d226e5a8c015806b01aa451c0718607142d038e1a08f88816f033c0474025804a44dc9ba81851a1e5a8c039c47b1a4d009601285570a1a44dcb518065830a280c23d89fe804b44dcb518025030a2abc23d8ab2804b06142ab850d09aa134c26893a9226e5a8c035808f016e05a4067802500e6038c05a806481c74bfc07193f5008e05d4b45815f2db5038e2988449069a1dea039c02500d644dc9d485570a1a023c06796a3016e05a426a84d309a24e74032845908a614c43bd86970eaa500a032c0bb02ce05b400586e505c2044406a8b5106fa1f843dd929f0fce126415685d900ce0a540d980ef00ca007a012c06b226e4ea42ab850d011e033cb5180b702d20b8426a84d1099a10ec2a681930f524e748f880f90176059c0b6807303c23ddc14e81f103e603545a880651efe39b47ac8f4d1efa3cdc00f80250816063c10980510776160c1e580e3137d01ce0c981430d461a9c0e381f903ca03545a88072828719048ea84f308561ddc35240f988b2114c299871302e9033e05e8649019e0a143d48266816f155c286808f005644dcb518699275201ac9018143017a)) (q (ReplayFast.packedGroup 6 0x4c01a80a78aa6576201ac0130032006c01a8bb1002600cc044836f0cc611fc05380b117e227ccb9081530eb2369a058d3c70916124460d806917ed029e5f38c4111ce3072044ca73150e29e41b488e6806b00d400980190036002cb8a80a72b92027c04440a78bde14142a783ef24823e0c09c817c813f004c04f848b1869027e1b480132b2a2214400847f091657cc6158c951619022623f8be680bb1554414925911c65654543405786d20d9c544404d81122a1a01ac0130032006c01a86430b2e1664abe8056806b004c00c801b006600d4026805780ae0224245834100ba1afc61b408997e224bc630405d868223bc35f8069180d015e5448a7303362a1a026c5050f7221cc010831b007e1c3a01ac5e3073200cc01a804d27961b3443992df2afa1c6c17f828502da03aa026c0350bc6004c00d955104fe1554414882d1066496494f8801009a015c4e48bf10e4e1f5c3b784c30cbe4dc434f82851609015e1b494df24e62772026c01b0026554400c803504fe1554416929f0bc600cc5f98c4d13be0b6408992c51b524d4458d8c2900ce0a140d3850f1376081c34f904704bd00d601a86cd2bad00d628985e30afa158c00c801b0dfe0e6434494cd072a43a4875804d2d9616747fb90e7006a1f3441280570c160bf407b405783a20572026c03321a6144c00d90ed0e321c6c9fb874b0dba0b5458c8a8725e22fc200dc0330016006c2af85610c7e157200dc00b00664e241cc80130032015c3c381b50ece1d8c1c787370f164e5c2a5805d0af2027c026808900360524acc408995122fcc6268141186d017600580332712004c1cc8057036a1d9c3b1878b060a1cdc2a58787272e1c9400c838f017e1d1c13f8d1d216643a48758555032220a492c876f24a61db447086e71091015e019800b00ae02fc35c80e30ad2017400c83990066002c2bc83911536434cbb4833b035e29d406c8bde80bb015c0098019073200cc1c7939721a65da419d8bdf0586272a02bc03300320e64053401380320e64019801318aa0224540805700ba2fac08c819b05ee314c5ff80a782be1ce492b92990d861ad4a97405d8026015c00c8c5515020224019800b00ba0bd404f80b118a5027e28985412d8615842b880e280bb004caec40578032004c62a8a8106de022400580f117d61bc40608c530e4e570c6ce80c500ba2ffc16a87f71876029c04f849b0a0a048c4b4823b00ae4ec4589811f25ea275a04fc013003231540608c530e4e2a041b7805d18761d6461780c5102e367416a80f117d602241cc8c45013e061c2f88157192a1aec1b2409f8026006462a80c118a61c9c540836f00ba30ec3ac8c2f018a205c3fb808901e22fac3788b1325ea275c2898ca3023e1aec04f8c210bde2e0c2ce91208183004c0788beb003202241cc8787072603040c340f180262a04044801918aa00cc00594d50dd21f04442959518a61e1c0da8bff0ece1d8c9ea86c90a8e30ea06cc36f25921fdcaf940898032004c62a8c510dc22a0406c80891875036600c801318a231540198a8105f61d64ac2826518a62ffc0af886280270064012801326ea202a064d34d20f608ba02fc25f1c4a03c200cc05f0032576202fc01900be2a040b58c5100660becbb98c53027a3084b8a977f2db234d461d80c90bee03645f5413d8032017c019816b05f65dcc6298a8104c2017c00c815f0e7e1edc09e40d98032017c149401982d6017c0c18025239e05ac0c196a3226e006406c8033031e29e454281e700de06cc53a93d7099242f47548a7f12be1be43ea41b382d6063c54286890616480c0db8a72831f05acb5191372d4a1aaa00cd6a3004a05ac2a883990066002c39987210032547c25a86332ef61dac311849f019621420b5c05f0066002c0c7816b26ea314a0c7c05f031e4dd40d985f11626456c171814313ad06ce0c782d526ea1bb402f901d27e21c6c4eb843d0a0a1aec9018c4517fe5c34437916d24ee2a020c7c05f031e050c90193750365063e02f818f030621645408beb24922ffc39f81c326be30ea0e1c05f17d62c4c31a91008367275c54095c117fd063e1cc9375030d05fe27c84f713b505ae39994410ec100ae30b9487005503c6a9b809b05820cc42b080f10efa37d20a7c0330ec10336083816a80bf11fc0e383990366017c0e180cd071a05ecae18c0317f619dc76240cd86d61cfc0bf935f00d2063c0668be713a6046427c8857051d03361b580cd08e227440a783ec831f05fc39f935f10b20dac23f80c717ce063c587417f82f62fbc0348c33018e05ec2388c3f06d65d840bf916d254a20a458b83ed0906276c64a8c24838f06cc02f81c3038e0cf4901817b06d6300c0a189cb07da207441441c78366017c17c81c38366017c0e18a85038e480c0a18a750f12261427c9260838f14f453981cd038e26120e6c25507d9071e42c915f1495070e0d9805f0386480cb8c8833100227dc53941c38366017cb8c8833100220ac91e86ff0a7a29d4936840328460a6a0d9c00b00665dcc39984350ec25104a728003149d017e543847f18821804005805e834733bc61a405fa6be14c433b943f08ca122402f418f82fe4a920b9d6d127c612fc9bc41699f06126c281961727621bd41eb83152241056634785a482ab08b41534143a4060f6a080c00b0c4d03ee2b0831881ef) (q (ReplayFast.packedGroup 6 0x2fe0098025002a00cc0448146814f004c00c8025002a00cc0de82bd012b253453a837d17bd01b62b190fc80bf04d4003892280a700543888268802702c4009401796262c145259023133d004e00c8025002a004c02987110c2604d40078017024a017c0e48019001e005c092805f1b76009400a800707b200cc0af806d076e0ec434d809503ba172a04ac69b0d2e002c5c9841b12ca477428e83330b7e0d8a036c025002a001c1ec80678066457202fc025002a001c1ec800f003200cc144804f0bce54b410184470be65774102856b0b760fc491991c50dae529494c89590ca9014e0098025002a014c0d48289004a0054019805da10e0a1c78640538026009400a804d80660c6a01ac8350ec5004e01280150eaa006400980332a6e059c0b6809b0d261eac0a2866d058215842b8877d00be0a241db83b103921d2440a964f0d6a00440119345000200d458980f3149500d60e78dd51bfa09dc6f8401b806654045ff8c53067e417a00cc06f014e014c00d80350162275c0888c5118a6009400a8033120a2ffc00c870918a900d6012818100a6006c0538025002a00cc0bf80c7006a0b540278ab100ba480ca47804d03b201b423f932f17f5017602e88db0bc900d6053817f00a6006c012803300ce00d4b688829018a027a033c38916f2048202ec17f006a5b44414882d018a4a7c4ef95df18bd006e0129359014e014c0c0801b00ce122c619805d186d019e0638025002a30bc4eb8c5518a202bc088948d0f761ef494f87a1177a121c0708b131842019c04a401b804a0054019801a814f009400a8033014e006c02980a7004a06141778bdd002a002c0c080bf1842314c482847b17fe30ec0af842f087241ec064845b08964ff46c040bf8922022c4e740a7804a06145ee80a709165852053cc1b092230ba029c05300de2a02029c0a700a6292c0588985017e0ba454240b183020092053c025085a014c5258033001602fc54280a7150e11fc53e878f1225029e27c96d1105a4a7c0588bbc80a700940378a8100a610b2037c1850049014e05f8053150a29fc0128033009e0a24afb8a89002a01bc54392af0fba015c40f406f801614f48ed847f14ea29f40af84391225014e0198025009e0a24afb8a89017e2a14882882d253e2084415923d1052496429c86e109f2072c00a80a723b611fc53a8053070a01bc097960701ea12945438703277625fc0ac40a7804a013c14485392646476c54392af14e901be012801500ce01bc0368a79149602562f984210512013caff820c80a7043c53e800b00a6029c53f4053950a0254094936b106e2a1c35d8052817f00945ee960c81630444087800b012a29fc23f8a7d014f12440b48a78812b044423f85390946009454284f914fa523c5448095105a2084a2b86bb2256014e01991e514fa002c787805281130ec4012407397e229cc21f8bde809b0d6458c4025802629dc0098073182201344e684f90066002c0888025183252348b6882909165b4423f8c0b182e1e3c6064025802601cc60880250922302423f819f18190136012801314ee031c026885902861bb45848be129aa0df43de87db0502197c0a68780809b004c0448c1714ee031c0398c1118320e0c0264089802629dc0448c0b00e63044019977301e50226009807309163042039d375004b004c0398c11004a17aa039c013182a29dc00988a280bb0e0c0534057828e521c428403598c22a1c4ee96fd18b9006e5e4864524aa4a448da87df0f8a008200cc15f0e7e0e1ca1d9229066a52cc00b82228027006400d801308fe310c01a803300161e3c68e401b80e600d400d801306de11fc6ce848b018a0b544148491220a0224053805d00ae30fa053c0c51052025428c85170c9901ce01a80130066002c23f8a7d0f1e244c0094035806a2a1c0538a7b00322a24009847f26ee01cc53e40a78916004a01ac019006a318400980191a3a006400980a7106620040bc8759299a5c82053c48b092244141f68c3718523134b8a89de806b006c01a86f10026002c23f80a71882153c49a848b0922441461a8c2708ba312a053c36f2286004a026c0c5105205ca01ac013003200d45428c5f05ba31741b7847f2e42013201ac035014e004c00c800315122a1c201851b0736059201ac013003200d404fca890006317a029c76100a61d9a044c00b0de2132c9198c1e80bb002c61984cb1859015e6128161189100d61b683a30fee1ffcbaf925924f64f8c62e401b803600d45f788b9002500d601a80190026006c02b836900ba5d7c16e405d8732066c1b483a32e5a0b6c2398c03150a31745c2847f189230fc24d8189020e153c129405798be1ecc5444035802600d423f8be70eb2243a01ac01b0032004c01a847f2872013661f848b0eb230ca01acc5f2d922a2200dc013003200d400d8be9220a20a45f980c514e5006e00c8013006a029c00d84f509da313453f8c1f08fe03642f78c39079a2c4200dc013003600d4aa8855510662004414925900ba0064009801b006a013402b95952e421d64ae4405d8032004c00d80352aa2022413f809f00ba318204fc01b002600d4aa88019011209fc2aa8833100220a492c9595220e277a044c019002600d40448c4d186e2a24ae484ed06ce046442b95f3163632547e140898026006c04f80b10111029e0538012806b) (ReplayFast.packedGroup 6 0x126c71e413182be15b2097c00904e904b601990e0825307e43ce409f881216a404f85d4801b1b3c363800d047504963ad850f0e361c742f486eb09c9048e00586c50d9a05f41fc823a8027004c1fb4121aa3e18341e041198412202208bc7390ebd032e8d091d5019504567208dff0472393207bd0c7047a3c5a077c7df0041030606080ef047a08e476c40ef842a3faa064cc710bf902c63e988250fa2201c20489370c56075a04fc83f100e02bc49b4095a1ee1c0487a40919bba385411b8df4811f00cc8434019811e1d1c00c849b0b42127c26b84cd1c5a2ad404886d9000219e47264091abfe0932047c033093600642d0849f011e024436c801909364f7c29687f0811f0064aff8019011e012424d93df0a5e12848ef86d4811f025426c84cd0e3e023c29687651c6e392c72a870118b9023e00c95ff09ae133404a8019093610941f4808f0092128404f80810de604343a0409fa34a006204ac01909364f7c0c9849f2bfe46942f080bd07a50246aff8018811f0064aff852d0a5e38b411f83370032005426c84db234a07841678b43071a391201fc0b3003d00ae0198174803338b424d84a100320114086813f0032011426b84cd084607d46ab401989ae133420f80190a5e4b740ba401989ae13340b680191eee093cace84228033135c266841f0032133464f802b04b2064ca438041094202cc00f96332d120d2429687650936388c7158c4a80570b7c0b8802a8033064c25084cd003200fc020961f0efa1654b1980c8807f006429584d7099a115c1ec803b08461e0c716402f9c1e37741188e148033064c297852b017a115c01982490c7a094436a80450a5e1b5424f849b0942135c2668381021a0fac889401380263f1c11b8114802300543888ef2800b00540028011001219645ab808e8023001400a8011068e1c42008c005032e00fc00a8019005e00440078007074e1af4047d2990e2100be00a803f1df100660778014800b001401f803310a20052002c0330009004e1fb82310229001601f8015076e0ec4009801909ba19641448ef30d361a5c0c9859b0c5e02440d684f32d160014adc8f1d038a0484017885f293900be791826d1dcd0066009803f00020ec41db8181002a035c2bf80190c1e1834319802f0ec2023c31786bd0ce607841648efd1e4a4dbc187827113fa398c765812b0129023e7798014803300fc00c8014805f005401f8122802700fc00a80b100261d8439b80199de600542cd85c305120afa009c0b1076e00fc0c28001002a08c432c869705121a6c00986550c22006433e8091035a1e540038cb9011d004e11882370b36166407b8fc9013e004c017811681630ec400a85970162057c2bf8cc30ca902c600a83b10b2e195c08c8185000208c41db80b1051a1a6c00c862f0b8619f404881ad0ce6137432a8421000a001c30881c519720b2400e83fb06e24dbc36f40b1802a0ec401f8001076e02c43398ef28163165c32b811904623bcc31786bd03c20b2400e936f015e262456d401d81623e8c8298e892092354c3d2801c824719642e18ef2824314fc72d4119a5de15bc2ba8654822b0fdc77a822b1db1044e1db80fa821f37fc700853681f71e9c420823701ef3fa480187011ff903d677c8014813f0c8c118822b1dc1013e02785c2807f00fc1db809e81df002432c409faa6e521c00a81711fad00fea43803f2a6e00cc7eb8014807f0ec401f801500121964a2387c7001600cc94c8761078a06140c0816d083651944b682fb060a155404f882924b209d4077812d121103c601983b8811f074c08a403f807e1d5c019801502ce1d4c0048229290e023c07885371c82383c1158dfe81e3153c2a682f0807f05b42cb80150caa183c32c882f29e21b645be80fb0a0a00fc9e8923309be5bca075c0410576196a071c3d9108503863479043210a08ac7ef40d9864e0c948ea4097812e11a2064c0b5003d03167b1868f1ebd03067f98f21046e433a05fc409126e00a43cb40b1a05208c4805405f8eaa017c10c40a78ac21df2052c0a508f2123c61d40a5984211f460e40838556020a048c59b008a06b2009c40f002608c40484095a17608c478a409184563b72047c6590c2247942cb82be802f1d54194801681130d4c0c5406f8fea0052012c4610aad006e1198f3280330a7c00a40178eaa1d74052821e80270ad477b400980de0022008c613011d002601280150066004c02b801b002600cc044832f00121adc78e4009804a0edc00c80330036004c044832f0546002400893870e7e005414480730382060400b8083031901ceb0e81ab0012475a02bc0571fad006e0198001012a00641cb80bf014e004c01280150066002c2a8801b0882188c32286330e6619dc043802b0195006e01280bf0026006400a801b0162076403984f901220cfc54393950261024600c802514ea12445008bf7160e17cc144804f012102fe0198013004a005405386c10512015a04ac0a7004a0054019809512aa1b0204ac033012a02fc86940958032025205fc013004a00540199517051200940098033002a545c05386970032030411b80be8183029c0098019004a005401986150d2e02fc1159062817f3f1c7fa827304da3d047028fbc814f004c00c8025002a00cc05380bf012a1714144961f21a60304119822b1fe503067e3823920c1)))) (q (q (ReplayFast.packedGroup 6 0x54dc0c896c0812f0004037815f0012001c00a80f1003604cc04380170089006e00a8097000a54dc227801b0342022c081409780e602dc20d811280df00240bb401b8836194a008c015009a001e0088015030a587c0034011802201bc00a801b1c5e38b400b401b803601bc060401ba90e006a037c3b10021007611890428023027c00a80970512043c078806f02520044a43869f0d260074b834097830a001c13a8015013e03e40778041014e1c3c4d28c7102ae5c1c00e809d01e205b40c081f301d6025c05240eb81d6005207cd53702ea15fc3a1884681df00547bb87eb01e1029e04f8015014e01040ba853101c50076175801c814f026c05382c0814b035400a814901de02940b486290256451c7ca40ef81f2199c7cb409f830a0002014cc4500d229fa00dc185000f001c00d857b0029006e00880152b3a06acaff8165013e1c4c00d400780220054ace81ab0f0657fc000815f000e03bc107802882cb004400a959d03561e0caff816481df05ac1d8817501de0604b1a416b87625c1a0b2c1f103c2072c00a809f041e08c400d8173035e06b47768f171d9e0014028812b02d500ce0198164838700ccb4b4145806605120e0c033100500be019802e837b00cc7ee40e180660382064c033019102460198090826700cc0994115806604520dcc0332e9903ee01980fa836f00cc7054121806604820d9c033232900d60198034811300cc04441b180661b520d1c0330fdd06860198616831b00cc3ef418b8066212a0bac0331e3905ce01985fe82c300cc15c415d8066548a054c0330151056e019821a82af00ccb20412580662142087c0330c090426019831281eb00cc0de40f38066436a05bc033016d03be019968a81af00ccba74099806654b2045c0331bed021e0198e2480e700cc043406d80660e9a02ec03306bd014e0199084809f00cc08440458066097a01dc03306690086019832e803b0054aff81b100e6100433484bb00da196a008c033002a00040af805d000f00cc00a80050e264b941ec4001806600540458001002600448434001806600740038000803b00cc008805302e1001e0198015000e01043f74007806600540458011009e06044eb87ef000e011401987ef0bfa00ec2e440118066022c00a80112b3a08840008013009e170c3f781e10082011422283b10ce6035c810801d2a023bd2008c033011600540088013000100460198011002a02640198015000a18e44ac8225004102660778c6680272ffc19f8c52802300cc045800b002a0ec40b680110132004c810815700090046019816d01e6004408440f3806605b41db808b002a03cc087861302c21eb438d80f518a103ce019816d0249022e019801501161f74079412580220492079c033011603cc011800502b903ce019815b011600541cc87ef0082011463383b1000a035c079803302b6022c00a87ef0762170c0f0804f008201142228673059229d4a5f8a7282b700540ad80578066015a0b8c03304be008c002415b8066022c00a85fd0fbe001c3f78ef8811700cc0ad801501160cfc000408b94ea06044e5808b09162fe20adc37f150e301427c808b03450526019801500023a341198eb4828f052474b4125806600d400a410f802a05b402640c18066051c00a40a5806631aa04cc033021203040d09020812700cc0ba9122804700cc04c8021001254647eb40218066026401080330132008c39c881f00461ce40c2810f076e060401987390eae1cd432580930016056c23781250e36134405283ff2ad9056e09e8c5513ae3144a908bfe827b1254097410f80660042011c02301ef00cc3b14023804600cc04380af0021008e04c844d004602fe01985291c22043a057c03307623c72011c0330ec2113432580af027a008a057c033089a056c0578761076e02ec05a800b003e18e40c283c107f2008c3ad84cd015655b405240b18316383a057c033089a063404c40938126035c1d880331fae0262049c0330132024c12f80870c2e1544399816723a900963998024812b00cc779409380665dcca8c809880c30fe427480610b7d00a604f8015005246340b94029876e005407b802910be08f40b88eb4805300540498029047a1dfc04a409f802a072c0fa81e103e2027c07b8093005208f475a90f121ea40dc02880af017d00a67948f331e5e39947768587081200a402885a90f25024e00a81b3047a3ca47978e651dda0144058809307623c920d9ceb5012a04ac35e8fb2813f0054002843b00be00cc2ff8efd20ca415c80681ad126e014404f8805017e1f3c17081b8835f3ca41189064835b41ac1188f2e835700cc00041a98066547a0d3c0331df1064601986bd03223be20cfc0331fad066e019849f0c2e065c309823a832300cc35e9158831f002c11d418d8c2e008a0c5c0331bfe08ac720402582ce00920c4c0331ed505fe019814682fb00cca9e4179806600820bac01b02e741bc11e8efc803708c400d40959d6a43c487a8f33206e025404f417183be43d20b5c43b017d05a67d98fb50d163ec2009c711002505969139084803b08c400e41618b2e044a0aec021002905663e183c08227184c32940f5802a044c07a41578c8213ca0a9c09b0661053636386cf0475052611e8e5c828b200c34885b0814b0294097414381364e120a0c03b07b1027e2c1809e827b) (q (ReplayFast.packedGroup 6 0xb402b4035838204b200fc553186e1ec455680b11a01005e9ef91910092064c0028351006a005c12781f1111e01b200bc00d009201a49ef91910b4200d400b85ab0d8e12dc1a88503032600140358151111e138408d801f010200fc07a4081800a459410e80ad07d6082c2dc809880d70034024806927be46442d0803500d60204041c5290055020600681930092168403493df23220d4401a85ab002e01ac0d480f50d8e140cb7184b7010618641ee808081070034024806927be464401a85ab002e22b404c408190320532035c3510b5622b400b819300d6060c002808104ea02a41a1804b07e216d48ec40818fe60352035c005048e04ec1a881e30b561b1c28196e30326553c0548503000a0fc4040806b012e0a8200bc5ab0d8e064c002835d07e20d4431d83eb0eae09241288503032638bc8228083002e16f2041ce2f041640648ec826d0b6a428a040c5510dee13a201ac10727bd003601a813f007a06e40028035007a56d400595d725f21b1c006856902b5003601a95d70d8e00f4ada800b0102001403c806d027201ac0068775054102060028035007a56d403c806d007e128409c806b0822105c0408183117a18ec0da861b1666095c125800d11e61b1c15083430afe020c37e80ed04e900d601e81b92752015a00dc54d00ad0016046800501ee1ce400d818d02fd006e01a8005800a050404680912a6e006a00cc70b00320044297852d1c3a10140b7401b811a067c0a080058036023400240418a5601a4228401b8082006c04d81350191006e0208009011a006c44580f70142045a00dc08d0035010604681250082068a050c0a1194903ee210801101f610142058e9281f710840088e95080e424a07cc14701f1024e249812e806b00d4049408b8a220042022c0450c1e18442b485610336022c29b40f3a0723da41399078811b002402e4089825a03cc0468691011103e6004805d011d021e099808701f1038e29280e281f30cc402240f1a34a02da041c14b0105014e34680528133012c0974097812e15fa048c073013202440b14017823a0de424b801680f701ec00840ef84a21162075c3ef002103a62848010819b1fb435d83a30ff6208438285c7018f44dc00840c3a69a0352000c001222903060008462817f000406140b9800211ca058c0012d5902be00082908157000460640a78002348a04ec00117e9025e0008394812b57fc05b406f8a1e2812034c49b00321ea2033c18b008901962108010807714c407b40258102004200ac42f281200460978a79012a005400884951842060c9ba96c9142900460088be2802b019c04a96a526ea025400889c119050046008806f1851004604a8011002a29e40bd8c210306197404a801500760b9c0128c1d14f204443cd403b8022005453c817b013a3082012c015002229e40bd8c2103061bfc01289ed0b9a225439f96e702be0e2c01d842f0c32025a012c015015629e200aca7900ca004404a8c2111de2fdc61080690d120a62008c001184e00942608c27004a00540084025a406029c24684811582009460e40a7a6ea309405380abad4a0252053d3750306154c04a85cd13da35f408c4015818e29e2008cc210d12005453c811f0df202546108003002235bc05382f5220a20a48b687d9020a3344b73838b0cbe248416840119842000c0088c24802b263400187e5142e005450a40a7927a358c0668d6e80230bd4008409f867a06aa037c09f013a01ba04fc12f012a0db404f8665014e1dbc51b85210a2e12f405588330aaa4dd461040ab8f824cfc53c40a79106486c5f28a78814b3b34172409f825e30940378183012a06ecade8094813b060c4e740978cf628d4b214025885e155c9d4802509a217d204ac001181101be0978067892a308202fc36d2a7100fe05c803e80bb0004a8c40578002061a014c37905e5008e0af805c8037069c02f8056802f04dc0154015a7de1ccc0d4814f0b2e1b0c00583de8023002c399814f27de144c0558120800f454c027400580ce025a000c001076e001c00a81a700020edc0038015012e54dc0038001002a0edc0cf4001800e00540008179000a001c000809b002a05f408a8330800b0044000c1850036000400b8005000e00540af802b00521ce494c864b0c72008c0c883b1036603a4a2a86b10dae042c2588143075900a600b801b000e00040028015012a184c00487ad0e9a03ec62880691509005e0028007002a54dc01181850002002c0b38009101e005c014806e802f001400a87ad0052005a04bc08f04824282014c097000e0054078828d02da00043a1873f0a4e14b405a815f002a51cc0bc844f0e9a194c3cf84bb0576057409780290d1e394a04bc001000e005419583b1033d005e000815f000e005400b8009051a38b47178715033d0136004828c802f02d400b804d051206fc102404d8ad2005440782c102f1005e000815f002a025c00b829d02f211340264017802a03c47168e2f002e067a04bc00102be0054037c4310ae21584026861302fa04542b6404d816202fc29b401b803601bc02680150512025c407800106ae106c1b18113015d006e004804d012e0004003815f00350136003801502f201340be811502a5025e0378001000e31c400a80050c72008c0cb929502b21334267816280df0004003801500de025c0b880352532) (ReplayFast.packedGroup 6 0x5b8c0308247016600fc05f81ab17820c7c014801f01a200c2030c193010601b40189405063d01762d0804900c6005c8d28069032602f403b805d0216041caeb808300da0184a0281f1063e479c652405d8326469405e80770b42012403180f700ba09440f881f500c203fc042809100210186304806c80bb02f40c991a500ee00ea015c02b08aa10c40c74043a28a16d411d4017800a005a011c0230005007e021801e808f064c08c804e8087010c18840418332065c06b800302120104021c30f061a413a020c199032e035c0018311021100ee78680df1d3500d62ab8056805715ac2af8005006a1b6401d93ff08b212c4015403b8ad6157c00280350db221dc282803b0bbe02f402085b7011a0262020c12f092603dc08240358086010422c812f0abe02f4228877d006a10bc240805e80830104021c03b012602a2020c0432bfe00ec0d28041025e157c05e93ff08aa4d340d88525008e01742dc85b50b6e0184256806302160434b1a809700de034c652406f83e2592405c8901218901862ab84e9026e015a02ec04300760104aff81a5017a4ffc22a8525086606c42af800b013207840f98eff013a018408595d70145011e2b4855f0dde01bc08081f103ee03d465280d323ce0ada021c05d0086011c9ff802a80bb024c02e40a3825e15a42af800b0a3a16d437d895f0172225c863405d80ba00ec2af80af0146015a057c06300ad01762af805d017a4ffc0158047010f155c03ac0e90a02042a02ec00900ba02d4046808680bb017405b403b80120304057803a80c3011c2af85bf00c201d2060c0bd033a02d4026808680eb01d4213810a807703c422c4005821e001405e803b08a9028e012809c80c7022c283810a80a7014c09640518d1202ba018c11d0275003609784930136018c057805d01ca090c127800d014603040f581ff018a032c7c98f551e8a3e040288589006205b479c40cb8d1a3d841368f52818b0444739400d825e026c031805d0486039405780dd001a0314065868d0d1e09cc83340cb9d661a4475740c583d609e4745826b1d01018e097809b00c603740068e990d1a3a5ca9b82731d09018e09784930272026c24680a31eea06246f38de50d1a3dcca9b858f1eae19941368f4b032a16cc1df80631e7e072c11588a51ede113c61b83af0195028e04d812f01461a343478f7101ca3e3a051c09b025e3e443488f7501ca3e4a006c09b025e124c24680c5019a036c71480991c4e426ca9b800d212a046c6fd8fdf01c222940e881db202e028c079411ba12a04bc7138e290396046c08f80e123e2049208dc25b114a3f7a006c599089e00340b391a281b704bc057805d03d2039412180db0d2240cc135906881b740d4135906c819b030485140c5813604bc346868f018a54dc06680e501b607bc98340e580ba095a06dd53701b50336a9b80af019a036e139903e819b54dca899306818b031405780992a2615ca062c0c5013207bc2b940c580ba07a41008243206209ac833409b825e124c24680e5019a031406d811b0d1a1a3c04d8f2b01823c2204dc09b015e3c1c6ee8ddf0b1e018c2bb409b839604d4783809b014207ec7828073024e3b4a09ac05d03d209141008ee904d63bda08dc0db025e3c2c057805d03d208047758f2d0d2209ac79882451df5031609780e5019a123408d8ec31eea02bc02e81f3039608047a28f910d2216147c98155048a031208dc12f0d1a3e54097868f09260394066848d023602bc7bc411b8396046c7b8809b03f602847b780731e7e049e08988a4823704bc02e81e9048a0804062826d1ea1039609780df01ba09ec2a180af00ba1a343478ec11d7e09140f5853f04da3ae2066c12f02361a34347812701b603947308e5f015e017412281eb019a09ac72c4127825e1a3c3468e6b1ce239bc057805d048a07ac066826d1ccd046e73180db1ce504463468e70819b396c06d8e68807f047401f40bfa80a4f8401fc11b007d02ae2498064814b042c04ec075002101f6344805c80bf017c1a080aa80bf00146204021892a30ba00fc021000701f4093805726ea027453a801f00062f7a00fc9c100f9000e601812f0006007c09a92e106b6027403e82e70199007e04e807d05ce04fcb4a8aaa80070274052800300be04bc00f848119ca02fc2468cda80bf000c36d807c803f04bc03e889919fd000e03e800317fe34040528d03155a0444093801f05ce02fc3cd8ce88007017c68080031559017e601807d05ce017a052c12f013a301c052889900f902966808aa900fa0444052413f8e8e04f409f8bfe827b124c0634089885e022203ec9cb027a060c5ff407780fa01dc035413f980629d40bd8c04827b154c09a413b812213a209cc0eb08d504d609e8bfe826703ac008408981d6119a01ac0890069032e0b380ca825718840a24013800a004a089c005022502fe00286468003000405f4129800a20c2092c005108d048600287ac823f001432c4119800a0d5a08bc005101d045600287fc821f0014328410b87fa0f9a008c4250021041620e80108207107c00840f787a20042064c3d5002102c620a8010815b104400840a98bc20042050c5ed0021026e20c8010812f105c008407980f2004203fc07f002102461f9801080eb0fc40084031806201d2040c0050e2d01ae09f806c800f13bc0034017802e))) (q (ReplayFast.packedGroup 5 0x2c035800500060024003800100ea0292005c005085e114c001934d0c9e002c01e80868017124c00080e90265001605e8003811a04bc0008005000604ac8504003800a000404c8693000500160019537033e000c000844f01f600dc226806301c600648f84003800200840018073037a01a4347801d0065000e01086130eaa00fa000c12f0006009c24a8001002606aa000c12f090212540138003000a06ac00080a7067a3692000c0bd0046003400b8003005204bc24980510082013c00080a1015210bc00a8453003600b406480b10016156c1d9805523ce0de2015c039038500a60978493090212540138003000a0224053809f1b49009e09e812e804704bc09e812f0006008c05e84930076009601480568047023c24a8012801b3ddc0fa804d004d000e097800d000616b405e801700560094016842f00b600d2006c493002a0354006400389261204001806d004601f4017869300a500be01786d10112017a017c01500bd008e001806d0926116407b88d700fa03e465280df0da23c243468f0a8007008c02380310b1e0124025807d005e06dc0014031809e1e0c07a4023804602340334023811a163c02c804b0062010c226844f092600ac05d802300c2011423080e300de1c2c26b810280db163c036407781d20412003c689000d00963448024808f1a2402340718d12026a006c6890019004e1858012800704c4001406f81b2000a036c689022501ae34480fc80030c2c00040698d1204a2031c689024901860ba800280bb1a24277405b82c2000a02cc68902310156344807080971a2408b40498d120452021c689024101061858c9a807f1a240404035ac86000a018c363000500b6344867e8057057c001402980f201fc005806a804f0024077402581fa1f8c2d680cf09de009422c401d803a3c2a012c009009d008604a8458803f0324032401b8d2a16b43bb8041075d005e05e863d0589003e24680208013007c02b802d003e005c8d280490b42064c05e8009001e04bc00d872d004a07cc0fd807b00b2015402b810b22aa5ae418f851d0c7a012c34280f4804b02f4012802704a23292013c01b036202f49ff4025803602f404180090b42012400f801700d2016c02b807523ce031c08592870d5a579c091863d0185006e004801f26a612b401a4009809202f42d0819300da002408584ad003e00d2004c049017a064c03680f701ce007c1bc800904a200ec09791a50b4201a40c981fb012e02b400d91b709d21acc02180ec8013012405e85a1032601b407b8009003e00ac9a6810d0fc6034c006401f8b4201240318017234a01a40c9805d27be009c08395d7004a) (q (ReplayFast.packedGroup 2 0x1c400a80d48003124c000800b000a0092000c0070006000400480aa800f0004249800b000a0044003800d0139004600080eb0022003604580568017124c009800b0002019407b800c8027002c0008493003d002e002800b007a00aa005c0010026002c002845900ba16dc24980768027002c0358086801b) (ReplayFast.packedGroup 0 0x25e124c063812f001e04bc00280010926)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36538 : (runProg 6 (evenMask 217) (s36538,get4 s36538 0) p36538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h26 h40 h64 h78 h79 h80 h87 h90 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s36538 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,Z7486,(R u1 Z8 1)⟩,⟨Z1034,Z5013,Z1034,Z1034⟩,⟨(R u40 Z1843 40),(R (R Z5604 u26 26) u90 90),(R u40 Z1843 40),(R u40 Z1843 40)⟩,⟨Z2680,(R (R Z6348 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z187,Z3884,(R Z7655 u24 24),Z187⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R (R Z5242 u26 26) u79 79) u90 90),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u40 (R u8 Z2059 8) 40),Z5676,(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨(R Z2836 u87 87),Z6803,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z489,(R (R Z4452 u26 26) u90 90),Z489,Z489⟩,⟨(R Z1461 u90 90),(R (R Z5314 u26 26) u90 90),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2269 107),Z5751,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3067,(R Z6973 u24 24),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4921 u79 79),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1591,Z5449,Z1591,Z1591⟩,⟨(R u49 Z2524 49),Z5826,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3262 u128 128),Z7134,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7523,Z35⟩,⟨(R Z1090 u87 87),Z5033,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1886 u104 104),(R (R Z5620 u26 26) u90 90),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2734,(R Z6476 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z4116,(R (R (R Z7684 u24 24) u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R Z1302 u90 90),(R Z5260 u79 79),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5696,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2889 u104 104),Z6843,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u107 Z554 107),Z4498,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1500,Z5358,Z1500,Z1500⟩,⟨(R u45 Z2311 45),Z5768,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3103 u128 128),Z7012,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z907 u26 26),Z4940,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5477,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2558 113),Z5843,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3395,(R Z7215 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R Z7574 u24 24),(R u65 Z67 65)⟩,⟨Z1123,Z5052,Z1123,Z1123⟩,⟨(R u40 Z1955 40),(R (R Z5636 u26 26) u90 90),(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2772,(R (R Z6598 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z300,Z4294,(R (R Z7747 u64 64) u128 128),Z300⟩,⟨Z1395,(R Z5277 u79 79),Z1395,Z1395⟩,⟨(R u43 Z2218 43),Z5715,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2958,Z6897,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z603 80),Z4617,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1534,Z5394,Z1534,Z1534⟩,⟨(R u45 Z2335 45),Z5785,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3150 109),Z7074,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z983 u87 87),Z4962,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5494,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,Z5863,Z2628,Z2628⟩,⟨Z3467,(R Z7411 u24 24),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,Z7608,(R u65 Z128 65)⟩,⟨Z1144,(R Z5213 u79 79),Z1144,Z1144⟩,⟨Z2038,(R (R Z5652 u26 26) u90 90),Z2038,Z2038⟩,⟨(R u23 Z2791 23),Z6727,(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4423 u26 26) u90 90),(R (R Z7793 u64 64) u128 128),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1423,(R Z5295 u79 79),Z1423,Z1423⟩,⟨(R u107 Z2237 107),Z5732,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3005 43),Z6943,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z663 109),Z4678,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,(R (R Z5432 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u113 Z2507 113),Z5804,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7103,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z1016,Z4993,Z1016,Z1016⟩,⟨Z1778,(R (R Z5588 u26 26) u90 90),Z1778,Z1778⟩,⟨Z2664,Z6088,Z2664,Z2664⟩,⟨Z3560,(R (R (R Z7433 u24 24) u64 64) u128 128),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7492,(R u65 Z21 65)⟩,⟨Z1039,Z5019,Z1039,Z1039⟩,⟨Z1853,(R (R Z5608 u26 26) u90 90),Z1853,Z1853⟩,⟨(R u49 Z2693 49),(R (R Z6398 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4056 u79 79),(R Z7662 u24 24),(R Z192 u72 72)⟩,⟨Z1245,(R (R (R Z5246 u26 26) u79 79) u90 90),Z1245,Z1245⟩,⟨(R u40 Z2063 40),Z5682,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨Z2840,Z6810,Z2840,Z2840⟩⟩,⟨⟨Z500,(R (R Z4460 u26 26) u90 90),Z500,Z500⟩,⟨(R Z1465 u90 90),(R (R Z5342 u26 26) u90 90),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u107 Z2273 107),Z5755,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3076,(R Z6978 u24 24),Z3076,Z3076⟩⟩,⟨⟨Z830,(R Z4926 u79 79),Z830,Z830⟩,⟨Z1605,Z5455,Z1605,Z1605⟩,⟨(R u49 Z2529 49),Z5831,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,(R (R Z7144 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,Z7531,(R u1 Z39 1)⟩,⟨Z1095,Z5038,Z1095,Z1095⟩,⟨Z1890,(R (R Z5624 u26 26) u90 90),Z1890,Z1890⟩,⟨Z2749,(R Z6484 u24 24),Z2749,Z2749⟩⟩,⟨⟨Z244,(R Z4195 u79 79),Z7700,Z244⟩,⟨Z1362,(R Z5265 u79 79),Z1362,Z1362⟩,⟨Z2178,Z5700,Z2178,Z2178⟩,⟨(R u49 Z2902 49),(R (R Z6855 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z568,Z4578,Z568,Z568⟩,⟨Z1506,Z5368,Z1506,Z1506⟩,⟨(R u109 Z2321 109),Z5772,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3113 45),(R (R Z7021 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z930 u90 90),Z4944,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1653,Z5481,Z1653,Z1653⟩,⟨(R u49 Z2579 49),Z5847,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3418,(R (R Z7256 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,Z7580,(R u65 Z71 65)⟩,⟨Z1128,Z5056,Z1128,Z1128⟩,⟨Z1975,(R (R Z5640 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2776,(R (R Z6650 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u8 Z309 8),Z4322,(R (R Z7767 u64 64) u128 128),(R u8 Z309 8)⟩,⟨Z1407,(R Z5281 u79 79),Z1407,Z1407⟩,⟨(R u43 Z2224 43),Z5719,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2983,Z6910,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z608 80),Z4622,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1549,Z5400,Z1549,Z1549⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5790,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3165,Z7082,Z3165,Z3165⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4979 u26 26) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1742,Z5498,Z1742,Z1742⟩,⟨Z2646,Z5867,Z2646,Z2646⟩,⟨Z3493,Z7416,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3864,Z7624,(R u8 Z146 8)⟩,⟨(R u23 Z1159 23),(R Z5217 u79 79),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z2046 u104 104),Z5658,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2801,Z6735,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4430 u26 26) u90 90),(R (R Z7811 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1433,(R Z5300 u79 79),Z1433,Z1433⟩,⟨(R u107 Z2241 107),Z5737,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3018 43),Z6954,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4688,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1579,(R (R Z5436 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u113 Z2511 113),Z5809,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3211,(R Z7108 u24 24),Z3211,Z3211⟩⟩,⟨⟨Z1021,Z4999,Z1021,Z1021⟩,⟨Z1782,(R (R Z5592 u26 26) u90 90),Z1782,Z1782⟩,⟨Z2668,(R (R Z6168 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3578,(R (R Z7452 u64 64) u128 128),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R Z7504 u24 24),(R u65 Z25 65)⟩,⟨(R u23 Z1044 23),Z5024,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1867,(R (R Z5612 u26 26) u90 90),Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4070 u26 26) u90 90),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u1 Z200 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5250 u79 79),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u40 (R u8 Z2067 8) 40),Z5686,(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R u40 Z2852 40),(R Z6821 u24 24),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4464 u26 26) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1471,(R (R Z5346 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u107 Z2277 107),Z5759,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3082,Z6984,Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4930 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1621 u79 79),Z5459,(R Z1621 u79 79),(R Z1621 u79 79)⟩,⟨(R u113 Z2550 113),Z5835,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,Z7164,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,Z7557,(R u1 Z43 1)⟩,⟨Z1103,Z5042,Z1103,Z1103⟩,⟨(R u109 Z1924 109),(R (R Z5628 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2757,(R (R Z6532 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R Z272 u14 14),(R Z4232 u79 79),Z7708,(R Z272 u14 14)⟩,⟨Z1385,(R Z5269 u79 79),Z1385,Z1385⟩,⟨Z2201,Z5707,Z2201,Z2201⟩,⟨(R u113 Z2928 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4588,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1514,Z5382,Z1514,Z1514⟩,⟨(R u109 Z2325 109),Z5776,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),Z7031,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z934 u90 90),Z4950,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u80 Z1659 80),Z5486,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2604 113),Z5852,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3436,(R (R Z7286 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,Z7588,(R u1 Z91 1)⟩,⟨Z1134,(R Z5199 u79 79),Z1134,Z1134⟩,⟨(R (R Z1990 u104 104) u110 110),(R (R Z5644 u26 26) u90 90),(R (R Z1990 u104 104) u110 110),(R (R Z1990 u104 104) u110 110)⟩,⟨Z2780,(R (R Z6706 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4338,Z7774,(R (R Z348 u72 72) u79 79)⟩,⟨Z1411,(R Z5285 u79 79),Z1411,Z1411⟩,⟨(R u107 Z2228 107),Z5723,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2993,Z6933,Z2993,Z2993⟩⟩,⟨⟨Z615,Z4632,Z615,Z615⟩,⟨(R u78 Z1559 78),Z5409,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5795,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3181 u64 64),Z7090,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z993,(R (R Z4983 u26 26) u90 90),Z993,Z993⟩,⟨Z1768,Z5502,Z1768,Z1768⟩,⟨Z2650,Z5872,Z2650,Z2650⟩,⟨Z3500,(R (R Z7422 u64 64) u128 128),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3874,(R (R Z7632 u64 64) u128 128),(R u8 Z160 8)⟩,⟨(R u23 Z1163 23),(R Z5221 u79 79),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u40 Z2051 40),Z5662,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2816,Z6744,Z2816,Z2816⟩⟩,⟨⟨Z459,(R (R Z4438 u26 26) u90 90),(R (R Z7829 u64 64) u128 128),Z459⟩,⟨Z1447,(R Z5305 u79 79),Z1447,Z1447⟩,⟨(R u43 Z2245 43),Z5742,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3035 107),Z6960,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4698,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u23 Z1583 23),(R (R Z5440 u26 26) u90 90),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u113 Z2515 113),Z5815,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3236 u64 64),(R Z7113 u24 24),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1026,Z5005,Z1026,Z1026⟩,⟨(R u107 Z1818 107),(R (R Z5596 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2672,Z6296,Z2672,Z2672⟩,⟨Z3596,(R (R Z7460 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z1076,Z5028,Z1076,Z1076⟩,⟨Z1879,(R (R Z5616 u26 26) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2720 113),(R Z6462 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4094,(R Z7678 u24 24),(R u65 Z225 65)⟩,⟨(R Z1278 u26 26),(R Z5256 u79 79),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5690,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2873,(R Z6826 u24 24),Z2873,Z2873⟩⟩,⟨⟨(R u43 Z531 43),Z4474,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1494,(R (R Z5350 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u45 Z2301 45),Z5764,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3099 u128 128),Z7001,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4934 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1625,Z5473,Z1625,Z1625⟩,⟨(R u113 Z2554 113),Z5839,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3363,(R (R Z7172 u64 64) u128 128),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R Z7568 u24 24),(R u65 Z63 65)⟩,⟨Z1113,Z5047,Z1113,Z1113⟩,⟨Z1939,(R (R Z5632 u26 26) u90 90),Z1939,Z1939⟩,⟨Z2768,(R (R Z6568 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u78 Z290 78),(R Z4248 u79 79),Z7733,(R u78 Z290 78)⟩,⟨Z1391,(R Z5273 u79 79),Z1391,Z1391⟩,⟨Z2205,Z5711,Z2205,Z2205⟩,⟨Z2942,Z6887,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z596 80),Z4610,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1519,Z5387,Z1519,Z1519⟩,⟨(R u45 Z2330 45),Z5780,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3141 109),Z7050,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z960,Z4957,Z960,Z960⟩,⟨(R Z1673 u128 128),Z5490,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2614 113),Z5858,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3462,(R Z7399 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3835,Z7597,(R u65 Z118 65)⟩,⟨Z1138,(R Z5207 u79 79),Z1138,Z1138⟩,⟨(R (R Z1995 u104 104) u110 110),(R (R Z5648 u26 26) u90 90),(R (R Z1995 u104 104) u110 110),(R (R Z1995 u104 104) u110 110)⟩,⟨Z2784,Z6717,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z354 8),Z4358,Z7787,(R u8 Z354 8)⟩,⟨Z1419,(R Z5290 u79 79),Z1419,Z1419⟩,⟨(R u107 Z2233 107),Z5728,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2997 u90 90),Z6938,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u45 Z634 45),Z4648,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1567 u90 90),Z5415,(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u49 Z2496 49),Z5799,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3191,Z7097,Z3191,Z3191⟩⟩,⟨⟨Z1003,(R (R Z4987 u26 26) u90 90),Z1003,Z1003⟩,⟨Z1772,Z5506,Z1772,Z1772⟩,⟨Z2660,Z6044,Z2660,Z2660⟩,⟨Z3536,(R Z7426 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z176,Z3880,(R Z7649 u24 24),Z176⟩,⟨(R u23 Z1167 23),(R (R (R Z5238 u26 26) u79 79) u90 90),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u40 Z2055 40),Z5668,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z2827,(R (R Z6792 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z4448 u26 26) u90 90),(R (R Z7852 u64 64) u128 128),(R (R Z482 u14 14) u26 26)⟩,⟨Z1457,(R Z5309 u79 79),Z1457,Z1457⟩,⟨(R u43 Z2249 43),Z5746,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3044 107),Z6967,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4726,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1587 23),Z5445,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u113 Z2519 113),Z5819,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3255,(R (R (R Z7117 u24 24) u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨Z1030,Z5009,Z1030,Z1030⟩,⟨(R u107 Z1830 107),(R (R Z5600 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2676,Z6320,Z2676,Z2676⟩,⟨Z3615,(R (R Z7473 u64 64) u128 128),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R Z7488 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1036,Z5014,Z1036,Z1036⟩,⟨Z1847,(R (R Z5605 u26 26) u90 90),Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R Z6356 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3885,(R Z7656 u24 24),(R Z188 u72 72)⟩,⟨Z1238,(R (R (R Z5243 u26 26) u79 79) u90 90),Z1238,Z1238⟩,⟨(R u40 Z2060 40),Z5677,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨(R Z2837 u87 87),(R (R Z6805 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4454 u26 26) u90 90),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1462 u90 90),Z5324,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u107 Z2270 107),Z5752,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3073 u64 64),(R Z6974 u24 24),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4922 u79 79),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u23 Z1592 23),Z5450,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2525 49),Z5828,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3263,Z7135,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z7526,(R u1 Z36 1)⟩,⟨(R Z1091 u87 87),Z5034,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1887,(R (R Z5621 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2736,(R Z6478 u24 24),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z233 65),Z4118,(R (R (R Z7686 u24 24) u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R Z1304 u90 90),(R Z5262 u79 79),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2155,Z5697,Z2155,Z2155⟩,⟨(R (R Z2890 u104 104) u128 128),Z6844,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4566,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,Z5360,Z1503,Z1503⟩,⟨(R u45 Z2312 45),Z5769,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3104 u128 128),Z7013,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z908 u26 26),Z4941,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5478,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2574,Z5844,Z2574,Z2574⟩,⟨Z3399,Z7219,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R Z7575 u24 24),(R u65 Z68 65)⟩,⟨Z1124,Z5053,Z1124,Z1124⟩,⟨(R u40 Z1956 40),(R (R Z5637 u26 26) u90 90),(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2773,(R (R Z6600 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z302 8),Z4296,(R (R Z7753 u64 64) u128 128),(R u8 Z302 8)⟩,⟨Z1397,(R Z5278 u79 79),Z1397,Z1397⟩,⟨(R u43 Z2221 43),Z5716,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2973,Z6898,Z2973,Z2973⟩⟩,⟨⟨(R u80 Z604 80),Z4618,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5395,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2337 45),Z5786,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3151 109),Z7078,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z984 u87 87),Z4963,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5495,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2633,Z5864,Z2633,Z2633⟩,⟨Z3488,Z7412,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R (R Z7611 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1145,(R Z5214 u79 79),Z1145,Z1145⟩,⟨Z2041,Z5653,Z2041,Z2041⟩,⟨Z2795,Z6728,Z2795,Z2795⟩⟩,⟨⟨Z406,(R (R Z4424 u26 26) u90 90),(R (R Z7795 u64 64) u128 128),Z406⟩,⟨Z1430,(R Z5296 u79 79),Z1430,Z1430⟩,⟨(R u107 Z2238 107),Z5734,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3007 43),(R (R Z6945 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z664 109),Z4682,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1576,(R (R Z5433 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u113 Z2508 113),Z5805,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7104,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z1017,Z4994,Z1017,Z1017⟩,⟨Z1779,(R (R Z5589 u26 26) u90 90),Z1779,Z1779⟩,⟨Z2665,(R (R Z6098 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3561,Z7435,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7493,(R u65 Z22 65)⟩,⟨Z1040,Z5021,Z1040,Z1040⟩,⟨(R u40 Z1856 40),(R (R Z5609 u26 26) u90 90),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨Z2705,(R Z6404 u24 24),Z2705,Z2705⟩⟩,⟨⟨(R Z193 u72 72),Z4062,(R Z7663 u24 24),(R Z193 u72 72)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5247 u79 79),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u40 (R u8 Z2064 8) 40),Z5683,(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨Z2841,Z6815,Z2841,Z2841⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4461 u26 26) u90 90),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1466,(R (R Z5343 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u107 Z2274 107),Z5756,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3077 u64 64),(R Z6979 u24 24),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4927 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1611,Z5456,Z1611,Z1611⟩,⟨(R u49 Z2530 49),Z5832,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,Z7149,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3759,(R (R Z7538 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1100,Z5039,Z1100,Z1100⟩,⟨(R u45 Z1899 45),(R (R Z5625 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2750,(R Z6486 u24 24),Z2750,Z2750⟩⟩,⟨⟨Z247,(R (R (R Z4202 u26 26) u79 79) u90 90),(R (R Z7704 u64 64) u128 128),Z247⟩,⟨Z1365,(R Z5266 u79 79),Z1365,Z1365⟩,⟨Z2195,Z5701,Z2195,Z2195⟩,⟨Z2916,(R (R Z6862 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨Z579,Z4582,Z579,Z579⟩,⟨Z1507,Z5372,Z1507,Z1507⟩,⟨(R u109 Z2322 109),Z5773,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3115 45),Z7027,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z931 u90 90),Z4946,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u80 Z1654 80),Z5483,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u49 Z2591 49),Z5848,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3432,Z7257,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z87,Z3813,Z7583,Z87⟩,⟨Z1131,(R (R (R Z5195 u26 26) u79 79) u90 90),Z1131,Z1131⟩,⟨Z1976,(R (R Z5641 u26 26) u90 90),Z1976,Z1976⟩,⟨Z2777,(R (R Z6686 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4326,(R (R Z7768 u64 64) u128 128),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1408,(R Z5282 u79 79),Z1408,Z1408⟩,⟨(R u43 Z2225 43),Z5720,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2984,Z6914,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z609 80),Z4623,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u78 Z1553 78),Z5402,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5791,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3176,(R Z7083 u24 24),Z3176,Z3176⟩⟩,⟨⟨Z989,(R (R Z4980 u26 26) u90 90),Z989,Z989⟩,⟨Z1754,Z5499,Z1754,Z1754⟩,⟨Z2647,Z5868,Z2647,Z2647⟩,⟨Z3495,Z7418,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3866,(R (R Z7626 u64 64) u128 128),(R u8 Z152 8)⟩,⟨(R u23 Z1160 23),(R Z5218 u79 79),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R Z2047 u104 104),Z5659,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u23 Z2807 23),(R Z6736 u24 24),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4432 u26 26) u90 90),(R (R Z7814 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1444,(R Z5302 u79 79),Z1444,Z1444⟩,⟨Z2242,Z5738,Z2242,Z2242⟩,⟨(R u107 Z3028 107),Z6956,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 Z702 78),Z4690,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u23 Z1580 23),(R (R Z5437 u26 26) u90 90),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2512 113),Z5811,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),(R Z7109 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1022,Z5000,Z1022,Z1022⟩,⟨Z1784,(R (R Z5593 u26 26) u90 90),Z1784,Z1784⟩,⟨Z2669,(R Z6186 u24 24),Z2669,Z2669⟩,⟨Z3579,Z7453,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7507 u24 24),(R u65 Z26 65)⟩,⟨(R u23 Z1045 23),Z5025,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1873,(R (R Z5613 u26 26) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2714 113),(R Z6456 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4072 u26 26) u90 90),(R Z7668 u24 24),(R u1 Z206 1)⟩,⟨(R Z1253 u72 72),(R Z5252 u79 79),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u40 (R u8 Z2068 8) 40),Z5687,(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6822 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4465 u26 26) u90 90),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1477,(R (R Z5347 u26 26) u90 90),Z1477,Z1477⟩,⟨(R u107 Z2278 107),Z5760,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3087,Z6993,Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4931 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1622 u79 79) u87 87),Z5460,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,⟨(R u113 Z2551 113),Z5836,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3352,Z7167,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,Z7558,(R u1 Z44 1)⟩,⟨Z1104,Z5044,Z1104,Z1104⟩,⟨(R u109 Z1925 109),(R (R Z5629 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2762,Z6540,Z2762,Z2762⟩⟩,⟨⟨(R u78 Z281 78),(R Z4234 u79 79),(R (R Z7711 u64 64) u128 128),(R u78 Z281 78)⟩,⟨Z1387,(R Z5270 u79 79),Z1387,Z1387⟩,⟨(R Z2202 u110 110),Z5708,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2930 113),Z6878,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4598,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1515,Z5384,Z1515,Z1515⟩,⟨(R u109 Z2326 109),Z5777,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3134 109),(R (R Z7033 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z936,(R (R Z4953 u26 26) u90 90),Z936,Z936⟩,⟨(R u80 Z1663 80),Z5487,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u113 Z2605 113),Z5853,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3437,(R (R Z7289 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,Z7589,(R u65 Z115 65)⟩,⟨Z1135,(R Z5202 u79 79),Z1135,Z1135⟩,⟨(R (R Z1991 u104 104) u110 110),(R (R Z5645 u26 26) u90 90),(R (R Z1991 u104 104) u110 110),(R (R Z1991 u104 104) u110 110)⟩,⟨Z2781,(R (R Z6708 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4340,(R (R Z7775 u64 64) u128 128),(R (R Z349 u72 72) u87 87)⟩,⟨Z1412,(R Z5287 u79 79),Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z5724,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2994 u90 90),(R Z6934 u24 24),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z618,Z4642,Z618,Z618⟩,⟨Z1560,Z5410,Z1560,Z1560⟩,⟨Z2435,Z5796,Z2435,Z2435⟩,⟨(R Z3182 u64 64),Z7091,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z997,(R (R Z4984 u26 26) u90 90),Z997,Z997⟩,⟨Z1769,Z5503,Z1769,Z1769⟩,⟨Z2651,(R Z5984 u24 24),Z2651,Z2651⟩,⟨Z3506,(R Z7423 u24 24),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z161,Z3875,(R Z7638 u24 24),Z161⟩,⟨(R u23 Z1164 23),(R (R (R Z5235 u26 26) u79 79) u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u40 Z2052 40),Z5663,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2818,Z6745,Z2818,Z2818⟩⟩,⟨⟨Z463,(R (R Z4442 u26 26) u90 90),(R (R Z7831 u64 64) u128 128),Z463⟩,⟨Z1448,(R Z5306 u79 79),Z1448,Z1448⟩,⟨(R u43 Z2246 43),Z5743,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3037 107),Z6962,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z714 78),Z4700,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1584,(R (R Z5441 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u113 Z2516 113),Z5816,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3237,(R Z7114 u24 24),Z3237,Z3237⟩⟩,⟨⟨Z1027,Z5006,Z1027,Z1027⟩,⟨(R u107 Z1819 107),(R (R Z5597 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2673,Z6300,Z2673,Z2673⟩,⟨Z3601,Z7464,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,Z7513,(R u65 Z30 65)⟩,⟨Z1077,Z5029,Z1077,Z1077⟩,⟨Z1883,(R (R Z5617 u26 26) u90 90),Z1883,Z1883⟩,⟨(R u113 Z2725 113),(R Z6464 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4096,(R Z7679 u24 24),(R u65 Z226 65)⟩,⟨(R Z1279 u26 26),(R Z5257 u79 79),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5692,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2879,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z542 107),Z4490,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1496,(R (R Z5351 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u45 Z2308 45),Z5765,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3100 u128 128),Z7004,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z883,(R Z4935 u79 79),Z883,Z883⟩,⟨Z1626,Z5474,Z1626,Z1626⟩,⟨(R u113 Z2555 113),Z5840,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3375,(R Z7190 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R Z7569 u24 24),(R u65 Z64 65)⟩,⟨Z1114,Z5048,Z1114,Z1114⟩,⟨Z1943,(R (R Z5633 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2769,Z6570,Z2769,Z2769⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4262 u26 26) u90 90),Z7738,(R u78 Z291 78)⟩,⟨Z1392,(R Z5274 u79 79),Z1392,Z1392⟩,⟨(R Z2206 u110 110),Z5712,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2946,Z6888,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z597 80),Z4612,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1521,Z5389,Z1521,Z1521⟩,⟨(R u45 Z2331 45),Z5781,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3143 109),Z7068,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z970,Z4959,Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5491,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),Z5859,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,Z7400,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3840,Z7600,(R u65 Z125 65)⟩,⟨Z1140,(R (R (R Z5209 u26 26) u79 79) u90 90),Z1140,Z1140⟩,⟨Z1996,(R (R Z5649 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2785,Z6718,Z2785,Z2785⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4365,Z7788,(R u40 (R u8 Z357 8) 40)⟩,⟨Z1420,(R Z5291 u79 79),Z1420,Z1420⟩,⟨(R u107 Z2234 107),Z5729,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2998 u90 90),Z6939,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4650,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,Z5416,Z1572,Z1572⟩,⟨(R u49 Z2499 49),Z5800,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3193,Z7098,Z3193,Z3193⟩⟩,⟨⟨Z1004,(R (R Z4988 u26 26) u90 90),Z1004,Z1004⟩,⟨Z1774,Z5507,Z1774,Z1774⟩,⟨Z2661,Z6052,Z2661,Z2661⟩,⟨Z3540,(R Z7429 u24 24),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z177,Z3881,(R Z7650 u24 24),Z177⟩,⟨(R u23 Z1168 23),(R (R (R Z5239 u26 26) u79 79) u90 90),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u40 (R u8 Z2056 8) 40),Z5669,(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨Z2830,Z6793,Z2830,Z2830⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4449 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1458,(R Z5310 u79 79),Z1458,Z1458⟩,⟨(R u43 Z2250 43),Z5748,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3045 107),Z6968,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4728,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1588,Z5446,Z1588,Z1588⟩,⟨(R u113 Z2521 113),Z5820,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3258 u128 128),Z7125,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1031,Z5010,Z1031,Z1031⟩,⟨Z1833,(R (R Z5601 u26 26) u90 90),Z1833,Z1833⟩,⟨Z2677,Z6336,Z2677,Z2677⟩,⟨Z3616,Z7479,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7489 u24 24),(R u65 Z19 65)⟩,⟨Z1037,Z5015,Z1037,Z1037⟩,⟨(R u40 Z1849 40),(R (R Z5606 u26 26) u90 90),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨(R u49 Z2687 49),Z6372,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3886,(R Z7657 u24 24),(R Z189 u72 72)⟩,⟨Z1240,(R (R (R Z5244 u26 26) u79 79) u90 90),Z1240,Z1240⟩,⟨(R u40 Z2061 40),Z5678,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨(R Z2838 u87 87),(R Z6806 u24 24),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4456 u26 26) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1463 u90 90),(R (R Z5340 u26 26) u90 90),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u107 Z2271 107),Z5753,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3074 u64 64),(R Z6975 u24 24),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R Z4924 u26 26) u79 79) u90 90),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1599,Z5451,Z1599,Z1599⟩,⟨(R u49 Z2526 49),Z5829,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3317,(R (R Z7136 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7527,(R u1 Z37 1)⟩,⟨Z1093,Z5035,Z1093,Z1093⟩,⟨(R Z1888 u104 104),(R (R Z5622 u26 26) u90 90),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2742,(R Z6480 u24 24),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z237 65),Z4120,(R (R (R Z7687 u24 24) u64 64) u128 128),(R u65 Z237 65)⟩,⟨(R Z1305 u90 90),(R Z5263 u79 79),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2175,Z5698,Z2175,Z2175⟩,⟨(R (R Z2891 u104 104) u128 128),Z6846,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R Z559 u79 79),Z4568,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1504,Z5362,Z1504,Z1504⟩,⟨(R u109 Z2319 109),Z5770,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R (R Z7015 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z921,Z4942,Z921,Z921⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5479,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),Z5845,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3412,(R (R Z7226 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3800,(R (R (R Z7577 u24 24) u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1125,Z5054,Z1125,Z1125⟩,⟨(R u40 Z1959 40),(R (R Z5638 u26 26) u90 90),(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨Z2774,(R (R Z6626 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4318 u26 26) u90 90),(R (R Z7762 u64 64) u128 128),(R u8 Z305 8)⟩,⟨Z1398,(R Z5279 u79 79),Z1398,Z1398⟩,⟨(R u43 Z2222 43),Z5717,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2975,Z6902,Z2975,Z2975⟩⟩,⟨⟨Z605,Z4620,Z605,Z605⟩,⟨Z1547,Z5396,Z1547,Z1547⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5788,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3153,Z7079,Z3153,Z3153⟩⟩,⟨⟨(R Z985 u87 87),Z4964,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5496,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2639,Z5865,Z2639,Z2639⟩,⟨Z3489,Z7414,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3861,(R (R Z7617 u64 64) u128 128),Z139⟩,⟨Z1146,(R Z5215 u79 79),Z1146,Z1146⟩,⟨(R Z2043 u104 104),Z5654,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u23 Z2796 23),(R (R Z6730 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4426 u26 26) u90 90),(R (R Z7796 u64 64) u128 128),(R u1 Z414 1)⟩,⟨Z1431,(R Z5297 u79 79),Z1431,Z1431⟩,⟨(R u107 Z2239 107),Z5735,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),(R Z6947 u24 24),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4684,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u23 Z1577 23),(R (R Z5434 u26 26) u90 90),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u113 Z2509 113),Z5806,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3209 u110 110),(R (R Z7106 u64 64) u128 128),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z1019,Z4995,Z1019,Z1019⟩,⟨Z1780,(R (R Z5590 u26 26) u90 90),Z1780,Z1780⟩,⟨Z2666,(R Z6122 u24 24),Z2666,Z2666⟩,⟨Z3572,Z7436,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R (R Z7500 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1041,Z5022,Z1041,Z1041⟩,⟨Z1861,(R (R Z5610 u26 26) u90 90),Z1861,Z1861⟩,⟨(R u113 Z2708 113),Z6436,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z4064,(R Z7664 u24 24),Z194⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5248 u79 79),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u40 (R u8 Z2065 8) 40),Z5684,(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨(R u40 Z2843 40),(R (R Z6817 u64 64) u128 128),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4462 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1467,(R (R Z5344 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2275 107),Z5757,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3078 u64 64),(R (R (R Z6981 u24 24) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4928 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5457,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,⟨(R u49 Z2532 49),Z5833,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3327,(R (R Z7151 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3760,Z7541,(R u1 Z41 1)⟩,⟨Z1101,Z5040,Z1101,Z1101⟩,⟨Z1913,(R (R Z5626 u26 26) u90 90),Z1913,Z1913⟩,⟨Z2754,(R (R (R Z6490 u24 24) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u8 Z251 8),(R (R (R Z4204 u26 26) u79 79) u90 90),Z7705,(R u8 Z251 8)⟩,⟨Z1383,(R Z5267 u79 79),Z1383,Z1383⟩,⟨Z2196,Z5705,Z2196,Z2196⟩,⟨(R u113 Z2921 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4584,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1510,Z5373,Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z5774,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),Z7028,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z932,Z4947,Z932,Z932⟩,⟨Z1656,Z5484,Z1656,Z1656⟩,⟨(R u113 Z2602 113),Z5850,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3433,(R (R Z7264 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3816,Z7584,Z88⟩,⟨Z1132,(R Z5196 u79 79),Z1132,Z1132⟩,⟨Z1979,(R (R Z5642 u26 26) u90 90),Z1979,Z1979⟩,⟨Z2778,(R (R Z6698 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u23 Z320 23),Z4328,Z7769,(R u23 Z320 23)⟩,⟨Z1409,(R Z5283 u79 79),Z1409,Z1409⟩,⟨(R u107 Z2226 107),Z5721,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,Z6915,Z2986,Z2986⟩⟩,⟨⟨(R u80 Z610 80),Z4624,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1554,Z5403,Z1554,Z1554⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5792,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3179 u64 64),Z7085,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z991,(R (R Z4981 u26 26) u90 90),Z991,Z991⟩,⟨Z1755,Z5500,Z1755,Z1755⟩,⟨Z2648,Z5869,Z2648,Z2648⟩,⟨Z3496,Z7419,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3868,Z7627,(R u8 Z158 8)⟩,⟨(R u23 Z1161 23),(R Z5219 u79 79),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2048,Z5660,Z2048,Z2048⟩,⟨Z2808,Z6738,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4434 u26 26) u90 90),(R (R Z7817 u64 64) u128 128),(R u65 Z449 65)⟩,⟨Z1445,(R Z5303 u79 79),Z1445,Z1445⟩,⟨(R u43 Z2243 43),Z5739,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3031 107),(R (R Z6958 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4692,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u23 Z1581 23),(R (R Z5438 u26 26) u90 90),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2513 113),Z5812,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3234 u64 64),(R Z7110 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1023,Z5003,Z1023,Z1023⟩,⟨Z1807,(R (R Z5594 u26 26) u90 90),Z1807,Z1807⟩,⟨Z2670,(R Z6188 u24 24),Z2670,Z2670⟩,⟨Z3589,Z7456,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R Z7508 u24 24),(R u65 Z27 65)⟩,⟨(R u23 Z1056 23),Z5026,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z1877,(R (R Z5614 u26 26) u90 90),Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R Z6458 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z218,Z4086,(R Z7670 u24 24),Z218⟩,⟨Z1254,(R Z5253 u79 79),Z1254,Z1254⟩,⟨(R u40 (R u8 Z2069 8) 40),Z5688,(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨Z2867,(R Z6824 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4466 u26 26) u90 90),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1490,(R (R Z5348 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u45 Z2298 45),Z5761,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3092,Z6998,Z3092,Z3092⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4932 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1623 u79 79) u87 87),Z5461,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u113 Z2552 113),Z5837,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,(R (R Z7169 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,Z7561,(R u1 Z45 1)⟩,⟨Z1105,Z5045,Z1105,Z1105⟩,⟨(R u109 Z1930 109),(R (R Z5630 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2763,Z6560,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z282 78),(R Z4236 u79 79),Z7728,(R u78 Z282 78)⟩,⟨Z1388,(R Z5271 u79 79),Z1388,Z1388⟩,⟨(R Z2203 u110 110),Z5709,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2934 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4600,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1516,Z5385,Z1516,Z1516⟩,⟨(R u109 Z2327 109),Z5778,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),(R (R Z7036 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u23 Z941 23),Z4954,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u80 Z1665 80),Z5488,(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u113 Z2612 113),Z5854,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3439,(R (R Z7291 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,Z7592,(R u65 Z116 65)⟩,⟨Z1136,(R Z5203 u79 79),Z1136,Z1136⟩,⟨(R (R Z1993 u104 104) u110 110),(R (R Z5646 u26 26) u90 90),(R (R Z1993 u104 104) u110 110),(R (R Z1993 u104 104) u110 110)⟩,⟨Z2782,(R (R Z6710 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4350,Z7780,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1413,(R Z5288 u79 79),Z1413,Z1413⟩,⟨(R u107 Z2230 107),Z5725,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2995 u90 90),Z6935,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u45 Z631 45),Z4644,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u78 Z1561 78),Z5411,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5797,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3184 u64 64),Z7092,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z998,(R (R Z4985 u26 26) u90 90),Z998,Z998⟩,⟨Z1770,Z5504,Z1770,Z1770⟩,⟨Z2652,Z6012,Z2652,Z2652⟩,⟨Z3517,(R Z7424 u24 24),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z165,Z3878,(R Z7644 u24 24),Z165⟩,⟨(R u23 Z1165 23),(R (R (R Z5236 u26 26) u79 79) u90 90),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u40 (R u8 Z2053 8) 40),Z5665,(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨Z2819,(R (R Z6747 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z474,(R (R Z4444 u26 26) u90 90),(R (R Z7845 u64 64) u128 128),Z474⟩,⟨Z1449,(R Z5307 u79 79),Z1449,Z1449⟩,⟨(R u43 Z2247 43),Z5744,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),Z6963,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),Z4706,(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1585,(R (R Z5442 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u113 Z2517 113),Z5817,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3250,(R Z7115 u24 24),Z3250,Z3250⟩⟩,⟨⟨Z1028,Z5007,Z1028,Z1028⟩,⟨(R u107 Z1827 107),(R (R Z5598 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2674,(R Z6302 u24 24),Z2674,Z2674⟩,⟨Z3613,Z7465,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3716,Z7514,(R u65 Z32 65)⟩,⟨Z1078,Z5031,Z1078,Z1078⟩,⟨(R Z1884 u104 104),(R (R Z5618 u26 26) u90 90),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2726 113),(R Z6466 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4102,(R (R (R Z7681 u24 24) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1292,(R Z5258 u79 79),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5693,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6839,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4494,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1497,Z5352,Z1497,Z1497⟩,⟨(R u45 Z2309 45),Z5766,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3101 u128 128),Z7005,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z905 u26 26),(R Z4936 u79 79),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5475,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2556 113),Z5841,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3378,Z7195,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R Z7570 u24 24),(R u65 Z65 65)⟩,⟨Z1115,Z5049,Z1115,Z1115⟩,⟨(R u40 Z1944 40),(R (R Z5634 u26 26) u90 90),(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨Z2770,Z6594,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z293 78),Z4266,(R (R Z7740 u64 64) u128 128),(R u78 Z293 78)⟩,⟨Z1393,(R Z5275 u79 79),Z1393,Z1393⟩,⟨(R u43 Z2213 43),Z5713,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2947,(R Z6889 u24 24),Z2947,Z2947⟩⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨Z1523,Z5392,Z1523,Z1523⟩,⟨(R u45 Z2332 45),Z5782,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3145 109),Z7069,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z971,Z4960,Z971,Z971⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5492,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2617 113),Z5860,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,Z7403,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,Z7601,(R u65 Z126 65)⟩,⟨Z1142,(R Z5210 u79 79),Z1142,Z1142⟩,⟨Z2022,(R (R Z5650 u26 26) u90 90),Z2022,Z2022⟩,⟨Z2786,(R Z6719 u24 24),Z2786,Z2786⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R (R Z4421 u26 26) u90 90),(R (R Z7790 u64 64) u128 128),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1421,(R Z5292 u79 79),Z1421,Z1421⟩,⟨(R u107 Z2235 107),Z5730,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,Z6941,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4652,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1573,Z5417,Z1573,Z1573⟩,⟨(R u49 Z2505 49),Z5801,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3202,Z7099,Z3202,Z3202⟩⟩,⟨⟨Z1005,(R (R Z4989 u26 26) u90 90),Z1005,Z1005⟩,⟨Z1775,Z5508,Z1775,Z1775⟩,⟨Z2662,(R Z6054 u24 24),Z2662,Z2662⟩,⟨Z3553,(R Z7430 u24 24),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z181,Z3882,(R (R (R Z7651 u24 24) u64 64) u128 128),Z181⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R (R Z5240 u26 26) u79 79) u90 90),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u40 Z2057 40),Z5670,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2834,(R Z6794 u24 24),Z2834,Z2834⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4450 u26 26) u90 90),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1459,(R Z5311 u79 79),Z1459,Z1459⟩,⟨(R u43 Z2251 43),Z5749,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3047,(R (R Z6970 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z748 u16 16),Z4730,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1589 23),Z5447,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2522,Z5821,Z2522,Z2522⟩,⟨(R Z3260 u128 128),Z7130,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1032,Z5011,Z1032,Z1032⟩,⟨Z1837,(R (R Z5602 u26 26) u90 90),Z1837,Z1837⟩,⟨Z2678,Z6340,Z2678,Z2678⟩,⟨Z3617,(R (R Z7482 u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7490,(R u65 Z20 65)⟩,⟨Z1038,Z5018,Z1038,Z1038⟩,⟨(R u40 Z1850 40),(R (R Z5607 u26 26) u90 90),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u49 Z2688 49),Z6392,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4054 u79 79),(R (R (R Z7659 u24 24) u64 64) u128 128),(R Z190 u72 72)⟩,⟨Z1242,(R (R (R Z5245 u26 26) u79 79) u90 90),Z1242,Z1242⟩,⟨(R u40 (R u8 Z2062 8) 40),Z5680,(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨(R Z2839 u87 87),Z6809,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4458 u26 26) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1464,(R (R Z5341 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u107 Z2272 107),Z5754,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),(R Z6977 u24 24),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R Z4925 u79 79),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1602,Z5453,Z1602,Z1602⟩,⟨(R u49 Z2528 49),Z5830,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3324,Z7141,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R (R Z7530 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z1094 u87 87),Z5036,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R Z1889 u104 104),(R (R Z5623 u26 26) u90 90),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2748,(R Z6482 u24 24),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z239 65),(R Z4193 u79 79),Z7697,(R u65 Z239 65)⟩,⟨Z1360,(R Z5264 u79 79),Z1360,Z1360⟩,⟨Z2176,Z5699,Z2176,Z2176⟩,⟨(R (R Z2892 u104 104) u128 128),(R (R Z6847 u64 64) u128 128),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨Z1505,Z5365,Z1505,Z1505⟩,⟨(R u109 Z2320 109),Z5771,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3108 45),Z7020,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z922,Z4943,Z922,Z922⟩,⟨Z1652,Z5480,Z1652,Z1652⟩,⟨(R u49 Z2578 49),Z5846,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3417,(R (R (R Z7237 u24 24) u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,Z7579,(R u65 Z70 65)⟩,⟨Z1127,Z5055,Z1127,Z1127⟩,⟨Z1962,(R (R Z5639 u26 26) u90 90),Z1962,Z1962⟩,⟨Z2775,(R (R Z6628 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),(R (R Z4320 u26 26) u90 90),(R (R Z7765 u64 64) u128 128),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1399,(R Z5280 u79 79),Z1399,Z1399⟩,⟨(R u43 Z2223 43),Z5718,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2978,(R Z6905 u24 24),Z2978,Z2978⟩⟩,⟨⟨Z607,Z4621,Z607,Z607⟩,⟨(R u78 Z1548 78),Z5399,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5789,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3158,(R (R Z7081 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z986,Z4965,Z986,Z986⟩,⟨Z1731,Z5497,Z1731,Z1731⟩,⟨Z2645,Z5866,Z2645,Z2645⟩,⟨Z3491,Z7415,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7623,Z141⟩,⟨Z1147,(R Z5216 u79 79),Z1147,Z1147⟩,⟨(R Z2044 u104 104),Z5657,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u23 Z2797 23),Z6734,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4428 u26 26) u90 90),(R (R Z7802 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1432,(R Z5298 u79 79),Z1432,Z1432⟩,⟨(R u107 Z2240 107),Z5736,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3011 43),Z6951,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4686,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1578,(R (R Z5435 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u113 Z2510 113),Z5807,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7107 u24 24),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z1020,Z4997,Z1020,Z1020⟩,⟨Z1781,(R (R Z5591 u26 26) u90 90),Z1781,Z1781⟩,⟨Z2667,(R Z6124 u24 24),Z2667,Z2667⟩,⟨Z3575,Z7439,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R Z7502 u24 24),(R u65 Z24 65)⟩,⟨Z1042,Z5023,Z1042,Z1042⟩,⟨Z1866,(R (R Z5611 u26 26) u90 90),Z1866,Z1866⟩,⟨(R u113 Z2712 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4069 u26 26) u90 90),(R Z7665 u24 24),(R u1 Z195 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5249 u79 79),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u40 Z2066 40),Z5685,(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R u40 Z2846 40),(R Z6818 u24 24),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z512,(R (R Z4463 u26 26) u90 90),Z512,Z512⟩,⟨Z1468,(R (R Z5345 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u107 Z2276 107),Z5758,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3080,Z6983,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4929 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1620 u87 87),Z5458,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2549 113),Z5834,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,Z7163,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R (R Z7545 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1102,Z5041,Z1102,Z1102⟩,⟨(R u109 Z1918 109),(R (R Z5627 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2756,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨(R u8 Z263 8),(R Z4222 u79 79),Z7707,(R u8 Z263 8)⟩,⟨Z1384,(R Z5268 u79 79),Z1384,Z1384⟩,⟨Z2197,Z5706,Z2197,Z2197⟩,⟨(R u113 Z2924 113),Z6875,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4586,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1513,Z5379,Z1513,Z1513⟩,⟨(R u109 Z2324 109),Z5775,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3119 45),(R (R Z7030 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z933 u90 90),Z4949,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u80 Z1657 80),Z5485,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2603 113),Z5851,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3434,(R (R Z7271 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R (R Z7587 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1133,(R Z5197 u79 79),Z1133,Z1133⟩,⟨Z1988,(R (R Z5643 u26 26) u90 90),Z1988,Z1988⟩,⟨Z2779,(R (R Z6700 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z4334,Z7772,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1410,(R Z5284 u79 79),Z1410,Z1410⟩,⟨(R u107 Z2227 107),Z5722,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2989,(R (R Z6916 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z611,Z4630,Z611,Z611⟩,⟨(R u78 Z1555 78),Z5408,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5794,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3180 u64 64),Z7086,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z992,(R (R Z4982 u26 26) u90 90),Z992,Z992⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨Z2649,Z5871,Z2649,Z2649⟩,⟨Z3498,Z7420,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3873,(R (R Z7629 u64 64) u128 128),(R u8 Z159 8)⟩,⟨(R u23 Z1162 23),(R Z5220 u79 79),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u40 Z2050 40),Z5661,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2815,Z6743,Z2815,Z2815⟩⟩,⟨⟨Z455,(R (R Z4436 u26 26) u90 90),Z7828,Z455⟩,⟨Z1446,(R Z5304 u79 79),Z1446,Z1446⟩,⟨(R u43 Z2244 43),Z5741,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3033 107),(R Z6959 u24 24),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4696,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1582,(R (R Z5439 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u113 Z2514 113),Z5814,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3235 u64 64),(R Z7111 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1025,Z5004,Z1025,Z1025⟩,⟨(R u107 Z1815 107),(R (R Z5595 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2671,(R (R Z6232 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3591,Z7457,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7509 u24 24),(R u65 Z28 65)⟩,⟨Z1067,Z5027,Z1067,Z1067⟩,⟨Z1878,(R (R Z5615 u26 26) u90 90),Z1878,Z1878⟩,⟨(R u113 Z2719 113),(R Z6460 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4092,(R (R (R Z7672 u24 24) u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R Z1275 u26 26),(R Z5255 u79 79),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5689,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2870,(R Z6825 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R u43 Z530 43),Z4470,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1493,(R (R Z5349 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u45 Z2300 45),Z5763,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3093,(R (R Z7000 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4933 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1624 u79 79) u87 87),Z5463,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u113 Z2553 113),Z5838,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,(R (R Z7171 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R (R Z7563 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1112,Z5046,Z1112,Z1112⟩,⟨(R u109 Z1931 109),(R (R Z5631 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2764,(R (R Z6566 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z283,(R Z4246 u79 79),(R (R Z7732 u64 64) u128 128),Z283⟩,⟨Z1389,(R Z5272 u79 79),Z1389,Z1389⟩,⟨(R Z2204 u110 110),Z5710,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2937 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z592 80),Z4606,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1517,Z5386,Z1517,Z1517⟩,⟨(R (R u109 Z2328 109) u110 110),Z5779,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u109 Z3139 109),Z7043,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u23 Z954 23),Z4955,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u80 Z1668 80),Z5489,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2613 113),Z5857,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3460,(R (R Z7292 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R (R Z7596 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1137,(R Z5206 u79 79),Z1137,Z1137⟩,⟨(R Z1994 u110 110),(R (R Z5647 u26 26) u90 90),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2783,(R (R Z6712 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),Z4354,(R (R Z7781 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1418,(R Z5289 u79 79),Z1418,Z1418⟩,⟨(R u107 Z2232 107),Z5727,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2996 u90 90),Z6937,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u45 Z633 45),Z4646,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u78 Z1565 78),Z5414,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R (R Z2482 u104 104) u110 110) u128 128),Z5798,(R (R (R Z2482 u104 104) u110 110) u128 128),(R (R (R Z2482 u104 104) u110 110) u128 128)⟩,⟨Z3189,(R Z7095 u24 24),Z3189,Z3189⟩⟩,⟨⟨Z999,(R (R Z4986 u26 26) u90 90),Z999,Z999⟩,⟨Z1771,Z5505,Z1771,Z1771⟩,⟨Z2659,(R (R Z6026 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3521,(R Z7425 u24 24),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z175,Z3879,(R Z7647 u24 24),Z175⟩,⟨(R u23 Z1166 23),(R (R (R Z5237 u26 26) u79 79) u90 90),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u40 Z2054 40),Z5666,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨Z2821,(R Z6781 u24 24),Z2821,Z2821⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4446 u26 26) u90 90),(R (R Z7851 u64 64) u128 128),(R (R Z480 u14 14) u26 26)⟩,⟨Z1456,(R Z5308 u79 79),Z1456,Z1456⟩,⟨(R u43 Z2248 43),Z5745,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),Z6966,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z736,Z4708,Z736,Z736⟩,⟨(R u23 Z1586 23),Z5443,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u113 Z2518 113),Z5818,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3252,(R Z7116 u24 24),Z3252,Z3252⟩⟩,⟨⟨Z1029,Z5008,Z1029,Z1029⟩,⟨(R u107 Z1828 107),(R (R Z5599 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2675,(R Z6304 u24 24),Z2675,Z2675⟩,⟨Z3614,(R (R Z7467 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3719,Z7517,(R u65 Z34 65)⟩,⟨(R Z1089 u87 87),Z5032,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1885 u104 104),(R (R Z5619 u26 26) u90 90),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2731,(R Z6474 u24 24),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z231 65),Z4106,(R Z7682 u24 24),(R u65 Z231 65)⟩,⟨Z1293,(R Z5259 u79 79),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5694,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u128 128),Z6840,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4496,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1498,Z5353,Z1498,Z1498⟩,⟨(R u45 Z2310 45),Z5767,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3102,(R (R Z7008 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z906,(R (R Z4939 u26 26) u90 90),Z906,Z906⟩,⟨(R (R Z1648 u16 16) u64 64),Z5476,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z5842,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3380,(R Z7203 u24 24),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R Z7573 u24 24),(R u65 Z66 65)⟩,⟨Z1122,Z5050,Z1122,Z1122⟩,⟨Z1949,(R (R Z5635 u26 26) u90 90),Z1949,Z1949⟩,⟨Z2771,(R (R Z6597 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R Z296 u72 72),Z4270,Z7746,(R Z296 u72 72)⟩,⟨Z1394,(R Z5276 u79 79),Z1394,Z1394⟩,⟨(R u43 Z2214 43),Z5714,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2957,Z6896,Z2957,Z2957⟩⟩,⟨⟨(R u80 Z602 80),Z4616,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1528,Z5393,Z1528,Z1528⟩,⟨(R u45 Z2334 45),Z5783,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3147 109),(R Z7070 u24 24),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z982,Z4961,Z982,Z982⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5493,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2626,Z5862,Z2626,Z2626⟩,⟨Z3465,(R (R Z7410 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R (R Z7604 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1143,(R Z5211 u79 79),Z1143,Z1143⟩,⟨Z2035,(R (R Z5651 u26 26) u90 90),Z2035,Z2035⟩,⟨Z2787,Z6726,Z2787,Z2787⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (R Z4422 u26 26) u90 90),Z7791,(R u40 (R u8 Z366 8) 40)⟩,⟨Z1422,(R Z5293 u79 79),Z1422,Z1422⟩,⟨(R u107 Z2236 107),Z5731,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3002 43),Z6942,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4668,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u23 Z1574 23),(R (R Z5431 u26 26) u90 90),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u113 Z2506 113),Z5803,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3205 u110 110) u128 128),Z7102,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z1009,(R (R Z4990 u26 26) u90 90),Z1009,Z1009⟩,⟨Z1777,(R (R Z5587 u26 26) u90 90),Z1777,Z1777⟩,⟨Z2663,(R Z6056 u24 24),Z2663,Z2663⟩,⟨Z3559,(R Z7431 u24 24),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z182,Z3883,(R Z7652 u24 24),Z182⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R (R Z5241 u26 26) u79 79) u90 90),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u40 (R u8 Z2058 8) 40),Z5671,(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨(R Z2835 u87 87),Z6802,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4451 u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1460 u90 90),(R Z5312 u79 79),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2252 43),Z5750,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3052,(R Z6972 u24 24),Z3052,Z3052⟩⟩,⟨⟨(R Z749 u16 16),Z4732,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1590 23),Z5448,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2523 49),Z5822,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3261 u128 128),Z7132,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1033,Z5012,Z1033,Z1033⟩,⟨Z1840,(R (R Z5603 u26 26) u90 90),Z1840,Z1840⟩,⟨Z2679,(R (R Z6346 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3618,(R (R Z7485 u64 64) u128 128),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36538 ok36538)
