import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s37149 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 87421577519247) (lf 123157516910646) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953526425) (lf 1099000916034355242) (lf 12953526425) (lf 12953526425)) (node (lf 1777863) (lf 8707908119275567382548) (lf 1777863) (lf 1777863))) (node (node (lf 79791760605869319544422404) (lf 3473755) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 1008919572671741992) (lf 26940786647049) (lf 26940786647049)) (node (lf 1441187619047669808) (lf 5239505895649074839560) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 130855038353476) (lf 1843297) (lf 1843297))) (node (node (lf 7600770206283894702214) (lf 12886237248) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228210703) (lf 950367282910494732) (lf 4228210703) (lf 4228210703)) (node (lf 119310502109321) (lf 8560117987306438590472) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047028777) (lf 8707655927592038826022) (lf 7047028777) (lf 7047028777))) (node (node (lf 117110136283269) (lf 102264782405656) (lf 117110136283269) (lf 117110136283269)) (node (lf 7852171285) (lf 116012436684880) (lf 7852171285) (lf 7852171285)) (node (lf 8781650092566125265038) (lf 8707655913298387664908) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 8560226095687728234544) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 123708011454609) (lf 116561923440716) (lf 123708011454609) (lf 123708011454609)) (node (lf 1126004372998078618) (lf 1098994319367241776) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385241) (lf 792724804620124198) (lf 5973385241) (lf 5973385241))) (node (node (lf 1812045835) (lf 3457393) (lf 1812045835) (lf 1812045835)) (node (lf 837764100167843978) (lf 8265069196502723313736) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 46734412161093) (lf 7674512142180183867400) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 8707610890496253411364) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090457605750796) (lf 819754099167117364) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477613) (lf 950350790370050062) (lf 4362477613) (lf 4362477613)) (node (lf 13758980235) (lf 1071986462813945864) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 8560226090190170095654) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159251) (lf 8264916047727113371672) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296204436) (lf 1004400584444756004) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5436448785) (lf 801728704132038670) (lf 5436448785) (lf 5436448785)) (node (lf 1908921) (lf 8560226100085774745656) (lf 1908921) (lf 1908921)))) (node (node (node (lf 9463472261) (lf 3277117) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 8264961087021922041886) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592315) (lf 1062965522885083192) (lf 4362592315) (lf 4362592315)) (node (lf 679963) (lf 1062942981286101034) (lf 679963) (lf 679963))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 1004399483054063624) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 6272631650169745866760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 9002803831672416895012) (lf 7047258149) (lf 7047258149))) (node (node (lf 114909770817677) (lf 94567664025616) (lf 114909770817677) (lf 114909770817677)) (node (lf 92487031301390908245950482) (lf 130856044838926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724082829) (lf 882793497290637324) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935630) (lf 1071953479746322474) (lf 16040935630) (lf 16040935630))) (node (node (lf 88520954912905) (lf 12080021544) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802102669479) (lf 950356289538883622) (lf 135802102669479) (lf 135802102669479)) (node (lf 941365585509941392) (lf 1071971070053580814) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1835200) (lf 8707908152260916215888) (lf 1835200) (lf 1835200)))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (node (lf 100066766635142) (lf 954863182198259752) (lf 100066766635142) (lf 100066766635142)) (node (lf 516127) (lf 1044949469739245648) (lf 516127) (lf 516127)) (node (lf 2056347) (lf 1062947379332612146) (lf 2056347) (lf 2056347))) (node (node (lf 918828891447050372) (lf 900827138058944536) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577741) (lf 116009215295500) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874249) (lf 8560054936911655288840) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 8707800041680603316260) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013707411) (lf 927820693310341136) (lf 12013707411) (lf 12013707411)) (node (lf 8929061901273685835922) (lf 1098994317488193556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8707800064226900869260) (lf 8707610877302113878028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 7010591507102250238000) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671579275) (lf 116559775957036) (lf 10671579275) (lf 10671579275)) (node (lf 35737953542185) (lf 1004399485335765034) (lf 35737953542185) (lf 35737953542185)) (node (lf 134704470204565) (lf 6493992585651732906004) (lf 134704470204565) (lf 134704470204565)) (lf 3293453)))) (node (node (node (node (lf 155659) (lf 3522847) (lf 155659) (lf 155659)) (node (lf 8191210140627843104910) (lf 113262180548666) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228341803) (lf 1004403883784994864) (lf 4228341803) (lf 4228341803)) (node (lf 2023635) (lf 747687708834709540) (lf 2023635) (lf 2023635))) (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112224777) (lf 7822257251347178405932) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575601) (lf 6493884492663606050824) (lf 12953575601) (lf 12953575601)) (node (lf 193520556802128) (lf 1098992669026058320) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 927828394254614662) (lf 13691543628) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1360121175547887630) (lf 1044951121422778380) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 128107132035209) (lf 7674701293364533772296) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 8707664934791293583398) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230218758660702340) (lf 113259898847256) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025331) (lf 129756533358700) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436465229) (lf 8707691942095406694412) (lf 5436465229) (lf 5436465229)) (node (lf 2023607) (lf 8707908134668730171440) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008911880453079184) (lf 123159530176596) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362559533) (lf 950373882530496562) (lf 4362559533) (lf 4362559533)) (node (lf 15101272277) (lf 936839992696242214) (lf 15101272277) (lf 15101272277))) (node (node (lf 10403029131) (lf 3178869) (lf 10403029131) (lf 10403029131)) (node (lf 1053944578863022218) (lf 1004379691844468744) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 117111747322053) (lf 765699906710355976) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925351) (lf 6789167521225479897124) (lf 1925351) (lf 1925351))) (node (node (lf 97316511015053) (lf 918841538581725238) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288670225) (lf 1004399483456716814) (lf 3288670225) (lf 3288670225)) (node (lf 8634004080183119200394) (lf 7010402336126691033100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 892973) (lf 8707908129171172032550) (lf 892973) (lf 892973))) (node (node (lf 6715326495144419672198) (lf 10603528222) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 1004407181514620964) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510223377) (lf 130852622286862) (lf 6510223377) (lf 6510223377)) (node (lf 16846315707) (lf 8560226103384309628990) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 837764092583575592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 950373883335802942) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 828759099197292592) (lf 1810643) (lf 1810643))) (node (node (lf 9887797121270128132100) (lf 3539327) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3020201997) (lf 950363984107126792) (lf 3020201997) (lf 3020201997)) (node (lf 13893181639) (lf 8560027915313891016712) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 7010591500505180471332) (lf 7852564517) (lf 7852564517))) (node (node (lf 114910844559497) (lf 105562780467216) (lf 114910844559497) (lf 114910844559497)) (node (lf 133602945179827) (lf 950349691261059092) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510062301381) (lf 1098966279404814348) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315726385) (lf 8560226092389193351210) (lf 7315726385) (lf 7315726385))) (node (node (lf 101715631349897) (lf 13422362664) (lf 101715631349897) (lf 101715631349897)) (node (lf 7010591510958326464662) (lf 1004403883113906214) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696403) (lf 9003074035555431710734) (lf 696403) (lf 696403)) (node (lf 3252619) (lf 9003074071839315427408) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208351879) (lf 3457357) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981061849222) (lf 927843783054671912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 105015911309471) (lf 1098994321514725456) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 936849888300892216) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080514063) (lf 1597480) (lf 2080514063) (lf 2080514063)) (node (lf 8707655931444491223180) (lf 950350790235832332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99135754527527676485877768) (lf 7010555456314998652936) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 1071984265669705764) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 7527109330774125920272) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 122606687879206) (lf 31339638579221) (lf 31339638579221)) (node (lf 1504246261309063238) (lf 6789167508031340363788) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 7852679253) (lf 8707691961886615994416) (lf 7852679253) (lf 7852679253))) (node (node (lf 837756402512576650) (lf 105565196386356) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511056563710617616424) (lf 950363986388828202) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9002984002601856041108) (lf 9002749779680795328532) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3490065)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (node (lf 106113677910169) (lf 112163071557696) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911276699) (lf 950373882396278832) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826967) (lf 828752502127525924) (lf 1826967) (lf 1826967))) (node (node (lf 684626317392527492) (lf 3539297) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999369) (lf 7084387493895012302902) (lf 57728185999369) (lf 57728185999369)) (node (lf 12953526433) (lf 8707493781512778776584) (lf 12953526433) (lf 12953526433)) (node (lf 15101206689) (lf 130857722708076) (lf 15101206689) (lf 15101206689))) (node (node (lf 44531361898509) (lf 14228414548) (lf 44531361898509) (lf 44531361898509)) (node (lf 401453) (lf 130856850128908) (lf 401453) (lf 401453)) (node (lf 8560226109437932765320) (lf 9002893888271801679880) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846266603) (lf 8707691956389057855526) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080579607) (lf 8264852997332330070040) (lf 2080579607) (lf 2080579607)) (node (lf 101716973625493) (lf 134154579869812) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535523123217) (lf 8707745985290935238668) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577896633) (lf 9003074054247129382960) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 900806791724859422) (lf 352291) (lf 352291)) (node (lf 532533) (lf 1098994319501459506) (lf 532533) (lf 532533)) (node (lf 15101272265) (lf 1098969579281874982) (lf 15101272265) (lf 15101272265))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131661) (lf 116009215262728) (lf 26941055131661) (lf 26941055131661)) (node (lf 117111478853765) (lf 855771899257929736) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990891) (lf 1071950180808736804) (lf 1990891) (lf 1990891))) (node (node (lf 114908697059465) (lf 1008913531397734458) (lf 114908697059465) (lf 114908697059465)) (node (lf 12886352044) (lf 950363984509779982) (lf 12886352044) (lf 12886352044)) (node (lf 44535388872717) (lf 6272559594774731063308) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233612) (lf 9003074048749571244070) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10330573028832560988180) (lf 102265185058846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123407757334) (lf 1044957720103157796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085573321) (lf 7231916388498450808846) (lf 123709085573321) (lf 123709085573321)) (node (lf 958557) (lf 1099009163713740862) (lf 958557) (lf 958557)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682631049378) (lf 900818886352863272) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 34638576148511) (lf 130856850538558) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827019) (lf 1044931881311469616) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835723) (lf 13087408144) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390292645) (lf 1044951121154342920) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893165191) (lf 6789149491433807593480) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 1071957877390245924) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638247921714299016) (lf 116557896908816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 102816619585683) (lf 950357387842568212) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510062301325) (lf 6789140486433576091660) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317388120112) (lf 9003056036550084984874) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 7969714099905612644488) (lf 15033172008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9076653869361651826838) (lf 950373881725190182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728659) (lf 792721505279934484) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 1099009166532313192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 918839882200645672) (lf 57727112241189) (lf 57727112241189)) (node (lf 105565935583390) (lf 130857454788712) (lf 105565935583390) (lf 105565935583390)) (node (lf 761933) (lf 1098979474886524984) (lf 761933) (lf 761933))) (node (node (lf 87420906365067) (lf 12080930868) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288686631) (lf 950356287794053132) (lf 3288686631) (lf 3288686631)) (node (lf 110514274869385) (lf 8707655911099364409352) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 6494019617145101828134) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182981059645083369476) (lf 7600977371862391160848) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64324987412501) (lf 122607358967856) (lf 64324987412501) (lf 64324987412501)) (node (lf 131405666967755) (lf 8707628891700623392780) (lf 131405666967755) (lf 131405666967755)) (node (lf 16443662549) (lf 8560145030894435418160) (lf 16443662549) (lf 16443662549))) (node (node (lf 1288063580369010702) (lf 116560312827956) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 101717107974297) (lf 1004417077522071594) (lf 101717107974297) (lf 101717107974297)) (node (lf 729111) (lf 7674638249566820237332) (lf 729111) (lf 729111)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 123708011454623) (lf 113263120072776) (lf 123708011454623) (lf 123708011454623)) (node (lf 102816351084699) (lf 1062965522348212272) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 1062939682751217700) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 900803498022609030) (lf 3285391) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90068884532266470469812234) (lf 7527136375461634375738) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1614019) (lf 7010402333927667777544) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 6789149506826970382372) (lf 942183) (lf 942183))) (node (node (lf 26939175837705) (lf 918841536971112478) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 116009215311886) (lf 4362477585) (lf 4362477585)) (node (lf 1663051) (lf 9002947931467330224136) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8707718977986822127654) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671562903) (lf 900803493189976088) (lf 10671562903) (lf 10671562903)) (node (lf 828761849185206420) (lf 1004396186398179364) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5436448841) (lf 1071986463082381324) (lf 5436448841) (lf 5436448841)) (node (lf 2007257) (lf 1071961176864702514) (lf 2007257) (lf 2007257)))) (node (node (node (lf 4630618117) (lf 3277113) (lf 4630618117) (lf 4630618117)) (node (lf 1400995) (lf 6715389548831227346974) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 950367285863284792) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 855777398426681386) (lf 14564270233) (lf 14564270233))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020251149) (lf 950350789967396872) (lf 3020251149) (lf 3020251149)) (node (lf 125907840311429) (lf 1062937482117349384) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990819) (lf 7674638258362913259556) (lf 1990819) (lf 1990819))) (node (node (lf 88520417976457) (lf 83572547584016) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 1044951121556996110) (lf 1466419) (lf 1466419)) (node (lf 100344827885064449117683724) (lf 747685508469276684) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307430383788) (lf 7231916403891613597738) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 84122774184073) (lf 113260301500446) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 130856850325540) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912724066449) (lf 1071953477867274254) (lf 114912724066449) (lf 114912724066449)) (node (lf 3129406) (lf 8707908145663846449220) (lf 3129406) (lf 3129406)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 864791188308672552) (lf 1368103) (lf 1368103)) (node (lf 4228341791) (lf 1062965523690389572) (lf 4228341791) (lf 4228341791)) (node (lf 2056403) (lf 828760198708920370) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835717) (lf 878307490117713936) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125925) (lf 1098994316682887176) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120453701) (lf 1071947979906400264) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 1071961175925178404) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 819734300642836496) (lf 1204243) (lf 1204243)) (node (lf 6863008549520194945170) (lf 950373880517230612) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 130305886822541) (lf 8707601870102859120652) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 7674647272159237783600) (lf 1990771) (lf 1990771))) (node (node (lf 7969822190145161560200) (lf 105564659515436) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772813337) (lf 130856045035558) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 936836693356052500) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3293449))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 40134926016521) (lf 40134926016521)) (node (lf 31338833174537) (lf 927851479636181032) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592313) (lf 1099008065611399276) (lf 4362592313) (lf 4362592313)) (node (lf 123160135106764) (lf 130854635700286) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 113810124972175) (lf 13087719478) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288653839) (lf 950360685840629772) (lf 3288653839) (lf 3288653839)) (node (lf 119311039013061) (lf 7674647250169005228040) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 7010555472807673069606) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 10200875032) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 122607895838776) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405532684431) (lf 7010555458514021908492) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547829) (lf 8560172052492199690288) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357615247) (lf 109963377180726) (lf 88521357615247) (lf 88521357615247)) (node (lf 12416639129) (lf 1062972119015325738) (lf 12416639129) (lf 12416639129)) (node (lf 974871) (lf 7674674278363839266836) (lf 974871) (lf 974871)) (lf 3408153))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 90117) (lf 90117)) (node (lf 105014031999119) (lf 105565599039546) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845495992472) (lf 950357389721616432) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2023641) (lf 9003056024455457079316) (lf 2023641) (lf 2023641))) (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128485) (lf 7084360466799689891884) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691389105) (lf 720652915320127496) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401323098192) (lf 1044949473497514064) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 927820697673220230) (lf 12885450816) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228177935) (lf 1004410478438940684) (lf 4228177935) (lf 4228177935)) (node (lf 128106595131529) (lf 8707691939896383438856) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282128667113555558440) (lf 1071953479477887014) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 810731505810817156) (lf 105563317338136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 64324987297813) (lf 122609506451536) (lf 64324987297813) (lf 64324987297813)) (node (lf 8781650092016033906830) (lf 1071953477733056524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974903) (lf 8707800048277673082928) (lf 974903) (lf 974903)))) (node (node (node (lf 1597579) (lf 3260715) (lf 1597579) (lf 1597579)) (node (lf 864779649745617040) (lf 123158993305676) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1126004372998013082) (lf 1099000916437008432) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510288969) (lf 801732003874881574) (lf 6510288969) (lf 6510288969))) (node (node (lf 2885787659) (lf 3482023) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578930204834) (lf 8265096218100487585864) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 97926681079912863791333380) (lf 8559955857719852957704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1071947981785448484) (lf 1990885) (lf 1990885))) (node (node (lf 10035389090457605750792) (lf 837768497676632116) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288702993) (lf 1004393985898496014) (lf 3288702993) (lf 3288702993)) (node (lf 15772278987) (lf 9003074032256896827400) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 8707800042780114944038) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 7822230218754297856024) (lf 10671546503) (lf 10671546503)) (node (lf 1499191) (lf 950360687451242532) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 855771899660582926) (lf 6510223433) (lf 6510223433)) (node (lf 1777849) (lf 8707800052675719594040) (lf 1777849) (lf 1777849)))) (node (node (node (lf 10000343173) (lf 3309885) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 7084387480700872769566) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592311) (lf 130856045183032) (lf 4362592311) (lf 4362592311)) (node (lf 614427) (lf 130853293522986) (lf 614427) (lf 614427))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3288702989) (lf 950357387037261832) (lf 3288702989) (lf 3288702989)) (node (lf 8412670172895966150788) (lf 6493992579054663139336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 6789203550022498926628) (lf 7315693637) (lf 7315693637))) (node (node (lf 114910844559501) (lf 98965710602256) (lf 114910844559501) (lf 114910844559501)) (node (lf 92487031319405306755432466) (lf 130856850145294) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130305886871749) (lf 936836692819181580) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040902862) (lf 9002803834970951778346) (lf 16040902862) (lf 16040902862))) (node (node (lf 101715631349909) (lf 12214255656) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642841255) (lf 1004399485067329574) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008921229322190992) (lf 9002947934765865107470) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 1071984268622495824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208302727) (lf 3490121) (lf 11208302727) (lf 11208302727)) (node (lf 126456052375714) (lf 1008906378532012072) (lf 126456052375714) (lf 126456052375714)) (node (lf 106115691405495) (lf 1044951125986181200) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 130853830393906) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828891648401540) (lf 918841536568459288) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 122606285062156) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485877828) (lf 8707628889501600137224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 1071971071529975844) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 954842291477217296) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 116009483894820) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 1071947980174835724) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846315699) (lf 7231952435987167510576) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550660251) (lf 123156845821996) (lf 12550660251) (lf 12550660251)) (node (lf 31339638497305) (lf 950357389318963242) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002018649834406084) (lf 6567779561946705330196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326221)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843072142) (lf 116560715481146) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3959840811) (lf 950363986791481392) (lf 3959840811) (lf 3959840811)) (node (lf 1728663) (lf 765702107344224292) (lf 1728663) (lf 1728663))) (node (node (lf 110510650499205) (lf 3473761) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339370061833) (lf 7822338316140471222316) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575585) (lf 6789032397843495747592) (lf 12953575585) (lf 12953575585)) (node (lf 193520556769360) (lf 1062977066146562152) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1187857) (lf 13691805772) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1044957718492545036) (lf 1450033) (lf 1450033)) (node (lf 128107668906121) (lf 8707718961494147710984) (lf 128107668906121) (lf 128107668906121)) (node (lf 1925227) (lf 7010591501604692099110) (lf 1925227) (lf 1925227))) (node (node (lf 954862087049461892) (lf 116558433779736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 129757338665068) (lf 99517816152213) (lf 99517816152213)) (node (lf 44535523155985) (lf 7674701295563557027852) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 1071984266475012144) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 3227955) (lf 1089541) (lf 1089541)) (node (lf 1008911880453030032) (lf 810734797835272222) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 532539) (lf 1044951123972915250) (lf 532539) (lf 532539)) (node (lf 14564368585) (lf 1044926383753330726) (lf 14564368585) (lf 14564368585))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 950337595827666952) (lf 1417261) (lf 1417261)) (node (lf 125907840344261) (lf 792721504474628104) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990887) (lf 7674611236765148987428) (lf 1990887) (lf 1990887))) (node (node (lf 114908697059469) (lf 1008913531129298998) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477585) (lf 950357387439915022) (lf 4362477585) (lf 4362477585)) (node (lf 1679437) (lf 7674485122781442850828) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1071984265803923494) (lf 7315497005) (lf 7315497005))) (node (node (lf 1253401) (lf 94568603549726) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 950367284521107492) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912858317001) (lf 8707601871202370748430) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846250171) (lf 1071971073274806334) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 954857684640038952) (lf 99517413499013) (lf 99517413499013)) (node (lf 532543) (lf 1044951124778221630) (lf 532543) (lf 532543)) (node (lf 1810635) (lf 855780696961564720) (lf 1810635) (lf 1810635))) (node (node (lf 9887797121270329483268) (lf 878285499884830736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7315234853) (lf 950367282642059272) (lf 7315234853) (lf 7315234853)) (node (lf 15503794375) (lf 8707601867903835865096) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 7674674287159932289060) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844690577) (lf 109960827043856) (lf 114910844690577) (lf 114910844690577)) (node (lf 102816485367955) (lf 950350790772703252) (lf 102816485367955) (lf 102816485367955)) (node (lf 130306155323589) (lf 6125057699778824273932) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315529777) (lf 8707800044979138199594) (lf 7315529777) (lf 7315529777))) (node (node (lf 119307817394313) (lf 13690830888) (lf 119307817394313) (lf 119307817394313)) (node (lf 9076653869361651925158) (lf 950363986120392742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745107) (lf 738678309751390228) (lf 1745107) (lf 1745107)) (node (lf 3260675) (lf 1099009164921700432) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 954865381221548072) (lf 26940786663461) (lf 26940786663461)) (node (lf 864796144299327646) (lf 1062977069569114216) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794717) (lf 1044936279357980728) (lf 794717) (lf 794717))) (node (node (lf 43432789811215) (lf 11544059948) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062946280693907596) (lf 1004393985764278284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 99135754527527676485861384) (lf 7231916385199915925512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 9003056033251550101540) (lf 15638257863) (lf 15638257863))) (node (node (lf 46730922074131) (lf 7527136352371890192400) (lf 46730922074131) (lf 46730922074131)) (node (lf 3557187621) (lf 116009886548010) (lf 3557187621) (lf 3557187621)) (node (lf 1504246261309063182) (lf 7231889365801174908940) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 7852564565) (lf 1071957878195552304) (lf 7852564565) (lf 7852564565))) (node (node (lf 1302559) (lf 109963242962996) (lf 1302559) (lf 1302559)) (node (lf 11511056563710617616408) (lf 1004407181917274154) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9003002017000365523092) (lf 6494001592850987663380) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3522833)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 123705863954585) (lf 113262583201856) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001528610995) (lf 1004417077924724784) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023623) (lf 855774099891798052) (lf 2023623) (lf 2023623))) (node (node (lf 7379382255801213173892) (lf 3228003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347826477860678582280) (lf 7379535399074901999670) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12953460897) (lf 720654014831771656) (lf 12953460897) (lf 12953460897)) (node (lf 8302034753247350751392) (lf 1099008062188847212) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 26939175854089) (lf 14228676692) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362477609) (lf 1098994316951322636) (lf 4362477609) (lf 4362477609)) (node (lf 8560262138234951729288) (lf 8560226073697495678984) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1071957877524463654) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691192343) (lf 819738698689347608) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025317) (lf 950350791846445092) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223439) (lf 8560226075896518934540) (lf 6510223439) (lf 6510223439)) (node (lf 2023657) (lf 1099009162774216752) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 918821190502776862) (lf 417827) (lf 417827)) (node (lf 532525) (lf 1099000916571226162) (lf 532525) (lf 532525)) (node (lf 1843417) (lf 792727003643379754) (lf 1843417) (lf 1843417))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 3020251173) (lf 122606285029384) (lf 3020251173) (lf 3020251173)) (node (lf 125907571875973) (lf 882793497022201864) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925315) (lf 6789194542823244169252) (lf 1925315) (lf 1925315))) (node (node (lf 97317584773263) (lf 900827140743299136) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879678096) (lf 1004407180038225934) (lf 11879678096) (lf 11879678096)) (node (lf 59928820162573) (lf 6493920523659648335884) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233580) (lf 1099009162103128102) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10330573028832560988168) (lf 105563719991326) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 93696104730988573316399126) (lf 1062965521542905892) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912858284177) (lf 7674638246268285353998) (lf 114912858284177) (lf 114912858284177)) (node (lf 208914994790492) (lf 8560226106682844512324) (lf 208914994790492) (lf 208914994790492)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 1026915284114751620) (lf 954862082686615592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228341815) (lf 1098994320306765886) (lf 4228341815) (lf 4228341815)) (node (lf 2056415) (lf 1062946279820984368) (lf 2056415) (lf 2056415))) (node (node (lf 95117487743109) (lf 878288798419763216) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 1044957718224109576) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503777927) (lf 7674593206973476683784) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 9002839860469435924516) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638256168252850316) (lf 123154966773776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 133603213631667) (lf 950360686377500692) (lf 133603213631667) (lf 133603213631667)) (node (lf 130306155323533) (lf 7231862344203410636812) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317387923504) (lf 9003074050948594499626) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 7969822190145161576596) (lf 98967589650476) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076653868811560468630) (lf 1044951123167608870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 801728704534691860) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 1099009166800748652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 927847081589604392) (lf 31339370061863) (lf 31339370061863)) (node (lf 105565935550622) (lf 1099005866588143720) (lf 105565935550622) (lf 105565935550622)) (node (lf 15101305045) (lf 936853186835775550) (lf 15101305045) (lf 15101305045))) (node (node (lf 113809185431691) (lf 13087703092) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228259883) (lf 1004399483322499084) (lf 4228259883) (lf 4228259883)) (node (lf 128107132035271) (lf 1071953477464621064) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 6789167522324991524902) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981059645284720644) (lf 8265060158517142978576) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3825639461) (lf 116010423418930) (lf 3825639461) (lf 3825639461)) (node (lf 131405666967695) (lf 1071950179198124044) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662517) (lf 8707718983484380266544) (lf 16443662517) (lf 16443662517))) (node (node (lf 1288063580368977934) (lf 123157382692916) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12416639157) (lf 1044951123436044330) (lf 12416639157) (lf 12416639157)) (node (lf 680007) (lf 8560081965106489327636) (lf 680007) (lf 680007)) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 106113677861009) (lf 116561655005256) (lf 106113677861009) (lf 106113677861009)) (node (lf 138001260109995) (lf 1062972119417978928) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777753) (lf 130852890869796) (lf 1777753) (lf 1777753))) (node (node (lf 900803498022609028) (lf 3375473) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102815948431499) (lf 7600977394952135344186) (lf 102815948431499) (lf 102815948431499)) (node (lf 1630403) (lf 7674485120582419595272) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 7010510435711887654948) (lf 942187) (lf 942187))) (node (node (lf 44531361882121) (lf 98966985670696) (lf 44531361882121) (lf 44531361882121)) (node (lf 532529) (lf 122606285078542) (lf 532529) (lf 532529)) (node (lf 5302231115) (lf 8707908112678497615880) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 1071961176059396134) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893319) (lf 954846689523728408) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296319140) (lf 950356289404665892) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 44535388905489) (lf 9003074034455920082956) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007225) (lf 8707908135768241799218) (lf 2007225) (lf 2007225)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 6862963501421172195358) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 950373882933149752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777817) (lf 882798996190953514) (lf 1777817) (lf 1777817))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 7315234859) (lf 950352988990685192) (lf 7315234859) (lf 7315234859)) (node (lf 8412670172896167502018) (lf 130852622237704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 8560081973902582349860) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97316510998665) (lf 684626310882066448) (lf 97316510998665) (lf 97316510998665)) (node (lf 32439284441139) (lf 1044957718626762766) (lf 32439284441139) (lf 32439284441139)) (node (lf 100344827939109294114947084) (lf 765699906978791436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407344877774) (lf 7674638261661448142890) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 101715094462613) (lf 116558836432926) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669491) (lf 1099000915631702052) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709085556881) (lf 7674701296663068655630) (lf 123709085556881) (lf 123709085556881)) (node (lf 25636552766) (lf 1071984267817189444) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 3691323431) (lf 900819985864507432) (lf 3691323431) (lf 3691323431)) (node (lf 4228309023) (lf 130856045281348) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 855781796473192498) (lf 1728667) (lf 1728667))) (node (node (lf 774698310208405636) (lf 13087473688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739125901) (lf 1004380791624548364) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874309) (lf 6494019600652427411464) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 8560172045895129923620) (lf 16443547845) (lf 16443547845))) (node (node (lf 3422724115) (lf 837748699420753936) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 1044951121959649300) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 130306960629901) (lf 1071946880663191564) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852679219) (lf 8707664940288851722288) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 130856850341926) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632852) (lf 1044923084413141012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728185999399) (lf 1008916274136809512) (lf 57728185999399) (lf 57728185999399)) (node (lf 4362592305) (lf 1099008066416705644) (lf 4362592305) (lf 4362592305)) (node (lf 1843423) (lf 1098982773421408318) (lf 1843423) (lf 1843423))) (node (node (lf 113810124955787) (lf 12483584058) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228259855) (lf 1004403881369075724) (lf 4228259855) (lf 4228259855)) (node (lf 128107132035269) (lf 8560090965708674318344) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 7231916401692590342182) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190661) (lf 94568200896536) (lf 99516071190661) (lf 99516071190661)) (node (lf 64325255864357) (lf 116011228725310) (lf 64325255864357) (lf 64325255864357)) (node (lf 8781650092566125297862) (lf 7231916387398939181068) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443416757) (lf 8707746005082144538672) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014166282395) (lf 112162400469046) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115288703129) (lf 130856045068330) (lf 106115288703129) (lf 106115288703129)) (node (lf 12618104419557378146326) (lf 8707691946493453205524) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3424537))))) (node (node (node (node (node (lf 90119) (lf 3473695) (lf 90119) (lf 90119)) (node (lf 8191075032088930599054) (lf 109963645616186) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1531963) (lf 1004400585250062384) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 1071986463619252244) (lf 1777815) (lf 1777815))) (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833158153) (lf 7527082324569524437036) (lf 31338833158153) (lf 31338833158153)) (node (lf 12953575609) (lf 6051162634893771505672) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401323098192) (lf 1062963872007028816) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 927828394321764490) (lf 13087801408) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1360121175547920422) (lf 950373879980359692) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 128107668971721) (lf 1071957875511197704) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257865) (lf 9002803832771928522790) (lf 15638257865) (lf 15638257865))) (node (node (lf 954846693886673028) (lf 109961363914776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101716973740197) (lf 127557510103144) (lf 101716973740197) (lf 101716973740197)) (node (lf 1712209) (lf 9002803818478277361676) (lf 1712209) (lf 1712209)) (node (lf 2023667) (lf 1071971072335282224) (lf 2023667) (lf 2023667)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 1008894837821472912) (lf 116562057658446) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1126002723126591642) (lf 950360688390766642) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288921) (lf 828753601639153702) (lf 6510288921) (lf 6510288921))) (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (node (lf 1053936882281627786) (lf 8265069198701746569292) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 97926681115941660810297348) (lf 738678308946083848) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 9002758795676143108132) (lf 1876163) (lf 1876163))) (node (node (lf 79724190736521) (lf 918841538447507508) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416572945) (lf 950352989393338382) (lf 35737416572945) (lf 35737416572945)) (node (lf 13893197963) (lf 720654015100207116) (lf 13893197963) (lf 13893197963)) (node (lf 893029) (lf 1071971071664193574) (lf 893029) (lf 893029))) (node (node (lf 12282224791) (lf 7600878297068635340824) (lf 12282224791) (lf 12282224791)) (node (lf 34638441930803) (lf 1004403882979688484) (lf 34638441930803) (lf 34638441930803)) (node (lf 53331750363153) (lf 936836692953399310) (lf 53331750363153) (lf 53331750363153)) (node (lf 15638143161) (lf 1071971072872153144) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 8264979101420431556638) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211743) (lf 1098994319904112696) (lf 35738356211743) (lf 35738356211743)) (node (lf 1558296054108602394) (lf 1098971778305130538) (lf 1558296054108602394) (lf 1558296054108602394))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7315267629) (lf 950360685572194312) (lf 7315267629) (lf 7315267629)) (node (lf 1630279) (lf 6789140484234552836104) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1071954578855313444) (lf 7315693605) (lf 7315693605))) (node (node (lf 97317584773257) (lf 100065222246416) (lf 97317584773257) (lf 97317584773257)) (node (lf 102816619602099) (lf 1098994317085540366) (lf 102816619602099) (lf 102816619602099)) (node (lf 112713566560397) (lf 1062937482385784844) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877774) (lf 7674701312056231444522) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 101715094446217) (lf 12482723880) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 950357389050527782) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008921229322158224) (lf 8707908115977032499214) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3187075) (lf 9003056057440805912656) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355786375) (lf 3375437) (lf 13355786375) (lf 13355786375)) (node (lf 126455045701766) (lf 864793387331960872) (lf 126455045701766) (lf 126455045701766)) (node (lf 106115691405471) (lf 1062965524495695952) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810525) (lf 1098976176351641650) (lf 1810525) (lf 1810525))) (node (node (lf 1171471) (lf 13087522846) (lf 1171471) (lf 1171471)) (node (lf 792728653582860428) (lf 950349690724188172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99135164195684672269221896) (lf 6567833598545164107784) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 9002947946860493013028) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013756563) (lf 1008885487810969616) (lf 12013756563) (lf 12013756563)) (node (lf 3825639475) (lf 122606553661476) (lf 3825639475) (lf 3825639475)) (node (lf 8707854107422429315212) (lf 9002758782482003574796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 7674674293757002055728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550627475) (lf 100067638165556) (lf 12550627475) (lf 12550627475)) (node (lf 35737953443865) (lf 950360687853895722) (lf 35737953443865) (lf 35737953443865)) (node (lf 8117540287063797563540) (lf 6789140490831622602772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3375377)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 8191210140077751713934) (lf 123157785346106) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11584834533905444192282) (lf 1004407182319927344) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827015) (lf 792723705108496420) (lf 1827015) (lf 1827015))) (node (node (lf 110511187370117) (lf 3490145) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728186064937) (lf 8265096202707324796972) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115288670369) (lf 7010393326728413020168) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101304993) (lf 130857454272616) (lf 15101304993) (lf 15101304993))) (node (node (lf 9346855575561) (lf 13825761358) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288703017) (lf 1062965519932293132) (lf 3288703017) (lf 3288703017)) (node (lf 8560262142083443769540) (lf 7674728314962298044424) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 7674674288259443916838) (lf 7315742763) (lf 7315742763))) (node (node (lf 954862087250813060) (lf 123155503644696) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573477) (lf 15973638304) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412361) (lf 8707718963693170966540) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781943) (lf 9003056039848619868208) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3277107) (lf 872488965) (lf 872488965)) (node (lf 303139) (lf 819741997224230942) (lf 303139) (lf 303139)) (node (lf 483381) (lf 1062965522482430002) (lf 483381) (lf 483381)) (node (lf 1777877) (lf 1062940782262845478) (lf 1777877) (lf 1777877))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 1004380791356112904) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713432342661) (lf 801728703729385480) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892547) (lf 8560054952304818077732) (lf 1892547) (lf 1892547))) (node (node (lf 88520417992841) (lf 878307492936286266) (lf 88520417992841) (lf 88520417992841)) (node (lf 106114751766673) (lf 950360685974847502) (lf 106114751766673) (lf 106114751766673)) (node (lf 42336231399437) (lf 1071934786035105804) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307900154029) (lf 9003056034351061729318) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759285257) (lf 98966650126366) (lf 31337759285257) (lf 31337759285257)) (node (lf 65424767508519) (lf 950373881590972452) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085573325) (lf 6494019603950962294798) (lf 123709085573325) (lf 123709085573325)) (node (lf 138004951548090) (lf 9002947961154144174142) (lf 138004951548090) (lf 138004951548090)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 819754091852234792) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592287) (lf 1062972120357503038) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 882802294725836848) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743115) (lf 10939924496) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 950373879711924232) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512007) (lf 1071946880394756104) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 8560118002699601379364) (lf 15906709733) (lf 15906709733))) (node (node (lf 6493974569610265067656) (lf 112159850332176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133603213615283) (lf 950352989795991572) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912724033677) (lf 6272631652368769122316) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 1071971071932629034) (lf 7047094321) (lf 7047094321))) (node (node (lf 119309428007049) (lf 13825065000) (lf 119309428007049) (lf 119309428007049)) (node (lf 9076653869361651925142) (lf 1004407181648838694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728707) (lf 747685509006147604) (lf 1728707) (lf 1728707)) (node (lf 3285391) (lf 1071986469256396904) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 1008908577555300392) (lf 31338833174565) (lf 31338833174565)) (node (lf 105565935583414) (lf 1062977070374420584) (lf 105565935583414) (lf 105565935583414)) (node (lf 6241820749) (lf 1062950677867495480) (lf 6241820749) (lf 6241820749))) (node (node (lf 5301739535) (lf 11543273516) (lf 5301739535) (lf 5301739535)) (node (lf 1062944631225090188) (lf 950352989259120652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455614661) (lf 7674638242969750470664) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1071986464692994084) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801155093) (lf 7527172381168909221904) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187605) (lf 122606956314666) (lf 3557187605) (lf 3557187605)) (node (lf 1504246261309030414) (lf 7674611223571009454092) (lf 1504246261309030414) (lf 1504246261309030414)) (node (lf 7852433461) (lf 9002839867066505691184) (lf 7852433461) (lf 7852433461))) (node (node (lf 1288046537603203086) (lf 112162266251316) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 11511056563710483300376) (lf 950367284923760682) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 729159) (lf 6494019607249497178132) (lf 729159) (lf 729159)) (lf 3178773)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 106113677910161) (lf 116561118134336) (lf 106113677910161) (lf 106113677910161)) (node (lf 105015911211163) (lf 1044951123838697520) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 936838893184614436) (lf 1630359) (lf 1630359))) (node (node (lf 900799099506311300) (lf 3260771) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 7527109351664846848054) (lf 1400875) (lf 1400875)) (node (lf 869299194036617376) (lf 6493893499862860808200) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 843877) (lf 6272640672762163413028) (lf 843877) (lf 843877))) (node (node (lf 44531361898505) (lf 15033720928) (lf 44531361898505) (lf 44531361898505)) (node (lf 3288670225) (lf 1099000914021089292) (lf 3288670225) (lf 3288670225)) (node (lf 8560262142083443769480) (lf 8707800026287440527368) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 7674701309857208188966) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691241495) (lf 837753097467265048) (lf 3691241495) (lf 3691241495)) (node (lf 134702591025301) (lf 1004393987374891044) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750412305) (lf 8707800028486463782924) (lf 53331750412305) (lf 53331750412305)) (node (lf 2023609) (lf 1071957878329770034) (lf 2023609) (lf 2023609)))) (node (node (node (lf 1409392645) (lf 3178809) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 927828389891735582) (lf 1351843) (lf 1351843)) (node (lf 434221) (lf 950363987328352312) (lf 434221) (lf 434221)) (node (lf 15101272217) (lf 801734202898137130) (lf 15101272217) (lf 15101272217))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 24741897609229) (lf 950349690455752712) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377247941) (lf 936836692550746120) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 7010555471708161441828) (lf 1925283) (lf 1925283))) (node (node (lf 114909770817679) (lf 918841539252813888) (lf 114909770817679) (lf 114909770817679)) (node (lf 105564995944592) (lf 950367283044712462) (lf 105564995944592) (lf 105564995944592)) (node (lf 59928551661581) (lf 8707529812508821061644) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 6789194546121779052586) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330573028832560971784) (lf 109961766567966) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015777091763) (lf 1062972118612672548) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573265) (lf 8560081961807954444302) (lf 123709085573265) (lf 123709085573265)) (node (lf 3129462) (lf 8707800059272789360708) (lf 3129462) (lf 3129462)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026919682161262724) (lf 1008905279020367912) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4228341791) (lf 950373883738456132) (lf 4228341791) (lf 4228341791)) (node (lf 1826971) (lf 130853696176176) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787525) (lf 878300893047848976) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577771) (lf 1062965519663857672) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486430125394151096454) (lf 8560036922513145774088) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 7674701308757696561188) (lf 16443613413) (lf 16443613413))) (node (node (lf 7674638256168252850312) (lf 711647908646338576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133602945163411) (lf 950363984912433172) (lf 133602945163411) (lf 133602945163411)) (node (lf 130306960629957) (lf 7674584201973245181964) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317119488048) (lf 1099009162371563562) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 7969822186296669536392) (lf 100067101294636) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1515577) (lf 1044957720237375526) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 828750302298963988) (lf 64327135043605) (lf 64327135043605)) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 954868679756480552) (lf 26940786663433) (lf 26940786663433)) (node (lf 105015844192414) (lf 130857723125868) (lf 105015844192414) (lf 105015844192414)) (node (lf 15101305037) (lf 1044939577892864062) (lf 15101305037) (lf 15101305037))) (node (node (lf 87420906365063) (lf 12215148598) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288686607) (lf 950357387305697292) (lf 3288686607) (lf 3288686607)) (node (lf 114912455614601) (lf 9002803816279254106120) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 6567833615037838524454) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516071190675) (lf 8265069165716397735952) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639445) (lf 122607493185586) (lf 3825639445) (lf 3825639445)) (node (lf 113813078204559) (lf 9002776796880513089548) (lf 113813078204559) (lf 113813078204559)) (node (lf 134706483601589) (lf 1071961176730484784) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551816850382935736334) (lf 102266795671606) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719513) (lf 1044957720505810986) (lf 106115288719513) (lf 106115288719513)) (node (lf 974919) (lf 8707655917696434176020) (lf 974919) (lf 974919)) (lf 3326229)))) (node (node (node (node (lf 1597575) (lf 3424553) (lf 1597575) (lf 1597575)) (node (lf 123705863905425) (lf 123158724870216) (lf 123705863905425) (lf 123705863905425)) (node (lf 855786745484361882) (lf 130856045117488) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288981) (lf 1098968479770247204) (lf 6510288981) (lf 6510288981))) (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 129205167038635) (lf 7600977402648716738632) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663171) (lf 8707502788712033533960) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 7674593222366639472676) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44533509398541) (lf 107214866432040) (lf 44533509398541) (lf 44533509398541)) (node (lf 401425) (lf 950349690858405902) (lf 401425) (lf 401425)) (node (lf 13893214411) (lf 1071984263790657544) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 9002866883166711824422) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282175639) (lf 1008889885857480728) (lf 12282175639) (lf 12282175639)) (node (lf 1098979476296319124) (lf 1004399484933111844) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510223437) (lf 8707529813608332689422) (lf 6510223437) (lf 6510223437)) (node (lf 16443580601) (lf 8707718987882426777656) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 6863008537417445982238) (lf 1351717) (lf 1351717)) (node (lf 4362592315) (lf 1044951124375568440) (lf 4362592315) (lf 4362592315)) (node (lf 761931) (lf 936842191719497770) (lf 761931) (lf 761931))) (node (node (lf 42334217674763) (lf 3359103) (lf 42334217674763) (lf 42334217674763)) (node (lf 59926403964941) (lf 1004396184519131144) (lf 59926403964941) (lf 59926403964941)) (node (lf 7822338331541218279556) (lf 1098966279136378888) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 8707655926492527198244) (lf 1876069) (lf 1876069))) (node (node (lf 114908697043081) (lf 86871082516496) (lf 114908697043081) (lf 114908697043081)) (node (lf 92484965266054652776169490) (lf 1062965520066510862) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100344827939109294114897932) (lf 792721504743063564) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040935654) (lf 8560081977201117233194) (lf 16040935654) (lf 16040935654))) (node (node (lf 88520954929289) (lf 123155906297886) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091751) (lf 950352991003951142) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085524113) (lf 1071961174448783374) (lf 123709085524113) (lf 123709085524113)) (node (lf 25636552766) (lf 9003056050843736145988) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 2617368583) (lf 3375433) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 918834384642424872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516151) (lf 130856850587716) (lf 516151) (lf 516151)) (node (lf 2056395) (lf 936846589766008882) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 89620398538776) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390243469) (lf 950340894631034892) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120437257) (lf 6789167505832317108232) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 8707745998485074772004) (lf 16443547813) (lf 16443547813))) (node (node (lf 10134659219) (lf 900799095143464976) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 1062965520469164052) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132676) (lf 6789149493632830849036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846332147) (lf 1071954579660619824) (lf 16846332147) (lf 16846332147))) (node (node (lf 3959676955) (lf 112161729380396) (lf 3959676955) (lf 3959676955)) (node (lf 35737953558553) (lf 1098994318696153126) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704738771141) (lf 1062937482922655764) (lf 134704738771141) (lf 134704738771141)) (lf 3244301))) (node (node (node (lf 79790579942186610048679940) (lf 3359067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 927853678659469352) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738356228145) (lf 134156392226932) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 936856485370658884) (lf 1827023) (lf 1827023))) (node (node (lf 113810124955783) (lf 13087752250) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228210727) (lf 950363984375562252) (lf 4228210727) (lf 4228210727)) (node (lf 114912455598217) (lf 8707664918298619166728) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274537) (lf 7674638259462424887334) (lf 7047274537) (lf 7047274537))) (node (node (lf 117108257235077) (lf 98966247473176) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557072917) (lf 122608298491966) (lf 3557072917) (lf 3557072917)) (node (lf 8191291231262545068174) (lf 7674638245168773726220) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 134705544077493) (lf 1071964475265417264) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88521357582479) (lf 113261912113206) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953526453) (lf 130856850374698) (lf 12953526453) (lf 12953526453)) (node (lf 1777875) (lf 9002839851673342902292) (lf 1777875) (lf 1777875)) (lf 3490073))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 8191210140627843104918) (lf 112162668904506) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341811) (lf 950360688256548912) (lf 4228341811) (lf 4228341811)) (node (lf 1728711) (lf 9003074038853966594068) (lf 1728711) (lf 1728711))) (node (node (lf 110511187370119) (lf 3408225) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 7084369473998944649260) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691323553) (lf 6272523563778688778248) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556802136) (lf 130855843659856) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 927828394321764486) (lf 13423370312) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1360121175547920398) (lf 1004417075508805644) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 119311039013001) (lf 9002839845076273135624) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 6789203551122010554406) (lf 15638241481) (lf 15638241481))) (node (node (lf 954862087250813074) (lf 112160387203096) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101716973740181) (lf 127558315409512) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412365) (lf 8560117989505461846028) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023655) (lf 9002947953457562779696) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3506479) (lf 1597587) (lf 1597587)) (node (lf 1008911880453079192) (lf 123159127523406) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362559541) (lf 950367285460631602) (lf 4362559541) (lf 4362559541)) (node (lf 5973286937) (lf 855775199403425830) (lf 5973286937) (lf 5973286937))) (node (node (lf 9597722763) (lf 3539313) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 950336496316022792) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 97926681115943859833552900) (lf 747685508200841224) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 6494019616045590200356) (lf 1876131) (lf 1876131))) (node (node (lf 88520417992845) (lf 900827140072210486) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362477609) (lf 1004396184921784334) (lf 4362477609) (lf 4362477609)) (node (lf 15772246155) (lf 6493893502061884063756) (lf 15772246155) (lf 15772246155)) (node (lf 893005) (lf 9002947947960004640806) (lf 893005) (lf 893005))) (node (node (lf 12282159239) (lf 7084387477402337886232) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 950363985986175012) (lf 31339772796967) (lf 31339772796967)) (node (lf 5436416017) (lf 1062937482520002574) (lf 5436416017) (lf 5436416017)) (node (lf 1108019664322756792) (lf 9002947957855609290808) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 8265042151815214858270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592311) (lf 950367286265937982) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 801737501433020464) (lf 1827037) (lf 1827037))) (node (node (lf 9887797121270329483274) (lf 3506559) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 59926672416781) (lf 1004403881100640264) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302198343) (lf 7674584199774221926408) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 9002812838871671652388) (lf 7852564549) (lf 7852564549))) (node (node (lf 114909770817673) (lf 102264245534736) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617462112403) (lf 116009215361044) (lf 100617462112403) (lf 100617462112403)) (node (lf 130305886871693) (lf 130852622270476) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726417) (lf 1071961176327831594) (lf 7315726417) (lf 7315726417))) (node (node (lf 119307280490633) (lf 12885426216) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322675) (lf 950360687585460262) (lf 135802505322675) (lf 135802505322675)) (node (lf 1008921229187940496) (lf 1071986463216599054) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3227907) (lf 1071986467645784144) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3391821) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981061849222) (lf 918836583665713192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691372703) (lf 130856045379664) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 855785095008075832) (lf 6510321749) (lf 6510321749))) (node (node (lf 1140973575) (lf 1335336) (lf 1140973575) (lf 1140973575)) (node (lf 1062946280693907620) (lf 1004392886252634124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754491495030974873608) (lf 6789194527430081380360) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040927463) (lf 8707908128071660404772) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 7084387473004291375120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 116009618112550) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 6494019602851450667020) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 8560118009296671146032) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 102266661453876) (lf 12550627467) (lf 12550627467)) (node (lf 94298575369917379513745432) (lf 1004403883382341674) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 9003002018649834406036) (lf 8560027921910960783380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457297)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 88521357598865) (lf 109964048269376) (lf 88521357598865) (lf 88521357598865)) (node (lf 105015911276715) (lf 950367285326413872) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023647) (lf 801730904363253796) (lf 2023647) (lf 2023647))) (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128457) (lf 7600923348458071916596) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953526449) (lf 7674476113383164837896) (lf 12953526449) (lf 12953526449)) (node (lf 15101272225) (lf 1099005863165591656) (lf 15101272225) (lf 15101272225))) (node (node (lf 26939175854093) (lf 13826023502) (lf 26939175854093) (lf 26939175854093)) (node (lf 3288702993) (lf 130856044822540) (lf 3288702993) (lf 3288702993)) (node (lf 7969930299079227113608) (lf 8707745983091911983112) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040960235) (lf 8560118003799113007142) (lf 16040960235) (lf 16040960235))) (node (node (lf 1237015) (lf 711652306692849688) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 15973736608) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465225) (lf 1071961174314565644) (lf 5436465225) (lf 5436465225)) (node (lf 2023669) (lf 1071986465498300464) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 1409359877) (lf 1409359877)) (node (lf 319523) (lf 837756396002148382) (lf 319523) (lf 319523)) (node (lf 483373) (lf 130856045133874) (lf 483373) (lf 483373)) (node (lf 14564368537) (lf 130853025087526) (lf 14564368537) (lf 14564368537))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 3288703019) (lf 950340894362599432) (lf 3288703019) (lf 3288703019)) (node (lf 125908377215173) (lf 828750301493657608) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892515) (lf 8707628904894762926116) (lf 1892515) (lf 1892515))) (node (node (lf 97316511015049) (lf 918841538850160698) (lf 97316511015049) (lf 97316511015049)) (node (lf 105564995944592) (lf 1004403881503293454) (lf 105564995944592) (lf 105564995944592)) (node (lf 59928820162629) (lf 720657313635139596) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 1071986464827211814) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10330428896601853558792) (lf 100066161770526) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 1044951123033391140) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858316945) (lf 7010555459613533536270) (lf 114912858316945) (lf 114912858316945)) (node (lf 958573) (lf 1071986466437824574) (lf 958573) (lf 958573)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 810742502000967812) (lf 837768490630152232) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228341815) (lf 130856045232190) (lf 4228341815) (lf 4228341815)) (node (lf 1810587) (lf 936845490254381104) (lf 1810587) (lf 1810587))) (node (node (lf 112709673787531) (lf 9664225296) (lf 112709673787531) (lf 112709673787531)) (node (lf 7315234829) (lf 1004417075240370184) (lf 7315234829) (lf 7315234829)) (node (lf 15503843527) (lf 6494001586253917896712) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 8707691955289546227748) (lf 16443580645) (lf 16443580645))) (node (node (lf 7674566190327676371080) (lf 113259361976336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133602810945683) (lf 950356288330924052) (lf 133602810945683) (lf 133602810945683)) (node (lf 130306960662733) (lf 6493992581253686394892) (lf 130306960662733) (lf 130306960662733)) (node (lf 202317388120144) (lf 9002947950159027896362) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 6789122479188201341064) (lf 14227767336) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076626847213796245654) (lf 950367284655325222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1990867) (lf 765699907515662356) (lf 1990867) (lf 1990867)) (node (lf 3293443) (lf 9003074085033454960744) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 900825483422728232) (lf 22542605918217) (lf 22542605918217)) (node (lf 864796144299327646) (lf 130857454690408) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 761941) (lf 130854233047096) (lf 761941) (lf 761941))) (node (node (lf 5301854223) (lf 13087637548) (lf 5301854223) (lf 5301854223)) (node (lf 1062946280693858444) (lf 1004396184787566604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128106595147973) (lf 8560081958509419560968) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 9003074047650059616292) (lf 16577847527) (lf 16577847527))) (node (node (lf 10182836929063844724740) (lf 7600959357463881646096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7852171315) (lf 116010289201200) (lf 7852171315) (lf 7852171315)) (node (lf 1504245711217672206) (lf 8560054939110678544396) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 13724904574675183108148) (lf 7674701315354766327856) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1288063580369010710) (lf 113261777895476) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 106115288719541) (lf 950373881993625642) (lf 106115288719541) (lf 106115288719541)) (node (lf 974937) (lf 8707628896098669903892) (lf 974937) (lf 974937)) (lf 3227925)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 123705863954577) (lf 123158187999296) (lf 123705863954577) (lf 123705863954577)) (node (lf 138001528610987) (lf 1044957720908464176) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 1044925284241702948) (lf 2023575) (lf 2023575))) (node (node (lf 900803497552822404) (lf 3342697) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3959791659) (lf 7822257256844736544822) (lf 3959791659) (lf 3959791659)) (node (lf 565315) (lf 6789041405042750504968) (lf 565315) (lf 565315)) (node (lf 876645) (lf 6494001601647080685604) (lf 876645) (lf 876645))) (node (node (lf 44533509398543) (lf 15033983072) (lf 44533509398543) (lf 44533509398543)) (node (lf 401449) (lf 950340894765252622) (lf 401449) (lf 401449)) (node (lf 8560262142083443753096) (lf 1071971069650927624) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846282987) (lf 8560145025396877279270) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 864774695634141208) (lf 10268893331) (lf 10268893331)) (node (lf 134702322458773) (lf 950352990869733412) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465169) (lf 8707908114877520871436) (lf 5436465169) (lf 5436465169)) (node (lf 2007273) (lf 9002839868166017318962) (lf 2007273) (lf 2007273)))) (node (node (node (lf 2483134469) (lf 3211577) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 1008893184392364062) (lf 1368227) (lf 1368227)) (node (lf 1423172670513905708) (lf 1004407182856798264) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1777865) (lf 828755800662409258) (lf 1777865) (lf 1777865))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964965) (lf 1004392885984198664) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747289221) (lf 1044923083607834632) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 7231916400593078714404) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559503) (lf 1008913531800387648) (lf 114910844559503) (lf 114910844559503)) (node (lf 12886352016) (lf 1004417075643023374) (lf 12886352016) (lf 12886352016)) (node (lf 100344827939109294114947140) (lf 738678309214519308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307833036972) (lf 7010555475006696325162) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 88520954929301) (lf 112160789856286) (lf 88520954929301) (lf 88520954929301)) (node (lf 101717107957927) (lf 130856045019172) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 8707655914397899292686) (lf 123709085556937) (lf 123709085556937)) (node (lf 25636552766) (lf 1071971073677459524) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 1105927) (lf 3260741) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 837769590141796392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516155) (lf 1044951125180874820) (lf 516155) (lf 516155)) (node (lf 1728715) (lf 1098975076840013872) (lf 1728715) (lf 1728715))) (node (node (lf 112711552868493) (lf 878301992559493136) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 130856044789768) (lf 95119232770189) (lf 95119232770189)) (node (lf 1646665) (lf 8707610875103090622472) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 8707718976887310499876) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638256168252833928) (lf 810727101253877776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 133603213598867) (lf 950367283447365652) (lf 133603213598867) (lf 133603213598867)) (node (lf 121509793800333) (lf 8560027917512914272268) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657384043480219696) (lf 7010564485504485965872) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 7969822190145161576584) (lf 102266124582956) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772813353) (lf 1062965521677123622) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632900) (lf 855771900063236116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227913))) (node (node (node (lf 40133852274697) (lf 3473749) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128487) (lf 1008911876090232872) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581121) (lf 130857723224172) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1062953976402378814) (lf 14832804045) (lf 14832804045))) (node (node (lf 113809185431687) (lf 12214362166) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228259879) (lf 1004400582834143244) (lf 4228259879) (lf 4228259879)) (node (lf 128106595147913) (lf 6789203534629336137736) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 6789194543922755797030) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235091) (lf 86871619387416) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852204085) (lf 116010826072120) (lf 7852204085) (lf 7852204085)) (node (lf 131405532717199) (lf 6789194529629104635916) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443547861) (lf 7674728336952530599984) (lf 16443547861) (lf 16443547861))) (node (node (lf 88521357615255) (lf 105565330604086) (lf 88521357615255) (lf 88521357615255)) (node (lf 12953526455) (lf 1062965521945559082) (lf 12953526455) (lf 12953526455)) (node (lf 581655) (lf 6789203541226405904404) (lf 581655) (lf 581655)) (lf 3375385)))) (node (node (node (node (lf 1204363) (lf 3162411) (lf 1204363) (lf 1204363)) (node (lf 123708011454617) (lf 113263388508236) (lf 123708011454617) (lf 123708011454617)) (node (lf 1126004372998078634) (lf 130856850423856) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973385289) (lf 765703206855852070) (lf 5973385289) (lf 5973385289))) (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 129204227498123) (lf 8265060189303468556360) (lf 129204227498123) (lf 129204227498123)) (node (lf 1613893) (lf 6493920521460625080328) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 8560036937906308562980) (lf 1892581) (lf 1892581))) (node (node (lf 44533509398537) (lf 123158389325864) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288703017) (lf 1004392886386851854) (lf 3288703017) (lf 3288703017)) (node (lf 15772262603) (lf 9003056017858387312648) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 8707745999584586399782) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546515) (lf 7822194189957278826520) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 950357388916310052) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53331750395921) (lf 792721504877281294) (lf 53331750395921) (lf 53331750395921)) (node (lf 1908953) (lf 1071961177267355704) (lf 1908953) (lf 1908953)))) (node (node (node (lf 4630814725) (lf 3244349) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 7084369466302363254814) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356244511) (lf 1044957721445335096) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 1044928582776586282) (lf 761883) (lf 761883))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703013) (lf 950356287525617672) (lf 3288703013) (lf 3288703013)) (node (lf 8412634141899923931268) (lf 6125057697579801018376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 1071953479343669284) (lf 7047258181) (lf 7047258181))) (node (node (lf 97317584773261) (lf 9664004112) (lf 97317584773261) (lf 97317584773261)) (node (lf 92487031319406406334308386) (lf 1062972117136277518) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912724082885) (lf 855771899526365196) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407344877774) (lf 8707655929791062081578) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 101715094462601) (lf 11543085096) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 1004396186532397094) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008921229322191048) (lf 8707745986390446866446) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1843393) (lf 1071986466840477764) (lf 1843393) (lf 1843393)))) (node (node (node (lf 9597689991) (lf 3408201) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 927841584031383592) (lf 127005875298439) (lf 127005875298439)) (node (lf 4228309023) (lf 1098994320709419076) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 1044932980823097394) (lf 1663131) (lf 1663131))) (node (node (lf 918828891648401546) (lf 878301993096364056) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130304007577765) (lf 1004384090159480844) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 7674611221371986198536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 8560226089090658467876) (lf 15369543845) (lf 15369543845))) (node (node (lf 10403094675) (lf 918813493921382416) (lf 10403094675) (lf 10403094675)) (node (lf 8929061900174174208146) (lf 130856044888084) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8117504253868195217548) (lf 8560036924712169029644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 9002812845468741419056) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671579283) (lf 113261241024556) (lf 10671579283) (lf 10671579283)) (node (lf 31339772715033) (lf 950356289807319082) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311307415701) (lf 1098966279941685268) (lf 119311307415701) (lf 119311307415701)) (lf 3260685))) (node (node (node (lf 79791760605864921497911300) (lf 3391835) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 1008918473160097832) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362543153) (lf 134156392325236) (lf 4362543153) (lf 4362543153)) (node (lf 1826975) (lf 1062957274937262148) (lf 1826975) (lf 1826975))) (node (node (lf 711647915559436422) (lf 12885426211) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 2886000655) (lf 1004407179904008204) (lf 2886000655) (lf 2886000655)) (node (lf 128107668906181) (lf 7674674271766769500168) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 8560081975002093977638) (lf 7047258185) (lf 7047258185))) (node (node (lf 117110136316053) (lf 100065759117336) (lf 117110136316053) (lf 117110136316053)) (node (lf 7852171301) (lf 116011631378500) (lf 7852171301) (lf 7852171301)) (node (lf 8781650092566125297806) (lf 8560081960708442816524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1103514964915290292) (lf 9002893910262034235440) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 105014166282383) (lf 116560447045686) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622745) (lf 1098994318964588586) (lf 12416622745) (lf 12416622745)) (node (lf 1827033) (lf 8707800032884510294036) (lf 1827033) (lf 1827033)) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p37149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f14824882919a60e9c82c508f846a1014150508d99be093c676901b05ea42340348c9aa11b093c11a88a92035422e2bc8618a11322c440b5085846a014c36f8254a08f421468c8363049e33b411a837706de0e0467f8cf91942013c12a86a31fae0edc1da9046a10b0d8c11a86dd04aa013c8428ca0a08f411c68450879a2a33b43a487971a2542161ba879b19fd206e3e4881aa107070c65a50818e6241fe38887130cc541f6387873ca0e3337c676901b05e60f0c684504d8d7600a412f86bb00521e340d383d0a08f0bdc669503f803e0a6c1af4567846a1b743af825700220d72127d04d208e33fc2b38ca106ea413481f8235049e094c00688a984ca1ce63798d16849f159c65086dd1a32413481f90410da6144483886bd0d3e414c66f907d1a1a00f424b823504c6099402b80691936029412784091a120f0c67c815b0eb6002c3b788a90f85093e1d1856719421b7468c904d207e4104369851120e21af483e824f0e7234241e1907ea0a708d482482530d3e1a84829507d849e413411a82310466337c67c904904a61a7c3508263068a0a8a824c00d001e099435482a4849f41348208d0d046a0944824824e8e73413483e8d19046a1ce4025906784a61b6482148a9916222a239cd04d207e410411a87390746419c36c8253001a098239cc567209a4104686907d1a32420439c9066a103328468c85d50d8e41fe67c875b20b220a43e288a90edd41f62b38ca1209a411c67f82350dba094c128800f00960e346478cf902b6101c1d28479067a20a43e2883d086e0b3c15c907b9a2a337c83ac7150549418e8168d08a0b3056c19e502d85fa40b466f482d8f9a20b2816c303205940fe669822f0ace3284826904719fe418c68a907b19be0aec81f802b0096014c6478d0d0ac2028c3618535150a41640648cf90fb6056c1d3840b0f8a20a419e503fa0ea34648318d1520f6337c15d870d0dba334c1178567194241348238cff046a095c1c68cf902b60e9c205833d10561f24410903f053141ee83a8d190dba413411a8253046a003c15290798e36345a831d0751a321b748269062a0ef41ac3ed5075a09a1ebc68a86d920c541ce24c80530dbe12fa838c5d30baa3434837c49900a61b7c260506d881e1d0a832d065196941a631685e88fa31f443f94739991e1b6468686c7209a41a439c8cdf0a56028c15c9058a0cf323c8338d0ca0d722c440f50698e2a1cca833cd150ac214d416789dca0cb04cc19a4567a09a08d402785671a2a1b6412950638e661c3c68b505f846a093a82dc13f1969414e1329051802e0a922b3d05b009e413411a905104ad15862b3864b0ac1413611a82df05ba0b4468a8c8f19be41348298d0d0dbe417c12a4189803213340c486390a2941860ff8222a0bf414c68686df05be345416e8c8f05a2337c826870d05560d8c82d8ca120ba33e41c6904e8fc3220c3f0505d806a126405182310816056c14c881f0f8a1f6c3f680c902e214ac2e984c2a0b70e5c827505385ba323c1688cdf01460b7c68a870d04620aac36185350072414c82c8cf908160a6440f87c50fb6032282cc039092e0e2c1c68ca11a32175406484a720af1f7482ac8ad10a9414e16e8c8f05be34541688cdf209a08d412a90518dba413e3d78d18a09b028c3868231055608d4008802b00a6092c0278d0d1942125c361853501921f6c3ee87c50f92207c42a8299094e101420585d519f23464825c75f06bd411e11a90411a1a411c007802b009e3284824825106c60e141c98cf91a3208cc0ad875b0baa05c43f687c510520d0c202840b0542337a824c04f1942012c647802b001e125c11a86a10d7a1b6436e8d151a3214d42ea84a710aa1f243ee82a519be028c15e80c8a08f08d4127825307261b64822cd1920871ebc68a5041846a014c36f8252a07f0bf468480a3191e0b7481ec0a5193604a481dc3352073121c65a5037915a203a81ac06904c940ce362803b049140c638f80b7054d40be17f8c9a91271f24449869ca05b326c68b80b120571c6c15250298ce618a434947378e6e1a8439c50278fca041e45f8800820b041400b810692df331c1be8ca092db25bc2d3859912d925be813896d0b1225ba813c5a10b2e2a724b6c9710b1e25b26f3c37f0702379a688c497007e129c2518d1109b617546504d119a32136c6885025815e408e0598662a04302c438a82a8a03f1bcc80ec70f0e89406e6698ced05e2337a80cc67b0c6216f434950178cf6172c3148618a02b09dc1358cc8a02719ec2d6851d0af913fe27f84ef0c31404638d873e95fb2bf457f8618a01f1c74152500da0021cea805c42520131eac3d486baa00f3f8c106900583c200a228bc6e504b9144628b86010a21400e24c85e10db6130a800c7190e2e198a7ffc5230cc61c5c2c14ffd8c7207527fdc63903ad3fe64438ff7917221d27fac1e101713fce45c888690df14942c147d38fa621ba7f8c21f13653fbe2fc87b69fdb19f4264851d0b5615f27f5c4c90cf616c42be4fe9999e339c13d8cee8e871c6c15447418e861aa43a04fe787f23f9631d81d6883f1edc0ecc807111e231a0e7c1d90c0a073a20ec41f0cc210727f1c19f03be08327f0c1e3040d3f7e30e86670d0d3f760ca81ee9fb716a4312868a9fb3189434140ad815202b43314fd782c20d727eac22d0489) (ReplayFast.packedGroup 6 0x331c01b88ab0195437e028818aa18b093c6638159065e0d441a290c5006e145c64750c5849e331c16586c5045a092467c837f2107344c3ce8d1890ab125c29a84a68a2f012484181828907198c056854501c105662418d1502b234448274483865e08ec42a84830832104466f85171a11423600680fe9a2308ec1c4875f06b9145e18082fd0a2e326c0348cd290ab05641978405216e08ec1278cc7045a1c443b1841b06ba337c1b1838707120acc6508d1900761b24124880f102622b444187dd107e216468882e1191e215421b8477218934461278cc71a321b2439987370dae1b342958d0d1a22344a241c159216e08ec1278cc7159a2b3c241852b0f8a432c6868c8f0d9600fc42a90db211943764418858a1b7093c1648cc6a11b093c663822d01921f74456880f211a092242ac09d0146337c16a907489070cbc20290b7049e331c116873705560b54170842319be323c24180370146215414c870b20f6344c67c880f115a1f74862508d8476093c663836306fe42341ae50d98e62435e34f873ca18b093c6638037218a42da83dc6cd0e6121561278cc7006e2084456880f10aa33e61278cc70d8208b4124824519f21dba0acc01f20f60562869d0cb01c141ee155823b049e331c15982cb20f5432e2a3855b0cc50566127816119420cbc1ab834b02b210144b790cb1a2a434c68c86d50fe7093c663803b045a1dfc3ce85d31a2605c436087f30492220c40950d3849e331c01d822d0d9209244078811115a226441f87f102de10dc0d584770805432e3cd904e8edf09c4669451785fa0984669432fa16e093c663832f0476145c1ad875f1a320d640b08ca10706432c3b74517876e334c1da8d09065e08ec28b8d1921a6412a28bc855049e331c1db8cd3076a34241d190cb065e08ec13890bd0a2e0d7c869c01f21a543560b080490305434e17e8cdf21771d0c68b45178d62093c663822d101622c440b87a11a2609c428b805d05fa326c85d8cdea19f0bf466f50cb849e331c11d90c9216d0cbe85b823b049e331c19790c985920acc1658c8f19be3454055871521950cbe1c48d19216e08ec864832f219e0d841da83b71a12334c17e8cdf05a6434605582a0a19f007c0088cb5027e036c1709042865f4324867832f19a5433e11d83b706c20064130432f870e3284864824f198e08b41c48d190d920d8c01d8249101e22b43ee90b704760cbc86782a9003e0fcc1b050cf991e337c05180c10216337c17e8d0909060cda197cc8f070e32841278cc7045a0e2468c86c906c600ec124880f115a1f7485b90d10182042c8678cdf05fa345c684870f09060bb419750d1814641e466f50cf8e2a410a866c4d70e05432e16982a6a19342dc1b1838719420e243b78d18a18f133401450c5818222ae08583368edf1d6435886a3049e331c11686c90076092440888991156203c45687dd0ede1ebc2ea8d151a1a1cc4399852b0ab20b546478cdf2187028c06444a5892e175425250b799da41b485b83b70476430c39c8268a18701a464d82f519be103c17d8d08a16f41b41db90b719d9430611d86a90d6209a400c8360a17f08ec85f50b7847642dc85fc017003e09a43558360a16f08ec39c8269003201a41b08c9b0d620bd485b506d99da08ec66982f920360bdc64d8d171a1202c483648298daa093c663802b007e00ec01b8d0d1942323c24c85e1105142f611686c906fe090a85dc0b1055142e604f810f018142de1548cdea16b18ac30c50b380a217840c5426780de099a858c6f70c31400e028900299f30d8c11b824f198e25bc1b5837f19f234641db875f1fad42be3878732a15b079c0f28028a157326c379806904d142a602b8028a14f05840c150998d621cf23e1c7c30015425e83a8d14924b323c68a84991a1a158429a8924a12b0794210508f845e0e9c19f508d8ebe3462833c6d90e654126456883ea08f34540559074a08b1264414c55909851f2624b86c70baa129a3e2c5550a86198a127c24f19da08d43e282ab0f92094c02582c3191d1f263e2824f19da1b641628d148f8b412468c87af1a2a1b648248d190f921ebc68a8cff046a1f143ad8cf9070a41123e2d067009e32848248d1900a634342ea802b001e1f2467f9047211a092c1c28cf90466056c0b887ed0f8a20a41a1840b211e337a846d0491a321ebc68a8235208b423412847ff916220a23eac1b30faa1ffa525c65d0ac521563d08d128f9b426441447c9a092346482287c90d8e343484690408f932b341278ced208e412468c9067009e32840298d0d0baa425c68984970056005482286d908fe08d45678a4b04e6334c85386ed0e12135c252885510ae42543e487cd19f220fc45583c3086e1dbc684875908121aec38a8cde9497013c0298a4b04962702525ca4b0e6e19dc2f55097809e014c14690a90496425a854d06914a5419e8339044a14f1bb4133806d00de42963cf87930c31428e0358618a0cf423483350a18932130a846c2d9211941168249044a13f01bc30c509d8dce1cf284dc6e70e114266458883ca0cf412468c823520cd425e8348a4aa12b1d6c849c8570f9a22ac3b750919a2e326c0588742a10f098413180170d520aa2824d08d2092093c16c9086a093423436e9047049e33b411a825104a60e5c1c9838d001e328467f8cf908fe08cc8478437107a)) (q (ReplayFast.packedGroup 6 0x40f645f88bca0770d141e650398f120694816c34507e60f32814c783088e1eda80dc8851fbd3fe63c1845f0f6d3fce38286f89a3311a40d28fe09a2f189434348b78992145243ac8b9116d217e27588751172217a669c63b0802334a67cc5c90c3a176c7fc8fde8ff3176c0d8887511721fe266fcfef03dd334e108819903a5326e7f988b6991f06740e94807911e201a567c801150f22fc42348ab83323f82293c1e70a4e198a414c67b2051207e0f08206848b00fc12248178cee12a42f2480f8a4a3faa3fec0ab20551ce638d873c84cf08dc37b8266898708dc26183c10c321bdc40b44c3846e098c23ec78721610dee35a86a900c6099214fc04901c1038e44787fc814b038c836823b014a34241e1873882b31c5405582db054d02960718ced014a0bcc66f40a5814a038c676823b05f64242052c15919fe093c66380e319da09fc11d80a51a1211f41b982bf053e2034459883705ee0bec6698d1719361bcc0348269055b0e8c1f4429f82b233fc1278cc701c633b413f837310510296202840f0826104468b815919fe093c663837301c633b466f82ad04fe20a440588b1103e2b3456780a50e161c3468a90d9053e432c17240a581c633b41278cc719be0ab411d822d0532029480d907121550a7e385870d1a2a435c39940e382b233fc1278cc706e6093c663837b191e00dc26180e3053e08b44558405081e436c66f82410146202c40788b1115a207c3ee82990e161c3468a8d17150e14ac062810b20752a1e86b873491572a1c4558cde950f0a7c11d9079054522ae0718489053e0cd465a813319360bfc6698d1707864304454c6f30e79177e05a866286f708ec2ef88a904760a7c2ef90d119be0dec09480e3053e40ea1bdca871a2a130c2ef837b1052202c458881f01c60a7c11d8acf1936029417f8cd3078622ac68b86f304d21cfc00c806f06c215f435185470e692a1e386824f198e130c2ef837b1052202c458881f01c60a7c116848920ca326c0528299085627622efc4c301c60a7c0ac8cff049e331c1168405081e337c1b982b31052202c458881f0bbe3454386903d0531130e071815919fe093c663826d050e334c2618d128bbf2b3c56680e308261044865829f20b6037a071c5df049e331c1598cdf0bbe436c647829f0476093c66380ab0596425a06fc0df001e038a492c4372092203a2efc9250bbd2a0e31b86188bbf177c684829f02b233fc1278cc706e611e4541834508ba2a1a650c6f30e3641441344a498e2a0a8a2efcd091492056467f824f198e0a1c2ef8d129493342414f823b1942337c454840914913286684829f04760a84151902d002e1aa41328cd2924b124c65a48a9849e432466345df849e331c14f815919fe08ec1368cd30dda40bc64d85df0602337a2efc2a1002e09921bdc15919fe093c663837906f632841978d18898708ec1e186ed04c50cbe11d8cf8853f345c0ac8cff0986337c1278cc7045a0aac1b982d51a2a1b141698c8f006e092440788ad107e1c6c3d78d19065e1d7c2618cdf04760aa481f838f053d130e12784c319a6177c17f8c9b052a2b345678d17091225bc81c812910b31c3c17644c382b233fc1278cc70476130c1438d130dda40bc4928c9b06023422261c15919fe093c6638373098606ac1558829101a22cc41b885904761ce639c826290b3056467f824f198e0dcc1d183c307ce11e468444c390b2334c2618069047622a2817c6ed2069130e42c8cd30986337c64d83011a12345c37989249053093c663822d105121662618cdf0bbe21648174829848642f412086c51a3220a468a5039a0861cf43a0847112de1a7c2bb8413082204a433182ed0e6219d43e04859a072216465a50438e8203e44b74d0d80ce1862420c899108133e60b0838f209525be2448336924b08ec1e1826291571c2c1278cc7045a0a642048d090786430242cc13320c11fce0ff846a8a2f19cc2f344c385560b541698d15191e145c3f9829f0ebe413a14fc2d3191e093c663822d05560b5468a86c5006e056467f83730492203c45687dd047621640078023013a0a7c81f80c9074214ac29a8d0d0db6130c25f86bb0bba132c28a86e71a2d216611d90ba902f01bc13247f385aa34543f9838f209d1fce0b082ab05aa34541698c8f0a2e08ec825904e8a2f093c663822d0d8a00dc0ac8cff06e6092440788ad107e0cbe202840f1a1211e421b418981620a920acd0b7091e05641db8cd3076a3424197835106a60d141d190b70476093c663818905fa337c28b82ab21b60b2c8238c8e8a2f0bf466f824f12de145c40588b1102e1fcc68c902d05aa410a3f9cca1049e331c116879d1a2609c4372825d205a015c00382d505a60a6c492802900aa1b6c3f94517849e331c650803b12de08b41248cf90d92420a0c4c159076e334c1da8d09216e062428b82d5219d177e17e8d088a2f08ec0ac83b719a60ed4831418982b20edc66983b51a1208ec816824f198e08ec1978159068a0ee41da8351076e334c68a90c50a2e323c01b8d0905fa337c409888310b21b141dd8acd159e0a6c1818c9b0312174c42a8d0d093201442ef90a3005106261278cc702b20b2c86283b719a60ed468482fd19be0cbc14d823b216e0d141a88517191e203c45687dd115614ac29a8d0d0932014426184bd00521b440c448ab849e) (q (ReplayFast.packedGroup 6 0x12fa8b8c051097d449628e857ca10f1f1c3ee505d8f121e9a82cc4c90a1940ce3cb90a2a02b017c032857ca00f0f7c8b84fff8d221f027f8c7670f653f7604b8043008e17a267cc043008e1792650c1a71493019430c44b5896a428a45fc1a1005122e62c487270a6e15a4435886491670db482e48b1834a3f72457c67f200d22b63c191249147199c67c48998cfa3ffa122c6cb0489225e11c9086912b08e452448558d862152447c2391941220e13a9014910308cc82c487f845a40ca43ec2131fe10d061198340867f08cc19f434384660d0a19ec23306790a6611882988947125c25144a7892e129a121c22d0485092611682488bb717242ed45d78b92175a123c22d048d090611682408fd3223c3f44863911e218a3e3c8ad0f8d1fbe45687ee8faf22b43eb480d91662032434c8a310d11f9e45187e68bf722bc2fd481d915e20723e5c8b90f95219e45c886690f722fc43d483b917e20ea422c845112d216e422885a8fb3220c3ec4839913220e23f8c8990fe11f0e45887c28d3b225434e46459102191243dc87d0c891f2e43f86448bf721ec2fd400b8f96002a3e3c7c70015444e0ee9112a3031b9412ec22f04b945fe00f835ea2fb0e243af816307720d722f1c62b0cee178a8bdc199040d436e33d90da903f19fc40f505187f2414204dc23b01351f2601e87c8831308e40c45035846e40d23fec2390ff9408611c9020a09708ec8254567871a159a8bcc6f32021403e11c900e90df19f4437474384721d0a12bc23504ad095611a82548977126425d44c1893213023b2c5cf0ec9059e2e8816684a308d41284253846a094a134c23704d10a8611c82a08d2719ec3494265846e0992131c23704c5098611b82608bd7172c2f545e58b9617922f4c5cb0bd114a624e8528897b126425e44bf893212fa2bec67d0af9135624d84d4855308e415442a384720a8a153c239054d0a9611c82a48aff19f42bf457b8cfa15ea2c0c67d0b01160e33e8582998f093c663435f84760d7a1b0c23b06c10d7611d835c86b308ec1ac435b84760d6a7ebc23b1fad3f9e0ce8fe6841719fc10542058cfe08127f0c67f1fc1081e33f8206841319fc10451358c6244d2887c469221d056611c8158a05f08dc8175031847240c28bbc2d120a53f8e33f8fe2841b19fc106517589961862272c4a109c945ce26485b30a2945c60c98fd98c4a06cc8688fd8a2df14742b147d58faa22428b6c041012145ae0a38098a2d316e428751678cfa132430c516588ba0f2a827c67f209d458e27b8618a2c3146405d8562a2bf175461051358cf619d42db869290c31d5489a886090a3214445d515d8da61c228adc19d03a9456607880f50051455e30a8514a2ab084c0e951538a3a19d42d6855ca2a3084c68c48ab8cf6084c455510787e205fc88341ef832207ba872c23521c92a1e5438480a29f22bc43048bd917e22f43db482b915a20aa8a6c885229722fc45e914988ae1ee28a3c453228b1e0c3db514388b2416e82d85f10bde44228a0c1410ab942f633f84c90b6642f289fc25b1c4114ee05d853aa27b035401445d98b92176289dc89b0ea944e626384e8a26f21ac3f25135915e227a899c3db064e1202898c235073521e61cd887907391f3e00588830f9d40ae11c902aa25f06440d8512d84d63922895c1e70a42198a894c5c902d2176a43cc04f04a5214644788788fd721443f551279a3a33341388cd890d722fc43550758082036a0dac23920e906be0da85f1035d449622e9118a24740f444d45e38b96178a40bc5cb102d228645188a0897312e402a51218626112c240511f908e120288dc1990cfe083c10281d703a603c488d511d8dda1e9a7f4ceff05223fa288dc17521f9446612d83b0a22f0c2488ac8c5104b228c41245e78b96179a889c459221144460c081790051443e33f81a503c60832886c6150c260f32885c51d0cc543ce1d083b7073d0f2e33590f287930f2430b83ca8ff306443fc5109883e07ba883c19d220b18bc0e951038c9a193c2104d198cfe3462880c1ef159f2b3c24050ff811e3fea87ec089010600a287dc5c90942175a87cc36b1c21213e428884ea1ef2314436c8a310d943d61fd81cea1e71edc81f86868bcf05fc2f350f188c21ee2877c34507391a0e31185a30d0543b607c8feca1d7173c33150e9815a00a2873c5f90f6943663c190d8a1cb1b4c128484d88be2132871c67f21c53f7633f84671fba017c1054fdd8cfe119c830881f03be00a2426c84d1fb9438e2328fe08a2f18cc2e58516a1c3345c0c8889103de20264288808a1b719d42dd8692a1b311743db50d7875e20c64578830a1a322243fdc8af0ff522363c387850d7521360ec8ff89003211c42688bf111e200444681ef0c7e1a1a543ca871179433e2b9873ea19301240c1801f01c143163668708a0d3172c83450bd81f215f285dc5cb0cee179a85bc5cb0bcd178e25485e2a1631b3439950ab9cce11fc72550a38b96178a84bc88f1119026e0b0835881330264006809aa1230f74240508381d207ca83cc7730ef21aea838c31b090141b61a2841ca0cb0d1421050638c76074a1ecc3d9075d418633f8467034a081a82dc687110a22fc40088bd19bd414631d8c8ea09f078407882048ff318842e487f8906721444195049911a223c42650479fbe410e7fc903f910a) (ReplayFast.packedGroup 6 0x12fa98dc7150db20b6439a53199d2239543a48e8ca62f0b5c02580e0a62b0aa41725313a6263b3474f827919914c4e989826d050a3352989cd0104de3c3a973c8a1111542360e28182999f333c1418277051e32fa667d08d051209c4667508da5ce330a79ed08d01b93ab679e82af057e3ab279ecebb05663cf2988d3111afe0afc6ab531185920b0c75d530f996e38ac1378e16a61b010c04b530b838a061a984c2b905663552983cd6d05923aaa982c3a102c20d82981d30305720b2475753039ae20acc6ac53018252050c2be52ff801e007c0c252fd801a00640c252fb8046005407052f98382024297bd2f7057e0b1476b52f79d6a0b2c7b952f58db2094a979c211040d4bc636e8250a5df34ec1598d36a5db012c82f52eb815a476a974c71b05454b9e13e8e96a5cb007c0c552e3a146062a970c04903154b7e0288028a5bb15ac31e8684a5b719a434252d98cd2167434252d781fa03ec01452d5809a4b4e05380dca5a3013c2f552cf809e014c2f252cd8d421cfa821d0430d0d4b2e4508752950b1ca43938a84924708ec11c841d12454b2631486732587428c96190b6a58f078c11252c5a16e428c0b092c380a2060a960c64d0c9e108a95fc47d04d14af62928028a57718ac40b52b985f238ba3dec45d0f7921de024804d0bc91ef6263851b10ee1ef28acd2a722b24016953820b0412068c802527b809649ea95bc0a702054ad6351835a89b313644f552b39c8e102c71952b18cba1572957c1e304114ab630286150a254aae26880f70af94a56955836d25294aae6e9837d1c1d4aa63c183caa54f077c0cf8206875f0dbc1d752a5a462128a8cac1df23294a8e2b985c2a543010406e529f8a3615aa94ec76306b946ae0d191aaa42b166490a529b898e15a294cc193032226ba94bc6310b7a1452434c66d094221a294ac36b1b951fe633787f8a5270a849465291a06e1f72947c2e520420bba946d28d057e0acc1648d66a51b4a346a782b91d4d4a3615782c31a994a2e0ae81a8a513361415c8f42a50f013c51ec6dd04ad141622e846108ae28f2279c50509e61862942c6eb0dd21862941c6670bb530ce2cc885e97772eec61952818b0a15ea93fc78324fb06343424bbb86de2eea93dc6d905c6095a619cc331cc949e625085d8a4ef1d7c7eb52758842403c20e5273801e0a92619c36b1c392eee1bf8e0e97432eec619837f17412eee1b7836b177549c616d81b4a4df18fc884526d853a1aea419c8331191435e3c190d7118549ae6928c930232367a934c5a90d11491e0ca9246831b22f44424187831a00440c352678f7e2762932c04b01b5498e18e8754a4c302c4014525f88ce474a92ec5730b89496e38a9066a4b301ec4df52578f120fdc81d83450f4e0e741cd804f0da6094a92ac0ab054945b6031916ca4a7011c8505251893a198a927c8910fd6048a841c4612105492e3338684933f27643df899f13c548d618e80e9024545963c19164933f27844cf897b1fbe221c7fb91e913a6221481e89d9246a492c3c490f11356119c0d283cd068a49368a489d6a4973f7c442903d21b22752924c6e70d9e1aea923c45b2105491638f80b7054940ee302860308c640ea921c45503e1490641888c31ff1450e0ee9142a47f1b5491ec70f0d7548ee81e90f0a3fb03ac8fe856aa473451c4eb51f183ba47c291bc72713b92a36129800d04c926860068268933f26844cf862515192686310861d134148d64bd89e113c63f7c1fe888713a63fdc8f4500780ea401a919c2492463216c40a522f8dae12fa916c1e101f60812915c4d50c3146660ca919890d3175c434853ca453017c0815227832a17ee7fc87830bf6230a912c19b0129488e05380daa44306740eb521f899215ea90ec7270f65486e84b86888f0b1e143b25219809a12f230bc61703a5485e32f8562a42b131c8c4521381ee00a2908c4c10dae158a907c7230ead48361a98764a417180430a81d4a4131b7c85052079d0638a41388e14a40b185c0eb520390da222a900c19903ad47fe2c39188a3fb190c0f651fb8992170a8fcc50f093e17628fbd03d10d647d63da85f50ad947ce43688c50f75217e250866d10be17628f8c45903dd47be02684be90a321443d951d1a3a223128f6c56921ee1ed28f5d14f09d147a6337816d0eda176a8f3c65d0ac94796348822aa3c718ac3bb84af214546660ee9198a3c300640c151df90da2012894c7672251477602380410ac1476e02480daa3b3147c35d51d78f160d243b251d5a07a3fe28e9c1e3068a443c210841d0f5606228e8c86d0ad5473e20d8662883f03a4230841f03e547360f1820ca34706848d151cb816240aa8e4c45f236a3fe28e3c7230ea515de80085770a514716264857ca38714842af51c1808e12f28dfc605041946f618e8122a3771b543d351b98daa1cca8dbc51f0cc522fe0d388bea36b231c8d9c80703e521de87b856890d321a443b51b18ada46be87b87b8a35b15a43a787d38fa622928d5c19f005146a610281e308d9469e3938752a34b1bec3d351a3868e059a8d0c6db097d467e072814ea33b14742bd519b898e15b28ccc4512211465e3608fd4a32b067c0b35193a0e60e828c8c0a5049e0e6a8c7c6d1097d463602986df04ad462e442868aa313146c2b45187868a0f228c2c6130f4d460e85190b70302)))) (q (q (ReplayFast.packedGroup 6 0x29cc33f8b4316662efc51a8955065a31446068a6918ed2efe077911c968702c43a18c50946b19f433f80ed01d228d20c6cb0b0cfa19fc0c6832d020a1d0462887b197fa0c045a1418d831a02ec1759353177e1ec45f54bbf8cfa0bcc17b8bbf203e2ff29a9c67d181a2f8417e8c1f203e2f0a9a6c3a7138546663c19198a23b19f44e650478cfe103c2384c7f9686314417d8c1e98ef0be45e64c71a5220302611c3f308e5301632a86530c1e184433f8421079e11ca600d11d17e3099400e86ba84bf097c1e74b3f8cd6450a59bc6a105512c560318b118de60992583c67d0cfe04bc08247b18cfa3144178901f1799063633e87b10cfa1d040c64a7d87e60f3a0c6ca7d031a2c1c16d8c770e9231c43cb87af18fd2c2e33d87c0960f0c2c17382e50cfa19fc58380a702120414034812716d20bc45b64b078cfa2c1c80f8b0b164e0bc45914b0b85ea4d7a583cbfd05ea2d0a581c10b02092bf633e867f15f7017c0844af78216037256dc67b07fa1f0253ec60d0c1e19ec30885ff14fa2b6c57b82d315fa12243e04af795b629f456f8aeba69e314256fc48914df19fc537847295b74d3c60f4aa980c600a2540c48b16e129f632a8653087229cc210834514ef118422e867f145929ce23084570cfe28ba537cb3f08e129b633f850494d71cb435d4a698cfa45e24b0c3ef07a1205e0588742831b063416b867d0f631d04588418d8caa194c0c68aef0f620e2c2128af7081627123d8c18d0f622bbc9a6867b0cfe29a440b8225065a04b457982f515b5205e9a6818d0f62191c534847715be092c1b1867d0ca219ec0d583fb0436205c58389610b86171427e856492c32bec33e867b0b861714295854b09ae14245818b0b007a1afc251885707db20e41f6481794d22bbc33e8a6b14da2bcc4b0881714de16542cf8a7c94df19f433d8a810b1629fa40bc5850ca2191c2ff88170abe4cb43a68b0a92c319f433d89610b262592536c58515de19f432a86530ca219fc32382df090e158c0828aff08464d5c56d8409180129ae04a805f00c62b6c17f8aea94d319f433d867f044e08a40e4808f028e051457d8b0715e611fc53b8a730b1a29ba3d8c18d14d22bcc9a6867b0cfe1ec4248895b87fe089a3d8ca6d162a1ec45548aef0caa194c30786110cfe17fc57d847f166e07541c5817f084a2bdc4ad89c70816122c5178a6b079a411c52b4b3795f62bbc32a86530c1e184433f8b370716109457b895b081628bc4ca8a650c4a122c82183cd14ad2cde32a86530cf619fc56f8227035a122c4c7899d0846450c4ca4a6d95522bbc32a86530c2217fc1c9838d072e075457d842515ee2b7c0d6840b132929a69a6867b09261f02533c1d5044d256e57786550ca619ec2128a6715ed063632a86530cf60b8c16e8bf1031a256c6118425180a299e2058a6c92b70b8c16e818d17e24d3459b8c230cfa19543298425180a102c6008a6912b6050406b8c130b0e299a611cc1b071a1ebc6114b3785ba06349a6867d0cfe2ca40938104831b4d349a9818d166d2cfe32a865326b12cde1718b3701ae24fa59bc67d0cf62cfc9ab85c30cfa19fc0828b36967f05040938b3f0e962cda0c6d35317e24d540c681dd08b207c498fc80911921ee2925c5a90d1547261f9877b263d298630e924a831b1954329867b031a29b4212834514c6297e0ca91c8831b0bcc33e86550ca606342fc878303e6041c4428a6114d2297c9acc345084929862f785950d15063633e8a6114d21654335818d0d11298632a86530c8e17fc212834507160e3485b83cb0be218748e48a60a6ab19fc4d4535385ea2fc29a8d03d0f71300633e867f145e03ac534496392aa25944ac904712c52fc6171934d0cfa19ec33f935126aa4d649a982291802050406b8be717e211fc53b8a730b0e29c29a9cbf90c2217fc1fd935303a94d661718bf9049619f433f813926b603449ae9359164d4d769ae809500c64d7e17c8bbea6bb19f433f935d12aa03bc4b0535d822e2fc4284874917e94d6e09c92d3164e4d6c5f8811726ad4d6e33d867d0b8530065fc839318014d6602f8100a6af19f433d896512c2161c4af535585c62fe433d867f044a05043a58bf0a6a70e5c600c7af18014d469a88be105ba2bba9a8c2d105ae2bca9a6cae305ae0b745b68b8f269a2dc29a7c67d0e814d3617a82f116362da49a5c6f320694d2601b8240a68f19f433f9345816201a40845341a68230fc604828317494d0e7f1848b04094d069a08c17050e2e729a0c27f051a2ec27d8cfb11f2528ee22b846114753ec67d882f31ea94cfe141828919cd4cf631b863b012d4cee1cd85e10731030e01c84a320ae030a99cc0311fa94cde03780690af9433e38786f3219d4cd601b8fd49bef4cd46fb837d1d854cd61b6836b1bc94cce31a821d21b54cc63af835ca5a7010409292d2953b167454e4a9f8b12163c54f4a9d8b26168c54e532f8e1e1cc27fac06103724c3207dc0fb1fe94cb628186d1008e130298fc63b02fe42ec98f85e890d3187c434415f8c46163434240af82be02bc014532b8c461a2a994c1a508ce085410552038b264c9c3da85ef0bea1a149018568a64f2314463886d212e15a42f68684a64b48543c191f2a647188c2d1927ca6430a8c15480ab05dd423e3ad908ea63f1e240ce87a703aa4c7602386d10a06) (q (ReplayFast.packedGroup 6 0xdcc7ca4ab381e614942be48518cde21442ed4a738b42469a536c6730bc929a62f084c094cf1b9c38b86ba94870c8c4b0c7290ea506360828961137e063451c8ae7015649c44ad4a3994720abc15f8b9894732e741598be092c306344b08349156e12445b28ab316e125861a4896107de06342488ada92c306345ca495b92b60afc1658c1a92b72e741628bb48f634d4c534446f809a1b5c8224349831a041456989d906922b9c2378b9d05660b2c5f09365183511be0c6810515a627641a48ae708de0abc1628b9926ca2ed2237c10515a60afc4ec4349820a0d243d8895b04a61a840828ad313b2063415280ab187e11ba4adc1050f622b4c4ec818d0cf619fc025895b08dd1ec60828ad313b206343d882530096013c0228a6708df2dc41618ae286930414237834904a61ec636e86d317a90d26237810515a62764027804514ce0d22237c10515a6276432a8653070a10942378a430f6111be32983850caa109433f846e86932db415c83488f6319543298beb08462ea415c8afe86932db415d82b316ca2b8c9b18b8a831b041456f86550ca62c2c21c8423148629b41f78961160e08dc3078611079a0d2451c8a730f6206341808be717320a145fc8287157a2fd41bd8c008f632b7c32a8653161610e42118105148629b41f78961160e2e1c3d84b07960e29cc5c79035205e1a7c1298ac6971f19f433f8aeb801a003c0844adf95d62c2c56f4a8d8dda1b4c5464b878cfa1bcc1328745001a4d7a585cb8f269e31445859369171e28e40828715054a003c97a80ab09262e1a9b4cb0b09262e3c0828b7d171628e49b482cf15c602ac0258a3ba6be0a9251cc1050cfe118451c911d1475411e1c58420947319fc22e8a38980b0a84151800f26bd2e3e6028487171d30165698105180a45dc823848926d22762823cc0522ee041456988950e2a0a9400b80ab04c2118c9b54c058cfe122423890470cfe11cc1f98c04a6d72e1c4ec536997160b2c5b25367847608e42125365815649c25fcc2b305962fe2390c7210d754d865b882bf16c92cee031809095670a045594adb96762dc2534ca6915b5313635482a497534d84626815917d60acc5d4936380964bd29b0c2bb05962fac5d480ab054e012c9afc6a104a54d7605582a0a6b741e43d353598da64d5e025825288df0fcc23753558a12025a5c3cb8715c54d4e3768262a68f1d6c1a1534188e61082573d34115e60afc573534185920b0c5ce501f85060b044df4c7f806e2c9a61fc67b0cfe256a61bc0170549302637683bd04c5300637686cd17e12f6e3698bcc94cf19ec308867f0bfe299a5eac60f0bfe1e9a5e6c04504a52e961a28472958f407c5638ba497872f0c4094bc98a6627725e1c7d900f92b1e5638289187d2efe03f8bb18fb2204a5c7c10506612e1e1648b6495a711dc5854a6994d22b4c1408bb094d30a0c5344b7993fe114c5054b69806a42e259dcb6504d60a0c5b48a7d170d2b0628d9202956f2cec55b8b9d050a2b0255bc28b04fe2ada59dcc09174a0a045634b338a120252591cb2318122f0c13d8c16965300dc04f8b2798e20922591cb23179209dc61f4b2384e60a345ea4b1f96462dc256dcb9d15820a2460b4aad8dda09a2540c75b02b60d0253ec6ed14df018c1344a69851e2ada521c457148528fe379826286071f84421418d965e2c7c1438285167629dc5564105831a19f433f8303147e2a045948a69020a29bc5e18adb181209e453e4a81950206341818a3f161629bc56d848b16472da41398b78950306341818a3f161629bc540896115b62efa540c18d060628fc5858a6f0cfa1d0454049618c1e18444b04b1b80d20982540c2f717b529be33e867f14de2ca40828069206a098437683ef182e30241488a7d958204b45b84a6f94de29f459d86ed04c609941f78063165e0a2c5564a7d851a0a3c5978aad07de2d0a537c67d0cfe0414034903504c21bb41f78a6f025a2e1c1468b7894df29bc61b8ad294df0a3c1458c3e94d329a45378a3f031a29f49a380b117862bf4560827d04f2305c3d08c0894fb303432a865317c2108c2048a43889619fc2308a4294df183c308867f08e629bc823934714f929a651f8303031a19fc5948a6908e611c45379047053a2a045978b95180a3004146839d0f2e2cea540c67f184529a65948b3315020bdc63f8a6916452a0659982f3164d28fe181867b0f8219f433f832d020a124c58d430395022bac1818a810cfa28fc3a08b8e947f19fc225845708c21174521911d147d2e3e2498b8e86072a041818bcd05f60bd45f54bcd981a0c045f043039502039463f8a6906062f3417d8bc286070c0c17c8c0c986f0a341478ac6977f303461b827305160a345df8bcca23b19543299064a03f407c14882851761407e5698287156d31de0218094980308e4329860f0bfe09341cb91d718012a0658584851502122c5bc4a81831a2a04146828b04e6122c5b48ab314ee2e1a540c48915012e569a08b95203e3024136828518ed2e569a08b9d174a09cc1458b9514ee2ada80fc26b04fe0a045e48a77158d31de9a08bc314ee2b025fec06304c92efe13182610dda018c5694b4380c6098253bc063146b1bb4132418d9616063433e848b0e822e3a0c6c6530caa0634210834514ee2baa516c10d00b201f24aac46108ba28b20c6cb0b031a) (ReplayFast.packedGroup 6 0x513aa2cc46128af1ee44639097100e345c31f81eea8ab18940c8845f0f0649bc82154538c5a42ea90dd21b118d514631b84c90b561452a27c3df036551360c881f2a89718949f653e381d24f8a9c4c5b32711512629080b8a4a31734928544786a24da29c2c23b270951160438ffca88714742bf54418fe2215aa1fc6670bad442e33e910aa87b0c740748461060d50ee18e8a72a38f14742d591c70ac547f607491fd0bee15b2a1cc07919dd490e0ee9242a86f14742d5921ea1d71aec80490eaa86b18fc342524381d2490aa19c35102cd1f4e263858f0fa5344e6898edf04de3c823e9c3170fa547e67fb91f8a1d3182c0cd90e8a863133c30c520580a2143a2c3c6690b0d180e3019204a85f42dc2f5862b20e550b636b90a0a857013c0c54a6980a229a2a12c5a3284950a62d1868aa84f18042be5425910a4caa8d0c5e5234242da8ffc86b23fd508e027905ea6d705d49b554218c7205f402a541fa5ce1d52a0ec24b05c9506e0728feca83308ec11c841ca7eb16e49fa5417889241c2a0ac46103e144660ca845b2231504e36b86d5214550462c784c70fa703bc3e94871809206120f6c871101207b2892c5af2249503e3548732a81b1ad4399540b8b7212a42af4d0d80d634323bac77523ad438633590e0a813017c014521d8ce248729b5c1e526d5501e0a48336a42348442af52198a9a486251dc04b01560b5c51d5027a04e07c2a02c08326da054aa01c319024550063528028a7ff14742d78562a7fb1b0412453fb864e273a647c3f1191d4fe614d8424a7ef1b2c12453db80d203fa43bc53727b61eca02ac4b119f221dc9678054a7eb035c0ab53f38b5a1a4a9f8c6350d254fbe0538156a7db19ac34347d38eaa1f4c2b653eb88920c6c88053e9909e112424053e79876301c08b8b2ca7cb1b5c25d5321899216cc9904acf81760b9221fc1dd087e2b3c0f8453b85ce0b94391853a8a531c7c29453e3863204821dcc3b90c314f8631884c90b62143a863c49b218d4f7e4248480a7bb4c9c1775027a04e04829edc49f0ece2f9a9ecc51b0f952e962128ba50845477e2c480ef253d21ee2c480ef03ea477c94f45f38a3621ac43d85f323114f5e1be8ed2a75b1a7c9d64b998d5a126c359849d17314f5605393d0a7a706741e853d180be03fa9e7c3d107921e2c1af520980a648229e6c3912797013c12a53c9867210929e3c04f04ad4c16982839aa78b1a8435187aca78705841af53c184c2098c036847ca77f3e4415f8eeea77b099403683cc8e5713f467c84be817f1cac19180bf1b014eee81e90d8a77302dc154453d846a08e417245398a7218f429e53b78912399a206c1dd0819463e27d918e966f2cdc12a53b582c20e1c1ae53b38dae1c4c39853b18db209529d7c7150e614eb63548730a757180c30283cca7531d743d653a780be02426eecddd1cd94e9636e93a385ba4d5a6eecddd035a32e23e6c7cd086d4e861e18360a73f0b7c39b539d8db64e6e02690a0a7330f1c1e28618a72f0b8439b53958bfe198a9c9c6d50dae17aa993c6a30d621cc22c3c51b0b0e4c9c3dd42578db2095a909c0f324254e4614d8422a71f1b7412a538d89a2160a9c5c475092947ee28991fb0a214e262648ab2a70f15fc2c184c90b8d4e1611a8398a707116493e5381a53e1f4c3a9537f801a003c07f48b78c6216c445b5379a6f23922190c327064226fa0d8c193036247543fb537d9ca61a447c14dff9f9237fc2ea8fb4a6ef4ddc736537b917a226a9bcc6911ec94dde3488fa29c6f399c2048e36a6eb02ac01453739d7a0acc79f53718936173430c536f8cd21a0a9b6c0cd01a600a29b5c34b26d134ce6c285d51a654da60cb8166a6bf3adc1658f7aa68717f430581d28c2f180c30b4071833601c299fc23b046e0f3a990c5150a1e4c5e36890a0965f2cbc596861892eb16842ce858912e91f2e2e4866d0f954c264888913005123d647c88f500514c1e3dd90f7253d4be61d083990ebe0d8297ac19b010e0742979d1230ea54af62d991c4a53718c42d88692a50f16243a952798b6a1a4c30086050afa197c10252718cda49e25f8c23717e130ce30f8c3290bf187c42f4abd8e2a2af254fc593153d47a602192f8a34f0a1c99f5127833e4d0a534c6db14d142d60cc92f281f7149407d50ab81564c5a822c04520bd40ee05882a09fb30fbc81d4fb98c4247a2122c22d0489215601c88549d8b06647624a6d8c5229b27d0c397250d3e562c0857f09a24af2795c6830b46222c45087569d8b08448714cdf8b9642d22c6c58d253515de33180b30aed135603284f109a922e628d86711171333e0f1820498a301dc8de4c3f841e06640eb904f21f9306e855847908f63922600cf4b055e3e0a5fcc78326452fd64608beb90ea1eca5f3c6290ce6428a5cec49d0d66126c35685b517392b7e56f912704fa0a247514ae38b722b8a5eacfa11f0209cc7904bb5837218625d4c4a11f712e7639e857a97331cf42c14b8f81ca01cc0a64adf9a3a3cac1378ee89107333c56f88831d3e0a0466a4b8ba55a3fea5c3d309260d2db622c8cde96cb01d47ec4b0b847a0b2c9814b07882a198a57fd32105cd2b8e24c849b011e18e42874adf999e33bc75d826f1dfd2b6e31685e495a718ec2e6849b0f12067430c4abd85aa1cd255bcab706ca0dac7684ab79d8a))) (q (ReplayFast.packedGroup 6 0x221c7fb8fb8aa9718dc8b35063832e418aaa4c65f0c9e16e425680d50abd4b562a692d4aa8f15cc3a04a2f88ae118451753cb8dba4f2c20e92c1071a1d7c84294b8a4ef066493b55458dba4f2aaa1c61909ee075aaa0c23b046e0f22a9fc9c51e9b118422e89a91a32270a34cc69904b93c967a682ff1e4953f6a7e8e9d04fa344aa7ec23d0512344aa0bd4fd282d54f6a318fd70ec6198aa9dc315298154e60cb817529ed54de94682e513b154d68bb8494aa6740c438a85df054d54c62e7835e98ef06741e881d703a6018c63b552f83320812a96c0b3020554ae69e810d195554a682b80c8aa4f066c52442cd859a1b14593540f8d3e503a874c19721d140e62349038aa4b1ba494284ff2a4718b42604a838e121e24541552181f24ca2a8fc1e104094f5e232846706c148ce01f9233094537966f2838127ad3b0e1bf8ec2aa3b0dbc763551b82c23f5c231835eaa33021c0469391805242b49c851fd8b2e47f2a8bc6bb20121dcc1a687848987130c9e055158d8a0b3499a55138332084c66751d181da47443da55118b2e29cc44d948d90d640f4a469188aa1f0fdc3c483ccaa1b18941e5550b833a0f329f9c67527e554263129164aa0f16743445505a0a23f9c021818aaa071a7c376877f0f4d44661eb9118a9a35344105550184ca003400c806329ff062c0ea53bba7762212a7ed351108d53ee8db86baa99f16b4a215277842618d4a679276a05b1e2481654f980de0992a67d4cf040d53de1ff9062a9eb47dc4424fef908e3fbc81e94f38bde1edaa78c19b010e3fea8d0c0ef1b7133e667c91a0a727034406c8028a3df4e4c2f590b70ab218ac8f747218b9a173c32b86590e4153bea778dd506ee377aa77c375070239c2a76c6d10981538627d84baa127175484984a489870efc261539b8da24e6a43fc2cb10fd4c0e203840b1c714ae6051870d053146a6376826704d201b430c4da9a35211ca5d8ce55257236a215bc2b710fd0e0e0888d3c845b005c0078090817b4c0c16782bb1a99002e1c185d5045a1b1c24b94ed049202f45d8800a817b02f4a708170a9db17544088bb18fe205c21a0c75b068100ce0198bb100fd091e3608246a9d709b412354e99f561a4473c54e7832a07ca9c0c72706364e0295bc05f256d539609881df83be08128f9c5b523e5508604786390cee12a495d85b92842143c0bb90c7019e470a912c1d3244a073a395c1cf0e5620a2a71c44d28e20c6488f54e1a882129aa6fc15b02dd47eea6d91fb0b8d53762658512a9b718dc31985c6a9ab003ca6a54d9801a00640c59126a9af199c3348a20a9ab02c4a3954ad8e4e28ca5d8cbb1048901c69e080708f631ec49e050f58436023c87a54a9a95252b2a69d3b105d6417aa68c63b0802533e0eb81d300be010c0575401846a500412a54cd808a532e3698254a99317442e5818a88a307740ca845103e94f2e1cb93caa98f0164016810d00fd52ae0e480909f2f4a3c02793b104aa0bac3508ed381620aa26a7d4ab1a9d179e31785e680ab18ac02a4ec79da63b1c1b98f969da70d941b58ed2a98b0f5c12d833b1e0d17e62fc9478a98711343dc81d903dd530612d8308a97f1c543888422a97b40aca5dc01704c952e656d877ea96f00d406054b587264e3aa59c09f018952c60318096a95f3acc76682771d3152b67068e11051a385aa55c2bf05960b246c04d4fa9560b141678d4ea9573af41618d58a95352a4141827f1cd552a672882871c9148ae23e922aa94f1e0c1d854a58e3a0a8a82cc5ab20b1471e7f680e50656471aa51c6690b3e1a22a50c5cb0b9e1dfaa41c44b0f7549e61098199235249da628c5a718a141c62219070a3e703e493c82170c96193c2be8615040915be1fa90fe83db16548fe8885290607b20f8c1f303e217dc2fc864323e615ba93bc1990426082a78dc45d04b63c6a6f5c37d06fe0dac6f58f0524ee3bd2a4fc3bd04c152762078742a9370b6412b4dfda43643626f2cdfd06fe3792190c3310642394aa4cc3ff2237446c0ef8c3ea92f1c540c4549597fa075a458c211033a0fd47fd808d11614ef61e486ab0f164ef2a23c19d0f120fe499f543583e607c42f89434a3fb21ac08391fc83db1a24345863d03d950fe3358688896b1ddc31684b4a53f162494f5279842e49e2941c61d25054ee60f29446a7671874a1f520d8f16483297ac543276549c630f9270a24f18e497a50c183be449a38fc71f277142fe1e1840f217e430415448b3857222ca3dec7830f792d961f18b64a9271ebc67a5491871a1d7c3bf548fa8e22212a46c5f50f692db60ee903d020e2db2a45c46128ed52262269350a90f0f5424051c7824202ec8e354858de61ce2937c5a924d249bc34541ed8be207b2a41c63f0d1107b607581ed0ad55206224831901d20c22a3fd1d528dd49be2f885ef24dd16962d2932aa8fb1c14265850ca8f7164c3445479917a211aa3bd351110951d636e877e9fdf11344238801207a3fba795c7011e5551ce17593b105c951c681e810708c23fbc841546f910a1a22a36c6d50efd51ae1a883cca8d31e1c3d3546786ee1ecaa32c4cf233934ae69581191b65517e230945ea8c717442e7835ca8c30f6c240545f8f7246cc46385f1212e4fb28d9c7b9118e03bc8d9545d899e15f23fbc7f70365516e1ef88aca71b14749c6544f80ea) (q (ReplayFast.packedGroup 6 0x11848d9439594da0e545f345e5a1460e5c2f2473b87160e342f5415f82be1cec472474581de370239dc91f089a236439d9371031e46cc487473b8e7623e2075c59701d51cee48780ef0046057c00e8109088a11dc35986ad0e8a11cc6de415f82be1cec48b47bdab1e394a39dc73b0c66578c48f87bd11a2084c46d892b11f11cee48f87bd1d8e23f446886332bc6243c35986ad11ae1cec1958015003a5444471913501260cac2cb84991d0232ec49388df11c2111c26f93512275249e03b892b124d238e471892912570f74ae3491fabe223660af89168f7b057c76386b30d5a007446c87bd126224dc0f18465042a4184495874504d23c6c48f47bd8c66085c86d8ec7121e1acc356873b126a16243de87bf12591ef610b86a50d6618cc86d87312bc61ef42de87271f8d1ef647c845d0f7a24cc23287271f5d23660af890f11b2162418d8727291a424644d928691b3236410b891691b3245c31990db12151a2631995ee82bf057c46c86891196243a497d1f728dd1a263448593121d1a26763892f121e19ac6fe86891252221488780e523ed23660af95e911b2243a560c28d050e330a48cd32b2912221246cc8cb1231235e0cc8023003a57fa46ac6370a25234e2219090919719a4560415faaa619ac0af88cb2bf6234a465d5fd02be2364465862527da2214443903d1fee235c46a8fb915c6254246bd03921b2235a46cc67f09323b1456988d911ae1e0c22384310796235430e95e512a158064728ec51209554e340890f0b2a57d4aa98688abff040c6675553aaa62212afecec711f9057e763815f11f957ee487859329161a2289cc7012271057e0af95e9a8be243a0afc15f11c92b8e24c8015004e18b433b90a32bd22b6e33b8ada82bf243cafd8d1902be2b8aae5c59323ed2b8e34095f5002a009c011801d120a164c47a8ec50f061174ae588da82bf346434095f5002a009c011801d0b2623d4223878302be49fc483862515c6236aafdc2152aa957e67a082bf1d6157ce79d82bf1d5551ee107819921fd3b1ea3d95f3122d2c2e9818e5a817b2c2c05e4ec39d8e3b0cafbc3771d8d486e90d9146abeb19ac48b547b8cd6452c442947b121d57ce21595f18f7e2412af7c21721b524d63df8934abdb11043dc55eb893200540138a6d17ce57a63bd8182a6e31e249b855e78f5e14daaf2c77b2b7f18bcadf53718cf618cc9b8558b8d5a00741325587ab0e562aaf1c7890cfe06949b855e18cb2194c30c55df81aa022c0ab40df8282037aaeec6d50d75455e83f90b09ff73fec31c91569173131c25088b8a9231b74a4855db85a22f32aecc04f04a5575e0878c82a20b05fc88255d58eda4a0aae9d4f327d9574631292a8a56b4ad412a5275a4ea0a94358835cab9f19ac99155cd93aa346422b89d6ab97189493e55c98d06276a838c3dd20e153d62c994f487b3114c3c183d9228d42f6102865f21794856462886d24294f7e9ef81b2ab8f0cac223911fa6a2447aae2c26d1ecd570e3488f6eab83197c2ae43d99066064c19d83d8ab7f05fc2f455bd833a54141a8950eab770fd491045878f06161a80dd489203556e61a29187079a1e34a4a54a782fe556a920c1952482529aadbc44723aa0f7488f52cf8b2e4b3aadac77b0a2d0c863df89db13b244d44ee87370e4e0c82ad9c42b13ad56c61959510a59f113407551f5918a228453940eba3ea03ac0f852538e823f1a51ed2cf147948ae36d9252a13f427c91555af8f1218622edc66f0bb556b671582871c113c1e12d83d71d320dac78355abab563d94786826b1d9556aead58eb904e63a72ad5c26d04fe3bf2a2dc19328b556a66738cd104d6331287cd0f91cb1569e355878d06be0f32ad2c21b12814b7e04790ff29e2073c0cb92dea26f20c41d9456d80ee131c0768591024644dc2b655a39e1e0a0c77b45db8c3e176aad0c5b90ac5567e70482831c5556761408e089de33bc42058ef4ab370ef451f55998c4a513e0c9944ea00f098c58d82610d5a0034802459f8b3e401a968d2f125a2417a96ec62500ea0c542ca80ed02461f943f3886b11164b72acbc54d231d120e0268482ab27062c0c1862f2145563e15d958e894b00f4252559185564102ac7d58f1c16564439195932b01565633b92d0ab274e943d78e44ab230b1471954418f9200f42ea9440ab1f1c8cac3558d802e036a9a3c15b268d5606ac08d3b05763512ac5ce0b05763862ac4c5d51cfd561e16582b31c81561615c82c91c15560e358877eab030b3c15c8e40aaff0abc69d557d8556037aa20d44102e555ee26b8092a8c30c94a305579842e34628fac8091192201443680eb23e95056a0a957783b243c2918d231048955d67108e0d04de32aaab9c4c7236155c62f781b2a5a3014c968556fa3561862ab6d4710fca48d2ab5c4c70b2215b2a7ad4f514c12f066038c03074e2f02ab4d5651831559e3a48c6eaacb1ebc610415f82be221481e87b4aac718dc2875561865a085424a555f83c6198a8e7c419239d01560c08054aabb18b4851555b8ef6514aaacd111216d555e31d83ff03a9555634087c0aaa703b48fb54998c76526245ec781117950560749414aaa31dec2f34c3f880218ec61f54e5a50a1c22827c199041e413ca7290fc8b0f112c2c3554f8c661a4a9f1d4710fca4f8a9efc7fb27bd43860ee90e0aa9b) (ReplayFast.packedGroup 6 0x2daa381c0410c0e17f404b8091027a1432372c4d709be13845f6921917dd1a66018837304fe090440987d900022ef41bc8bfb26962c921bcc059022601fa123c0470b96130436b874917ed05be5f9932d17da17543cb8bfe80fb0f54015c6090bfa1e9a000c373000209b42e5802b10261f640b786cb0d8a1b243608bed17ee2ffc5f9846f265a2bb455d803700b61b9403f807d09ae06b45348b4c82df00041bc816f2b8a2daa0b7c26d0056204c3ec824717da00fc0b78aed0e060e9c5f1823b06f2502455d805b108a029c000823d17be0afc49089bf16d60b9c0ff85531e790de60b78aed06f21a6409c8b6a8d332c9434c82f917bd1a664b7800086f300ac1238bed007e2c9402e800102de2bb440987d9157625741bc8113102a2daa1bcc26d06f21a6403e495d84da172c2e8810b06f201f45a681ab10e1248655d8bed0c0e17f45f7850f09ba047c4ae4845821604ac03f84dd17dd1c0e5b5816f15da00ac4088839000209b438183e70356577c5a68921035a2aec09c9409164a0be440acbdf090e0cda381c0010cae181c23b847f17be57145fd87411ffe15f20b7c02b102220e44059089000209b411e80bb0e0605bc1d18f2082df2dac38183d5047a05bc2e885cf102a2f8c1ae83a10086172caf7416f847a00ac40987e1048e2fb401f870310221fc4164881517c621042e785d1108a43345a683a306c2101421b83dd02de0024064852b0a6a2fdc5fd93ad20f9433611e826d000200ac40590890e06204441c80bb1e432dac1f4847708fe2f7cae28145164a017419a825d17f60bb4371907c908b172c2e88043071e062a40ac25907aa196c32c85cb0ba218243058339074e0f3c2128815169a010c0c2881983822daa40ac5d102d24be44f247038056091c5f6803f10261f643f0800104da2aec02d86e500fe2dac55d84dd17de1b9405d803f047a172c1648703029657144a88b25094252ca381c2e5137d1a5632b85cb0c922062123c8130fb2091c57687030b961a5440a8abb09fa130434f86a10e7a2fea40ac037000209b42e585d100b61b941bc807d169a06ac0c246e5821a1b92381c00104da011c0288abb169a016c0d68379145a1b9608c8b2516d657145ef4695848e2bb401b826d17de1a54023805115762d3402d811b06f11a565f78aed102a211440987d90cae172c324869517e61b9438184d71033484425e46958b964cb4a768abb09ae016ca144247902a211440987d904da172c026869517de091c5f9932d29da2aec26b803100b6020479086998356577c5a64695809a172cacb854d17e612f437290cc848f172c237803b8e8e2fda015c03b00550006000803b8d921b045ff879717e500060008819101a18241ea860b04b20f4434c802ba9d600ac018803b15762d34003d5f116d5000630483d50c1609641e8869917d20ea413685cb000e1ffc4058001230209745f9869529d600fc0188bed265a2aea000c26d0b96000402d94eb048e2aec3658bf3265a2fb234cc36306ce518c5f1400797d20ea430483d50c1609641e8826d0cb619642e785d106e6108c1b08be3080e0cf419f80070d31502602085cd0ba2029ca0455f18b961744af7c1c1030924861ea86090c1608ec11b9385267e2f8c5de83a7124157a616582b317ed577e2e585d110e12b265aa81ad15914e565a781ad157d2f0e2fe939486f309bc0188379035a2f0ca7555c78cee158a6b3d5c7059e0aec6b355c79b020ae479f55c5890e04cc19b55a98c422142ad1c53518a9560e34f86a10e7955d62998c58aaa7007401180fea1f7187c87d551da91e3f7a2bac67d0c0e15d43314ec3aa3a3b0a6f4c6910b8d216639e873910b137966f2837506e60ddc6f454d58d2e0a62a58c4d7245d52be33a932ea8df1e242394b07882e2c1aa14c11b00fd505e0b081849a6734cc6bd540b889a505a7f7c44d1fdd002e01d800a859b00dc16653d5806a05c29b8c0a729a9091601f8244945b00b451653638b72577a2cfc6690b3d4d1e0a294aaa1271b2c849525b85b2496a1b8c371268d4d5638790b0a5ab04ac96a5339824a4f5243fc37d10fd129636384a4a54b0114a584b999732057a5cecb9d02bd4a1e02294b4a41b0b749ac452985c64d8a05bc0b70a5112d633b84b4861f0c6418789d8831340d43548188a09b550482651b38c4650a287bc6772815424e01f84a6a00b1ed487b956a9fd31f943f38107111650d27d7c04124453cbe3d4920c9e4306b40404f0f814654a2122c6cb254a091277fc04f0722417a77bcecd04fa3a6274fd5751dee3a7c7044ef784ea09ccad44ec79d8e3bdc75c82771dbd3bde138826b1f013b1e7908efd05063a7274fc27f1c493a06363909299ab3a0474f8fe9051a0a2c66a4e9f9d02334477b828f1e1d3a067408e9f04ea09dc6804e9f9d02339c13e8f669d0309cc13d827919dd37063cb8dbd9b8236f4a57827304f63aea6e0cdc12b4609fc1438efe9b833a6474b828d1d3d36f613582712b89358e33f86630c16081a49bc6a12b0524d611c800f004602c48024209a0760822499ce850a6a39f2498c6c5267124b62f48678925318e404681d0841308240f082a0924f3cbc17c8dc6858f0b1c6b182f91a59247e0a993550299243e0d293ce91c7119407c92ae91c3112c3dc48df880218ec108920091b34a9c1ac8e5a91af))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec4e989c128e60a3c0068aad17e520560398001172e182c2fe8be5091a2d340ea81ad12f912362e585d12855091e2e785d106be2f8c24683a717ca020401d8bdf04ea091c381cbf300e600045cb86070bfa42145f6851309be2942123c001172e172c36982470f3a4f345f68a531ffe2ffa246c03b17be09d40408a4c848f00048428b96807700045cb865b0cb2173c2e8803b048e0e141af835d076a108a123c03b00022e5c12382df17ee12341c987d8891b00045cb824717c6020416f8bf705ba2bb48428bed0a6a192432b90850aca27b2040c001172e0db41b78b4d2a8a2ffa01dc001172e091c16f8bf70fb22f9401d8abb00022e5c12382dd15da00b4155860b0bfa55145a681d506ea06b44be8979071a09e41488be3177a2fcca6f902f0fe22c943ef810d0101091e01d8abb00022e5c30585fd091a3e845a692f107262f940ea81ad048e25e2246cbff091a00045cb804f0c1217f477f82530da61e9a246c001172e196c32c85cb169a12345f2904117da17543818bf321ca0e142128a0b085e2782381cb4d00022e5c8208bed0baa00ec55d86070bfa1bec26f85130b96286a246c03b169a182c2fe83d503aa00ec55d81ad00022e5c2e5904117da17544cd824784f20a445de8a8d17e500ee0008b970c1217f4123848d0e06091c02f8001172e01140978091102a4d0cae28be917ca196c32c86090c16108c01d938f071a2f8c1e683a5080e27d201dc00100762e5a40ac70300be04bc8f48b6a8e07091c0008b970c1217f43819545102a2f6c3d3481580022e5c381954500751c0e592824717ca00045cb8045046a196c32b85cd0b961744304860b169a1c0c15582dd05be2bb405c8bf7013e00d4014805700c62ef41178815271e0e341e78be3074e056c4e188f70f8e09ec3ee8bf301924cb429a8bec902b2fdc3ecc7af17fd1c0e1238001172e18242fe848d979a2f6c174c6dd0f4d091e0008b97008a52d45ff8247179a1b648c0424780022e5c02294b500772ffc16f918080032dac01d800117ca091c0a2848c848f00045f2803b0392091c5928815047a2f7c172804102720be459d8bbc848f091c01d881500022f9411e805f05d22dac0e487d90e060b923ecc00117ca00ec11e88150fb21236246833685d300045f2803b00be011c90c82e914f11f66097812505c91b96023942c85d3091c5f9803b008e205411e85cb17be0be459282e9098213f41bcc74d17dd0ba635386d728120ba2040c09f296d01fe26b8098807700045f287a112ba2aec0188bf305124d1c40987d900fe042c01d84d709c21b9403b8bef15da28b459285c50ae62fea01dcbf300762fbc0408bfa807701fc55d837917be205408d8aed05c200ea422c6e3206902065f9807f02162aec0188289268e204c3ec837917be25740008be5108a2c9402c808116d606ac246822a908b2fcc03f810b15760a244ae8815047a181c2fe8573254617149f285130a960bb203fcabb00620a249a388130fb21f841bc8bdf12ba20541558f3d17de2fec422807f00b2016c592934b1779211655d84d70dca2bb4422852b018a027c592813724b9211626b88450b8d3cf6270807f00b2016c5928a79a52e2ef21bccbfb06f22fbc53c874d17e529e655d837917de047c0188281268e204c3ec85cb0dce29e479e823700262ef402d807f09ae1374a768bec94f30de45f7874b17ed0de655d830b06f229e41238bf286f32aec0188281268e204c3ec830b06f22c94a148aed023201fc02d90cf177950a655d828100624d1c40987d906f22c944ae812b27ca4a8c5fd53e5902a0aaca1450cf902a08f417490cf17f529e640a823d0dca4f94174495d94f22572a14c52b0a9a09145f65297a6962fea4aecbdf252e00045f28bef0e9a257253cc00117ca123c53c53e58b96135c26f8bed0a964f9253cca79066d4d1e40a82ab00022f947ea86c90d822ffc3ce8bf2a6031b9c79e4a7994f24a5e3488b6a94f32aec0008be50cae181c32485fd17de1a4c10b8133164a15f498087a117e64a5c2708a7901de28c2980cabb00022f94144895c8dcb172c372523d8baa14d45455219a68e2daa8ddc3bd168546063d78bf6902b46041988814a30320540008be5091a2daa866c1c916d53ffe2ea8b4c92bb1e845f9481597be0afc1238bf3050626fa123c0010f422f92000c23d00022ef411b881517be11fc15f82470dda40bc59282fb17f62fa479e82e712ba2daa79ec5cf0b9a1b3491e495d89162762123c81517be09fc15f823d048e0b9c4df492196d61a662458be8848f1a641238b6a8d33172c01f803717da11bc576424780022ef434c8abb00c620545ef827f06e60afc5f986c10486204c3f082370b9a172c2e88921008e091c27e942d08de00a45f7852b15da027408e80c492431a6455d881517be2fcc11e8bed12422bb4172901e9243010409c95f1169a248426b84db17de154c6f44921902a2f7c13f8373057e1b04121881321ba00045de82370b9e17342528bfb17fe1bcc91f469997e620545ef827f057e08f42e589bf0d320b9426f846f17d9205640a89210cae181c4ae847916d62fa4ae2857d1e43052c19b495d80022ef45fd86f3046e0f542e785cd0c1217f44ae870f0d761b348dd495d8c0e195c490823d2bd227641769301066d24863a08bfa908b052c5b548158926) (ReplayFast.packedGroup 6 0x224e364824891030d045af82f3110210144494881852a196c32c8881084a0d1417a8b1b1681224e2e785d1185e4e8462743418816196c32c8295067210941a088818562028c1b189c5062a0c4ca5b8303860610da422c1ff10890d065af834105e22d2a1a0d34b068121561788bd8908b04b411148198de60a04acd8bfd158920562e785cd247d1fd617a8b1c8fdf1fbca6f47f384ee2eba1e1c6f30d750d0617a8b16810300dc13f8240807700ec24f80bb0da6000432b85cb0c920c2c15880810aca0d0456a85350786094c545804f0baa2aba1e1c0bb05d50d0605d800105620c2c17580bb0c92127c32b85650b96094c4df804f05162d4c91e8c40810308d49808c430076000411a930101020d041c58b5e868300ec11a930100020ac41a086c7092e028c32d8659084a1b4c11a85cf0b9a18243058c2f08161d6c1e1870b0d761bb41e78bd9074e295a1e1c23105320bd441082f11682224c4228bd8868308d4980828b15ad02063b385d50bfa182c0b481d50b960e7417989cf1316310c2e5828b159209cc1ef8ab9078627fa01dc00101460d8c11a804517b60aac01d82df260202041a087c90a62175401c80010146172c3f9885b094a135c3fa94b70fba1fbc0b981ab18ce45ac5c647f5862a273a3f9c7e30fea42e40b98b8d168206ac1bc47c98072028c3e4434180720d043e4d5290f910d06295853106823042040c03b010214ac29882352602319c1a0c509275a4312040c23500764c045ed82df0556011401c849f0002028c05d83630cae19245af838b0102157c28490c50dda0d043ee882b188630bc5ec840b211d0d06062810b013202540e0805f16de05be0878b18810308d401d930117b60004369865b0cb20e2c2128081081630ba040c2ab0d8e00e405186570c0e020426b8509094615ec42d8a9b0fc603142cb8c6681034eb4384403b97b60aac02280bb00020bac01d87af0176192424f86570aca000432d86590b9618243058b5d18820e2c2128a77185a0f3c5eb840b074e2a5c54a84a10a622a4c2848c648077192405d849f0cae15942e585fd02d2175401d8a210a6231940a48509013237a4912403b8baa00e429a8f0f10a900ae30487a6800f0114a55400180022e5c040800700560e5c0b7402b800e020401d8bdf00022e5c32d86590b962d34015847f086610ac5f28385072610945ff87af17ee0b8c2378a890baa2fb2015c02b00022e5c003804b00762f7c2948bf70f5e2ffca5a8be50f2e2fcc14689c6805700045cb808106820e345ff8007000200ac5cb434181020d8c5a6847706822f945f18001172e0e7436e80070096094c15589210f9b0e9420386998f9a22021a0c007010200045cb839302df2ffc015c5292301001e040816f07fa0d0401d8bdf17ca00ac003827314ee2ef2003c3410b9600ac9968bed17ca02040008b970c12182c0038b4d139e17545ff838d0d322f8a003c001172e0d0402280068d3329dc5de83cf269900ae01d8bdf17ca2fcc146816f010200045cb865b0cb22dac015838d17c610944e284070d311f0e1c687a686832bb455d803b17be05bc161808100022e5c30485fd06820bac3e187f3072e1e9c0008b97046a4c045fd47f3957600ec5ef8be50516182c2fe8b4d0fb307540d689788f8702041fe816e868300ec5ef8001172e26fc147827505162fcc5de8be50da61bb41f789a104a505be01d8bdf15da0b0c0408001172e05bc006824b008a26fc4ec8abb051e09d423f847b17e62ef45f28be9077a2ab20b7c5cb0ba205bc0c283408e0709cc1d38a5886f304b49d3434182de00ec5ef8001172e08d432d86570b9a17445a6834117ca11fc4c181ad138e2aec5b58273177a018c0148091025a02e21a0cb4d0cb6020401d8bdf00022e5c32c85cb070a0e4c2128bff06be2fb48378341265a13f41bc8bf28683172c0008b97169a196c5768081070a2f8c32c842507262ffc1af8bed241214ac837875b02b608cc01a803b17be0b0c1b18abb0232032c3ee87db10560d0c1a0840707462fa438187f316d51c0e01d8bdf15da2aec08c8b2500b2027c3e188cf0b7205421afc5d5141610ac50a416f80762f7c57682c301020d8c0008b970cb6196430585fd03560d7c5a6803502de0e141c983f117c610945ff815b29be1d6c3f687f10ffe1f7c1a190b9080e2c945f490cd0fe607420b7c35f169a00ec5ef85cb0c1617f45f281d508fe28544e3828d02dd0d7e40c8001172e020401d8bdf07222f9423f8abb0516271a040c001172e172c2e8942b0ba2173c32c865b010210941ae8423076a118c01d8bdf17ca11fc5a6837513d1091e2e585d10c1617f4a7f40818ba200045cb85cb2856173c2e8835f17c602045f48407169a0db44f340818b9e17441af8be300762f7c0008b970102091c3818be5077a2ef43ec8045009e2aec5a6827506da27023ecc03b0002534c5cb470397c600ec0008b9707aa0d9440a88f6848f00045cb927b17ee012c01d8bdf29961d245f940818b9e17441af8be30102091c57687d9157600045cb804b00762f7ca658bf3051e1c0a4aec5cb0c0e17f428985150a9a48223ecc001172e49ec02594cd0fb22f940008b97271e01f23eccbf700022e5c94387d8848f00ec0008b970176091c47bcabb008a534a123c5cf0ba20d7c5f18247177a020401d8bdf0586)) (q (ReplayFast.packedGroup 6 0x11ec85f8ba685631c6c11c830b06c6173c2e68b1d16420904379816b02de204435d82ef080a210436a8437073e11ec85f8b30847b00ec000871b04720be41589301047a2cf4179c7af16890ac603e82f9165a0ff404082b105f22ce418580bb203e0bbc32b86070e8221643e0857d0b5a4eb2158c2f9163905be37994bb0e8505ae37994bc81030bcc0b5839300760004158808116c21fd48e582d902dd02061618393070a172c04083030712278417c85d520822cd21c4c2d905f21ebc59e430385f22d12040c2390e3602041b191cb102e0b64202830318f21d24639430386061ebc6164303806a0b0c05d86570b9619240ad8371105e1ffc3e8883d29be4f5421b81ab0baa11dc3d78b8918b207fc904906f2b42088a158c16b05e6566c01d800107260e145ee8b4b05620c0c8e542b185860ac4202803517ba2f14590837121720d063f0882e85630ac49748bdd06070b643d78bd685e705ac1c2803b00020d8c32d86590842205c15882c306822f2c5a58bc5164211ec01a8407060642e2158c71b0472173c2e686f30d760934974416b80fa05ac61a803b00020c2c2e582c308f60ac48e589d9165a125408795a5133d0ac611c871b0b9e173412686bb0de60bdc5e3416b8076000411c871b010201f461e865b0cb2173c2e685d10c12182c0b5824d04961aec3798bc704ee0be459680b1102e00a4a4e805f079e2b1408c893f01ea2ddc245934082d71c6c11c85cf0b9a472c9748b2d081e0be41ce8bc70dba0f0a03ec2c300f902062e785cd0dce1b4c35d407d81020f5401d80010e3608e42e785cd00fa1bcc35d824d0dba28fc87792e880fb020401d80010e3608e42e785cd00fa1aec12686d3056226fa03ec081007600041b186e700fa10140b58b4b17a60bcc01a88430fc242e459091cb05b20e220b5c07d0dce0ac43718081137e0ac401d800104720d8c2e685d104960a6c014805702d6017c2fe83d50c160754304897905ee2b2420783cf13860e9c5a881ad158505ae20282f3107e210c40d87e105ee09740b583a3081e1f1a03ec6e7056202041ea803b00021824305881725d20b641d4807d071a0f3c3e347f585f22c5a3e3c9c3074e0be459543a997a60e263a48bd686830bdc17c8b30856309cc1468bd282d72d545b48b3081030f5401d80010e3608e418580bb02d60aac1d082ef047a20543798dbd05620f541cc803b00020d8c2028345081e0d040408b93174e0ea44e1434190222104179c47f086d0ac618583d50076000411c871b074208f40b580bb05de20543798dbd055614cc1b185d10c12182c40b92f907a20ac404088130fc242e423f89c709162c6215bcb5d0a6a2d5a0b5c3d502d50ac658e82f9172505ae01d80010e3608e4185839907424ba41a2888f047a0b0c0b5423d8b9e1734924416b9b7a26fa01dc16b007505be3d78b5c807700ec42a82f52a8e2c5a0b5c23d05620d8c0b582b70102204c3f0816e84631c3c8dc416f8562028c18e94b682d702ec11e83410476215414a830b071a05ac175930100f905ae1a0838d047a00ec42a82b107aa08ec05182950462172c179847f13c227640b58c530baa4104623416b8b9627844768035061602ec32d86570b9a1744245954702de4d0c05c94b7128225ec3ee814d02d6011485487c6856f02ec14a830b05e611fc5d3953709162d8a11ec341007608ec42a8295061602ec2e785cd047a0b9412682eb070a1c3c35d86f3178e551c17f8b2c847b0ac41a0823d056e00ec42a85cb07122e8c1c689e12a8e2204596920920de043c2dc894087130e14aa387f4856f2d241c28b52847b00ec1a088550562028c1b18037119e08f45a9838913422d843648b26847b00dc11d82b101460d8c40c8389047a4c044d094b70fba40dc15b82490d9231e24d0c329137d08f61c482b1006e08f41b188f710261f8480f82b101460a5418580bb170a52dc248832b2a6d23de9fe82490d9231ca40cc2b1006e028c1b182f32a8e2cb408790b9059a1f74620903727fa2062467c23d052a0c2c5674533806e00d45a4403b8682215401d853316b208ec980874d16b514ce5ac874b16b900ee15880bb0c920a5418588cf05d6195c2b189dd06820d8c2e588f70a660e141c692091336318c634803b18a9266e29895748a6700d415880a30b96266c08e85310a6652dc5d98c5918d61f74996903715aa0a04120499b8b96318c6328bad059a14d408c8c55265a2b3247bc363056202ec32482950616233c17586570ac627741a088f7133626841c48a2d14a73194528c7af18d128b601a82b10146047429994b717661f7481b93fc934331042998c3a93370ac414689be91ef1bec30485fd1241233e1a0823b10aa0ac4051829506c618242fe9301119e318c1798c4911ee24861c287c291ef00d418580bb175a4ff440987e1296e0cac5c0848b2a6d233e1a08855014600d408e82b101821f7481b80bb05e6233c3a6881984764c0438783631896419c5d78081048209ac40c8bd2919f08ec980870f052a0c2c2e785cd05ca093435d86f30e9a0bc45e9434190aa0d041588295061602ec2e785cd11ee30a4490870f13360b941268235119d266e47593010e9a30aa490cc290176195c3248c2d05d6158c5e448f78682215417a95471655233e35d86f305e22f12440cc450baa30e242ac88110a9) (q (ReplayFast.packedGroup 6 0x107448d82d505a20b4c94a8bbb06ce25549de896d084219742b286db14d212a43bf496d8cbe079485985648f8f16a42ce895e86cf1144196848f083a0b4414d87c70842197c5dd9295123650644aa83c927b62e641e4900306cd1f1e5dd92952006246ca0c865d12aa0f249ed8b9906cf1efca8787970f32069c45f826500861bcca6e91fb270e25b470a8e6906ce3972228c48f065a114455687c7149a2abe52794ef2096004442a4a4f809e4f0c3518254949b28bc48dce6706ca396a3e3c32d091e114455682d1046a4a9c487900706b2236452b8a9b0f8d23665859303081238d2228c9571236293c5578abb149a114451590070f8f399c3e388d888a303a42288ac39012232486c4abb949e243c5158ab583ba5052557ca4f089e1154526890f14552ab62478aad145e243c54d4aad891e2aae73383731c25243e95381a50416243cad390349537115c22e8a56932711744c94a97843602240e74a9383365112546c6772ab92a2e545828505163aea545cf6705023b32544c0ed23612a06108819929a245ea53cc9a9138646644e24a598c7245ca516c65f0c9e03542d780f90abe011c0a749a181f2054a4cdc7b51267448c3a748f7830e505c1cd48ed854a491415181e70cc515de2bb820c919f1824800888c912f2f9c8b885169103084c0cc94f690ab0e349c748438d8600e4251483f907e045c08f8c92907f32ac08a8d9e9057393c65a81191a85206e16f904090331b041448fd4902b16744c647f58c5a18623f9c70f20f51f7e4998d428fb31df485b47c7874e389a34cc00d23c1173606b8562856f551415b456f82da2852299cc9b0f6511ee2fa91eb11110f0e36886cf21450e2610d819d0add0d7e2da909e860726a410989d085f706641098206856f421436e94b8848310ac4f3423d8ba254c20b7c37706ea228a040c99b2b46319203ec3f103a900ee0b7807d0076000411c85cf0b9a181c304835f0e2a1a64040823d217e0f0c37c95dd074108f61c48398810301f4627835f06c602040b78533056e08f41208811108201f401d800105f62d0423d83028d3305bc34c43c38b9e17441e146998f2e1e841d043c3881e0ed41b0435f810205bc15b830b01760bbc4df4303886e0bde202902085e71b44a7042c18d5240d215bc2c1047b05bc03e8bb682df05bc040807d0076000416189bf05b208f4ab38c6a847b01f4040803b00020b0c4df82d90e9231d2119cb5d18f2175462c416f817605bc1d4808100fa08cc15b899b05e6316411e85cb0c1617f456a89cf0baa31e41c987d918810bce29a8c5a847b172c4e785350942319428489c8846702ec324816f0cae0ea42b289cb010301f401d80010c0e1824040823304e609d416182f306060bdc16c86f917b62abc562879b047a2b62181c233060609ac13987a117450bce161823304ea09ac18580bb0cae172c32482f306062ad45d9932d0aca2eac29a82ef13b90bce119827300fa310c119827707261e841794233810201f45ec416f8076496c000408182de02041b182c304661bb41af8b4307461a645d7828d17460edc1de8b9f07862e9a34cc3a304fe0a0c61e83b7077a30ac62583c3880e11ec34c435f86be0a0c1408ad086bf2ad41478bae846705bc03e8bfd176e0a0456b416f807600040b7808100fa08cc11c94bb15ae17342e8804515510b363d78c7284670bdc11c85cf0b9a0a2c1478233059a1aec36982f284670b0c01a80bb071a0e4c6128c3d0466056c81783a9165a0d7c61c42cd858600d405d82cd188a31cc1c2902f075230c45a28c5f0466056c1afc09f00b242e424b9086859b02ec166902f07520d7c3d78c4086bf046403982c3061602ec2e583c30baa25444f0814d053a12441af43c38f5e31621d4c6570b961924904906f09f6158a17bc2390b9e173438a86d90d7505be040803b0002172c376816f05160a3c61e839318e60b0c17982d9208227842ea8c5685e731cc166c7af18d505be3768081007600040b78ad1051a2b14161839315b208f416c87af15a908f62e5904113c21754565416f8d3e01f401d8001008a094c16c8c750076000402285cd0ba208e4031802901621bb40b78b39051a2cb41c982f282df1bb403e8c6f0076000434f804504a617342e8823900c600a414d8897013a0aac040807d051a310c1d18363070a0e4c08794b70fba20ac6178a8118f902065af807d8076000411c808102de472c40b830b01760bbc9a59301080a0aac299807d047a0bdc166430384d61fca166c2cd00fa0204299803b0002472c1558817080a0c2c05d82ef04724c049a5823d06c60ea41358241060624921d4cba3174e103c1c4c79b073d0c0e12083030a564eb2181c8130fc20c6406542cd8076000411c830b2396020405d82ef260202c440a9011073e15cca4e8c490e9a312a11ec363047a2e4c1208811108210dc23b847b178e2d9c5e581ff184508f69a5838882df0204161823d02de0b3458e8b2105021bcc5fe8aaa859b0204299803b00020c2c05d8363013e043c85c87dd206e0c0c177816b17260b345eb430384724c0418188150de60e265c9828317a50c0e1b1839f074223dc5c982b1876e28fa0b7c23d05860204299803b00021c6c11c830b01760d8c2e785cd056242e43ee87df206e21049a48b930de605ac0b786bb05de101436a8437073e) (ReplayFast.packedGroup 6 0x110c89989ce88b7116c4ff4bbd8df616e47fd445b9d8a26ec22d89111226100486c88c5118e209484b8807248e254410d866b0d06286c04785b921fe1854ab189cf25be096c18b80cf233e0c225dacbb513752ede4dd820f1a310ba636982e8975f55143d34bad81b250725d1ca211746282c5d68a15175e2ed681c843113e12eb64c58baf1a32443c10a89510c4a4fb444588a111221fac44280e50b520c7462891f724c6048c50d8a250df62eb25d7c98b28b226ea5d6c07328a12eae067913c974f153417748e3842a238a5d1c98b2a1227fa5adc44716b52e5e9dd924a972716a46fe4b6ba29a3f6a5b4d03f0d0529660478a5896bf51aca824b5ba0520f745434b5996b20b2c1678d5696b3365c1648ee696ab09c466840b7816e2c1a5a6d35d1a9d243e68c890e875f1e0c0ca845f1ff22304461887510621ecca3383ae9697131c5a0c46101de46c243bc6710e4e146ca468865116a21da22cc4590f712cee313807b22712cd631a821303320742598c675221515d603586070cc615d4a964b2da462424a593c24113d12c9633f835d06b2518c3b1955e9643012ca65456f8ade260a58ec15f0cfa494258bc64f08492b3eaf982b3159d2c2e58d8b4302992bce1598f3895df003400b80e095db192c32780b8959f57cc1578eb8959b2b3415982bf1c652b3670682af1c152a6e24d849d0af6057a531ca6315360abc1628eae95373af415d8ea694c70afc165937294b7296c6bb82c51b11296e16782c31ed129161a59094947b49cc129466d8cda43ea519ca331e6a0afc7544a3385660abc759495988ae2562518d28905860abc6ba4a2f945e2bcc15c8be0945f0abc1618aee933b359c15782c5058635c235cc6b90f1600a41aa87649327004c012818a838f071ca648bb4931f563c736495988c2291249dc599094214e2492d58f1c812476150903b016b02d410248dd947a428a0f4c16503d122c6387909c907300440b290d2906f02bc331480d8f120f4237ac47d250a36f2371c01f0022036a1f6c00f25c90fa60218182854f1a84351917f054d0f36305860907990eb6886858287570c2c08f81131a550e3e376836797fa3f9a156c2ad2b5a3892156c2ad1cd609b470b42ad84e209ec708425d994a09c465342438b52493c7ed405d80ba115ca9f805d80ba2b3c244836706c6123c19682ab08ee0ab4202824305aa0b441698e771c2634fc4929514848710140d583631c7210741a282431a7e0e3c6588b431c4e09749d383ac84bb38e469f80a30556092c021825d05d90e3e086811b1b4639ccaa38e7884870aac16e82e11c2639dc362892504850ab6244848f06ce017419682ab055a39dc1d58d3f05ba0b4c1c78e12875b0bfc6d1438f86c61b141218811108220e42448e67035611dc21b87af11b239ec1c7875f07d2375c1d181ad06c232c400c801101210eae24482ad1cee0d9c05d83ab05da0eb41c688d913890eae196848900ba06ac56783ab0e8639e21d5c22d0162368c0868cb0855b1224247836706c60aac16f82e105aa384c69f8e39269200dc0518811102620e442087e104ba122471c80a31cce0d8c23b8437019223642958161264e0ab41b0425d86c634fc709934910261f8401b83a10daa0324295932f1cf10176244836706c6123c155847700ba0b7c170825d1cce384c69f934907da204212ec48906ce123c4c983ab04ba0f9e7ec83e684bb12242479541145e1b8c540405d89120d9c247832d00ba264caa083ab04ba18e41f38a2f11621b8e22b891c87cf0674adc43ab88ae11844ca8d19131d0976244954104ba115c2448a2f123a2a0212ec19d1fb2461c63b86f52929039e33a93f080bb0cb424483ab08ee0d9c1b1848f1cce0f9c41a8837101a39dc02e87471cea1e5c1d6405d81ce39cc73c954704ba368c49d805d1c4e2c547f3425d8556551c6d1805d1c4e2c54658810d126234fc16e8e1280bb422417f805d04b9039e84489591cf228fc71388dd1ce6551c6d180e705fe097612e8e390dc61ce246ec5a10b52169c52e8a63226a296a1d5c4890746264c73b88dd07550eb63d78e7a8757123c24483a31326399c1968e79147e389c1d583ad133a24fc73c87411462231c3dd4a31a12e201c9238a9b146e16a4a5191b31ce628cc2d58a30953718d49f994ac933b2b3c4c790d91333076484148dd891e12241d189931cce0c2c9538a9b159e237486c9007118a39e471388250e820e9c72d8ac506c24abc0729547060e39cc14a85a90b4e4b044ce929b13312a6e24492a71cce0e8c762819904162c6c71383a71cb608ec1b086b71599264e4c989551d8a2a6a56bc5a90ead2b4623e8bfc959f0cb449f4acd89122a02565c59d207e4b6a20fc195083d2abe5648aaf15560cbc55d4aaf955e2b26565836515920dcc1bb8e0f2a8a3992565ce5921f20db41b78dd52a8a39c21b3c48906cd2b2672c83751ba52b163559098955b4eec7ed436786ce2702526d47111361d4a4b6cbf521e1257e393895e88a3107494e842286cf11442478367254e34644b682d1083a4cc45564367891e11441b38a4d12d92aee55d8e1106fa375255dc37306ea372a526ca4d155b53bc555816105a2421402792c12b252aae555837f06ee3842555ce7106e63872526c2d1279525b62478aab1e9a114248dc461146d0d9e228848f2206)))) (q (q (ReplayFast.packedGroup 6 0x411482f804f039d45c65ca8c9aa2d7085468c5161a58a4b0c0d0950ea27b0fd410d832d112d44663c190d91066446244bc46309290f0e3398633112e0f0c3d3513b89223462874d00921d144e6461883111592bfe3988afe90ef162443b5129862e53022c5c58b01da4c1a5f6c3f508ce550433f8bec97c31e0c39385a117c144968d7929e8aef19fc2bb5123a3fa165c89d512182be03e45cc511382ea0d1c8ca50fba45e0bba877c00f21dd43e6a028154a1df148490850e9a4da108a869c45f24813a0601e8e809f2b2a6c7ca50cf88620902866c3d52bed2fbe1fd8bee949f0e2c527481980622062421c53510853ebe0928faea18b01a4a4f4a158762285285fd4192a3142e631c9542a1671aaca8150a98d3e549284fc49925bd426630890e89bd70d8c6f5509580e653f2849d26b2a56044caeb47758f521dd2847c1e70a4243aa03ec19d00f92a1e5439482a1130e2c28b508782ee4ee283dcb3109a242b2833c595125d40ee1ff863b0ef605fca5395e5039e185c81d4fdd8b9632847ee504b8c5a1decaac504980ea0f940d9503fa09241c281dd31d0f4d407e2e584b50cee401e80494fa9fff1e1c4469009236d3fee88587ab20122234a1844b1896217a27f1c77b23060f0c7a64f67a42a1ee27a6c78907e61e9a79ec5cb2826420279ac4ff0da21c2277fc58927013b362be815e97d31c9c5f44eaf8e5a4c52733c5b928f939962f187089c8341fc3994e398c0a081269fcc4b0d252fc669f839a879b0d1483683c927560f3414e847d17e1097e14e829b0d7600a43c6825e9bf705ec12583989bf3326c1e84de987ca44826ebc29b28e537563c4950a9ba7326c1e74da38de240326bac19b0106075a6b8ca6b0ac2158c25591d89acf16b428e933704ca133c379919c9a7f44a41cc4cd18b5a4672658c5852335326e30c847d29f1324e47b83a098fb46943ab4c7386720a5420e4c6f8e1236f2634d0ad033a0d149b583cf00522ff414d86f72bc21092633c1a7117e42b49fc4b5f87f206743c4902d16bd318e380875098b7112c88f4a6b8e5e29aa62bc4432265315633a85ad22dd314e7f1835c8e873884728827d195502d63a1881701691546076953a8a8315042a8866298a30b9c59082ea932318844c844f389e6427a39fc6ab0e7d313e32d82049897193c1024c478292158239fc6b10e7d30ae07c912497ff1c043aa4b3b8b1e2cea5f4c59d0ea52f4e393875096f301dc2c88122922703b4ab549118b2e53a22b5c59701da1d4c2b581210e46458223dd03d11c10ec623d89bb16f23b14505891312222a042338bd312a227fc3c184390762288418e8be888f711ec4a883b114422db62d08a298e4e2932512c767234911ee23d8b79080218ec1d88a210e4e19c410d87bf1452232c5128aa313fe117c1d7878313e24c8c5f78bff14352a8e23183e72b7911ee23d895114161efc5b68a2888f7282c5bc840103d6086c23d842f185511ee5bc821b14160ec451086710f7e0e247f38a2914362a8c03989cf0c464dbc9c1870108f530f64628c35914250ea615c9e1065a4e2a611c63917ff023c9904bfb833a118c8164bf78e4e0eba5f9d3ef02a92fbe0bd8a9697db2b4c5404be9a6f629ca5f2d48f29452f8e91d88b4954716742cc8aa2949b0c745264be1863a11749bd875297bf01141724b798f7e262c51486250762288496c8885207a2de486c89fe96f32de45ef81e30cfe28a41d88a211316189496c888710ea1c9c2ce86790cd2346481c8215030e27c41fb87890f66519c3b3838116a637e46f28dfb29b60ba48404bdf937628a41d88a2113161894a4592d897b31feca274bb58cba197c2104b799452262c3128a0b14520ec4510845ba29a4b621f3c3fb08c60f9a213c46707de12521d8c52b0762109a220c7bf0449109e3df8a288763288422d8bd90762262c22089ff0f06451c463903d212e2de450a8bb512a224444899499084d2ed62d48bb524d2492c512863d0bda47b25bcc44117b20ec44c58b7917a727fc4888913080a334c46f9499080227c404d89cf168653125bcc951088227fc8a388c50b5210145bc88c7212e20943c1866b265649f450d85ed1512273c512941b2a7511061d8898b17b22f7c50a84412292231c81e909717c225445e98427884e27c25f0c5a9176a492c51285ed15112f7e5ec83b113162444489846715010ec61d88b6b12a10ec61d88bdf142a110418d911f07ca273a5efcbd9034a244448984672652548410a9159040e0394512954908ae164cab98a1a876318945ec840513fe2de43c191470762231c50a90971fb6254410a866b085e49f44f085850b26035c19689a114492f6659f89ba96db2db4442924b0be217bc889443b811e4fd21d8c19307ba189421d90290f062d6c46187fb106206cc1d88275139d2f4e33f944715a652625e5c64d0cba157a5e4cf9721812e8e047870888b7288422d8ba2976f40fca1f4bb58b521f94442889b0b4a49a450d8665238d116e5058bc9142a116c5db89510b522ed434081eb089203a41148fe9280601cc7f34bb79416116c5db8a0b08b60fe45e48a15033a11243c4945f26a210c4512888513e246cc1a28a1b079e50dc9a58fec97933b144dd845b08c60674a87902d06a21184a82821b26a225444428bc78b5250fa22dc9ff08b6285486c88c9109e) (q (ReplayFast.packedGroup 6 0x11847258b7b16fa39d413b93c11c4d45864bc89a928aa270a3d8cb430f6142fe01190bea27b09dc65350bf802e003c00f9160a10f4c0c1418281196d107e20f897698ef18bc89e9087033a124cadd93c30f12194c85f8c76a723554c5cc435386a64ef23bac3fb02fe1dec81d955107420e7424584930eea4b028b8ccbd0f5e32e28b0d4192721127699c813d093a4db23eac62503221f5468b511d85ca0bbc14e8730a09b2e6409a93fe8efb1f141774775853a10641a6877b047618b41c5824b049a0b5ca2985e921f61264874888d0e0a1e9a1e4c3450792562c836829d05360d143ba83cd07320e6c0c081790efa41321e6d06d05364474a0c824b049a22fc1e64d7187de118c1a283c9223a172c3bd91d725860e6a637c62d22c11bd65ca91710dea31ba3b8c4a90bc6399c2dc87711ae150a619493e4a83f12240ce87890c760fec6ea83d1283e0cbc7a68493071d507e2499050a83b05eca0981cea82f0d1423183ef230e41b4a9a8bf0a82b0394a7a5413808a010c1d043e784360f9aa02d5452512073aa01c4010c76086c6ba94472a0a1e24828801f0022009c0b080c71fc609928eed4371cce1cf225cc72f23ba12e29ffc6ad0d664fe639e8a9aa22b445486c52e7833219fc1fc878908d24b9a833c0ed20cd446e1ff863b2242446a77dc4a1062e096c77d519382fe0ffc3bd95e5294e464a914c81f2452082a9f7c31d01da048a898c7a1110508ee11d9130a2c71e4c8b153e58d06168c380941ea17b03e485e53b7a76e39229edc58521f14f660229400989f19fc58d8c4f27814b8eaa29085009e4b8a8bac78722e9090e03a832904854eee23293baa7871e2497353bb834a4ee63c4867f07ee4b9e97383d0a743051c286492f8b2624ba93ad27508a1243e10a846707ee243a900c31711422fa287dd07321f5473606b91cca3a711a48e9513f862e44fa8f5c58929191f361b487cc950704e454150b3805a47aa733c6371ccd423e10992009bab0fe46ea425f8472097a7fdc67d1ff515ae18e856a9fff18247ff507b8042423a24dc49b20f520e600f8838838f010c0e3438f871e4d4a467c60f119d1f3623c87cc9e1f0af47874fe38f0e42ca2a8c45d0aa11ae63168fe28d6f1adc35c45758c1a15d2557c363155d473653582ee9f57164c7d55115a22a44a20d1cb1b04c2068c8e6538d87fa12529c5d40f2b014e1e30e862513154e0eac78e76a70314742d793ff25562eaa9bdc19d20590a4e380807b0525205640a8986a6e737d47bd85d51f214d362ea8e4ca5cf172c3168c9a92c329849738960a3af1dec3168f4c8ee71dcc8eb4bc397861e9a9a4c72906221d429a3c28d04e638aa258c62b09614d0e07c8c2b0c2a082a9a0c3131389314e8878c52954f2a9c01d8abea48300bc920533f8f1206741fc83cea66f0774501456d863a15b2651c70119454cd6032901295534cfc55480c6944b1e24512532180c2019480b5315a26a27aa5a5c6732aa11f662c28b4a8e5718d4339817f0fb21caa22cc1dd08b14c1e5d585608973036425c5305832226664cc90f090c31c044308b3aa40318d49005303995639441448e0ca5e3039452f52e9864e0cac49f52e5a5ca250a8adc3f922b54b967dc8950a5bf1aa435587aca58b165c8fb52b796620422640c117023a32025dfc11b1a4d2066018828909c22efc40c4c378e2a0b5461b8732a4330b6482048a98e1e22a287bc3bf24313fd687b83b09d9b23542df4125824a4ada54fca9d153d077e0228254833f067c0ef449d89361274766435980220d6234ac503008e1c2434a8ff521510a8e23182a2a5871b4c51aca3526a545b616b935c950707248b64a358dda28d40378a82986f1a7c3508c3704c94a86006958ca53b0aac152529782724a82498c93100b62efa932c0ab05ae49922e3c4d70b8d4a563738572949301845245289808a4e3a939c2ab01b5457632795c08b8b01148ae85090b8a02548f6938ca0bf49143a0873923964a22128c25120be1a849394a4b8c9a292a8f3c64d23cd485e3279216950701b454151c58c6e026284dc7170e791c6637387410e7a560c38c91c521354a26378857c86b74c141ad526d8a3a4cda243c4872b0d49ae05191fca4d3098c130869f001a094a626c26104c6005c62647f58b961fd2931c53523f949762508906a4ab072c0de8618a4a3005c0078096a49f19fcab740cba3560832063c8bf079d000e06380030195492604a80990c76549a2e0c4d70b8112fe26b84be81ff042c07f5241835a537a861c2b5218548fe168871b147948f638d9230a46f430c9489334a18700dc861523185a649528f6c05f23d94576284915ca45f00c46388818a44b4b9c96c521987821862599c041027a2cca90ac6d905be2f32061c09f0222030a8fec0392a52128a8f6c13101294576373915c8187136c29886bf018541de83b80c0a3d7027c08680c08ae715cc80851e181da284a227d1e11406113c4fb519f8896467a8f0c43d088627d28ecc31d063625228dbc5a10b32252a54fca9f1542166455251b181d203bc4a751af8e2a1c7c2ef82a8a34b11348cfc4571405460e0478fe6a3031ca491b4d418e4e288a697cd2f1a8217546a451558d461ac4399471d8e3a1eb222cd3d911821162536c63522a91cae53686290ce61caa8aac19922a945fe1558334a2e7) (ReplayFast.packedGroup 6 0x2d44e8893f0b5250fc442903d21e226a21e4c7bf016a0f5a121c63722e902d63df80b500ba238c1e48243044a119c0d2841f0f120f4418b898d00ea16ac1e68a0c8b57119c0d2878907a2443c81c934b13e6124c1f18f6a84870894233867f034a107c9e183b10cde1e241e88fdf110a222c81e88a10b560c5c8338242879b115c24983cd238a33a2121d149285229cc4c08a09140a281ca0d82428b5719bc3c481a50cfe443c81c80e5206a3f8c2fe82431729107e0d2867f12a624e431293ed110a221c9e1903d1fee4b948a49039128d0f26471805d016a124c18b82110792067431d8789083e26f433590670b5226e4a14943f136a222c8b388a1182229cc2d589b6883f1e2431d819d08c2122c1e883cd981a302c64d43c9833a24f44a98b3f08c6517c4a7867d0c761e249bd93c307a23f8ca8041a391c6118c1a983c9068a0f345f883b0816b02d402e8219043e068c4cc897e834751f43c18833083d02d605a94630cd60c5c40f894512fe4b747ed8243285227f444580e513f222847f681a2903f03f4a3e41a394e627ea05ac05d042202d4a1a89bd135e03f63358b92816b37ac639405d91c6068c05a805d112e125423387bf12b102d63df8b5f016a068c47180fd08ce0694830865b0f120f4455a88e308ce06943c483d104b2082c07290610cbe207c6278a0d0652115c88b9148989f01d4312866b0d0e22443f580692696039418b90350206048c2679280956b19fc4a9866b062e326c31b93e5129503f659f80fd137a2ad450640fd80ea18949f680fd11092f96a4689e681fb40f407e8b65a29226c259fc947127a2cfc4a94b5f816a068c68c8b5f1a322d9498289bc96cb238c68c84630c4a19ac9f688871fee2d941e4941707612d9631293ed11221fac442903d0cd616a45f289ad21ce2d925f2c5a900ea48d25afc93d28b2254a05ac1a3016a238c4c6866b16be26343358981228625dc23381a520c2196c33f878907a22e56a17863719352d7e4c6893908c634644bb9067285e2f9423089890b52261c2d58e7283471efc0d14999928a4a644cc89ae8347068c4e881a3016a25e4a8489c2834702d40d18a0112fe251431293ed110a40f412180e5155e45248684aafa1e21ee44d78439255d068e0d180b528c522b622e9114834702d40d190d111c622b41ef90d108ae0c5c9db48ad927216a4335921a834702d4557846503464abc41988ac955f20cc49c943512ed22b649c85a908ba096c78d95471e2902d647180b500ba1efc4568bed112e25664e889c5167e26a2456c0b507af27443359118816b1efc05a40fd8b5255b205ac0b50f1241445f6819d11c60c5c9c883d701fa28344ac8953137a452407488c5104a50f4184829504b20f441e78489149e2e541738dbd28d622b44588c1c81fb02d44718bed27220f5c18b80fd020a507c5b788ada0a23f9c0218789033a18ec64d8dd3249242e41c58dbc81fb03f43359143085a26b21ebc8e308c6225c63b8b5e8677458ca7240fd955e279a05ac8e3115a0f5c07e843909120f5c0cc863b189e0c5c74d8a01141a096c781833b016a2b14a9c83611de13a6e46f8cd30086066431d8c4f062e3a6c4a287b90b52231446388a1212e29cc3aa8a6113f61bec1d884b5294e09546de4e9b833218ec627913e81fb237c6698043033218ec627867f11c6125485a92a70416207c914865b01fa23d404a845d04b6459c8b1878f1e163c5c78e82870f5e3a6c16f8f1887af14141eb48ad9d8a22b421c83d798e650d44de83d7135d31ce18b893d128a254c3c18ff90cd64c8c462894b104a22848948be901ca46c47f6894c915b3b146399435137a26bc22e83d78cd616a43dc878324fa230c2f8861d106222b41d883d7207626b2a1ac46101d243c446288c7104a425c403953b140216a4a1a4c73862e24f44a28deb032a096c3c18ff9118623144188825076631cc18252b594e6272a8fad1f522893bd613d8e2096f7180430a81d687b327e41ec89ea8677280450689f306762dec77a835986b24ad2471c3fd11c5518ea3189d091c7238c20083f7085a27044be883313c952368a189ac91c7238c4e2840113020fdca464bd997b2451aa4ec42d12f952564c0948d906627d25eccbd9118543464c0894713ea1894acc90d127d951f64198938a8d7283421689f2a8c72804419898ca607197c327855f05c61572843c59d062e1d4a652d303210e32941478e16a77b27cc9de89bc9d2f3a5c4be54518afa15fc2678738a88b43644f25431811605340ab85b315d550be4c29161862e4f9289dd16113a1376e1c8942e9b9b373413b8ddaa23324fc4e18b9313a13be64d489c113862fdc4e54ba78a962e9a471c7bf11c53a5e4bf911912ed37ae49e845f12892f7e5ef947296f737ac74b492f84c60984355801906b9238e5bd88e31d8a26344e8883322762802471cb7b091e0fdc23281a31d8a3be431288e322ca270a471cec508ca0fdc0d18ef90cd65424a188945042a238c95789fd01ca24baa18c62527da22243fd8885207a0f5403a90e703653be64bc897f04b6117418b8ef8a1af065422f90d71ff150ae713913908c2515c4bf5139832a44e47fc4b7b96f627444de83fd07ee27cc9ded11914012dee200848f092212141fb87a30f4245845bd8e2792ee2df64d78833a8b620cc86c4b7ba2c2))) (q (ReplayFast.packedGroup 6 0x43e40ca8029215a0394079829b21de0ecc32693c882cf0ec402e832d11c61254231801102d210e43df8167137a27cc500866f0f721db41d788c11a823fdc21d85db1439059e1d8861d0cce172402e832d11c61254231801102d210e43df81670cf2071c3e988090352451491388c11fee1764aea84d8838f264c1f6863b011e427c87f8b8b032e1c1c97192e12239059e02e832d11c600441d8861d13260fb42e4849508c618ec6ba843901ae10ec404858502ae054c5ef8afd02120a740b384c50352489c3e941a98b4627e20b3d3ff038e4674ac1888c802306a40b380110c5a172c02e832d11c6125421c87bf03ba0414aad877b0bd20e741d0907306721dd41e28a7909fe28044c689bd07be435a27fca412ba231da1e2c5cb0f12475c1e284fe9483261c46589888eeb13249cc847483bb06a40b3805d065a238c24a87bf28d610e40ee866b19ee2e3a0eec439130225dc0ee866b20b506a652081678022017419688e3092a1efc23181a902ce518a0f9d201118906a602e832d11c618b43ba8a97039e074c6ba81f3011e065c5af849d21f617a43bb94052239059e02e832d11c61254231801108721efc0b3866b155e06a43bd839d067244ec40185f10bde18943dd897f1186096c89b41a98cd606a44db8977135e1674312927e835319ac4c881a8955f4aec335887b8f9651dc68b47cb92fe2fe44c2416780ba0cb4471849508c600443168775152e073c0e98d7503e6023c5a1819716be33e424e866528e643ec77c829b0bd250046e040118022059c557845b91c6017419687bf092a10e422d83b1131a26f45118d41141a06440ee887b2292289c46088c5118e1f2c45088070a3207d407292bd13a2287418b8c6288b70ec49c38667171e450c22d89b69bd7116c4c34aaf82ce004402e832d11c6125421c87bf155e017406b832d163b26344de8a0d032207748a488c7100e07d407280ef163a054a557c05d01ae059c4718aaf270a041400883b1065a12541a3c4390cce11d41a38b8f19ee378ea17897899ef453468b4b8f9302515c4d843478f12199c31b85b926c64ffc0a980e5068e484c5c794f51763450c4dc4b8f9362517c50443478ba206841a38dd282cf238c008805d065a059a58ec5af144d2c2e4fa8bf914092abe00883b10f7e2904a358667155e2f94aa68d16955f52744c04a4180ba0cb44718167892a414423a401180ba0cb4471849508721efc231801102ce518c51bd38729ae200e89d8e27100625fc4c8d48b1a2d200ea2a8783102a49f20b3c16711c6017419687bf00222d7c24a8463076210e4a9c90f517de53dc0e784bd0c2a2d0c4018a1d13a2280477d8a229007200c404c3b114c2221481e90f10fa5200e2c28a9d27fe2acc87e416791c6017419687bf002219e45af849502ce200a0d4c9870e4e06a2401c4630fab44eca3184159d2e50ac1f183df13c9059e02e832d11c6125431d8a97039e074c6ba8197093a51cc14d8417082a2c7487e401180ba0cb4471849508c610e40b3801100ba035c3df94630baf0ec4337805d065a1efc89d942f1a2e2214083903d0fa6175c5c7944c8fa70ec433784b88baf51343ea80e507be2aba008c01102ce017419680d70a7a238c24a846308721efc31d953917de53dc0e786171aea063c2a780e502624ffc87e90ad24260a6c87782e50c9a109419c838d0f4e1bec1d8866f0bae12e452088ad146d175e2eb877d944e28743e989d08baf0ec433783b329ea27f21d9c7831ff2230c4638831100e0ecc0fa825b0c86480c4e6454f81ae2e6487e90ad0536512225cc9af17f226d20d4c97d075e25fa008c1f300ba035c19688e3092a118c3df8b0b227600440a6815719aa16bc57594cb1d3d0046471805d065a1efc24a846303e6059c89d80d7161649442a7813100be2bf457d80970a3a004402280470abe06a425c8dbd0c921e7ca72454f80ba0cb4471849501ae118c58581530a9e16bc3a0454f80ba0cb45d841f380ba0cb406b853d11c6125431d8a97039e074c6ba9473032e0a6c20b841527b243f458e82ef0a9e4ffa0b3c05d065a035c29e88e3092a118c1d884390f7e18dca1893f50b722c2c042808f27fe054c85680e50efa33dc909834b02ce0e740c787670f2e416424f880303e619bc3dc88c11fee4ecc4c885d6900719bc40188091fee2324a7985d699ef1b84082853d02121d0400f829b0a4206a4175872d111a2a6c32486071fe643aa54dc88d0c6e0cec121935a8efb16e49ff80d70a7a0214856947326e20a7420b802915fa04242e891dd210a1df2206c15f0b662a6a1e6c3cd07364db419c82e5052a103263bc97f135e43844fa43659bee0dcc1ba83651bc531ce07480ed13711b0e3619262989f33dc1b58cc4987b45244f34c0d88c20f8c18b8f6095872b0c92346e18ef20934255872f0e0e1b825dbcc3d22912e5612c818f079d0f2607485a91fd20f225b5c45d0b152d7e353823504721ad4a0c873109120b9a55ac76d02da56a24ccc5a912b32edc87848978b5249f240fc0e5115914ce393853325b116aea8e83b0883f3b0c04d8de487af279422f89ac879b0e840b0839a879316a48de40b5a5ca24e202ec7bf016a0f344e8805d042225e449f83c916d627121e4c0b507920f3402e821112f2274449f85a9287e221c7fb9039277627047dc83b0879b) (q (ReplayFast.packedGroup 6 0x238cab0843903e71e0c419927d0b3a272a0d3c59d140d06063e590bd148105de02e912111be05dc61f92d3218105f635382350d6a2bfa0b3c05d11c60044ab0846701ae05dc0b3946282ef0174196853d11c65584890846519a630fca4c8bc882cf017419680d70a7a238c0089561224210e4233866b02ce05b40bb877b0bc621ea0bbc05d0022238cab09121065a085406b853d02ce05b4335843908ce11940c087cb16160f645b487b882db334c0bb8c3e82cf19ac02e88e30022558419680d70a7a0854890843908ce119433f83b10c3a05b40be8167049a092c0f9863727ea16e404281a702a603e40788203005217441218a9b0e5a158424f84d50bb2186445e887283e719ac3e581f313f245844e141f38cd61e0c419927d0b4627220d3c1690496017406b91210872085433f832d11c618dc9fa85b9010a054c0788203005217448ca9163071a1e9c3c083ca82fb06040be41a397f227920c0c0d70b724d8c0a9947301e22cdc947416d80ba238c0089561224210e42338465293251ec0be4025862e2ffa008c05d0022088410d816d131a26f40128a0d02f355dc8f8402582da01740088221043600944de8a230ce2263448b817928c635c41d8923b0c4221cc0d14179944619c44de898d1a82238c4f98ab5075e0ec4500862d0f12118c230923b116a1ecca3387671f3a3e7c3f987a682db01740088221004a086c0b6862527da222c4509459136e26a4393908682db25dc40a895882cf077400f92ff25f10096012805d0022088410d8167137a26340c8805d01ae0cb423090f111ae231c51388070b5e1474a2692ab01ca3fb4a288151175a025a0b3c05d0022086c059866b00ba004401280d7043641340b3862527da2214443903d1fee18940d1899121b226ba0b3c66b12ee25e4a17945f24762624442851d1fbe3fd2082d23b2849009602e801104360884012946b016719ac05986250d0e221481e899116c902ce4c0914312ed02be3d88dbc804b009433b805d0022086c571832d01ae14f411088e30faa118c1a98c6f0ece0adc17791cd0e4602bc05989f313a2263460689bc816719ac3d988bb212e4fb43128de2815f12a4733402580ba0044110821b076200947ef89f313a226344de876d07c605b43fc40258762221c7fb8885207a43c44d68fb912ed004602e832d11c61254012847502ce02cc00884390f7e069c22d877b0476475c37d80af137a288c4e890f1062e23144508bd2815f475c0c081790c5a041419c81f3002e008c0669389123e02bc05882eb1e7a19945c791431762232c4db43398d72199419c8b8e83e71e24863870519be22fc359873d0819069e02e832d11c61254012847502ce0414059801101ae14f40f987890b9618b40c0877b15c619dc25a91d7151a178c3848fdd0d521aac9428157029a1eb40d3853f106d07ce02e832d11c61efc21c80d7163a04141a383b0804b017419688e3092a118c05984390f7e0094a31866b2276200c2f786250f7607cc4c3402580ba0cb4471849508c602cc3df946300ba009419688e3092a118c0b380b3002210e43df83b30ef6178c335913b285e26445be43b380ba035c196818526c6175a012c05d065a238c24a846302ce02cc00884390f7e05e4a318a3700ba0cb44718167002205e424a84630166035c1a5815d03ca17440138025020a10e42eb93f504861b84805829d1535059e059805d065a238c24a84390f7e059ca35866b171e10b45f2433999ee26143118dea83bb3abc177416780ba0cb4471849508c602cc3df94630166017419688e3092a118c3df8415227502ce00880b302ee05fc2e585d302ce18ec02e88e31aea0cb43df8495055611d43c49447033a56ec1c4849d1f2e054c0ee852b0cee12d42d792e30e821bd45d38a8d065e374c62e8b2d1771077602e832d11c616fc33e8dd32a36293c9ee41c78e82291c53d8aa1062e4682059c16700ba238c19687bf092a071ca9c80b3122a245c4de805d17de10e41968475071227443dc8a1d062e231438088a10efa1d5490993da8167071c0b3801100ba2fbca9c8105076218ec4718d75065a125421c87bf08ea1e24a23819d2b762b4c1c48073093a00a40ee858521f24a3c9098a4f1ba602cc54f8649242107760828ad3033a511c3c4863b0c3a199c6ba816914c249f44428887111217d441d8ff7229e4a0c3b387a70df60e3c27483cf140a26d41c583cc838f059c02e832d11c61254a01847482fb199c585842d13ca2fe44f541678022059c0bf805d065a238c24a84630c7635d43df817d038e4ef44e8417d82fe0174196847716be05f4afa890b2c0223cc5fb88f882fb05f40bb817f00524db46eb41c78022059c0be817700ba0cb4471849508c618ec6ba80d70a7a071c02e832d0876238c24a84390cd612e4335805d065a10ec97889f916d243c20e3c0d70a9e05320b3c05d065a238c24a84630c7635d43df81672a722fbc13081c7137a245c48a8a0113a200a49b690ad04b622b418b829b01ca03bc7818153017215c451341c780ba0cb4471863b1aea12540b3953917de118c21c87bf038e2d7c33c81dd1012161454e93ff242643e20eec10521fe308c305815f016e4db485682e505d6093484041c780ba0cb4471863b1aea12540b3953917de0ec433384630872035c21d853d0fa620242c281a927fe) (ReplayFast.packedGroup 6 0x275410a9455135506c60d889df2aaa278c07684ff0b7a16ec4ed89dd10ee138a27fd55513c606c44ef80ed09fe4ccc344897b0aa226aa27fc1b109fe1cdc8c0925289c722e44f041b189fe55544f189d901da06c44bd933306364604190d2f311c106c6aaa89e301da13fc2da863323e626ac4ec83210362436c271940f20fa03b42da94cf0266164618d8f8489c72764aaa89e309fe03b42da91f3135618cc19081b10a3a19d486d86270cf623bc4758c550aba4e04093849f0ba2533c80984c5099e4d44a61885d03b6190421884e32002489c4e986fb20f23d344ea41b18c4e135c4ee873723023a14218868d13a616444f095b50d7205a44ea83dd0361164626b85d309423ed48e092591a2913feaaa89e313b213fc4d580ed064216644ee93330b210c860768321043a16464bd89bf0ae30f94a0544ff81da085c8f983210b1e277a19ac80122650c3e07685930b3a168c4ef89dd21da276a10fc7670f5e31f20f6c66b24f903b607684fe820f188c95440ed83da278c05989d92b6607b44f180b313b203b44ed89410b4a2244427830f0896120408389ab23a634644e9822b02de4b9c4f0410781da276c4a081ed13c6523c2d240ed9282087c44280ed28e226aa076c1ed13c6250407684c90ae219f42c881990fea278430e8107172e2752083c63703da278c08389d9043e22443f5888b114203b42c88571099219f40cc8619128219242d491c7061e0cd46088885207a3074951910f2499164631b81ed020e276410f8891109e250418780ed099215c433e897b0456234c4ea81a50c320cd45b7410783da278c4a080b313aa087c4428107207a491c4d58591155a25ea2c8cec5247115c63c484ff93aa117410f8885207a451210fc1ed13c62f1c4a041eda4ce56cc0f689ab043e275481c843113a5087e4a0831901da07b44d58633205223144508b5b12f6084c19093f30b4e46043a941ed92820c64224842b13ae538c21883d513a625040748a5f13aa0d143c480e921e223144638825100e0c245ca908281db277c4a0857112f603b44f181ed09fd03b64a0857112f603b42ca85910642084c10f89ab13b211340f8d0f103b207c22cac9410ae225ec2ca8321042626ac5a085f711ad16564a0857112f6131c5a084ff89fe26aa2b8c59701da15c44f191f70fca226c2ca90050f6a47444ed88c50a3621b44ee86750ad716dc2b5459581da15c44f18551135617d43c18a8913aa112c22b81a513b2275c10c90e28ae3165431291f7231515460c888d689ff250427f89d91d8a2fb44eb89d5228e23144128551137d13fe4a084ff13c6153e2ca844b20ce18f454485f523a113fe10983210b22131c2258a8888b7116c24e44e980de43da26ccae712b628e4207815889ab3e2c25ccf850e8e3e3a24ecfc30e963f3222dc74d1f8d10ee84a8d130ede331a213c4611365105620a82cb0592351220acd37059e3862206c2af1a6217546b543e785860ae46f685d51e710f666a68d69050e35ba1e6c7bd055e2492196cf791be617547c641f3891e12440c0c181057e0b2c72941819c1a0b1470c40b59a7a0afc69b40b3816600440c080b5076207cca909329282a277a0f9c0b303e602cc05a801122d626ac1e683e706590f3605a916b0022060405989ab016a0044a01832c816702cc23381a5016a0854008916b265208241e683ef084e04a43c483d1271610ea1e6c0b5121e02ce1e6832f01650f36231818107621874335801107ee3f7c4438ff7079a0d14836918720a62fc2197c181016a0f64a0183f5043600440ce83b10c3a1e2431d94f71fce05a41978489081a1e9c1f6c76707d910365ed83b3071f503c3668ba2865f0674a7b863b0f1237541e8832f071e3d321ecc0b50436060455140b5816a060400883d9081a275c4a083b10b524534530440d802211dc762899e816b06041d880b5081a3f7c44588a1082910ee81a820a816b0f645f681810762004492f8fdf110e222c7fb88a1016a10562d48a4287b300441ec8941135606042d543d98d0219ac1ec822503020ec430e83cd1fbe221c7fb941701651036217894687db1ca442843d983020ec47ef888b1142221c43a83cd0cd61a0431d8bfb167e1ca41918ad70df63fc47a643cd83020ec47ef8885086a48ec4d641f3802219ac0f943cb9c920a3c65743c5a742144a1d9cb4d14c50e2682085e486a74c449ae8eac868f463446e433980220cca101d58525dd07ce4eb9143135506060c081a508ce4ee20c0c1810022080c19c81810cd600441a383530ece10d45f181f286a70ce41a3862d0f120fdc3d386fb21e223144509348868f19ac00890f11332231c4a090970712572219cc1810022080c008832d030210d40b3432da8b225ea15bc4b51cc9080e4d58435135907ce4e987290f6506061fb81810cfe119c0d293c2830335c48e480b282fb115c22e89f482ef2604a2a89f482cf51644be405d81ae19dc3b840118f7e017419688e30022558423382030302004402e832d11c60854ab0816708ca05f40bb843908ce19ac19c8625056e189433581f2867329044d087cb0b6629020c0c05d065a238c008956108ce0604101c46502ce05f40bb94628303017400888e32ac211942338439065a08540b3817d02ee448406980cd235619ac0c0862504060ade4fd8acb0f71080e312866b00ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9677382c51d75071e7b486a51f1102de00a83670022086c8b98bef04a61b4c3088cd5011e410436e95bf0db21a8411a8495087203b43df9583016e1614827813d23da14cc152863b05d2184c3c0886f063e0c340e387011f150c361d8861d03d902de00a821b092a00441b3917317de094c3df830d0da6184466a808f01062c8c82086dd2b7e1b6411a80ed0c7654e4a4c82e908ea43f4304861315661abc54f8679016e1ab2357c015260d1ab660082bb058a3cea352c27b1e010c361b38011043645cc5f782530da6184466a86d90d42125407682a32b0614cc09e830d09a918461b38011043645cc5f782530d3e2ff47f3926886cf086c00880ed06ce090c6a780ab054a1a8435480ab047218ec6ba82651b7a1c245d190ff213e073c2eb829e86cf086c008940f0c2236f41b382628c23005439b940f21620e3c36687090c761ad40eb85b929e24d8c0cb8bf30051154677782c51d810ece00883b301d9107e1b18ec31bca3f5c2f28051083e15440cc8611030d1a167b6837f1d65184630290a30cee4c9a2ebc6150c0a45a22a8cde50bca00342eb928a883f37941b1841f1d86179402480bd08321844352953d0aa219cc342455186c63b0c6f285e50092003c7eb86b10aa200443e046a586c6192c6f285e500a2181485186858bae061a2f2c3631bca3b0c0b085e5030517de16582cf1aa117d61b983771dc917962eb8de48bb7135c38445d9802a18443058067215a408c01445d7836e2aaa2e4ca6f1b7916fe31d87a68b57182430790ca8b2b303c8af8b4e84034abc6b182011fc115a616e9040806300c413789308a7b3ac41648d7289333b841648d94890f0b3c6a1445780220c44076444592aa02cc48d43ed80224d7219ac0110e6d05de0bb89b0861f25d418785930b2e25ca187c97512e216a455242ed80864812173d58f1d0908fe11f8901086223c214bc239046a14f494680ec84870b9c53180ec847f00440768435002203b411f89230d6a08e4357873d052e115c7a3423f802203b435a8239046a1a9c399848714c506be3c18b6a835321243fd8847207a53cc89741a38d3e4b320afc64d2561036e00a823924c1026e66c8f13050a3a8a049c195088a187419a402384220054762801101da334c2008169012640ec1d8861d0cce026c06d8a81293210e421787830045036e1f6823a81373b14059801101da10bc4fa40938802066476280b3002203b406d947b22e6024c4fa89e5138608fc18f8297123a0ccc75340938802004405980db22e6237c33f8cd3008653240cc824314de3b1404d809313ce3c1c4e240db81b60376008843501d9036e059801101da036c4f281a920760c444b083b081b7005476287830126279c50288fb2076188c5409499076210e433380228127004421780ec804f27944f389eb08a6068a011c897128d00769128be8802b007400880230d661a9400a873525f6009c2d54015802a057c35986ad0b5e4fe2013d3ff002a04dc5cc401d8f822e7400ac59511b6036c2ca8499002a009c011801d11a206bc0b485bf2612037431986370456024c483807719661e642ea8cbc81bb036c46881af02d216fc013801d002a008c9848621120a03742b4888911221fec42782ed11ca064482488e885db578c83888f881bb037406d88d1035e05a42df8027003a00540119309120a0bb42ca85c9061e175c111430f9216126435986a50e621c9cac48e9281bb036c46881af02d216fc013801d002a008c984890505da16540af84990d661a9418785c901ba242c39885a10e4e175c11187df1cfe16c492e45d7abc62d6c47c45c982be16b49ff430f81b623440d781690b7e0bb40af8499122e15a42d4888b11420c3c3aa86fb20b2241c38088e8861f245c3b38027003a00540119309061e242a2dfc0db120a126431685e90ef610c447941af81b616540af8499002a009c35686a5003a024448288e907ca01d40d787fb111215a4af593e1030a241c3848ca28ad3245cafa86250b521a1206dc0db0d4a004400a825281b71acc00886a50e66004400a802301b615a22d5c2a50a6516562d587bf0b5600440768435085e23cc47e8ec50b2916ae48285bf0c76057c33e8ad3002a009c011801d11a223d42d593f312160bb422391f48b5716ac48b45bfa722084c1088917120a16ae00a8023003a057c33e8ad3004e23d42238499255210c430e88f32bca4c222cad5f502be19f45698499002a009c011801d2bca0ec448b861d11ea410c47245698d66008c2a8c2a5017914ce4ce82eb85d603b2176c9050656234205ec2ed017a03b227fc51f20fe1572271c77905d20e82187c61d0cce14ca10fc21f0f650be62329274836311340d842219fda039498f944c8363131c3dc94c3118a190c436856882db1e24650410787ba434c17c8a5e81db03b44ec844b020d03b608380ed02da26ac10a95cd08ba041a0b6c461020f06c427189e3016627543359145118e425c0838d1712f5041e27189e30cd60c3c4f0810713b606c405989d5044203b447788eb02da40eca1089ab13a62fdc4ee430f820e276c31b81b109c6278c05989d50f06088407686670c3a0c3c4d5945512f6100404790ff039e18540b48ff903da23042c291f8820f06c427189e30166041c4ea44e38f7e06c2187c30f03d9088607681b1043625ec11089e30166) (ReplayFast.packedGroup 6 0x127650b842b141907ae36c8a36802b19ac341944b130a4fb42198015270d07862b0855f0db2147c399405d893a085422b805d0b5e03e428e8c2b2556514486081e114861854625405d893a0044ac887bf046a085405b81eb00ba02cc53585f7009e2b6c1d8804510761d0453c90e30bae13544b04a7982fa23cc6c782b91e8d29ae0088465085e52544e24a6793d61c044e044d589aa289c2c78a1c89ab168c2c98a18893b1a243e0445b89aa116c3a4849c94c71dc43fa41e1819e0784a244a4f922e1572523c433085e280a521c23500521dd4029855e948318b479e4a3d85d21de41cd48cfa0da0a6c35642ab8556233a51bc2ab215d1a9e15586a694630aac97645cd85564b42076c5cd01d9278e155929287130aac1c44015802a03b21a9c2ab06a507760ee80ec868f0aac1a349e1a60603b24efd28f01d9202640480ec93bb2e9c07649dba17e03b2008c01101d92766155940e93af0aac83a49d58556417a0b5c2ab02d50946155825093a70aac95042a385560a8a4dfc2ab26ad26f6155926893570aac62649a1855645524cfc2ab2845267615591da8fe71fcc07649999bf603b212fc25f01d91f563ea80ec8fa71f4c07647cb8f9603b24c9c2ab1c8106d615581b493230aac51e497b98a203b24bbc2ab15dd25d65d680ec854f0aac153497385564baa476c2ab11d925c61558fae8dc70aac3714839855620e2104c2ab04112566155953292830aac858493185564d7242cc85901d908c6155823083130aac0c449238556455a06fc2ab01bd247e1559496923b0aac9aa491b85562f32241c2ab0905245e155918c90f30aac43c453b8a7603b248ac2ab21c9243e15594a492174dc4076490785564912482c2ab2371095e155825691fb0aac9e3489585562252357c6af01d923e61558bda91eb0aac9ac48f385563012478c2ab239523be155902a91d70aac91148e985564112472c2ab1509237e1558fa091bb0aac92b48db8556432214fc2ab053d223e155888e8ffb0aac3fe48d7855640c22b3c2ab0acd2346155900e8e5b1cb407642e385c603b216fc2df01d9092e12580ec85af0b5c07642dd85ba03b2170c2e101d90b6e16d80ec81b3036407642d985b203b2168c2d101d90b5616a80ec85a70b4c076429d853a03b2068c0d101d9094e155825286630aac198433385560cca150c2ab05411cde155873681c30aac07042ef85de03b2397c72f01d9093612680ec85cb0b94076473385561cca066c0cd01d9034e06980ec85370a6c0764107820e2d6a06bc0d701d9233e32d86550cc202a49759075039d22fe00880ed0bd221ea45ed51f005122ee3b887a69173000415782b3173522be1c883930bd1225e1a2839a911b34f41628d44911322240e782cf1cda377473b83a512fd22261678e6090f70ec4206c40d05860b146c88d9b0baa34d242ecd2f057238ec6e785d51c890f9e1f38a30881b4dcc1678d3287cf0f9c2068d3288c70ae46ae43ef88c60fbc8369535230d20ee06a85f6906f00440c080ec85f300448b581e305f11a6634c930c902b1c6c19741ef80ba1efc05b898d002203b4394831121e2230443a88c7100e231445087510df61d4c2c2819108c2004407688d703de5134513863f086a039428e857d0f6627cc30086130ece0ff43d3405d8f7e0044076805d016e10bc506916b28c501763df89bc802b005402e4809802a4e4a401c01525ad200600a8aa8818f005406347f9802a493a065c01501951fce00a90e88fd7005480347df802a41ea12fc01504bd1f5600a8c688fa7005453547cb802a319a3dec01520951ec600a8ffe8f33005480f477d802a3fea3bac01517551dc600a888c8edf00544674735802a49da37ac01523551b8600a90988d770054a8b46b3802a43aa357c01526d91ab600a88be8cf300545334611802a42b22fbc01522b1126600a907888eb0054888445f802a40221ecc015115d0e3e00a900a865f005435d4029802a00a210dc21b139102de20080b6843750844e540b7816e086c00880ed0f7e27441978023138626a422f89d113860c4486c866b0f06231499188a113922fa49a4808f177a272a05bc21b002203b405b838f0c7610047f38d7503ae180c0e78261032e19e424c85f708ea005400880ed05920acc3538bab0c220f648588715190e0a146b44475802a17dc00880ed071e100410d863b1aea073c7f3826103ae065c301867909321a9c5d5847505721ab438a91b9216216fa353c6a728191ab66608e9504f23aa22fbc01101da0e3c200821b0c7635d40e78fe704c2075c0cb86030cf21cdc24cc6a50bee012424c82cf1d9e3a8413c8cca8d4b0b2c3528d0304da335a352c28504de3c422fbc0150d5a1abc13c8ecf0bee0aec3528ea88d5f005475082cf057611d43528e948d5b005466582cf057611d466086a584724dd233cc2e92bb1126623a82cb19220a146c44475990a352c13c8d50871f02dc247821b016e12641c79215002211d2308c28704e235721c7c49900220e3a1eccd571b0e0acc13683d9186e357a24cc7bf002203b405b813b0932086c20a4499816e04bc044808f0292086c00880ed046a41045e6904517b60c3434f8bfd2a72560c7ca8a9f0e523f04791827b1f4511d6a078bfd05590d9e24c82cb059e3552186c13b188d02de20080b6854b0a9415f82cb1f11)) (q (ReplayFast.packedGroup 6 0x38f41598e148be317c473645f39cda38b413c8cb88be338b413d8e8a8bbf177c15d82cb1d55177e7a582b31dc116966ca82b91e95163672182b31c35161e1598b628ae355f4939855b0152264a2b6c6d9009e094a2b5cd9905923bb22a7cd5b057e360a150c907121e177c150443d802a27a21e8c7bf06610ab61e682ad05860afc1578e0b24f634ea156ce3305720acc69e927b1c19091e0859272847b010402481ce844306d4007949a843f18740d8420b855a27020d9c23d0c3106c64d6904313c9009e1ea821e802b009c4d681b1002a27ac2d18918802b009c0d889ad002a250ca45844d24dd00560d881b3110a29ec0d881b3110a28b44f6823f284200520d9c027291226b20d8c9f3004e26b40d881b313ca1e24105810b259e27bc2d8822112fa0fe40ce954b0cae487c7f5934b07a210cc4b7890b26fe4f4412342218362009c4d6820b259e27bc226822116da27b2105c1b313ca06c44f9820b004e26b42b889c08417250c4be8b3f230506ce81488c9109e009c4d6844d226627020d8c1b1004e27cc4d68943259e27bc0d989eb0b4e082c3918c5501764f8a105c027149a26b20d9c027135a06c44a189eb0b4e28a44f641b193d627cc01389ad089a1ee446288a1036225f499989ed0e4e1664533874e8363009c4d6844d0f72231c40388c51142230c3fd88c110ce27cc11f8191298647c4a26843303b618fc32189e701ca06cc4f680d7041627bc2c781b0841719d4319901318aa1854303872f0ef906ce31387270b321d4c3a7853708fe137c0d941af910a4fb4ae985f12369009e10589e5004e25f40d789f30c4a090481f868a848316742d485a30b2627b41208942835f06bc013897d04162794495894323e61a244f7858913d906be0d789ef23e6250c1958027041625f45ad89e4835f06bc4f68689004e25f410589e5128606bc4f6832b0cea234c2b68847109627ac43587e7114215aa0d7c31b041627943938753113640f4814402783320c6c0d78943041e009c4f991f3266627bc4f68eff0e4e162433880e50ea6081444d81db0be509064f590ed13dd009e0d78943041e066410589e5047e436446288c710da425c12089ef0b0e009c2c989ed199e298407289f116d650844f541af841627940d789f30b522e4c5cb90d90a9e19943348623118a27bc4f689eb0fce22848e341af84162794109863506364364462886d114210f44f781af12264c544f6443da7e629cc4f642418332083c8f990bd13e616944f5402793ce27948a388c7212e08fc2c988cb14c227b44f89421004e27ac31e858c84170904887820b1716250c1958849034a19fc23b8789087a08ac319844b104e24442d389eb2a960cdc6054911a9d2551c2bc8c490c31209e4f78741122110f60d288490f120fe41e88259048245444f9910f01ca2e2c4a1832b08960c249738a81104d082e68c89e7087a0694424820b01ca4a9c5c58943065630f446288c9104a213c1848259290e4f3a5c5c477164e21248878d192af203e409a89f313de1d042258faa945b19a4a8345a5a45a08fc2d2936f128627b407c85af0a3a08140cf92ab145a00a2424c47708d22c9a3dbc191089a12044238849207a1fecab887b68bf706542fd42b5856a48da45dc23b1175109e225842696fb165c9f74389a9a621821a3c389068d2dae2c7919a86d30da492048dd91ba004238ec7630e3921e601f93f680d308dc034481584722052151c2a30021219694e801090c34a34172423b847608fa3eac3f10fa91fce2c788608f6350643f9449b8c0e126a307c60f0f6120e62e888388cdb08ec43c46418942219443995e70cd907c607781f08bf717ec320884c85df353c1774b178c9a2c5a0d4c1a909012da60008b65855e0aec60c4b5f8812102c7ab4b4d88fe271a591cb2311ad2d066f28ec3030e05849644aff9a060aec66e471d88361c7254fca9f17360b145d94a9f857e0b2c60c4a6b97ae1ebc5ee42cd8cb2195c1668afe907f3524744811d1cad0e0e02f80da821f043c1c18d25023a367a1c1c1170705044e41f8e4f1b4a044c65a43ab94d6093c1d58a9f19292cfe4be821d12852c8e1a28bb4953b2c8c7c14a6b94d62a7259bd313166e1a9413e82911d312cde3529313198a09ec65f4b2d965a0b141658cc2965b33c415f8cca96470b2c75c40b596460b0c05a4b23816a0b247064b1d9e323b5c1378d0a8d3736541628d7c867b41ac3ff833d067e002434d829880d3029c034802895df184421243ab95de0eac1274b0b920e198a57fcc6d18d6198a57ecc15182e198a577c3ab19012056373881495c70d141f8839895af1e242df4ad3920e158a34ac6d10d292b2e6a182c91c292ace02f9334955f551494481d495571d8c3d64aa995520a341438eb495533b241418f60812f135c04b4aa5a67a4172551c1c104552a8613f8cee953f045c0888c8894d704545354a9d9a56047c5df4a9b98e23f52497c3b7125d2a5e5458a9705123aca3c2c785065d2a5e1478a8a821f393c6a1810f1b492a162ce8593143d2966047863b0b66132452c93890a1e1e8484f43c980e60f222c6d5ed118a21b42c64a81a12e29ee7ef89f09347187431289a294f317b48ff889a94d70eac695810d1af9290e36c873292c30c6c509483b9ee63c0417e8f3e8d073e447c387471f1917de09381330a65) (q (ReplayFast.packedGroup 6 0x2dfc05186c284a30bd45a241ef84a2123c2dc86570c9214f42b281ef0db211440008715132114f6247855304a216e40f78a3b16d107be0f7917e89270004228c2b9055e2bc2128c251091a195c32484510aca172c2e7825128da124c16c80010a562b845bf8b910f922d1a128c4930cae1924228856505be08d42e787d305b2004424785b70b72135c303860b0bfa25d429e94f70e0a0944289453d8b961744304860b0bfa06141c8839703ae17142df44b1851a2d32249c6570c9211442b282350b9e1f4c008848f0b6e16e430385fd09262a8c38285128927123c2dc80110b6e08ac0d586570c9211442b282df046a173c3e9872d05b21b6429585cb092651b48ec8b4f181e30841c0944089270044114822b046a196c32b85cb0ba217f44ba83ff0e0a2a4c45d8029292202e40ff91d9169e300c60387cd1815114624785b9046a172c2e886070c1617f4025880908a2021c28984930962555ca6544b180220b7417185cb0ba24b841cb81c3096212d660c8c4115aa0a2c5a644b180224764ab24493a24e53c41c894d888a30b8c008848f0b6e16e426b86070bfa08ac1288b890a261ebc3cb8b9084a308ac5bf82350b8a2e1435f825108a2499416e940900022dbc17a8b1888a32dfc29586570c92159457082d924d60002128c25108a1123e32b86070c9217f42ae855f0a1e143447c82e288c702cc1ae445195c20b0c8bf8b6e84a30944932846300021b6415793a316dd0946128858708a109461288463a4ca563c5c44451a6ca0002222c5c90405110644a8010882b35cc1578d82836b4bfc0da441395e20afc57243f787ee0b241618eb287ef35dc15f8d5087930f241f7c2c305923afa1e8c2c91d710f262a7801085f30afc6a942ed87ce0ec215bc53d05720acc6ad42ad84ae293a118c6a90d3e1fea101c291158102be10180af0402218400887370aa62b3c118823d8f2e3ab4103c74d05f102be1018011040222e41768a39055a02bc43082b70f7e08f42b886cd2afa15642a9848b0dc649cc05483ef015a0f241d081c10a22081c56743c9a78a2b5c228423d84020044430957d0aa62b3c2ac80410092482cab18206815f0ab415b80110406080443082ed117228e411e85710402218415682b70f7e0044519820305da22e451c86cd00220fbc0578973015a275c0e740af8402125421c93c50c762b5c2df8413015e180c866839b12ae28ac1e48a54855b080400882b7040621841f782ed117228e420a849507a225cc33083f7278a104c1cd82ac882b0bb422042f985f257e21fbc3ef13250f461d082ac85f30acc75f42b787fa004410082b685db0bb417c83fd07410d9e209841121950be605b820110c201241b3848511ee004417c820286cf0bb41b3820127190d9e1008861016e012424888f70022080c100886105f30d9c39b42ed816e0804101801107a2080c17682f887df156c39b43d190c2236c0c383678ab22a3217cc0b70f7e004439b89f328a602cc4d1866b03610bb605b820110c200441b18209056f1244156420b80220fdc4d0835c84130d8c76190d51bc9080e12182018022124c0f782012b0e004419c8737092607bc1008203028604a418687410b1a0042100c33903de1224249848f002208e410592a7126a0824871877d05f206d494e88ef255e181430a86a10d5204dc094836704022d643cb870905da0e82105c339016e07bc249848f00220adc39b89d9036a1c5400b89410e66241413284b525fe37941d0820a856f07bc2498011082a0ce43df80b703de1224249848f002204ec055923d24621a8435483ef0e121e5c1e882b7088a035447b8de5074227cc73c80b307ad11164bb829f04ca37941d088e50d4a386215bc2b701c20a7c25843ef802224c405b801107a22cdc56389ab04ca01b405993c3205a4bf455d89f287a3111473c430d8a3a510c387830c868f1ad439e430d8afa15fc267873c84a32e241658b62840f081c2d485a71439081e4a585a312a508063a3856a83df004419980b72b221224249830b04a207bc10089790e5219ac79589850b72081c1868561241a1442100c489040207bc059825100220ccc3df80b70926123c1a383d100ba44ea1e8c0b307be0174a2c89ae868f004405989bd068d081e19985b92b2214a40f592150db20784a1b85d7029e094c327820715d50d1e0089591068e14a42b68e3707a20fbc4e243d1802215b471b8529016656441e883efa7964b042f5863c87a327d412d84631de50d1e4c7801083df094400881ef0665094610084890926004439b83332b1e4e0c4929581060204a46d342018912124c0088907104e0ce4ac888f304a20f441f783470be6159c20d85f11fc20804302892c8be3004424988f304a20fbc2478489104e4c6c8bb85f112aa1ca473b45f18e5217c22f9c48f0926122419c8347002228ec479825107de209c98d839d0dba246c91f85f2868f004405b88f3009e212412991030d424a7497f862d068d2126027838b214d209e00889070912124c19c95911476496c47982510ac215948f383ef0b5e193c33b9103208e0ec42b38849001e094c34f9011104d212600889070aca19dc1d888ef104f124c0088d2f059e3a423fdc62d11751df67f089350de917ce4448d468be339b471685f10be609b447c8e188d131f1c53f85a112c918f642e83b08c47) (ReplayFast.packedGroup 6 0xe5c1c5802b010206b414a82eb0c0e17f49a98513275a29ba0d6c6090bfa1e9c14a82eb00224c040d6850918860dd4178825115d10dd632c865b052a10941b4cc031782102c4fa42518cb2196c14a842508fe0bc45e28bcf17a2102c2988a98835b310c0088c2f0cb2196c14a8425081606b423f8bc113e906b65328a9117820e9c1458ab88103001c015824d002200f41c583970722013c0f784d7046a196c32c86090c160b7416882df000210940d68369079e09446208c2d161a2f5c20583a7152a295c04082790a122b521b4c5cb0ba2181c2fe86ed0e422c5419b93530a1e052c910818484a31ebc62f8233162506b630385fd0a1a144c0a4802b02e7004419b402b8bfa001c01e8391072e0e2c01586d30cd900f60b986dd04a226fc12881ad03de00f45788451059e000498d8c18807b09440b9803d0bfa181c28786dd03de0da48bf814b15c20b3c2c68b8886d317f4303803d0a1e09440f78333066a052c5c482cf15c10946003801102e60e4c305803d1ffa06b41c683630cb619641ba8429274a00042128c07169e300c55f93950816269c4ca83db04a20da21bac00702e60e4c305803d1ffa06b40f7837505a20b646038c0f18322bc49ca8535130d0dd632d8007002205cc1c9860b007a3ff42fe86070a1e06b41c68659000210941ba82df091e052c8f24375980e300c9ca840b130100f60d6800702e60e4c1c683630cb619642469215180e2d3c6078c03007a14bc16c8001084a0dd2297c1730dba246a246c1730dba246c0d6800702e60e4c1c6836303de135c008848d00020b442148c07169e303c6018c1915e200d429a88431396284442b83e50fe2537a246c00702e606b41c9838d06c6196c32c8295084a12349d28c07169e303c2978c0286eb102c1ba448d8cb2196c14a842506c6135c2468af515f22b74580852f881600f41bac01106e9123632d8659052a10940088363014612345ab8c591872309c01a870d08160a6450189c510420f943f7448d8cb6196414a842500220d8c01c823316ba3104616840b06eb280c4e283e507b6537c128c33d0fd908ce01c85351e1e210a0d6c00702e60e4c1c682350cb619642e8830b035a08cc000842504a250241ba8b65091a15b4284800700020c2c5b2801107260e340f785870816309c6168b2b18523094297811708fe25aa2c3c00700020c2c5b280110cb2196c1c68425072607bc2c3847f187230ec9f38c410a5e25a22c3ca65062a259a2b6c30b06ea2d9411a94090ada0bd459c456d8ada15c617a8b2a8adb004430386090c1617f4205854f05ea2cba2a7c47f051a29921bac2af05c5094632c865b000e05cc1c68233084a000401d830b072607bc57a8af90a66102c23f8335140508ce0d68007007605cc36e842904662c3448d82d88467173c30385fd0466143440a8b0e846714243a48b08835b05cc2fe86070f2e144a0b9c1730a9e08cc0d6837502822e420d6c54f046605cc21480011842001c15782e318f200445b0804b03de182c1288ad90ada0e147fe8c45051606b423f89968adb000415780110cb619642e884251862102c17a8b4500d22f7413a895f06562992128c54f046605cc2148001184208d4a0482508a9f05cc0f786070bfa483416e8513027655f2119c173085208cc2a7852916d1153e17187af18310dd611a85d10c0e17f4287850d11f21232119c1730852000415782e306ea1ebc119442983de42aa1bac173046a172c2e8801105c610a4246837512a1129637c8720891b021435744298022172c30385fd0a1e0dd44a881410f5e2e221bac329065629d20b9c00709ae08d430385fd0ada144c1ba848d154e14f40b9854f26022c3a0b9c53d06c6172c01d802d169e303c252885710b628542c387f10fc6282c9ea817308520024a5b8075139d14f6589803b184112360f785cb06ea28842fe86070ada144c369848d18be2c4c29a858d18f112361ba85cb076217f4303856d0a1e144c0f785710b2a123429e45958da616322b8d39f0a9f1ebc58643758bfa181c2b685130da6001c0f784d70a9e0dd40f780070bfa181c2b685130da6143c2b885950b1a1234008853d85a214f22a7c5710b2a2c4c2c6848d0a9e08ca2c6cabd05be0ae40004571861615c22b6c00709ae15b490a858d0b2a15c62b8803b162516362e58a150b1a10ac505458d8b96196c50a92150db2011432c8587007611fc57c838504a60b642124587880a172c50a836315e230845a78c0f094a00d442988570ffe1fc41b8817318060e141a28c0707ba27fa2bfc03b15f20a341398b0914fa2ba22b8c59500760dd22b6c00703de123400885cb0ada28842b88b0d00760204a038c188ae315c429a87af18bd15c63d78b128adb001c11984d7091a1ebc2a7cc5f162600e4421853500763c3c2ca82d1000112362a78233091a0b3c589454f8b9610cc50a448d84660b3c1bacadd0baa2c02003c37511d2001a174c65b0cae17440428131017200a2003c37525120dd402293b10bfa0dd402286090a9e023c043825505d2001c246454f8022181c2fe8375299a1434246814723c912365c487af17210dd6246801106e912362fe8607122a144a1bac5fd0c0e144c3cb848d0a9e10f42b68b6106ea31122b6c37707022d4a2b5d3fb1429153e2fe86070f42144a29ec0011e42123e26b8ae11712)))) (q (q (ReplayFast.packedGroup 6 0x8042ad81b50169084624a840f05460d6a0dac1f3066a156c100801110c205943df848b092208440da801103e61c5439989a107420a9c48f8c5284231244332821f1bca0e842c38210843f080419a855b002206d443041658f7e07cc19a820100220594332855b0cee21841d8871512824c440f6840113420fdc1ad840f1d8a125410881c10406274430e89a92086270a108c3b11bca0e8410f89f282cb0804008816510c20844155c41b121d08460f981650402218438a801115ce0cfc476416583e64d9419a85530ab205941008011147202bc45c84ff1d8a2aac8654165816e0804008864f0cbe05942a880af10c2084415583f507f62c922a8c6610caa196c327841912b1120e05591c28767120c9df41f3802207cc1d94483859615421d9c20104860ecc207841908360bbc0558011153e256c2418049133a0a7c05b88f70cee2c2a241c20100222a7c4ad82ef0b1a192c24185eb0f7e0ec46f283a10022080497b84950b0e1ca49b9832307ae08544a1458d87423794008820125ee125454f895b0cc6199434685870b1a08441eb458d93e625f43128687110a40f4a224587816627ca1d9c201076515fe22f86f12bc10f4e1788e3e836706cc1e9448984de3cb21cbd313050e0e5a227cd01234e33120f6c3f915ad069e77187471dd905de0bb8a070046280c81488c7212e28b20bbc1771416187401183a3089e4aa20bbc177128e008c3c183a3089e23eca8689812842573c50241778046280c22181a70bde05dc423903d290505de01181771405069e0118a030886492c448884f02ef51844e24023804626c43df8a0d016627d40bb81a70afd008e3df8a0d016627d401189810c4a05dc3c181a702fa07b20bbc7bf141a02cc4fa8177128e16a424489b10aff51fc31f884c891305dc4a387bf141a02cc4fa8023155a26020bbc7bf141a02cc47d80b7130205dc31284890f7e28345048593016627d43c1845d03d9122610a851d0b5e03e49a192ab033e1dd424481528ae34cdc4d9456d84de34122b4cf5505e23cca2a7c25b13ed14f621a843c8a6b080c54b452f8e221eb2172c2e5235e0bba25ac6c90d963ef2036c06f00da56bc9e044b1846a08e412144a58aa61cda247ca110b12284a246ca9d058a0afc77043d187a235f223bc5971371118623081f088a324cc3dd442987e62032209c28904e2335a1f5ccd704e2346a1d4c079049d0e9e13e8e08872f09ec1488cbe86eb3a84773827d19950da6085833286830d045a8837d173d0d061b6836b16910cfe20982c305922e6a175c71b0e1e090a166cf3b08163d62128c42d14050936218801483df18ec1fc878909c60674aab9447068a2b8c99f80451236018c3ea41ad88ee55520c5d03900290616215894681030cc416f4069936a406c50e403b802214d4508842b140d00ae4e58a1107b627ea003c02b000e5644003806903160e4c1c285cb241208d432d8659007611bc2a682d701ae00042129569010230b4632840b128e047c08b8ad528122cf2040c74b14a100ee0c5806907260e140c285cb000e4824295853d0f5e00ec5a78c1915e2300c01a92190002028c20580c906820dc201dc06903160e4c0c2853d0f5e001c2e59209046a173c01d8b0d0a961f4c58786e701022c220c5d085000d0616003805300d2172c2e88391031501a600386090bfa06142818baf000e061428185cb241208d4ac885cf00d21f4c237802b210a00440d686f3183a00ec57c84b1161106b600390850056172c034846f2b22196c0c292190002004432c86090c1606b421283cf06d215fc01d8b4d15f106b63048007030a140c84285fd0f85061600380690b96482411a95910b9e1f4c2a586070bfa1c1428a4069800e172c0d6932d2b22061416b8001241208d42a6802b0022014c36f8797096a559403482f114d501a62e880690dda1c6439041ad800e56440c282d70b96482411a85d110121b7c4ae940900c63fb43a081ac830b001c2e592090cae182432485fd2b420ea42b184fd0b6e2ebc01580072b2200443058ffd030900ae00395910022172c90486570c92206c2b4802a835b181c30484a4830b08ac2e580072412181c2fe85150a962dbc5c287491711020601d874d160900f601e87490e9a319201ecc110e8e3062015d5a1066d001e003803d072e02040c29565000e00f41c88397030a06b4391865b0c9200ac146828b04e60b3453586ed17fa1ebc56c402b830a00ac00881ef049a1c9c538424d800e00f41c88397030a11fc0d6c7af18890616015818500020b64003803d07221824305838b035a0f3ca428c74830b18243058007007a0e441c581ad079e0e8c040802b049a0e5c027836303de08d414a82eb030a310417182512602310a175cc21180630643ad840b05c60cfc578882d0146208c174c2990e161cc20c2c007007a0e2c1c881ad00560e5c1b186090746013c2fe81850f4e182430583cf0dda40d42b8418588fe172c2e8840b067a20d40c281ab07d506b6040800700560934008803d07160e5c1c882350cb619641748001084a06b41718c19188230b423f840b0a9e2a446358705074e1c8451f8a6a85d30204003802b002200f41c5839105b230646208c2d08fe0ba43818bd685d3181c2fe93531686144a128c6070bfa144c28682e900c647a45bb41ad846a07bc003803d0722) (q (ReplayFast.packedGroup 6 0x62419a8219081a0ff4008848b0f7e059459183ad0361032e0088219013210341fe80bf1356335205fc33501320ec400895910f7e47ec34485c881330ec410c840d07fa02d40089591046a011448d869f0db21b7452d848b0f7e0594011835b22060e7446e8565038229bc96393a7045a026406591e3038e258c1918729017e3d6c7b983a514b9071e39481c6876328ec10c421f99aa255210cc01109161efc24989bf04021034011841d071614a410f93cb04325644960873b0762175422b95831ef9124e01181650839103600887bf146203721f3c04b009e05941ce430f8a520f3215dc2b91e81085610080110b8a16fa0d8c5c3061d059606e838d071608040b280112b2241a443d40dd8402037415d83b10022245c33782150ace06c424994910819085648b88fd24b6290c49b83e683630ec430e80b30046004405a848b22062ed42b289ed017e250c10a81b085770044249856701660aea2b3c43513e50aee15d8011122e159c8344493933e004215dc0110916008c88185cc8547290c92d87110e2628bc249866284af095c1518cf084af0aec1628cda843f087c12b45d7855633c2187c30f0b931724167869a8b933e0c1618d948b8b0b3c1618f728b7f35e41628d8c847b0d9411e8ec28b5736dc15d8dac8917122c05a45a587ca0f6c4d245958a3a517219bc01101ae0cda2c6d32d2ab64c720d6c1ad12a5161e26b8a688aa30e1449744a591ea0b5a232c20105de1b4c00882530f3e1e5c02788be87870bec49e84a5129a11948db894b0aa2161c4a283f90f1215a41e189508b0f0bec49e84a5129a11948db87271ff223148ec92ca8ad33f9c82881ed00e605a437d885e8aa30bec49e84a5129a19c4393856888cb0bec49e84a5129a19c4393855107fe11942b4c76712d91546218843c88cb53c417d893d094a253439388cd2a725074974802908ca253c292d1eb21211196a9c84d708ca4a6c2648525101e1934327857b01b62e949a59583295e11c419b883a894b18d433a93f3226a4fc44a787d912950bee17d842b03c6251a17dc2132a5e039417d843923b21ee4462886d114215444a687270ea61614aa784a5127d154631a867527e644d49f8894f1962252a252c64f2a5e0394456894522a2061211ec8df047a056443043d187a20afc1618d54847b237c36a9365146e129411e8ace8a8302bc29ac215016905ce19981728a5f2c9c867825089ff0ffc2df433184020cc226cc22d13ad122668f84891dd512562b48f92872f0e5c24a444f952e113a24ad313092a2d54662449585123bda248c7c5285900b6051802d20ee4ae2242c6f5199d119e01b8a9a80bb089c02e822a88cb16d42d8894a88c71dcc197435f8cf640641af8692804f211c44d88b5004e1202220d3df0bf2120220dd29104910b2e6fa82cb1bc1106638a815912824172150c01f120e0a8446881e50cc5100638a873287f71d0415b435d86c20d7414d824b00510fd62d282cf057635b21f6c34b0051071e18f81c6879309c478042c787920b1c1678d828793249c7c7435b976a235a1a9c289051e3af219fc71b21390bb61618c9085570b141678c88854f0aec79d421f858a0aec6f64219843e0862151c2af19c5095e6f782af1be9008e008842f0045086610c8f90843f0b141578f5284330aec7a141b59e760ae46be40b5843202d41008011043e06d2110c1870bc61a6210fc219016a004405588650d4226fa10cc20100220f3405a8529159902d61008011016a084610882c3057238ca108d57f1a7902d600882010416496c05a420b8416394c1618d4484170b3c44641f3a41244d4837416582ca14a40544165802202a4ac881f301520e2c008833502ca082410080110762496c1f342098cee1cea0f9c335015200440b282572b2a23f448b820105da0884008416591be1d7c1c69475122e2b6a054c20100220594054886105de056638a8904815305943af8201002202a40ac879b092a13649b280af08ca4f5c297883882b3080441b80a9802202a41008335048602ac070804d2afa037c0b28797041102a60b28201002202a4121895b153e02ac0f9841b0832056494e420980220804152848d092204e4596851109c214d44e441598e3605620f9c20101520fb41214159840215043cb845a815305943af82010022156c2ac855303e6056451c80af1172085437183610152432c27f93a8815302cc0ac80af042a08040088491146602a44eb8797043208040088353040627420f9c01103e615440f180ae83e705942458011297e24120dad365030105960f98335040200440b285cb0cee082c24582090cfe08540da88610ab247bc0248973214623ac33091be836b082c104848b03e60cd40b286770022154410890a30c0a06d2104c16503e602bc10482118022154419a86770b9608042ac854315ce198c20d8440841302bc00882ab02ca07cc19a8677214617fc00880af0e2a172c47641b5923e08320b2c1650f7e07cc1008011134206d41058491042202bc430821504121b8c43883a108c627ca108c491002207cc4ec83350e2a154438e89410422151c2d58bc284230cd41008011067e2b9c885900d0791082e0f98011134208041058495043e02bc38a8210843f1194233835a841707cc0088201090a0ff410592a7015e1c7405a9361107106d60f98011066a) (ReplayFast.packedGroup 6 0xc162f0877e860718dca9142c7846e4f043568c9a8543172c003906e84a7094c70e83811b95094e1bf837d1bbd090618b801d14f22fa2047c08f00d108f63ae8763073908b61c98855079d08ae13c828b1df908962888068843f44d4034421b83c611a48324219ab86392a10ac51b0b12131c38091ac840314740f8d21f00d1071e33a954e836336f401541af8a6621840c6c6d90e61062e8988e9e804b0094015418783fe54e4401416f862e00aa034c01100d21f0207ed133005501a60088633035e05bc03480fd130a061c82883f90f1206749108d19084e010c4da831b21e210c44628015104a4dac1a28801267e079c12c830529020a544a58ba5162e19641af4187802206bc07e898513f200ac45683db01ca44e493c89b481fb06bc0b7806901fa26d468c89f92052230c418945b005505be0c581ae8197004423640b7816e0d141f984170ee61f2c12f40b7919e40b2034c1af0362281403480b70426085c4a580cb002a06bc4c29039125627e205bc9b5016e261407ec1af0246502a05bc0690362281410e894b136a06bc0748319089a2b0c4fc81af019600541a2933f0f72096488b4069802206bc05b822700d2286c8c9818c816f06bc0d88a05143a061c107894b016e05bc07e89f882df004481c92e7087a05bc50d4187802206bc0d88a05063626141158b5b13f2443c07c8186836310ac0d7c011141d06566f4802a831b032c21e4187943228740c681871109063650e84d5287d062e2158a04830f40f4ae595ed01ca443c5024167802208aa091c3e5005700ac4e881230896059c4d48187127e51c407481ae830f059c4d4802b024627444739459247625e4442901b145a46cc10d89ce82cf048c0b389c30f06112c01589d111ce459486c950d086218744638979002a273c84b911b294e1f1ca1f41678246059c218818a824700444e340ed86361d4a015c011138e06c40158123031a16d407681870992272c80986752666147489a812712f2071cad040ed802200ac09185b5031a271c0d889c9032a272c33a93330a3a25e421980ed038f113418688e101ca231c403944c832b16640ca41b1935200ac8f98122830f239c0158123030e25e410e8a58830f00444e3802b024647cc4d487270ce218c45ad89c3030e502c91d875107aa22d437d8ff120b90636008831b138d048e00889c70636273409189cb0e4e1492091c011139a00ac4e385bb0cea553c10b89a9089a07c2015c1b1002206344e586750056271c974893f139a165c96789a902ce443c8a881e301ca25e496287e511362de409181210ea61d544e4807301761c8c37d86310b6e145452585748363059c008818d139600ac4e381b1086227020d8c0110cea16b4aa792e9068a359c225911f07aa461c234933f0445063600889c725d224fc39385a103190656393818d8ea6061e00889c702d711ec44d402b8022271c974893f0d02270c81484470f062d6c46288c9207a25e4450884f086200545a589cf0cde05ac0c38303032a44249678a5f0c862734072818d1392187c2d385fb0c821314809802a831b00444e392e9127e3fb495a41878022271c49f92e913862d6c4bc90290862005446288a10fce18cca9c8167030e26a496789cd27e64ad20c3c3ff11ce2204847951302f601cc4018b7d139905ae00889c725d212020b3c011138a10ac4e341659cae4d346e841598022165c50940dd802210c44a440cb802210c450740bf889a3fbc24040b78656316a05ac0110a7902ce0cb817503a902be00887c0815300445234099802211aa011d0110179004624587bf004602a40578165083a496c3df80a9015e0044011816522062ed404c95910ac9026605480112b220cd43df8023015e05945da841d01ba026405b820111c602d405991871fb244340c4846502d60f1406592a502b102ce05a87bf0046080419a80af042a238c05480112b2205945da841d013202fc0658147026a02cc0ac8267058d05662c18ecc816702cc008888f043d032e19a87bf004602a40578165083a00444ea845a817f1efc05480af01ba004436980bf04a502be1d880a98f7e080424580b50132032c177814100222a7c12180b3015e02ac011818d013202dc00888e30152440c5da8399053e157499d82a110e1032e05980af0022032c0ac88e301520e6a065c541013102ce29a8098815f122c01180af016a026405b801111c602a48818bb5047a3b0c1b282ef030e17848a088da815f02bc4d68099016e059a057c567002102663df88e3004602bc19c80b5258e0264008848b0152107488184210cb2194c05983f705de05644ec823d12460e6c98880cb088a2702065d3ab083102ce011848b013202a420e80af06720044055899d06ca0e6406583350aa6276405a8099002208944e989f3016609044e082692b55032e04c80a900220ce4011848b083a02ac4ce839906ca02bc26c8b2d12fa270403a8942815f004419980231d8a026400880af01960bbc38a848b0152375411e815912820e6c98883d715522702065c0231d8a02bc31d8099002202ac4eb899d03aa06749b2848b00224bdc054839906ca0f5a057c0af0133080400880990da6094c20680bf87fa1efc3cb83e6813308641d880990022564492d848b0f7e0594011835b2206159204cc0990762086420683fd002202fc66a816b0196))) (q (ReplayFast.packedGroup 6 0x4ce0998010828b05140084131826200420a3c147002105260a48010827704ec008413d827a004210bc217002103d607a801081ef03dc00840f981f20042078c0f100210336066801081a7034c00840cf819e004209cc1390021020e0418010841f083c008408981120042079c0f3002104b60968010825f04bc00845278ce22faa1f5c3eb212908b6116938e86bb08e41ae43358c1a368a15ec073066900b615e802c8a2b0d8c5a0430f8f56149a156c6470559084618782108853192421442518862094225ac6c10969135e36993cc812b135c04a44bb89ae12ea260c4d7098112f626b84bc80d31454034450d8a1a01a2287c50f00d113ee27d806889fb13f403444a9895201a2256c4ad00d116e62dc80688b6716cc034408b811601a227ac4f500d113c6278806889df13bc03444ed89da01a2257c4af00d112ae2558068896712cc03445e38e0a01a227bc4f700d1142e28580688bbf1c1c03445038a0601a2284c50900d113e627c80688a0f141c03445018a0201a2042c08500d1021e0438068811b023403445d78c5601a2266c4cd00d1132e26580688b9b18dc03445bd847e0cba2dbd34f201907764f181dc8b6319ec2d694650f3116ae0d094328b2737e41cf8dd2899319cc26486b888c719742918462899306943c490390c6613242d891672bc2192432b954f243e3fac40b934b036515b618a802a8abb01a42de80108137026c2ae8ccd04f23b422aec26d0ad901b603682648a231ebc7e544dd8b1e3f0a248c833005511463c1845d0b321c9c2284023a03a008a1ddc5b700d10ee618e912287570eac646811119310eae08a811b1a510b0e6dd8d8b021a3422157c3ab02a3054400841b587760ee2003c1b505860abc6b6400191f2001c0008069055e196c32c8c0f1822136c57e444f995620ac08d8d3c888f111c15381150b55111e162811f180110a632b82a10ab90c66029861109210a7e308907f053d0be6288806905f20c642f18cec8633136c2708cea85f31444214806883f30c6417c8d7a83ef07dc0fc44299f0233bc26e8f7887eb2b3c75684db15e63ada1ecc54b285907ee1fa920d0bbd07e60fc81fb07b10fae1f58e9d04f21e8476543eb850a09bc3d08f0c85db10642c983f68557175c15582ec8767144422342a7854e30021cfc3a5068a0eb21adc5f7002106ce3c486330cf607fc0fc81fd084610a40d943558e0200aa1a9c3ff01961cd210ec1992a720384a7b80431005077e2d88068832b087400840c7832a232200cc78b008a006400f8355018e4a1c0ef93cd0d6e19848d1431985860b2475b42cb8c7201a215fc3eb06e90a96430838508490a7e197845f06b5080e2d08597143d0606015812b889e080c5458aa1199103861ff8fe481bf0bbc12180df165a02ac2f989d681bf0bbc06f824301560134070854d03021e5c095418184860bbc3fe845a82570bbc06f824301560134070854d091a2a7c1a480a90aae15148e7839b00561e84152874706a5037e05780df063e00aa06fc29f01be2f9c1d98073057e2a7c177812b06320b2c0c085d513150c663198349009221c447b92fd02ba0fcc3d092bf06bd060606f807301520bbc1cf83a1068a00ac0c0913100f60504133956300d10a7e06f8be707660afc12182ef015600444ce85cd07420b2c1ff85d5131601d4015412b843a060206fc073057e17e43cb80a9255a144406f85b7015d037e12182ef015655f414f80e101be04ac2de8929199e0c622fcc06909be1e5c15245f38272060215fd35f058a4d7c15f8edc8be310cc1eb45eb91aa01a22f1cf7709be3e02289c51300d117865428a230b12289a2e6c32300210ab632883490559171668681088b7f0e4c6ed457585de1b5417d410f82a6043c008457185de4084430414d829a424c008430f861e2b322b7c6050d5a46a20cfc19f1179159e20c858f091e164c034913507ed15961bf88928a4b20a40f944b184f200aa223c4df00d10bee17793af10c106b645b8068830b0b7c2b040dd8ba21fe200ac4c900d100462928185119a06b433d8011088e251417d82230c6a067406e8433002a4dac1f88345133237542358a3d1ba602dc32c865b08890bee0d682fb0961111e0d68783088e159c17d893907ba15922b3c447127a03f68ea884701f9004600884b1896224e2008c011035912c6258844b0246447a0cac84f0329159629284b1150d154e31880688a9f16142cc81f08a8305fc03e405580aa01a229ec04517fa2b4434f834904a90ce619c867107ad0f0e10993f0802300441e142fb80220bea02ec01100b909460088250810300440404535802215c2297c0110a9d123e008848e8a4b00444a444d98022478221ec011087913560088960893b004424e44278022109a258c01123b1124e00891a4891700448cf4473802214ba238c0110add11b6008884488d70044a374465802236a222bc01124f111160088ba4869300441a44229802208a2210c0111201089e00882268807004420142238022088a20cc011142510360088a8e87fb004450143f78022285a1f3c01113ed0f5e0088a10879f00444c143c58022240a1d8c01111fd0eb60088470874f00444d943a5802211ca1afc88300550d6e1a68aee86732fd43da4335a61e0a241d341ad802206b44a4431980220c62199c4b10ab20a5a18cc2270301) (q (ReplayFast.packedGroup 6 0x2ff42d5869f27990c961de8533004e07342038e7b0f5e39da147c0c9006a054c14783a302990a3e02594b522e20a3c745831f8f5e3a3a0b2c31f006903260a9803506f60c94064928702ca0e22192c0c9250e0e2402285290db24ec49e6891b06c6373416c832504ee0f4a192ce231a72387c3ad815b0146102c1a1882f0ffe1f8441e94b7064a10da1bdc03502a60e142a880c9250e01141c493b106f50e2671882771d1d0dee0a98385006a24bc0b2c1650f5e3a2a0b8c1612119059613b87af1c590326064828f227903267158275196d00d60a98e5107121d0c71082711c1a4a1c72b804507820844719837b0a521b649d88d3d279a0d8c1c280a31ba2391c959815b006a0dc441787e10fa203240b8852b0ba61b940b2437b84e23834943837a86b30e14013835908120ed472543c1a50e395c92d87af1ca50e260a9828d1c8e0e241de83bf1c96101c0138fe1084d0e8e9a593188713054c5a18261163632940a6800d0a5252d41bdce53067b1ebc72b428d82a60edc2a88b431949054ea54838902a639447248291195601141bd8063051a14a436c93b11a7a246c1b182d9168638cc051804507462a9442a95451c8e4acc6e8833d0fb652da1c4c389268e39ac13b8e248713394477a8e4886f70c54a54804500c6024404a82cb16de2d0c0ce853c851b054c7288e49052232ac13d8e2100c62c4498c415382a60a3413b83cb1c4a018c5888e6e82a739ac1458273196e38ac03182650de63a3205cc23705c605340318a6f008a0e2457786110cba02e4014936b0122025c0a985b927590a061408a3f1c86102c01342c191b20a0e20e80268503073471a8e4705020bd46d04281a696398a0e6c1cd05823b4a0e6c0271c8e0a041418e5f039a00ac72d828d23763962141ca77050300ac7238cad029a0a048b68e0e839b10e446c84050152101c01581cd05a2383c141828919590a0e58a8e62839b00ac2038e47051a3964202817d080e391c5ba8b730872236420283c1077e00ac64d828f050632b4707806306f607340228a3b1da6025c048850702a5114673a8e130506392a1fec0150b66143a12cc5e30bfd076603f801506f202442be86571491072e2a983bb0d25031e28e85c6804f009c06383fc830f011c25e41778aa617ea075c5bb09c502fe2ae8828804f26040bb8a0d017e009c4fa87830396061c33a83bb078626c428280eb1412005480980e50f760764a734187839605dc5068a0704b2077c504818707f909664c0802713ea02fc12c8ac313610966013898102ee283410983c30c9e12020e5c98102ee283405f81cb08a2084c41480e71416281c250859b1cfa096425e4451804e260405f89b1158627d212cc04700a22cd20e5c585130205dc506802713ea02fc065845d158626c4a74954708ad009e4c08177141a02fc0138a07039616141dd85ad1412131c2458a88839705dc5068981004e281c33a83fd0f120fe405f83c31362072c3dc88c5104a0eb49e982592901061e4c095b1017d009e1fe898102ee283405f80270656061c0ef95111411061e0bb8a0d004e1614348898102ee2834393905102d2061c505861f0ad21d9c4284187969611ca013c98102ee283433883fd07f2067447d8635017e0cac2d087272a22282401382130e6a423c5368d3f0086061c2394027930202fc1fe832b02ee28343c4863503964d440134177930205dc2288a0b23920ff421889e688a30ff430e93ed07c311ec44241778d0205dc4fa43139492186404a84f08397124c4d840c7818e238205fc1cb08a205dc4fa80bf0a82282c1fe802b06261144506817713ea072c30181691fbe228c4458767114207b437d87af0ea102fe228817713ea0fe44f3845107fa05dc4fa8a0d039600ac1f083130c16282c3179221041e02fc4d8460b87fa0c4c1f0845102ee27d40e58fe707fa1144506820f1fbe26c49f488908c130dcc7b245418c5e1502301c63b22b5138e06b801088a300ac22881950aba4fc4332864f10520d4c503863503963f9c4fa848113621c9c1d789e701c20ffc30a81cf02f617ca228c353140e06540e587011fce11444fa4353832a16ec07341cb88e60ff447d81cb09c6180c1a944e38396065431a8609191e138a304c08f0056072c0ca870100e605a40bf8a0b1866281c2dd81c689c726c401589f507b644e2078c0f1033d072e0bb89f507e2067450683490056023c3048145028e07040e593410b461c046088f810f12138c19d460980560c4c047802b141a05dc4fa91071416199c9f24603833a020c044820f2226067c2f7c0f1005113962668618898b1314272801482ef05dc5064481819645ea220c441090217bca3c45ff899614322fec0150b0117ee2ae86928bf317342fbc01500d117ce03493170a1d171e00a857c8217042cabd4095821602522e0c10b0b81170e08585c68123042c04842298216170a080c10b0201040e085810280ff042c03f4223821608a20b9c10b02e5059e085816682af042c111401182ae00420a7c14f0021054e0a9801082ab055400845b98b7200422d9c5b30021022e0458010810b0214008408f811e004206bc0d70021035606a80108b7716ec00845af8b5e00422dac5b5002104d609a801082830504008414b8296004209fc13f0021049e0938010826f04dc008414382860042094c1290021) (ReplayFast.packedGroup 6 0x47608e8111022e05cc6c1411d9a5a04740b98db884670eac161422f899601a2108c433086a1032105c04b048d074e20289de82033434080411f805a0a34140811f0021062e1e687fd0415056e70d8e8d04e238ba087c6050c2a1432086c6e70bb5032612d8a00807710cc1fb40318dae1432016c02d007639a2016c031005600b470a826d021900ee018802b005a1e8401d9206806300ac0168e150062032471e8cb5021e09bc0ad82851c5236947348301181239ca0c4d54f015d03160e380ae806300b40648031018a0466121855910c103160168e15006206242ac8d43006e032471e80a30a5604643118173018a1f7481b85650f2e3a220c4c0c9005a188c19b80bc8063046436880c9005a188c70a8b8117064c7465a8189048602f4742804d097e28d40b9803083130464064802d0c4600d41708e870dce216208cc02d0192046405e86d70312032401680bd265e3a1a0c4c119005a032405e8e8306aa15540c441199d060d5408c85570313072c0574171899a292403441199d0e560c02690a1105202ba016c0c91c7a00d401682e7057248546a1920d021e15649cf402d806a032471e8b8305ba0b7c6a18e85005a046474186d3299a057473e82330bb61b9c743415d8d2a163208cc03500560b7c74282dd1a86032471e81191cfa1c041194119805a00ac08c8e6904f60436714803b962a3a1a016c03505ba350c65a810d1b4a00b4734803b1d060a44015403ba05e12c4714402d996a00d416f8e8505ba350c0648e3d023239f42b08233005601e401d84050059046601a80c91c7a0b7c742870d05ba350c02986df210a4f341c28dd911663972087ce83196a0ecc73e40c98192043c565811905aa00d208cc10f1c2a032408c8cb51a8604346d2802b02b709bc1448e29205e3a0a018c0311c510436072810d029d046608780c905de3a146a18e15006e2b2c0b9812f1b4a046440987e10e4e52ca08cc10f1c2a1b140648d43006e2b2c124887f06c60dac1b98dd91cba39a40218170821f043c1688034821f0324243925b1d09032601a923d1d0d00d6015802f81920464108810f00e609ac0ae802f006a09d4714811f0022034c29494b5031238b201ac02f006a043c135815d00e60a04294815b164100be01a810f04d6057408c821102de00bc4bd815b9ca60e4c19e402f82de062c013810f006a09ac0ae84d71ba200bc0648e2100b608bc08c8e33042214a43d28d3d0146074c7238b1706da056c21e824b0726395c85b837107b220bc72684970f9d074e01a810f04d6057426b8dd1070a1e7421e83811cad062e08c8e3302ba043c135840506b24aca0c4c7af1c61057608780c902ba09d41458e2482bb043c0648e2104f23922087c119006a05740c5810f048614cc3698189027a2ccc0e9832900c22dbc19d4189831200d43cb82368313062408780c91c5a394c1398e6c846f0624064833d0e9638a41398e68821f043c2948189046e032413f8e248317032401a87a1163d043e01a86cd02ba046443094cd008a0d2418b8b6f0316043c03f85db012a18ec0309284821f04645b7803510c253341a48363008a0a5c366850b09ee140c2848e4d021e017c0488e550dce1c3c24c832f0ee220fc3ac86191d0206e46e8418b862e34f408c8861006a1b340ae828f0a12062c727428f806a176c3738e548317046471980a3006a533410885031c9a14c401c80c50fba1f6c82a906b09461a5c36382991cae0e34959415d823203246548cab05e2329a08cc0c9006a05740c584a5029a0464146929519750a366418cab0022047465a411982ba00d4064818b094a05341468e211a72046400892951c5d0a3613c827503123922140c44f002109ae135826f04ea3832135c0c92b3a38820aec15d006a09ac3d0827f846e44b4708427781562bda135c15d046e03240c48e24846f032411b8e2104fe382211bc27304da38320aec0c90312074c0ae8b6716de09cc5bb41d38f3e00d20aec035299a0d2402280c902ba074c11b8c8f07164cfa11bc035008a53340c486d3069205740e981cd11f2176c35586e9250a29240dc835d04d5074e01a80970f2629220aec035299a0d2425280450da614240878383046e05740e94237806a53340c48045094a14240878383046e058c135c797073908de01a94cd06921b4c0e9c33b006907360ba819703a506263d0803482a7205c2bd41139492025a064c03514ee00d43769035006a0534064815503122c8436989bf00961bb42ed83290b9a16cc0668349046e1e84089879302a5062601a815516de2dc49614155806a1bb418b8e0d02aa39241428bfd1955055618b8b6f16e200d4376935304ca1e9427441538ade13ca089cab105162dda064c11302a900d601a80b90312567c06480b9194a00d40c4959f02a646ec05c80350312567c14682c0831309dc1358e1682cb05840e2838707d1032605c8ca502a6018c14691bb08a20594064934b01622c6c81a8bb51a321bdc57d80ff026215ea0b2c28d0172114406492af084d03260138407039902e60a9837b0192059429486d9017208440c4891b029902e616c82c1077a431405c828082cb0594064837b02a60a3c19282d723760b02192c28f02a60594064837b0a66018c022823516860ef419280290536009c0e68b11080e39e2192c063008a4a1c11a83250c22))))) (q (q (q (ReplayFast.packedGroup 6 0x19c06d401181ae004416f82d1242e10941c2838b039d03d69b586df00a60b0411a85b90a9204d426085d902fe0742035c02b00d604dc09a802e80d7018406b80730692014c36f82a1046a03d432781e303ca184490b85d900d60b7c3968011044e02343b8861881eb0184039834900a60a8411a87c500ce03d42118aef069617bc1cf40f581ae0b4414d80db0022291402e81ff256d019e1a480530dbe0a8411a80f500ce03dc22282d1053a0a3485486ba81732bbca2483ec80cb051c0a4803480c300ac0308147029200ba030c18f0692014c36f823501721844030806504a902e606b834902ba08d4150805300e6063c33b820d0f8a02e4146425581ae08d490b872d14c508362d7910b0a3a4054308418f81ae01cc1a480530dbe0a8411a84c1265a16e40428611063202e41468c55015d02e606b8235028a04bc168844528921212039c34900a61b7c15082350c9a198422f80b90952132c10680d70b72292c92d80af043e154c1a9802b0c1e178c30c806902e2063c039812d289200a4356834b083a10e413c8255223e0f941ed897e84ab0f3c12a8a1484f300ac193856b079e09561f3862126a20f7c3fb420d841a1b7c11a845f0172132c330864d0692014c15080af043e154c30785e302e218640de8280849316a42cb8a26841b02e41dd80ae817302e433086df00a6130401582350f52083433c955b294e4f3405785b10492030403c807b0b7626242c78fa4849308d43d486df00a6130405c820d0cf2556c9e6845f0ef602bc376802b049201e42d3919104a7152c3489170849300ac06b85bb14960b7c0b78cf304f23c0a106c661046a193405786332ab6183c3bd93cd0f4d02e636f8053098202e41c6838b0a2e02ba05cc6610dbe014c260802b054208d422f8701069202e4aed829b082e05bc124806100be083485484271ee102e636f8053098202e4a53807e8173035c05c81490a9614ca05cc0d70cc21b7c11a845f0f56292c16f80d70692057436f8053098200ac11a80b901ae0d2409694490492134c0308a628493025c014847526d1018e04280630e022f520c0c7dd0fb640dc83594d5049103060c08173018106060158ce7062a03060608cdd04aa0b1414c8d0305b2060416282531a090a66162829919cd0b161628cff029632ba162c0c119ba095416a8d030e8e341419f8d0085331d2468282531a01095614c825519150ace38a89408533030466e82c9059e331492d8d0284ab030466e8255247a341212acce7058a4d9468140c1852a030457f82b3198a07ac68240c19a0a03041298ce7005633549a582f5192d030612a8d010f2e030468187af1a0d09560608d030e8e33fc682802b0e0216cc3a040c19a0a1c3c17082df19163314051803701821f7481b85651a0e1b543cb8d01232e4ff41cb86f3198a0d8c1bf8c4f0b7a1d7c683425384aa094c14c8141195d0a6618e8ce684ab339c67f874b1162340a129c8b1067e14ca088cf830f2e1ebc7c340cb81960c740888173047f122c7ba4111863a032c2458027269e1d04ac18ac5047e169c00a8173181602a40888f730e8e3dc440a8f3716be0d840b190a48223032c60587410b4e00549a782e30e1e35e439e811102361bbc7258daf19d249540228378847f0c740b98f6e84431b5c39941c38f2e0e5a0a9c71f02a506ee03380fe81bb0374014408d8aa618a4260401f84aa15841929085087a00ac14c801f011a06ec38084cb0b9a01a40b9814504a5023600f82990f0e00ac12a8561210a0c94355869f047e52843bf85dd0cee12dc25485630ca21484163808d149202540898029028a1e6c831408d8f360e5a00fc2550ac21aac34f830504aa158402894c90d3e0c0c00f82990f0e00ac21e90850d5222ec04682210386060c0b08ba10c3211f43788ade83871a7c35488bb03860312110c1c50441023611f86ad01190a6621e82550ac2421434f823f0bc60a6400f80510b0e0c0c26094c90cee158c32892850d5a1794046c08d08050a663758787087a09542b090850d561a7c19e85630ca2148419b877f0f3a12dc3fa829906c90cf6355869f0cee1dfc19bc7a11bc9095605a869f01ae036412a843d00560ca419b833d0dce1bcc6de83410f361a0a1a0c7af06fe3af219ec45b0bc6169c7c2433b8b9a143200fc561003e1484ae390de864b158484282ee862f16a40ac8cd107ed0c062d382f182ce00b2173c43d29920d02161c741156d0b06165862f09810a7e0b38034853308fc0b186ad266106ee6f38e0306fa3baa046c19d0376107a010c08d004106f630a81bd00d10a460ef85a100590a3e9b386ba851b1d0422d428b8aa60ff2142c2170d26192c07c857d0c2a34fa140c09100d109fe0b9802e8043021c01440138042004c57b829684f71a4c01685a70aa503860cd808301c109d61ff9539005205ec04481ce84d7066c27241ef83de009a122c1c302cd045e0b98116846f34843a38d1c822f0c7411b8115022e33ca11bc31d1b71045e08e85850b4e17f42d08117046e05cc72a845b1f164d941358f7d0a523afc103824504e20a1c7818a831ed509ce14f80a884d71564101423782e6169c2d08117046e010413580ab048e140c7be82d71d7e091453b8f0304da1e847b5426b983a307c7a08243258609aa11bd365046e3d0453b826b85fe3c0a11bc36905c1) (ReplayFast.packedGroup 6 0xbbc36b82fa80d70f5c43b841880bb18441c74011a10a0044904805d169602ba032cb17004d0176057801100561b7c02984bf241208d402e95b502d2019405f821700d6021c1eb8987136e0c9c22681a8810f0044904802b00ca08d436f8053097e0174035808701970c9c62d40878022482436f8053097e02fc10b855d005608d41d38877083201e41f3852f21a501e600a834900f101ae2ae834900fa21dc03583cf08320f7c00a83e700f31e248eb87f50bc61ab423180f30af901ae1a483e507b626244bf801508561e248eb80270fea178c22f87ca80cb004490486730b7e00ac3bd832900d6019403c887700fb0f5c1f2898680f3482433985bf00560ca4035877b0dbe014c25f85d706920a8403c83cf083201d41ef81df23220f9c0b6809080f31b7c02984bf24120f941ed898912fe077c26481570a4901ce2d2841880cb0ca4032406ba41216142d082030a4a0f5c4c3815716b613244fd4065a6f20b7c9bb87af1f4e1a447384061844e00ba02ec38d2111004605786df00a60234030806b09820eec02e801107e6032c03e4061815e0174008802700e601740578061043e055c01584a90dbe014c0468011004e0d24150842b079e28543108bd907ce1e240d28065193608b2030c0af0dbe014c046805d00220d2415084c100c2176c374877b022600ac03e81cd00f2094a03ec02700e701cc031c42b079e05e41d340618dbe014c260877b0dbe014c26080af00ba00440138517071600ac3808061065201fc03c8cfb19de102c1688ce080c3018405786df00a6023433a805d0022009c06b85bb00c60b7c2b1851f1175018e2dd802b055e025c0318ab30b1e0452030c0af0dbe014c260802b011a01741a482a100c201f42dd852502663354118806c80fb1c041948173287101ce2dd82170a49019e00b80f080cb1e9c277861880bb0d2402986df054208d4160807100fa053427e808f010e01940e093cd02ea06e402e880906261484033856280cb08d4029807100fa05340438503011e13f407386df05820d24150806505c60b74404845b032e0c4ca7b80730edd019611a805300e201f40a68087011e13f436f82c106920a840328199062653dc3b881f70e5a147c525866280cb01f40a68503011e039c111806507fe185c27f406580fa0534047807100560ca427e80e70022009c943838d00ba14842b1925b05be019416640f589ce17b427540e78dbe014c07a80e6822b10ac20c40e780fa01c436f801106920a8411a84fd043e13c428183c3039249540e0878701ce08f43e9832f14961c5c16e845a81cf0d2411a878f073a1d843e9832f0a3e198c2b180d103d101f603886df00a60b0400880af01ce01f40a6821f077606f403486132aae551427f40b39f121ebc7c6407d80a61b7c07a86df00a60b0408a8353054208d41dd8b3500fa0d241ff955702fa0264059819b0dc208cc8128028822b0d2402982a102fe06dc0f940e7815e00ac1a980710dbe014c160801106920a840c782e305ae0b742a680e7078607340eb8115036f06dc85487931e69045636f802706a600ac19481d1039a014c160807d022a3cec2048099043104561a9811503a9075e330806908b6005419a41d586a6165c01583290dbe08d427781d50cf20c5c668847713fa0f6c21f41d587fe08f20e8c235049e33c466d8747081633bc6798ce50ec619e20e6c5a70751063e05786df00a60b040088027031e01f407a821f0776292c16f82af0856039443e8a5f07cd063e05786df00a60b040088349054208d49e6954502fe13040f983bb036e292c39688bb0ee24b7c79a414d8dbe014c07ad4a7098101ce0fb822280e319d405740658b52127202ec6df00a60b040e6814c8023019402e823500a64dac150834900e6063c01486df058200440e880f5053a0754038877104d5075611a805300521b7c1608349054202e20e8c02b06524dac0a6823500a600a42a681d5038200842c681d083ab1b7c02982c106920a84038826b099a1e4c03440f58056017411a805326d60a841a48073031e00a436f82c1002214cc396854b03aa03d415741d586520d24010815d03a3169c3808f80831f079c068829b0f8a14ca0a6c6df00a60b0411a80290336053401084c100d644120a6c1d1279a075a05cc77114910176032805d002201cc1a480530dbe0a8411a802b00e202e406d8675043e0234895815703c6442c331851f0a8a0abc08180f58ee2343206dc167005d02e61dd829e80e300ac19480530dbe13042d38079049e152c678877b292501960b9801080bb00440b9801100fe13f4029809100be031c01583290e82045c7c2401180220172030c05f012d017606b80730692014c36f82a1046a00ac02e854b0b72152429f85bb00ca130433181e30c220184113814d06161dec8b8807b131a19ac9f2406ba96a4f3485d406180a61b7c160819b0bce05fc1c981d480bb035c02e806102a1017606b80730692014c36f823505be0b440309217084a02e40a7834500d619d433b84c1099a017402986df054201c2035d217084a0d141a6823500a602e41a486df05421fac269806b00e30b04038406ba42e053c02e82170889004603080d700e60d2402986df054208d403582c101ea004430892171a1a019e3968770802301cc03080f5002204cc9b5805301ae0d2415087c50a66)) (q (ReplayFast.packedGroup 6 0xc32022c145008e023434940238076011405786752a9e018436b80230e8228dc45488b1061a0044096835e8047011401d80af0cea01842a186d72a9e19ec14b8023288606ec8ce80f3025a181c267805310c207740318715239e117c3cb878480a71b5c008925b00a609cc48b40639ace0d7a011c045007602bc33a80610dae042433d82970032018c0a88aeb0982172c038872d00221dc443080b1004501c618880eb019d018e01d80af06a6042433a8063004e01140308427003207dc36b80470982172c2a186750cf60a5c3968011032e218414d91cf160e1ef47cc8ed906d610f2022c0af008a00ec00c86750212157c213851d0e8253a406b8f74808b00ec0578109074a006414b8561179601c4022867b043219d417288610132197c28e840f01e21e343a084832a9e0d4c347802303ae05bc04b81d100861e843cb811281e31cbc39687d31e5e0a3c3cd82c308790116057803b01e2158492d8bcb02120eb41d28425078e0d4401d86750abe14840788bcb04322cc4aa781090cf601c414b868f0046075c022802880e300ec2b0801901d6218407880710545042610b81c681ef1e5c10a40f18c9e07844f040eb8e2a496c4a0822103cd035e2c784d480c314cc56981b8804700ec07581510d1e171200cc03b01ae008c14b81b90e5e018400c8011023212b42aa8543015e19ec10f821701e2109c07b83ad01320e9420785d1016e0b9a078c0af043e085c06b80230032004408c8061084e03c407bc16f1ee9026658391ae803302bc00c803b0432018410080d7004606e4397872d052e19ec33a821f0aa6157c10b87710a42075c0848151011613dc0b780290c321ab40b183a5176a08fa00cc03b04322f2c03080d7004606e4397872d052e0704112808502de07545fe832f0b9a1434309860d015e19d410f855f042e14840148099004e11cc00c834f037902661ab876500ba496c3cd81b080330a5c04c801905c9018606b803b00c219d42a980f70432157c32f851d0b6e03bc2ff40f78e8200ec06b80230372150c256801100c2154c10f8675269e1cbc3968297018e005407b812d13be01a430886e70d65018606b803b004606e43a080c7002a03e403082cb011e22c4034406180c200aa011c023028a087c0574023815e0d4c011803b01ae062c0c2c0110309062e2a9802b03f6062c3d085e30f2e026c132800d042907ee034822f15be07e6266826483d310ac2188027087a0a7414741a3853a009a0c5c6770bae12a48194023815e035c01d821f0aa604cc06380ef044a08bc008802281df068c39f86e7102a40740f4856081af0cc401d831101ae03bc6c182b907de496c7a040ef8076035c4ec901d03d61c3c063886101e64a7206bc03b0ac20356ac882ee819f0aec20a403b81ae07e4067803b01aa1ca41888127086607ec06382ed0832085c1d380ef1b7224746db40d5819e07e406b87290622035406b80cf0076087c21981f9041a24740c5403b8076033c0fc80d703f71ca418880d59f0624747c2403b81ae03540fd8127015210cc21085a30b1e00ec20c851d288616542be909b093507ee06b85a3038e00ea067c1f901ae033c06a8129027e02a42198421090a0e9c0fd8567018e14742be85a30c024fcc1fb41fb83f6510c3a2841883f723bc48e81fa83f3035c19880d7019e08f40fc9591023107e606b80cf03f208f69b288ef08b507e606b872903f20c441fa802b0a521c047c441f981ae0354198816f005607e4353855b0ab20be4087813912e20214047819f039601820fcc0d70662116c0fc9583137d08c61e8925b000d08b6165808f0a1d086632486570abd085647b8112841b0fdc2d1820105d906e60dc856083f3037c05a4035827200d20fbc6d72b22100415b41f387d602920f4c0110179079e1e881f909b64c420ebca491a1a05420eac5cd04b107460e88f8b09b63e120e8cfbb1efa1d347db41cd8536009a0e0c08b095a08920decf5d080e3dd20ddc4d101ee15f20dcc01105dd065e00d8047032e13020dbca230402289a0d4c22300590576368815d0a064c7400f85da8337155c33990a0832f1dc4990418f8dda08ba0bfc6d70da2116a0a1c3d72a221062095d17d0f22186200bc017015e157433d84fb09da13f427c801100560ca40b98883028604aa0bec449088626ba0bacd19004d05b637a81ba829b0ffc21e4143826e30545cd8289157d050698782bd04b904de87b93c0822737941d0843c802f005c057410b8f42026a078c4170759039e1778243009a09da00bc0f1002e05cc2dd408780be040a00bc0f106161614008849f002e01340238051021616d409b802b0e02039c39386710eae227443388750a6e487428d87670832145c21884bb05e61af436b8114802f03c40b98011097e1b5c00b811308621b6c35e918f01e2021c09b802b0e020c7c08acd971dce2ca46e2411387ae1c9c08585b508320854015410b82e603c200bc4bf0db612f48c780f106161614008849f0176050c96a85c115ee005c1eb87270a72219c44e83550ead005e00b86290ce642dc218843d02fe042c08987a70c26560c4374113886210f400b869f2b060fcc1348adf005503c600889dd01e21b5c36882ef048601340558af70b6a021c09e835f22f24c62078c4bf009a0bea073c701143e50444db87f3166a261a043c1410296) (q (ReplayFast.packedGroup 6 0xc74015817319da30447b2863b0f26326c115400780fe025400380210152014c00c86350172169c0ac8201018e00540c280eb0a1d02e603f800700a6025433a83c303ba4fc443e86fb00a6006418e845501d2490c1dc9027100a106405d88a1241e45ba04ac021000e014c00c802b00fe0f3c03a80c107c60f7c21e879707ce46442d485a702b20fdc10f85e3018e080400a815702a64d2c84d81b280ff10ac0034021800e10ac015801900c6008406d8007065201fc3cb87930cea072c05c804b00a610b421e941306f2076438c84d9022e36ca010c79700c6012c01580070476025428184f700421e4c062402180a6174410c802101520342062d255005d025603180b9009600640158329000e014c2d38c110f2629240c59413012902e600c850b0c7601fa025c67b015d001e05c8019000e169c029804b010f031c3a0404b81721d0400c804b0172032404380070b4e16a402980c511624574075c01102e60462064c6e7068d031600a80e5269e1b9c02995830e7a22c456280eb037a03248008429018a090a064c43900320c74324867507ee238446288250b9a0c240159399019102e600380870032169c29585a90b2e014c0db86750396080448681171606035c0ff80b90bbe178c07740878096006400385a70b2e16a4029852b039a046c09081110402045c08180871606003426681b70cea154c1e1850f095203da090c05300220b642b0411b809607340d1800705a6427400c831d0b4e165c2d480530a56080460e8117036e040c33d85530f263432088c04b03464272025c019000e169c2cb804b0222038c05582b300a6006409088f1018e046a090c0ab0566006402982010237084410580de8223012c15980190b4e014c2b084a9265a0da400c832300a60bbc15582af023623c46c1404b8032169c029804b02220da4299404b8032014c09083690486012c47c8257088e029e05382468243014c00c85a702232474080c201007f10cc0ac400780a6006401f832301c6304c6088101159e0a9c003804b0ab6290c10d8246820300fc071805305661724055803f0032014c071820b0919038e1b48018807f014c071803f05c2040436795830a223f1a080c0e3007e0b74080843d06920b4c170830b01761bec02980190f2e294c0888f4b0eae22943f48a351e460bfc0904111820210f41a480530f5e3d3c0298a351e4e0bfc17e8dc31f5a0316ae280c48203014c0808ecb06fe1e5c7d3410180a61e5c2fa403f807e006418e80531eca0ddc0f1403f81c603640298019007e0b8c00882d713c2057c04d802b10aa0ca47c387af1f0500fe07186fb003204040888243063a1c8c21e834900a614ac6088eb91eca3ddc3ab86cb10f200fc919889d1022204c7fb884121ba10dc25384790cde187c7b781e717e10446029801905b60c7408841e38f2e3e1a080c0e3087a0d2402980190aae151408c831d182207da071c6fb00a60064127872300c6040421e834901c62184129831d182235f43ab8037113a3fdc0f18f770aaa150c0fbc1f70f2e0e6a0f1c0531eca14ac365887924662044409884121ba10dc25384790cde187c7b7809917e1038e21e872300a6006429582d9002227841258bcb013600ac42a838b012e08241948df11afa3cec3ab8f771f0e175405188a50d8e51044ff91fd01c6189ca27410180c6093c029801906c6094412982d900222784a668219179602e4157882b03fe088c33d867516621e4c34781e30201094e0298019063a3ae2128c05300320c74304418181460602127c05300c606e211fc5530a1908f63cb87a117ce085202ec4cd0a25009e02e802682a710140a94221854a009a10dc30f004d0836202857083ef473c01340b7816e009a0f3c367004d079610d802683c744ac01341e1880a09420eec4050a69075e2bf802683ab225c01340a9880a02a20e8c9db004d0706202848a837b1ec401341bb8fbe009a0cbc25f004d062e2028472830b101440b41638d76009a0aed513004d0546a0c802682671114013410da6d6009a085d2c1004d0426455802681e7454401340f1a21e009a077c45f004d03ae1c7802681c3079401340d783c6009a067c405055102e62118026813710940134099881e009a04bc345004d020620283ac80e311a4013406382e60062029c053015d006e00d80b880a70064015869104fd00ee37f82b4804710440134019803216ec057401f81c209d200cc03b0032008c029801f00c6020436680710b46163c513809708020fea038c023003e018c36680810df61c8c029830b003200ec3ab889b114a21ac84b932b00e203bc16a85db0dda025c5138f2516d5025e031801f0d9a008c00c85db0dda00ac01d805301de020433a87a12a9e051404d407188022e1a031c0530032018c02980230616006403885a30b1e289c1a98109131226e43138449032200ac1f2807b27bd01c600f8023003200ec29583310056061416a87011dbe3d246c980372186028c218842b0301007e00c802300a6007c01d806300561c041988185061614ac03885a30b1e289c1a98109131226e431383e500f611240c893de80e33f046c98edf0e4a000c21880370835018e015870108321d0426e401f80761584368802300320cc4015810d0bb6061400f86ed069205740854061ab220042029c0af004600ec62a81c70266) (ReplayFast.packedGroup 6 0xdd20c3c0d501860b4c168815d0e8e1bec0c38dab025e4d2c1ba802a830f035406182d305a205743a3818706fa0dfc0cb812f2696104c01541979b3a02546e441878d82035406182d305a205743a38c7f000a20640c38c9d028a369a0c3c7470df604bc9a582bf005505763a385850df63efc6cc81a700961b040ae8b2918fe371c002812f103208da0aec37d06fe381404a8fd281ab0cc406a40f389c2089206ac0c30e9a1d1c2c284b91ef61ff406a40c38e9a1d1c2c280f302ba061c25c88f11b6e030c3fe8d80830f0cc40aec0f30df6127c2c284db044a1afc3a3803902ba0b4c1688d991ab205ee58a8d6104e200aa0aec04b01e61d1c3a686bf09b600e46c082d71d7a161425c86fb093e0894086c08500562c441e440f389b61afc3a680e305aa0b6c01c80f31b0500e602585310072128c82b800281e71bec24f858509b602e480e8015067502de00a823e81231b5c048408182f63e12009c1970056061c0578013085603cc0ae881f0231004e057844b02e6004c0c386350cf60cac040804b034502062198081074a11ac1fc819d086210f4086839f0b26266451e86590cb602dc09941a39ede1a44218814d1835061e0c38077032f0cac0b58a72831b1b5c97a809b03e1061e225802b06560f9403a8440830b11ec45a417b8d2239520b6d53920c60584564843c82af055c00b80150bd5050e13f802a800300040a140e78002039a035c00100d501f6000807c82bf00049cd41598002170a0abc0010451054e0008af680270004009415180020ba2092c001097904860008186823b000425d411b800217ca08cc00113f5045e0009316822300042ba410980020ce2081c00105f5040600081ae81ff00042f040fb8002063207bc001091d03be000929681d7000452040e9800226da071c0010e6d03760008a2281b3000439540d180022422064c0010aed031e0008f3c818b000437240c18002482205cc001275902b6000939c8153000499340a780024e5a052c00125a5026e000932e812b0004801409180021cc2043c001214101fe0008a2080ef00044c340718002287a031c00107ad012e2d0804b000217c2025c0010b4e16842d48a230aa6018c4c3804b02ae0f5c1958203002a2d6c4fd8789034a5784218842b03ca10f2031c0010b4e16842d48a230aa60f5c101804b0b0a084c4db8053158627ea029c42b002a19f40ce878907f21864af085d10b9e195c32d81f1086210f404b81ef02f604ccac181968097000402585a10b0a16a42d3820307ae288c195827b0c96171c00083d708560004072864f0c9a24241eb88e10896231488f8825060e0a54085813300e208744fd83dd130d012e00085a1049a0f5a01fc001245500ee1f881d4804310e4084842680370004a5840198c7606741fc8aaf03d9001e1338a6f0a25000600d8001000e014c00c8021063a05cc60e81b9052e1cbc396803b0b4e047410085cd16060564124867f038e10ac33a81fd0ee218640b884cb0376040a01dc053003205cc18e8f85004302bc3a0802100a6006c1868c548043008433a8053003614742af8001002200640b981d2804319d400d8c550076014c28e855f008e0004397808d009615e43498011269e001c010846d2b8a22a401f40218cea014c00d851d0abe000462a872f008e02343498ab30e5a00640a8877100c607340e880fb0cb24954010406381ba03fa025c053061900ee0008053003619d428e855f0022001c02586f30b2a553c1af95c50002006c62a800700a619d428e855f0022012c37980630032169c03f835f05aa553c21d82830076029421380770426112c1e7407f8cea014c025954f0002006c28e855f0022006403185a7000e1bcc21d859518aa074c17b95c5038200ea031c00700a6154c2fb403b8002014c00d86750a3a157c0088007003208cc01d85790aa601a201dc01b000e014c00c852b0b4e3ea46c58f4500763b52025c00100363154396873c8037000400380530032018c00d831d00960be4008811906be45e49368b108097006418e8063000e014c02585a706aa3e02025c0af0cea006c000800700a6154c025801105c610a44f085ff22a616da025c0af0aa6006c031800101a20364003805300320bac03f81250af208fc19984ab0ee2012a03fc01b00a6021a025c67d02da50248454041a90a0d7a00dc04100a6018c003845b0ab2000400c831d05f23074025872d0e5e036403f81c70d1e006c048407f80a6006418082f104020922020c0af00a6018c003845b0ab2006418e82f90ab60f0c99c94cf022e31cc6d9403f836207241af40218cea014c01080188003038c003805300320c8c01f800108b601042d387fd054d010601f8053000e000422d80410e8201340298019014e031a020c05300020064191815f22ba01fc15382430b2e01043008613002a084421780071242026a03fc00100a6001c22d87fd007d000601f9365007e014c00c8323000e15644ec800107ea2b3c75682070082005480e4041800e014c19d4001807e014c00c8323000e156417c80410a8e156c52182ad00021c440568246807f001c0298019007e116c2e485330866169c47880c702b100fe02980190462169c03f81eb10c223c4063803e80ff00642d38053020100860ab827a800f1e8404a80530032001c03f83f70b5206a40cc867f0042)))) (q (q (ReplayFast.packedGroup 6 0x3e0201cc3d5016200e42d1858f01ba01c40a6863300ee00ac142832700f61edc074403980560c9c6bf80391ef102c601583271afe14c47bc40a180c602443388d930e9e3b7c6308fb318fe228429680a10c89029600585a1013a0ffc1f9802b05e21c047638633000d027e00585a117ce56fc178406b8f3602e400187a10036038c16d81030d7a1b5c02f843d0e461614035800b013a010c61a888a8087002c009802b00860c5438081df0001027600983f307ce1e0c4cd406b8b0a017c07182db0e4600143a7889b114a21ac84b886300d60c6c02b8a61029a0fdc1e7855d0b6a00ac59d841880d735fc7c58ebb0ae62ca46da405f81c61c8c3b6805f0b0a00cc002874f1136229443590970862015e2c28063142a2f9c1fb932b0d1616cc2f69189083100ce0098a1517ce18b42f480570065017e3b680e305b600740028041002628545f3862d0bd20bc412281c5023d0076218837f00c6355c76f85311db5006e430801d003602ba02bc165038a059c5dd403586fe3b8a00dc0030eda038c3cd8431142a01ac5f3804d002e006c0c6401d90c21e8421e801d006a015c02f809d06360be204ec013027200b202fc0130f4202e409e835f00b30fcc1314057806a038c21e801d002e1b5c04d8590806b2184071843d003a004c06680d30f42161401a86d708de006c0c6809b0bae03fc02b80ef03f600aa01ac585002610f401a85990b46163c06e8071029a0fcc319807702320a1408380e8806b004c01a8224803b1e84031801d01361b5c02c805f0b0a02462cc859d01ee02dc1fb405f90c20fcc0158a3f00b70d7c09e8ec680b3007404d86d700c6218405d87230f36168402c805f10ce016a02fc0630b4219c43d080e30a76146c20c801507fe1734015850d03be036a00ec0630ce2218405d87a101c61c8c3cd801d0b42016402f88670a76146428d8419002a07c42c181df014a00ca02fc0630b42016e44e856d0ea5016603185a100b2219c44e83550e9d016603185a1127614e450a849f2b7e2f9c0ac82f0803b018c43080bb01c61c8c3cd80d300b2006c02d886712762854adf8be7079e0fdc313816f0039016e0318599113a009202cc0630ce21e8402c8031002a16cc97a833a80b3018c0718723083203dc28d853b10ce227401bc16f0ea500c62d981f0800700ac01880b90f3601640058063064e1e8401b80e31b0a3e342158003000a1f6c0808f4320d61a840518150806f018c00580e305be0b54218843d07e60464131825b1aca000c75287dd206e00dc215843127fa06047a84059815e016402d843d07e6017c3388723030a1eca02fc3cf10660f9a02dc67b0e461e6c1b1843103c20f3c55a8a15259219cc07080ea80b31c8c1fc814d08620f9c3c181088087004c02140318f36029c294805b110e00c402c802b00be3b043d08f8d051209c467a8f051506055202fc02b064e010e51683f68063016402d889d0f3600c42cc805f0f42010a02fc0bb0e46166443480e3002e2f9c0768a1480871e6c1aa8fc480631e842a980e305b6029c05c879b0086407404d801503be00c2021c4951f620ef4537826900de010c02e405b8e46149c02cc0e30a52029c3cd80630862016401583271d823dfc3d084b524661c047c6405980c6029c36b809b06363e4a02bc395002e20a2021c01700d100ce0ac81568017004c031400996223b1a002c16f01c6496c16a8041000a3ae400480e3002e3adc66184df0aba02ba004c0e305aa001492d80411d72051c706400581c60b6c00282d5008235f40048c89028e34f2004c0e305aa001416d80411afa005c6bd84df051200cc02c8d27026a34f2002c0e30e2a0b5437d80050012024417c4009800a496c07182d500160274004400b8d821bec917846718fe220c8d3837d06d60dfc64f8ce519ea05841db8d108013001404f802b24b61c5407182d50df60a243808883192a16cc58d8135268a033c0ba400581c60b6c92d82d502221b0492d80e305aa001404f8b2908ce0d8c3808271050e023c342840306fe0dac78283b71ebd001602080e305aa1c5404880570d8200146d981471b3d001601b80e305b6496c16a8239026202c47c3837f0aca31fc405800500121ffc02f800b1be2010c01481611eb21d6c106834280af3ddc0988db080831d34061805701c60b5438a925b05b601040488d7b1d6e012c360805b165236c40968e4c80b70dfc1b98f7f0f363d8a020c05701c60b6c92d82d50e9a1bec02580411b063afc679922f000a2062020d25b01c60b5402040578e9a1d1c02b805b01863dec06a80110b0a12e437d804080b71d34061874700ae3dec06a801105de1614025813900b6168c09085991052037202dc0d500ae1d3406187471ef600442c284b90096043475e40578096030c06a82d305a205743a380571b223b74360805b025e2c546df8f1f013e09c4233405b8e8e161437d80f31a1d015e06a80c305a60b440ae8747025635640bd8c911032015c02d8b111ac105ee06a82d105a61d1c0958d59018605ec0ae412b81aa030c16982d102ba4d3c3a38187013e065c360922f08ce2ca43808271050e0dfc1b581a3162a13c42808bd71e223cc40958f0883470a1c2098d03056233f20cbc0d505a21d1c0c38197028a38620cbc0c301aa0b4c168815d0e8e1bec66584e121661f743eb94c7290a) (q (ReplayFast.packedGroup 6 0x16406084b31925002e0999583158a205445d4001800e00041d381910016006c2c285a10b3203dc414855302ee006400a8427142a192c326864f0cca03942bd80032b062b1439390f1156a2304463843d10ea201c3d981f50ece07740998739102a51a200dc00700020e9c39390f1001f23144508036801700041d3945907ed0006003800107ee167431292db110a40f486c914902ea0f9a000c00b0002003c006401983be1a4c32585c6801b03e4006400f976e001a006c00d0cbe16d4a1382848003001c0058419001e0f9c0d281c10002006407282050c9e3d9c0bb4019a24a001a007c007083203dc0058453264a003c00384530f06162a005c0d702ea0f9c005800d01ee1064003845d264a003e2ae802c801b16d407c8e390509002e003817517c20f9a000c56d00010026165811a800f002c08c8063001203a418d8013000e56dc03b8195015d002e00480e900c6502c005807d0055002e031800901d2001c91d888508c201c40098433032a03749f681050c3616cc029400980c6004c0038217041e037403b83e12895001e031842b00560024074800702ea20cc08c400980c6001c0d5802b00fa502a003c077000e037406880630026000c00580e9211e0024044808302da00a2005c63501a2018c00980030866002c7f28089010600ac0b68029005e03342158149025e073457686928017018c226819d01fa0462003c0630d02000c00980d100ee001c21e903b003e01fc00480e90016067408c80930055002e7f2808f0056002c017814900590026007819900cd001e2188062800b014409240038f4200140018061000e02d419880de800f000c3cd8007001205bc05940098006001400b800708b60184121802b015e19ec380803d0082154c3ca81710011001e002801700060064030802b015e001c00687010082154c05e813b0bf21d040fd400d8006001400b80190036018401580af0f363b9c7e78c6b0d920dfc21e801d1a3609bc79483f30cf609849e08263001a1a7c046401d825e04ec08a401b800e1d1c3cd800500c2000c3938063003200ac05787af086210ac7e8843d0f2a006c2448a3f16220efc879803b00de405c97e401b828a3a3a003c00500c202bc33d80030f36006c00e80070f5e3b9200ec7af1f89001e3cd8003015e19ec0028061003600ac38082710b9a001c2788a530f5e04dc793401b80563b847e48fc118ca09c41bf87011e4610f42e683f327810066030817301cd002e2cc85a301b9001e117843b00d2181c03640058056001c001800500c61c9c3cd87a300163d341c888af07fe0f9c50a83cf003a006400d83f70b3e16cc1208418803715740ef83150001006602c8dfe801710f40038003000a018c393879b00163f3c1b783811f3638040b0804f279a060c35180192769002e3cd80030f4600140318727016a10f40038701003628542e58be720d2428c1fb93cd0c8e1a8c00582d102de130c7c882411e020dbc20c852f1eb600540da401b8e0210f403187270ba61db463c8c7b0f2a006c691827d09863cc200dcc7b18f210f49858e0708e2023c0df804b0c3213d47e440078006001403187270f3600ac00385d3003610f43b68eef1f9e0a241be8d232616381a013c01503be08fa00ec7011751006e00283f307ce0ffc24883ce800f001450a879b0006018c3938be70c5a428c32383f70b3a41a42e5802b0ce2001c1858f2b02e6018c1208419002a16cc286400780560bbc12180ab0092054c261805a800b00ac1ea80ca80071e6c07180b900061e8400286d905c6496c16f80fb0e22001c00d801d0722093200ec01120d200741c2824c803b09342b583ff07e6262c4ff819308560f54110828303b6035c21c91011375006e0098011046a1db421e839104960e140158327065a1c043d1842b004e021402e4007800a03ec38586d901c6004416f925b0f42000c05c879b07620f1400d8a1500564f343b587690eda05bc21e832d0f460e141f987010dfa001c34e8841086e14bc778401b800a038c008879b20d20e4421e80e3000a004492d800301521db4005c3630f3610c40c58a150c5a41a4851810b00ca0ed49da40058f42000c07180050016005c36b809b0036007401a80e30dae026c00b804b00561c042e6818d03f603fc0628673008900761bf8ee88037002c36b809b000a1e8405c843d07e6098c015817315be05140ad400b800a0c2c3d0800301c61c8c3cd801b0016004c2d08a73114a425c431801d006610f40a6809d013e0f3c178802b142a188431980750e020004262850c80671e6c001801b00261db450a8be7015d007600e843d0eda00ca00ec00b0b42010c04e401b800a029c07182d506161e8400187230f360f540158039003616143a9889b114a227c4359097103a015c3b68a61087a05341fb83f3079e157429782928037018c210802b061601643a9889b10d6006c3808225021e021404585cd025e05140cf850d074e00548ef84188037007476f84b500350166048806280730014071802b05aa0c2c3d08723007210c4215843d00be089402c81450216062202fc70102d61d4202cc225025e051408783f308c900e6002802b0f4202e40a4814b049a01640a0401b9e92364c76f80a318fd00163d080030172038c391879b00360b6c08186bd0dae017c21e806b014a001405080390636) (ReplayFast.packedGroup 5 0x6404a8431087a0e6404b817d004202e40c7801e8043098c0e1401d8856000200cc001000e000c21980110226014410a85cb015e145421e839b093e00ac00585530cf6003439381d502fa4f0400c8589003a007e05e80991639007600080af0ce6127c21980110016154c00b867b001a063406389b9131201cc0ed819127d500660008433002e00440f9400b800e0004001831b0e4e1664380842b0eae227445288a710ea218c427921d086203d462b8767087a01ec0ea897e800b00040098003000202bc219801710520044005811d000a1b6c089400b800202bc2198017105200442a980190016053c045808f007e0852005c01101a602b40af800b042900660008019086602bc0158553002e20a4008800d025e2bac08b811b072e08bc0fc4019800202bc0bb864f0c9a192c2a98433002e004400c8031002a0634097812900d202f436886e703d1006e175909c8017023c5bd800a801b001c0008727015e006c0098217001a1d04748401b800202e405780130006085c006901d1cde000421980af0026085c00680b9203a18cc33f801b000211fc72a401ba03a0b7c0158b8d1c3601b41368e2e801f004c0004009ab06026a000c0092296001c0018001079e003c05780090316036450a88730036423c536816924e2050c047401b800e000c00083cf001e02bc004818b01b22854439863b074e0774426845907ce1064828922102d249c4148808e801f001c00083cf015e00245db81948013001c00083cf000602bc01087b9118a2284a1d8001079e0654007808f0aba02fc0e78b7b045a0144004400f800e1664012400b80d2005c2894001800e00040d5800b02ce0fdc113859d0c4a4b6c442886b207a003c00d914901e1006e003800b07ee16743348dfd07cd003e00380e501f24a7c20c400b800e003c00580010d1e006c10b83a7084e48eca74889b116a0e9400187270ce21ecc512874e80370004007800b0d2215b40b98f84801f0004348800b0002001cac184210c66026c3938c650d1a003c87887b921b21ed48a483a708720f9c3c080d7034a075c064400f800e1c9c007400b800e19c439380010b42085c1d380f70b3200542c2867b0356006c005843d086a0ebc1f387890fea068496487970eee01642fc801102720514081400b8ce6172c00183a7002a154c21080550ef62f9c257807907ce297c8cc884d01ca076c2c085c711321974005401b800e1c9c00180010356285455a843d02f200743bc801a803b001c07b8599084200742f18163000e16642d085850d62148c2a785c7013620541ad401d800e03dc2cc858500b217e402380868037001c2cc85850bbe))) (q (ReplayFast.packedGroup 3 0xff4013822d011608f2008c0070b32161424f8016801f001c000800b000a0c6c29486d90136003c2988d82801f00042198011000a0c6c7be400b8002001c002831b08661c9c00582ef1b0200442988f7a801700040038589015e1664393831b000a394c0ca800b0b0a10cc09c8127051606b42fe80110035002e0038001000a1c9c18d80031ed2048c4c44005801e0014057800b0aba005e0008007000602bc2a9831b0ce21c9c47088c1118a21d445087b317a61d9c37d9185047d002e003800106361c9c2cc8320800b000400980070002001400e8433002e004424f80af001a1c9c0ca813f028a00ac001800b0aa6) (q (ReplayFast.packedGroup 2 0x2c05c800f003a00544dc901d089210c421e801102fe040c026846f03363dd406380232675004600380010b1202bc00a8017032a26240088003000a0c6c0918f62802b001c007800b0b32161400a80ae802f001c007800b015e16642c28017002b063400a40178002001405c831b203a395200ac553002a) (ReplayFast.packedGroup 1 0x10026001c0008727000a02bc18d800326fa0024000800500060c6c04080ae8007001c0008005063602bc33d800d0b0a16642c485530006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37149 : (runProg 6 (evenMask 217) (s37149,get4 s37149 0) p37149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h56 h62 h63 h64 h78 h84 h87 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u23 Z2796 23) 56) 63)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37149 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,(R (R Z5133 u14 14) u78 78),Z761,Z761⟩,⟨(R u124 Z1458 124),Z6444,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2228 107),Z7283,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z165,Z3738,Z165,Z165⟩,⟨Z1001,(R Z5398 u84 84),Z1001,Z1001⟩,⟨(R (R Z1650 u16 16) u64 64),Z6713,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2435,(R (R Z7380 u16 16) u55 55),Z2435,Z2435⟩⟩,⟨⟨Z348,(R (R Z4150 u14 14) u78 78),Z348,Z348⟩,⟨(R u23 Z1162 23),Z6074,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1878,Z6843,Z1878,Z1878⟩,⟨(R u56 Z2647 56),Z7508,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z505,(R (R Z4910 u14 14) u78 78),Z505,Z505⟩,⟨(R u30 Z1326 30),(R Z6270 u16 16),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2047,Z6978,Z2047,Z2047⟩,⟨Z2999,Z7673,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z823,(R (R Z5166 u14 14) u78 78),Z823,Z823⟩,⟨(R Z1515 u94 94),Z6486,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2246 43),(R Z7308 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z199 1),Z3829,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1089 u87 87),Z5797,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1742,Z6758,Z1742,Z1742⟩,⟨(R u113 Z2507 113),Z7407,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4422,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1216 56),Z6114,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z1925 109),(R Z6878 u55 55),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,Z7552,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z554 107),Z4961,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1359 u94 94),Z6308,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u56 Z2065 56),(R Z7057 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7754,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,Z5253,Z904,Z904⟩,⟨(R u63 Z1576 63),Z6554,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u45 Z2308 45),(R Z7328 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z268 u14 14),Z3882,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1107,Z5984,Z1107,Z1107⟩,⟨Z1781,Z6780,Z1781,Z1781⟩,⟨(R u49 Z2526 49),Z7432,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z394,(R (R Z4753 u14 14) u78 78),Z394,Z394⟩,⟨Z1278,(R Z6158 u55 55),Z1278,Z1278⟩,⟨Z1973,(R Z6925 u16 16),Z1973,Z1973⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z7575 u55 55),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z602,(R (R (R Z5075 u14 14) u78 78) u84 84),Z602,Z602⟩,⟨Z1395,Z6354,Z1395,Z1395⟩,⟨(R Z2098 u120 120),(R Z7160 u55 55),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128),Z7833,(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128),(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5357 u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u63 (R u23 Z1592 23) 63),Z6653,(R u63 (R u23 Z1592 23) 63),(R u63 (R u23 Z1592 23) 63)⟩,⟨(R u109 Z2327 109),(R Z7349 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z298 u78 78),Z4088,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1137,(R Z6038 u16 16),Z1137,Z1137⟩,⟨Z1856,Z6813,Z1856,Z1856⟩,⟨Z2574,Z7475,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z440 65),(R Z4792 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1306,Z6226,Z1306,Z1306⟩,⟨Z1992,Z6955,Z1992,Z1992⟩,⟨(R u113 Z2934 113),Z7644,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z5096 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1424,Z6404,Z1424,Z1424⟩,⟨Z2201,Z7190,Z2201,Z2201⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,(R (R Z5141 u14 14) u78 78),Z774,Z774⟩,⟨(R u30 Z1468 30),Z6456,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2233 107),(R Z7293 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z178,Z3760,Z178,Z178⟩,⟨Z1005,Z5458,Z1005,Z1005⟩,⟨(R u128 Z1660 128),Z6719,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z7386 u16 16),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4158 u14 14) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R u23 Z1173 23) u55 55),Z6082,(R (R u23 Z1173 23) u55 55),(R (R u23 Z1173 23) u55 55)⟩,⟨Z1882,Z6857,Z1882,Z1882⟩,⟨(R (R Z2677 u84 84) u120 120),Z7518,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z509,(R (R Z4914 u14 14) u78 78),Z509,Z509⟩,⟨Z1337,(R Z6278 u16 16),Z1337,Z1337⟩,⟨(R u56 Z2052 56),Z6997,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7678,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z827 u78 78),(R (R Z5178 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u30 Z1521 30),Z6510,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2269 107),(R Z7314 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1094 u87 87),Z5956,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1768,(R Z6766 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2511 113),Z7413,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z382,Z4484,Z382,Z382⟩,⟨(R u56 Z1220 56),Z6124,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1939,Z6893,Z1939,Z1939⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7557,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z559,(R (R (R Z5057 u14 14) u78 78) u84 84),Z559,Z559⟩,⟨Z1365,Z6320,Z1365,Z1365⟩,⟨(R u56 Z2069 56),(R (R Z7065 u16 16) u55 55),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u109 Z3150 109),Z7803,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R Z5316 u84 84),Z908,Z908⟩,⟨(R u23 Z1580 23),Z6606,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2314 109),(R Z7333 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3886,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u30 Z1112 30),Z5998,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u107 Z1815 107),Z6788,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z7445,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z398,(R (R Z4758 u14 14) u78 78),Z398,Z398⟩,⟨Z1284,Z6174,Z1284,Z1284⟩,⟨Z1980,(R Z6930 u16 16),Z1980,Z1980⟩,⟨(R u56 Z2853 56),Z7618,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z608,(R (R (R Z5079 u14 14) u78 78) u84 84),Z608,Z608⟩,⟨Z1407,Z6364,Z1407,Z1407⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7168,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3322,Z7838,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3675,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u87 87),(R Z5366 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1610,Z6666,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z7356 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u23 Z308 23),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1144,Z6046,Z1144,Z1144⟩,⟨Z1862,Z6821,Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z7480 u55 55),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z4851,Z459,Z459⟩,⟨Z1310,(R Z6240 u16 16),Z1310,Z1310⟩,⟨(R (R Z2017 u47 47) u55 55),Z6961,(R (R Z2017 u47 47) u55 55),(R (R Z2017 u47 47) u55 55)⟩,⟨(R u62 Z2952 62),Z7648,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z5117 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1435 u60 60),Z6418,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2205,Z7200,Z2205,Z2205⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,(R (R Z5149 u14 14) u78 78),Z809,Z809⟩,⟨Z1504,Z6470,Z1504,Z1504⟩,⟨(R u107 Z2237 107),(R Z7297 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨(R Z188 u84 84),Z3764,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1009,Z5653,Z1009,Z1009⟩,⟨(R u128 Z1670 128),Z6727,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u128 Z2481 128),(R (R Z7392 u16 16) u55 55),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z357,(R (R Z4166 u14 14) u78 78),Z357,Z357⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z6092 u55 55),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1886,Z6867,Z1886,Z1886⟩,⟨(R u113 Z2712 113),Z7527,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4932,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1347,(R Z6286 u16 16),Z1347,Z1347⟩,⟨Z2056,Z7018,Z2056,Z2056⟩,⟨(R u124 Z3082 124),Z7683,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5199 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z6526,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u107 Z2273 107),(R Z7318 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1098,(R Z5966 u16 16),Z1098,Z1098⟩,⟨Z1772,(R Z6771 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2515 113),(R Z7420 u55 55),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z386,Z4536,Z386,Z386⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z6138,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z1956,Z6904,Z1956,Z1956⟩,⟨(R (R Z2781 u120 120) u126 126),Z7562,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5062 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1385,Z6332,Z1385,Z1385⟩,⟨Z2080,Z7111,Z2080,Z2080⟩,⟨(R u62 (R u30 Z3177 30) 62),(R Z7815 u55 55),(R u62 (R u30 Z3177 30) 62),(R u62 (R u30 Z3177 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z931 u84 84),(R Z5343 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1584,(R Z6620 u55 55),Z1584,Z1584⟩,⟨(R u109 Z2319 109),(R Z7338 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z283,(R (R Z3980 u14 14) u78 78),Z283,Z283⟩,⟨Z1122,Z6010,Z1122,Z1122⟩,⟨(R u107 Z1828 107),Z6796,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z7450 u55 55),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z402,(R (R Z4762 u14 14) u78 78),Z402,Z402⟩,⟨Z1292,Z6190,Z1292,Z1292⟩,⟨Z1984,Z6936,Z1984,Z1984⟩,⟨(R (R u56 (R Z2862 u55 55) 56) u64 64),Z7625,(R (R u56 (R Z2862 u55 55) 56) u64 64),(R (R u56 (R Z2862 u55 55) 56) u64 64)⟩⟩,⟨⟨Z613,(R (R (R Z5083 u14 14) u78 78) u84 84),Z613,Z613⟩,⟨Z1411,Z6378,Z1411,Z1411⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7176 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3326,(R Z7846 u55 55),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z139,Z139⟩,⟨Z993,(R Z5374 u84 84),Z993,Z993⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6680 u55 55),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7360 u16 16),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z328,(R (R Z4138 u14 14) u78 78),Z328,Z328⟩,⟨(R u23 Z1149 23),Z6054,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1867,Z6825,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z7489,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z484 u14 14),Z4876,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1317,(R Z6248 u16 16),Z1317,Z1317⟩,⟨Z2025,Z6967,Z2025,Z2025⟩,⟨(R u124 Z2975 124),Z7662,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5121 u14 14) u78 78),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1442,Z6428,Z1442,Z1442⟩,⟨(R u43 Z2214 43),Z7232,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z813,(R (R Z5158 u14 14) u78 78),Z813,Z813⟩,⟨Z1509,Z6478,Z1509,Z1509⟩,⟨(R u107 Z2241 107),(R Z7303 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R Z192 u84 84),Z3823,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1067,Z5709,Z1067,Z1067⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6740,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z7401,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z365,Z4224,Z365,Z365⟩,⟨(R u23 Z1209 23),(R Z6106 u16 16),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1890,Z6872,Z1890,Z1890⟩,⟨(R u113 Z2719 113),Z7542,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4943 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1354 u94 94),Z6300,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u56 Z2061 56),(R Z7031 u55 55),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7709 u55 55),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5210,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,Z6542,Z1572,Z1572⟩,⟨(R u107 Z2277 107),(R Z7324 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨(R u30 Z1103 30),Z5974,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1776,(R Z6775 u16 16),Z1776,Z1776⟩,⟨(R u113 Z2519 113),Z7428,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z390,(R (R Z4733 u14 14) u78 78),Z390,Z390⟩,⟨Z1254,Z6150,Z1254,Z1254⟩,⟨Z1966,(R Z6918 u16 16),Z1966,Z1966⟩,⟨(R (R Z2786 u120 120) u126 126),Z7571,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z593,(R (R Z5066 u14 14) u78 78),Z593,Z593⟩,⟨Z1389,(R Z6340 u55 55),Z1389,Z1389⟩,⟨Z2088,(R Z7115 u55 55),Z2088,Z2088⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),Z7823,(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R Z5353 u84 84),Z936,Z936⟩,⟨(R u63 Z1588 63),Z6638,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 Z2323 109),(R Z7343 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z292,Z4012,Z292,Z292⟩,⟨Z1128,Z6022,Z1128,Z1128⟩,⟨Z1838,(R Z6803 u55 55),Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R Z7465 u55 55),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,(R Z4787 u84 84),Z406,Z406⟩,⟨Z1301,Z6210,Z1301,Z1301⟩,⟨Z1988,Z6942,Z1988,Z1988⟩,⟨Z2893,Z7637,Z2893,Z2893⟩⟩,⟨⟨Z617,(R (R Z5092 u14 14) u78 78),Z617,Z617⟩,⟨Z1416,(R Z6390 u55 55),Z1416,Z1416⟩,⟨Z2177,(R Z7182 u16 16),Z2177,Z2177⟩,Z3357⟩⟩,⟨⟨⟨Z160,Z3713,Z160,Z160⟩,⟨Z997,(R Z5383 u84 84),Z997,Z997⟩,⟨(R u30 Z1626 30),Z6694,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7374 u16 16) u55 55),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z335,(R (R Z4144 u14 14) u78 78),Z335,Z335⟩,⟨(R u23 Z1154 23),Z6062,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1874,Z6833,Z1874,Z1874⟩,⟨Z2626,Z7504,Z2626,Z2626⟩⟩,⟨⟨Z495,(R (R (R Z4905 u14 14) u78 78) u84 84),Z495,Z495⟩,⟨Z1321,(R Z6256 u16 16),Z1321,Z1321⟩,⟨Z2041,Z6974,Z2041,Z2041⟩,⟨(R u124 Z2987 124),Z7668,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z752,(R (R Z5129 u14 14) u78 78),Z752,Z752⟩,⟨(R u124 Z1449 124),Z6436,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2224 43),Z7251,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z767,(R (R Z5138 u14 14) u78 78),Z767,Z767⟩,⟨(R Z1460 u84 84),Z6450,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u107 Z2229 107),Z7285,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z172,Z3756,Z172,Z172⟩,⟨Z1002,Z5433,Z1002,Z1002⟩,⟨Z1656,(R Z6715 u16 16),Z1656,Z1656⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7383 u16 16),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4151 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1165 23),Z6076,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1879,Z6844,Z1879,Z1879⟩,⟨(R Z2652 u60 60),(R Z7509 u55 55),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4911 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1327,(R Z6272 u16 16),Z1327,Z1327⟩,⟨Z2048,(R Z6979 u55 55),Z2048,Z2048⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7674,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z824 u78 78),(R (R Z5167 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1516 u94 94),Z6488,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2247 43),(R Z7309 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3830,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1090 u87 87),Z5802,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1754,Z6759,Z1754,Z1754⟩,⟨(R u113 Z2508 113),(R Z7408 u55 55),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4426,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1217 56),Z6116,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z1930 109),Z6879,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,Z7553,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z556 107),Z4985,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1360,Z6310,Z1360,Z1360⟩,⟨(R u56 Z2066 56),(R Z7060 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7755,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3603,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z905,Z5258,Z905,Z905⟩,⟨(R u23 Z1577 23),(R Z6558 u55 55),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2310 45),(R (R Z7329 u16 16) u55 55),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3883,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 Z1109 30),Z5986,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1782,Z6781,Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z7434,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z395,(R (R Z4755 u14 14) u78 78),Z395,Z395⟩,⟨Z1279,(R Z6160 u55 55),Z1279,Z1279⟩,⟨Z1975,(R Z6926 u16 16),Z1975,Z1975⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),Z7576,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z603,(R (R (R Z5076 u14 14) u78 78) u84 84),Z603,Z603⟩,⟨Z1397,Z6356,Z1397,Z1397⟩,⟨(R Z2099 u120 120),Z7161,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3317,(R Z7834 u55 55),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R Z5358 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1599,Z6654,Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R (R Z7350 u16 16) u55 55),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z299 u78 78),Z4092,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1140,(R Z6040 u16 16),Z1140,Z1140⟩,⟨Z1858,Z6814,Z1858,Z1858⟩,⟨Z2575,(R Z7476 u55 55),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z446 65),(R Z4793 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z6234 u16 16),Z1307,Z1307⟩,⟨Z1993,(R Z6956 u55 55),Z1993,Z1993⟩,⟨(R u113 Z2937 113),Z7645,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5097 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1427,Z6406,Z1427,Z1427⟩,⟨Z2202,Z7191,Z2202,Z2202⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z775,(R (R Z5142 u14 14) u78 78),Z775,Z775⟩,⟨(R u30 Z1471 30),Z6462,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2234 107),(R Z7294 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z180,Z3761,Z180,Z180⟩,⟨Z1006,Z5482,Z1006,Z1006⟩,⟨(R u128 Z1661 128),Z6721,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7388 u16 16),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z353,(R (R Z4160 u14 14) u78 78),Z353,Z353⟩,⟨Z1201,Z6084,Z1201,Z1201⟩,⟨Z1883,Z6859,Z1883,Z1883⟩,⟨Z2681,Z7523,Z2681,Z2681⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4915 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1341,(R Z6280 u16 16),Z1341,Z1341⟩,⟨Z2053,Z7010,Z2053,Z2053⟩,⟨(R u107 Z3041 107),(R Z7679 u55 55),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z35,Z3557,Z35,Z35⟩,⟨(R Z829 u78 78),(R Z5195 u84 84),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u62 (R u30 Z1523 30) 62),Z6514,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u107 Z2270 107),(R Z7315 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z5958,Z1095,Z1095⟩,⟨Z1769,(R Z6767 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2512 113),Z7417,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z383,Z4496,Z383,Z383⟩,⟨(R u56 Z1221 56),Z6126,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1943,Z6895,Z1943,Z1943⟩,⟨(R u56 Z2750 56),(R Z7558 u55 55),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z565,(R (R Z5058 u14 14) u78 78),Z565,Z565⟩,⟨Z1368,Z6322,Z1368,Z1368⟩,⟨Z2076,Z7078,Z2076,Z2076⟩,⟨(R u109 Z3151 109),(R Z7805 u55 55),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R Z5321 u84 84),Z926,Z926⟩,⟨(R u63 (R u23 Z1581 23) 63),Z6610,(R u63 (R u23 Z1581 23) 63),(R u63 (R u23 Z1581 23) 63)⟩,⟨(R u109 Z2315 109),(R Z7335 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z273 u14 14),Z3976,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u30 Z1113 30),Z6002,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u107 Z1818 107),Z6789,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z7447,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z399,(R (R Z4759 u14 14) u78 78),Z399,Z399⟩,⟨Z1286,Z6178,Z1286,Z1286⟩,⟨Z1981,Z6932,Z1981,Z1981⟩,⟨(R u56 Z2856 56),Z7619,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z609,(R (R (R Z5080 u14 14) u78 78) u84 84),Z609,Z609⟩,⟨Z1408,Z6370,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3323,(R Z7840 u55 55),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,(R Z5367 u84 84),Z990,Z990⟩,⟨(R Z1619 u87 87),Z6674,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7357 u16 16),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z309,(R (R Z4130 u14 14) u78 78),Z309,Z309⟩,⟨(R Z1145 u94 94),Z6048,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1863,Z6822,Z1863,Z1863⟩,⟨(R u113 Z2604 113),Z7481,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z463,Z4860,Z463,Z463⟩,⟨(R u30 Z1312 30),(R Z6242 u16 16),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R (R Z2020 u47 47) u55 55),Z6964,(R (R Z2020 u47 47) u55 55),(R (R Z2020 u47 47) u55 55)⟩,⟨(R u62 Z2963 62),(R Z7649 u55 55),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z724,(R (R Z5118 u14 14) u78 78),Z724,Z724⟩,⟨(R Z1436 u60 60),Z6420,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2206,Z7203,Z2206,Z2206⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z810,(R (R Z5150 u14 14) u78 78),Z810,Z810⟩,⟨Z1505,Z6472,Z1505,Z1505⟩,⟨(R u107 Z2238 107),(R Z7299 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z189,Z3769,Z189,Z189⟩,⟨Z1014,Z5654,Z1014,Z1014⟩,⟨(R u128 Z1671 128),(R Z6732 u16 16),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨Z2483,(R Z7393 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z359,(R (R Z4168 u14 14) u78 78),Z359,Z359⟩,⟨(R u23 Z1206 23),Z6094,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1887,Z6869,Z1887,Z1887⟩,⟨(R u113 Z2713 113),(R Z7528 u55 55),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4940 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1348,Z6294,Z1348,Z1348⟩,⟨(R u56 Z2057 56),Z7022,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7685 u55 55),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5200 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u30 Z1534 30) 62),Z6528,(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7320 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1100 30),(R Z5968 u16 16),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1773,(R Z6772 u16 16),Z1773,Z1773⟩,⟨(R u113 Z2516 113),Z7424,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z387,Z4556,Z387,Z387⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z6140,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z1959,Z6905,Z1959,Z1959⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7564 u55 55),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5063 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1386,Z6334,Z1386,Z1386⟩,⟨Z2082,Z7112,Z2082,Z2082⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7818,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z932 u84 84),(R Z5346 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u63 Z1585 63),Z6622,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u109 Z2320 109),(R Z7339 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z285,Z3984,Z285,Z285⟩,⟨Z1124,Z6012,Z1124,Z1124⟩,⟨(R u107 Z1830 107),Z6800,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z7451,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z403,(R (R Z4763 u14 14) u78 78),Z403,Z403⟩,⟨Z1293,Z6194,Z1293,Z1293⟩,⟨Z1985,Z6939,Z1985,Z1985⟩,⟨(R (R u56 (R Z2864 u55 55) 56) u64 64),Z7628,(R (R u56 (R Z2864 u55 55) 56) u64 64),(R (R u56 (R Z2864 u55 55) 56) u64 64)⟩⟩,⟨⟨Z614,(R (R Z5089 u14 14) u78 78),Z614,Z614⟩,⟨Z1412,Z6382,Z1412,Z1412⟩,⟨Z2155,(R Z7177 u16 16),Z2155,Z2155⟩,⟨Z3337,(R Z7849 u55 55),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨Z994,(R Z5375 u84 84),Z994,Z994⟩,⟨(R (R Z1623 u87 87) u127 127),Z6682,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2356 109),(R Z7371 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z330,(R (R Z4140 u14 14) u78 78),Z330,Z330⟩,⟨(R u23 Z1150 23),Z6056,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1869,(R Z6826 u55 55),Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z7491,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z485 u14 14),Z4878,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u30 Z1318 30),(R Z6250 u16 16),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2032,(R Z6968 u55 55),Z2032,Z2032⟩,⟨(R u124 Z2976 124),Z7663,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z5122 u14 14) u78 78),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u124 Z1443 124),Z6430,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u43 Z2216 43),Z7233,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z820,(R (R Z5159 u14 14) u78 78),Z820,Z820⟩,⟨Z1510,Z6480,Z1510,Z1510⟩,⟨Z2242,(R (R Z7304 u16 16) u55 55),Z2242,Z2242⟩⟩,⟨⟨(R Z193 u84 84),Z3826,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1076,Z5725,Z1076,Z1076⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6742,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z7403,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z366,(R Z4262 u84 84),Z366,Z366⟩,⟨(R u56 (R u23 Z1210 23) 56),(R Z6108 u16 16),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨(R u45 Z1892 45),Z6874,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2720 113),(R Z7543 u55 55),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4946 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1355 u94 94),Z6302,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2062,Z7032,Z2062,Z2062⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7723,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5211,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,Z6546,Z1573,Z1573⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7325 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R u30 Z1104 30),Z5978,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1778,(R (R Z6776 u16 16) u55 55),Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z7429,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z391,(R Z4735 u84 84),Z391,Z391⟩,⟨Z1255,Z6152,Z1255,Z1255⟩,⟨Z1967,(R Z6919 u16 16),Z1967,Z1967⟩,⟨(R (R Z2834 u120 120) u127 127),Z7572,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z594,(R (R Z5067 u14 14) u78 78),Z594,Z594⟩,⟨Z1390,Z6344,Z1390,Z1390⟩,⟨Z2090,Z7146,Z2090,Z2090⟩,⟨(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R Z7824 u55 55),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64),(R (R u63 (R (R Z3236 u47 47) u55 55) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z941 23),(R Z5354 u84 84),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1589 23),(R Z6642 u55 55),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2324 109),(R Z7345 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4052 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1131,Z6032,Z1131,Z1131⟩,⟨Z1849,Z6806,Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z7469,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4788 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,Z6214,Z1302,Z1302⟩,⟨Z1989,(R Z6943 u55 55),Z1989,Z1989⟩,⟨(R u49 Z2902 49),Z7639,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z618,(R (R Z5093 u14 14) u78 78),Z618,Z618⟩,⟨Z1418,(R Z6392 u55 55),Z1418,Z1418⟩,⟨Z2178,(R Z7183 u16 16),Z2178,Z2178⟩,Z3372⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,⟨Z998,(R Z5385 u84 84),Z998,Z998⟩,⟨(R u30 Z1627 30),Z6696,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7375 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z341,(R (R Z4146 u14 14) u78 78),Z341,Z341⟩,⟨(R u23 Z1156 23),Z6064,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1875,Z6834,Z1875,Z1875⟩,⟨Z2628,Z7505,Z2628,Z2628⟩⟩,⟨⟨Z499,(R (R Z4906 u14 14) u78 78),Z499,Z499⟩,⟨Z1322,(R Z6262 u16 16),Z1322,Z1322⟩,⟨Z2043,Z6975,Z2043,Z2043⟩,⟨(R u124 Z2988 124),Z7669,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z753,(R (R Z5130 u14 14) u78 78),Z753,Z753⟩,⟨Z1451,(R Z6438 u55 55),Z1451,Z1451⟩,⟨(R (R u43 Z2225 43) u47 47),Z7253,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z772,(R (R Z5139 u14 14) u78 78),Z772,Z772⟩,⟨Z1466,Z6452,Z1466,Z1466⟩,⟨(R u107 Z2230 107),(R Z7287 u55 55),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z174,Z3758,Z174,Z174⟩,⟨Z1003,Z5435,Z1003,Z1003⟩,⟨(R u128 Z1658 128),Z6716,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7384 u16 16),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4152 u14 14) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R u23 Z1170 23) u55 55),Z6078,(R (R u23 Z1170 23) u55 55),(R (R u23 Z1170 23) u55 55)⟩,⟨Z1880,(R Z6845 u55 55),Z1880,Z1880⟩,⟨(R u124 Z2662 124),Z7510,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4912 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1335,(R Z6274 u16 16),Z1335,Z1335⟩,⟨Z2049,Z6980,Z2049,Z2049⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7675 u55 55),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z825 u78 78),(R (R Z5172 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1517 u94 94),Z6494,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2249 43),(R Z7310 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1091 u87 87),Z5818,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1755,(R Z6764 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2509 113),Z7409,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z380,Z4440,Z380,Z380⟩,⟨Z1218,Z6118,Z1218,Z1218⟩,⟨(R u109 Z1931 109),(R Z6885 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7554 u55 55),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4995,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1361,Z6312,Z1361,Z1361⟩,⟨Z2067,(R Z7062 u16 16),Z2067,Z2067⟩,⟨(R u124 Z3098 124),(R Z7756 u55 55),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,Z5263,Z906,Z906⟩,⟨Z1578,Z6562,Z1578,Z1578⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z7330 u16 16),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R u30 Z1110 30),Z5990,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1784,Z6783,Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R Z7441 u55 55),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z396,(R (R Z4756 u14 14) u78 78),Z396,Z396⟩,⟨Z1281,Z6162,Z1281,Z1281⟩,⟨Z1976,(R Z6928 u16 16),Z1976,Z1976⟩,⟨(R (R Z2839 u87 87) u127 127),Z7606,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z605,(R (R (R Z5077 u14 14) u78 78) u84 84),Z605,Z605⟩,⟨Z1398,Z6358,Z1398,Z1398⟩,⟨(R Z2100 u120 120),Z7163,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3318,Z7835,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5363 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1601,Z6658,Z1601,Z1601⟩,⟨Z2329,(R Z7351 u16 16),Z2329,Z2329⟩⟩,⟨⟨Z300,(R (R Z4124 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1142 u94 94),Z6042,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1859,Z6818,Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z7477,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4794 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1308 30),(R Z6236 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z1994,Z6957,Z1994,Z1994⟩,⟨Z2942,Z7646,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z5115 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1430,Z6410,Z1430,Z1430⟩,⟨Z2203,Z7192,Z2203,Z2203⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z776,(R (R Z5143 u14 14) u78 78),Z776,Z776⟩,⟨(R Z1492 u61 61),Z6464,(R Z1492 u61 61),(R Z1492 u61 61)⟩,⟨(R u107 Z2235 107),(R Z7295 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z182,Z3762,Z182,Z182⟩,⟨Z1007,Z5494,Z1007,Z1007⟩,⟨Z1668,Z6723,Z1668,Z1668⟩,⟨(R u128 Z2477 128),(R (R Z7389 u16 16) u55 55),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z354,(R (R Z4162 u14 14) u78 78),Z354,Z354⟩,⟨(R u23 Z1202 23),Z6086,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1884,Z6863,Z1884,Z1884⟩,⟨(R u49 Z2688 49),Z7525,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4916 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1342,(R (R Z6282 u16 16) u55 55),Z1342,Z1342⟩,⟨Z2054,Z7012,Z2054,Z2054⟩,⟨(R u107 Z3045 107),Z7680,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5196 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u62 (R u30 Z1526 30) 62),Z6518,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7316 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,Z5960,Z1096,Z1096⟩,⟨Z1770,(R Z6768 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2513 113),Z7418,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z384,Z4516,Z384,Z384⟩,⟨Z1241,Z6130,Z1241,Z1241⟩,⟨Z1950,(R Z6898 u55 55),Z1950,Z1950⟩,⟨Z2770,Z7559,Z2770,Z2770⟩⟩,⟨⟨Z579,(R (R Z5060 u14 14) u78 78),Z579,Z579⟩,⟨Z1369,Z6326,Z1369,Z1369⟩,⟨Z2077,Z7095,Z2077,Z2077⟩,⟨(R (R Z3153 u126 126) u127 127),Z7806,(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z927,(R Z5340 u84 84),Z927,Z927⟩,⟨(R u63 Z1582 63),Z6616,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2316 109),(R Z7336 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z276,(R (R Z3978 u14 14) u78 78),Z276,Z276⟩,⟨Z1114,Z6006,Z1114,Z1114⟩,⟨(R u107 Z1819 107),(R Z6790 u55 55),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z7448,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z400,(R (R Z4760 u14 14) u78 78),Z400,Z400⟩,⟨Z1287,Z6182,Z1287,Z1287⟩,⟨Z1982,Z6933,Z1982,Z1982⟩,⟨(R u56 Z2859 56),(R Z7620 u55 55),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z611,(R (R (R Z5081 u14 14) u78 78) u84 84),Z611,Z611⟩,⟨Z1409,Z6372,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7174 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3324,(R Z7843 u55 55),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,(R Z5368 u84 84),Z991,Z991⟩,⟨(R (R Z1620 u87 87) u127 127),Z6676,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 Z2334 45),(R Z7358 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4131 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1146 u94 94),Z6050,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1864,Z6823,Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R Z7483 u55 55),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z475,Z4868,Z475,Z475⟩,⟨(R u30 Z1313 30),(R Z6244 u16 16),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R (R Z2021 u47 47) u55 55),Z6965,(R (R Z2021 u47 47) u55 55),(R (R Z2021 u47 47) u55 55)⟩,⟨(R u62 Z2965 62),Z7650,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5119 u14 14) u78 78),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1439 u60 60),Z6422,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2212 43),Z7215,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R (R Z5151 u14 14) u78 78),Z811,Z811⟩,⟨Z1506,Z6474,Z1506,Z1506⟩,⟨(R u107 Z2239 107),(R Z7301 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨(R Z190 u84 84),Z3771,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1042,Z5655,Z1042,Z1042⟩,⟨(R Z1672 u94 94),Z6736,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2490 49),Z7398,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z360,(R (R Z4170 u14 14) u78 78),Z360,Z360⟩,⟨(R u23 Z1207 23),Z6096,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1888,Z6870,Z1888,Z1888⟩,⟨(R u113 Z2714 113),Z7540,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4941 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1349,Z6296,Z1349,Z1349⟩,⟨Z2058,Z7023,Z2058,Z2058⟩,⟨(R u128 (R u124 Z3085 124) 128),(R Z7694 u55 55),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3581,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5201 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u62 (R u30 Z1537 30) 62),Z6538,(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,⟨(R u107 Z2275 107),(R Z7321 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1101,Z5970,Z1101,Z1101⟩,⟨Z1774,(R Z6773 u16 16),Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z7426,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z388,Z4560,Z388,Z388⟩,⟨(R (R Z1251 u87 87) u120 120),Z6142,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1962,Z6913,Z1962,Z1962⟩,⟨(R Z2783 u120 120),Z7568,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5064 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1387,Z6336,Z1387,Z1387⟩,⟨Z2084,Z7113,Z2084,Z2084⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),Z7819,(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3635,Z87,Z87⟩,⟨(R Z933 u84 84),(R Z5347 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u23 Z1586 23),Z6630,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2321 109),(R (R Z7340 u16 16) u55 55),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z286,Z4000,Z286,Z286⟩,⟨Z1125,Z6014,Z1125,Z1125⟩,⟨Z1833,Z6801,Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z7462,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z404,(R Z4768 u84 84),Z404,Z404⟩,⟨Z1296,Z6202,Z1296,Z1296⟩,⟨Z1986,Z6940,Z1986,Z1986⟩,⟨(R (R u56 (R Z2865 u55 55) 56) u64 64),(R Z7630 u55 55),(R (R u56 (R Z2865 u55 55) 56) u64 64),(R (R u56 (R Z2865 u55 55) 56) u64 64)⟩⟩,⟨⟨Z615,(R (R Z5090 u14 14) u78 78),Z615,Z615⟩,⟨Z1413,Z6384,Z1413,Z1413⟩,⟨Z2175,(R Z7178 u16 16),Z2175,Z2175⟩,Z3339⟩⟩,⟨⟨⟨Z158,Z3708,Z158,Z158⟩,⟨Z995,(R Z5376 u84 84),Z995,Z995⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z6690 u55 55),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2357 109),(R Z7372 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z331,(R (R Z4142 u14 14) u78 78),Z331,Z331⟩,⟨(R u23 Z1151 23),Z6058,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1870,Z6827,Z1870,Z1870⟩,⟨(R u113 Z2616 113),Z7501,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z488,Z4884,Z488,Z488⟩,⟨(R u30 Z1319 30),(R Z6252 u16 16),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2035,Z6969,Z2035,Z2035⟩,⟨Z2982,(R Z7664 u55 55),Z2982,Z2982⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z5127 u14 14) u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1445,Z6432,Z1445,Z1445⟩,⟨(R u43 Z2222 43),Z7234,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z821,(R (R Z5160 u14 14) u78 78),Z821,Z821⟩,⟨(R Z1513 u94 94),(R Z6482 u55 55),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2243 43),(R Z7305 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z194,Z3827,Z194,Z194⟩,⟨Z1077,Z5789,Z1077,Z1077⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6744,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z7405,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z369,(R Z4272 u84 84),Z369,Z369⟩,⟨(R u56 (R u23 Z1211 23) 56),Z6110,(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u109 Z1918 109),(R Z6875 u55 55),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),Z7544,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4947 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1356 u94 94),Z6304,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u56 Z2063 56),Z7049,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u124 Z3093 124),Z7744,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z883,Z5247,Z883,Z883⟩,⟨(R u23 Z1574 23),Z6550,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2299 45),(R Z7326 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z257,Z3880,Z257,Z257⟩,⟨Z1105,Z5980,Z1105,Z1105⟩,⟨Z1779,(R Z6777 u16 16),Z1779,Z1779⟩,⟨Z2522,Z7430,Z2522,Z2522⟩⟩,⟨⟨Z392,(R (R Z4751 u14 14) u78 78),Z392,Z392⟩,⟨Z1275,Z6154,Z1275,Z1275⟩,⟨Z1969,(R Z6920 u16 16),Z1969,Z1969⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7573,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z596,(R (R Z5068 u14 14) u78 78),Z596,Z596⟩,⟨Z1391,Z6350,Z1391,Z1391⟩,⟨Z2093,(R Z7149 u55 55),Z2093,Z2093⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),Z7825,(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3652,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z960,(R Z5355 u84 84),Z960,Z960⟩,⟨(R u63 (R u23 Z1590 23) 63),(R Z6644 u55 55),(R u63 (R u23 Z1590 23) 63),(R u63 (R u23 Z1590 23) 63)⟩,⟨(R u109 Z2325 109),(R Z7347 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4058 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1133,Z6034,Z1133,Z1133⟩,⟨Z1850,Z6808,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z7470,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4790 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z6218,Z1304,Z1304⟩,⟨Z1990,Z6949,Z1990,Z1990⟩,⟨(R u113 Z2924 113),(R Z7640 u55 55),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z5094 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1419,Z6394,Z1419,Z1419⟩,⟨Z2195,(R Z7184 u16 16),Z2195,Z2195⟩,Z3375⟩⟩,⟨⟨⟨Z162,Z3733,Z162,Z162⟩,⟨Z999,(R Z5390 u84 84),Z999,Z999⟩,⟨Z1630,(R Z6702 u55 55),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7377 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z344,(R (R Z4148 u14 14) u78 78),Z344,Z344⟩,⟨(R u23 Z1159 23),Z6070,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1876,Z6835,Z1876,Z1876⟩,⟨(R u56 Z2635 56),Z7506,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z500,(R (R Z4908 u14 14) u78 78),Z500,Z500⟩,⟨(R u30 Z1324 30),(R Z6264 u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2044,Z6976,Z2044,Z2044⟩,⟨Z2992,(R Z7670 u55 55),Z2992,Z2992⟩⟩,⟨⟨Z755,(R (R Z5131 u14 14) u78 78),Z755,Z755⟩,⟨(R u124 Z1452 124),(R Z6440 u55 55),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u107 Z2226 107),Z7255,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z773,(R (R Z5140 u14 14) u78 78),Z773,Z773⟩,⟨(R u30 Z1467 30),Z6454,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2232 107),Z7288,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z176,Z3759,Z176,Z176⟩,⟨Z1004,Z5444,Z1004,Z1004⟩,⟨Z1659,Z6718,Z1659,Z1659⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7385 u16 16) u55 55),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4156 u14 14) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R u23 Z1172 23) u55 55),Z6080,(R (R u23 Z1172 23) u55 55),(R (R u23 Z1172 23) u55 55)⟩,⟨Z1881,Z6846,Z1881,Z1881⟩,⟨(R u124 Z2668 124),Z7512,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4913 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1336,(R Z6276 u16 16),Z1336,Z1336⟩,⟨Z2051,Z6996,Z2051,Z2051⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7676,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3542,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z826 u78 78),(R (R Z5173 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u30 Z1520 30),Z6506,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u43 Z2251 43),(R Z7312 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,Z5954,Z1093,Z1093⟩,⟨Z1756,(R Z6765 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2510 113),Z7411,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z381,Z4480,Z381,Z381⟩,⟨(R u56 Z1219 56),Z6120,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 Z1936 109),Z6889,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z7555,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u107 Z558 107),Z5002,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1362,Z6318,Z1362,Z1362⟩,⟨(R u56 Z2068 56),(R Z7064 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u124 Z3102 124),Z7757,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,Z5280,Z907,Z907⟩,⟨(R u63 Z1579 63),Z6602,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2313 109),(R Z7332 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z271 u14 14),Z3885,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1111,Z5992,Z1111,Z1111⟩,⟨(R u43 Z1789 43),Z6787,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z7442,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z397,(R (R Z4757 u14 14) u78 78),Z397,Z397⟩,⟨Z1283,(R Z6170 u16 16),Z1283,Z1283⟩,⟨Z1979,(R (R Z6929 u16 16) u55 55),Z1979,Z1979⟩,⟨(R u56 Z2852 56),(R Z7609 u55 55),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z606,(R (R (R Z5078 u14 14) u78 78) u84 84),Z606,Z606⟩,⟨Z1399,Z6362,Z1399,Z1399⟩,⟨(R Z2101 u120 120),(R Z7167 u55 55),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3321,(R Z7837 u55 55),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z986 u84 84),(R Z5365 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1604,(R Z6662 u55 55),Z1604,Z1604⟩,⟨(R u45 Z2330 45),(R Z7354 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u23 Z306 23),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1143 u94 94),Z6044,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1860,Z6819,Z1860,Z1860⟩,⟨(R u113 Z2602 113),Z7479,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z4849,Z455,Z455⟩,⟨Z1309,(R Z6238 u16 16),Z1309,Z1309⟩,⟨Z1995,Z6959,Z1995,Z1995⟩,⟨Z2946,Z7647,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z5116 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1434,Z6412,Z1434,Z1434⟩,⟨Z2204,Z7197,Z2204,Z2204⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z808,(R (R Z5148 u14 14) u78 78),Z808,Z808⟩,⟨Z1503,Z6466,Z1503,Z1503⟩,⟨(R u107 Z2236 107),(R Z7296 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z185,Z3763,Z185,Z185⟩,⟨Z1008,Z5610,Z1008,Z1008⟩,⟨(R u128 Z1669 128),Z6725,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u128 Z2480 128),(R Z7390 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z356,(R (R Z4164 u14 14) u78 78),Z356,Z356⟩,⟨(R u23 Z1204 23),(R Z6090 u55 55),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1885,Z6865,Z1885,Z1885⟩,⟨(R u113 Z2708 113),Z7526,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z512,(R Z4921 u84 84),Z512,Z512⟩,⟨Z1343,(R (R Z6284 u16 16) u55 55),Z1343,Z1343⟩,⟨(R u56 Z2055 56),(R Z7013 u55 55),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7682 u55 55),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5197 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u62 (R u30 Z1528 30) 62),(R Z6522 u55 55),(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,⟨(R u107 Z2272 107),(R (R Z7317 u16 16) u55 55),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1097 30),Z5962,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1771,(R Z6769 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2514 113),Z7419,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z385,Z4524,Z385,Z385⟩,⟨(R (R Z1248 u84 84) u87 87),Z6132,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1955,(R Z6901 u16 16),Z1955,Z1955⟩,⟨Z2779,(R Z7561 u55 55),Z2779,Z2779⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5061 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1383,Z6330,Z1383,Z1383⟩,⟨Z2079,Z7110,Z2079,Z2079⟩,⟨(R u62 (R u30 Z3176 30) 62),(R Z7812 u55 55),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z930 u84 84),(R Z5341 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u23 Z1583 23),(R Z6618 u55 55),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2317 109),(R Z7337 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z277,(R (R Z3979 u14 14) u78 78),Z277,Z277⟩,⟨(R u30 Z1115 30),Z6008,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u107 Z1827 107),Z6794,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z7449,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z401,(R (R Z4761 u14 14) u78 78),Z401,Z401⟩,⟨Z1290,Z6186,Z1290,Z1290⟩,⟨Z1983,Z6934,Z1983,Z1983⟩,⟨(R (R u56 (R Z2861 u55 55) 56) u64 64),Z7621,(R (R u56 (R Z2861 u55 55) 56) u64 64),(R (R u56 (R Z2861 u55 55) 56) u64 64)⟩⟩,⟨⟨Z612,(R (R (R Z5082 u14 14) u78 78) u84 84),Z612,Z612⟩,⟨Z1410,Z6374,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7175 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3325,Z7844,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R Z5373 u84 84),Z992,Z992⟩,⟨(R Z1621 u127 127),(R Z6678 u55 55),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7359 u16 16) u55 55),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4132 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1147 u94 94),Z6052,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1866,Z6824,Z1866,Z1866⟩,⟨(R u113 Z2612 113),Z7484,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z480 u14 14),Z4869,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u30 Z1314 30),(R Z6246 u16 16),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R (R Z2022 u47 47) u55 55),Z6966,(R (R Z2022 u47 47) u55 55),(R (R Z2022 u47 47) u55 55)⟩,⟨(R Z2970 u60 60),Z7661,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5120 u14 14) u78 78),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1440,Z6426,Z1440,Z1440⟩,⟨(R u43 Z2213 43),Z7223,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z812,(R (R Z5152 u14 14) u78 78),Z812,Z812⟩,⟨Z1507,Z6476,Z1507,Z1507⟩,⟨(R u107 Z2240 107),(R Z7302 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R Z191 u84 84),Z3800,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u23 Z1044 23),Z5657,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6738,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),Z7399,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z363,(R (R Z4172 u14 14) u78 78),Z363,Z363⟩,⟨(R u56 (R u23 Z1208 23) 56),Z6102,(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1889,(R Z6871 u55 55),Z1889,Z1889⟩,⟨(R u113 Z2718 113),Z7541,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4942 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1353,Z6298,Z1353,Z1353⟩,⟨(R u56 Z2059 56),Z7027,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7695,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3582,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5203 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 (R Z1540 u14 14) 30),Z6540,(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z7322 u16 16),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1102,Z5972,Z1102,Z1102⟩,⟨Z1775,(R Z6774 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z7427,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z389,Z4572,Z389,Z389⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),Z6148,(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z1964,(R Z6917 u16 16),Z1964,Z1964⟩,⟨(R (R Z2784 u120 120) u126 126),Z7570,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z592,(R (R Z5065 u14 14) u78 78),Z592,Z592⟩,⟨Z1388,(R Z6338 u55 55),Z1388,Z1388⟩,⟨Z2086,Z7114,Z2086,Z2086⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7820 u55 55),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z88,Z88⟩,⟨Z934,(R Z5352 u84 84),Z934,Z934⟩,⟨(R u63 (R u23 Z1587 23) 63),Z6634,(R u63 (R u23 Z1587 23) 63),(R u63 (R u23 Z1587 23) 63)⟩,⟨(R u109 Z2322 109),(R Z7341 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z289,Z4004,Z289,Z289⟩,⟨Z1127,(R Z6018 u55 55),Z1127,Z1127⟩,⟨Z1837,Z6802,Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z7464,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z405,(R Z4786 u84 84),Z405,Z405⟩,⟨Z1299,Z6206,Z1299,Z1299⟩,⟨Z1987,Z6941,Z1987,Z1987⟩,⟨(R (R u56 Z2866 56) u64 64),Z7635,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z616,(R (R Z5091 u14 14) u78 78),Z616,Z616⟩,⟨Z1415,Z6386,Z1415,Z1415⟩,⟨Z2176,(R Z7180 u16 16),Z2176,Z2176⟩,Z3353⟩⟩,⟨⟨⟨Z159,Z3712,Z159,Z159⟩,⟨Z996,(R Z5377 u84 84),Z996,Z996⟩,⟨Z1625,(R Z6692 u55 55),Z1625,Z1625⟩,⟨(R u109 Z2360 109),(R Z7373 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z333,(R (R Z4143 u14 14) u78 78),Z333,Z333⟩,⟨(R u23 Z1153 23),Z6060,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1873,Z6829,Z1873,Z1873⟩,⟨(R u113 Z2617 113),Z7502,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z489,(R (R Z4904 u14 14) u78 78),Z489,Z489⟩,⟨(R u30 Z1320 30),(R Z6254 u16 16),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2038,Z6972,Z2038,Z2038⟩,⟨(R u124 Z2986 124),Z7667,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z751,(R (R Z5128 u14 14) u78 78),Z751,Z751⟩,⟨(R u124 Z1446 124),Z6434,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2223 43),Z7238,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3517,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z822,(R (R Z5165 u14 14) u78 78),Z822,Z822⟩,⟨(R Z1514 u94 94),(R Z6484 u55 55),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2244 43),(R Z7307 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1078,Z5791,Z1078,Z1078⟩,⟨Z1731,Z6752,Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z7406,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z372,(R Z4296 u84 84),Z372,Z372⟩,⟨(R u56 Z1214 56),Z6112,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z1924 109),Z6876,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),Z7548,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4960,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1358 u94 94),Z6306,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2064,(R Z7056 u16 16),Z2064,Z2064⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7745 u55 55),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3601,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z894,Z5248,Z894,Z894⟩,⟨Z1575,Z6552,Z1575,Z1575⟩,⟨(R u45 Z2301 45),(R Z7327 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z263,Z3881,Z263,Z263⟩,⟨(R u30 Z1106 30),Z5982,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1780,Z6779,Z1780,Z1780⟩,⟨(R u49 Z2525 49),(R Z7431 u55 55),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z393,(R (R (R Z4752 u14 14) u78 78) u84 84),Z393,Z393⟩,⟨Z1276,Z6156,Z1276,Z1276⟩,⟨Z1970,(R Z6924 u16 16),Z1970,Z1970⟩,⟨(R (R Z2836 u87 87) u120 120),Z7574,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z599,(R (R (R Z5073 u14 14) u78 78) u84 84),Z599,Z599⟩,⟨Z1394,Z6352,Z1394,Z1394⟩,⟨(R Z2096 u120 120),Z7154,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7827 u55 55),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,(R Z5356 u84 84),Z982,Z982⟩,⟨(R u63 Z1591 63),Z6646,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 Z2326 109),(R Z7348 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u78 78),Z4076,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1134,Z6036,Z1134,Z1134⟩,⟨Z1853,Z6812,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z7474,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4791 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1305,(R Z6222 u55 55),Z1305,Z1305⟩,⟨Z1991,Z6954,Z1991,Z1991⟩,⟨(R u113 Z2928 113),Z7641,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5095 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1421,Z6402,Z1421,Z1421⟩,⟨Z2196,(R Z7186 u16 16),Z2196,Z2196⟩,Z3376⟩⟩,⟨⟨⟨Z164,Z3735,Z164,Z164⟩,⟨Z1000,(R Z5392 u84 84),Z1000,Z1000⟩,⟨(R u30 Z1636 30),(R Z6704 u55 55),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7379 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4149 u14 14) u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1160 23),Z6072,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1877,Z6842,Z1877,Z1877⟩,⟨(R u56 Z2640 56),Z7507,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z501,(R (R Z4909 u14 14) u78 78),Z501,Z501⟩,⟨(R u30 Z1325 30),(R Z6266 u16 16),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2046,Z6977,Z2046,Z2046⟩,⟨(R Z2997 u126 126),Z7671,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z758,(R (R Z5132 u14 14) u78 78),Z758,Z758⟩,⟨(R u124 Z1455 124),Z6442,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u107 Z2227 107),Z7279,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37149 ok37149)
