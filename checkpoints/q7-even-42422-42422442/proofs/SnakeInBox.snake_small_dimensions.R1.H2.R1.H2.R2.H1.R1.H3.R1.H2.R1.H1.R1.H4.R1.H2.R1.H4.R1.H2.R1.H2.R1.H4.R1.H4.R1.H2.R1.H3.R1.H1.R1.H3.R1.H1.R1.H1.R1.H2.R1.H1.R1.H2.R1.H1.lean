import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s37510 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 16376103028) (lf 57349)) (node (lf 129205167038635) (lf 1144030862041055267) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 1008908582655885370) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 1062977070374420584) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3342691) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 13825064988) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038938879508502) (lf 136352327729216) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13577312605488510992432) (lf 103363622862862) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14295408773) (lf 131954482479132) (lf 14295408773) (lf 14295408773)) (node (lf 17114341567) (lf 810742501530304542) (lf 17114341567) (lf 17114341567)) (node (lf 6241755165) (lf 8265060184905422045248) (lf 6241755165) (lf 6241755165)) (node (lf 8523800691) (lf 12751994942) (lf 8523800691) (lf 8523800691))) (node (node (lf 1351717) (lf 12885450816) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 1116987276863143976) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 9298276037806919712880) (lf 16443613413) (lf 16443613413)) (node (lf 14093884494345342271550) (lf 12616925232) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597587) (lf 3408193) (lf 8781695128555888640080) (lf 1597587)) (node (lf 1062952877763674252) (lf 756691601501437980) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 132505178595529) (lf 1144037462198173792) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104396091597) (lf 1044925280483049480) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319459988) (lf 1008911876090232860) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288981) (lf 123159127523406) (lf 6510288981) (lf 6510288981)) (node (lf 16577896691) (lf 81367618945044) (lf 16577896691) (lf 16577896691))) (node (node (lf 118757994446996) (lf 1008913529518686238) (lf 118757994446996) (lf 118757994446996)) (node (lf 12953567420) (lf 9371756724247253647390) (lf 12953567420) (lf 12953567420)) (node (lf 1826975) (lf 9298167925027583557696) (lf 1826975) (lf 1826975)) (node (lf 136905641238745) (lf 747687701318516772) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8412526037914533249156) (lf 16107724912) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8634004080183119200394) (lf 7084387486198430908456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 1044957718626762766) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 1062963868517138480) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 130854635782286) (lf 864783491727163420) (lf 130854635782286) (lf 130854635782286)) (node (lf 679955) (lf 7379562419573154644020) (lf 679955) (lf 679955)) (node (lf 69826572574823) (lf 114361826410504) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695887) (lf 3219847) (lf 1695887) (lf 1695887)) (node (lf 103916399648923) (lf 1117004865827602460) (lf 103916399648923) (lf 103916399648923)) (node (lf 761931) (lf 139654083887216) (lf 761931) (lf 761931)) (node (lf 66528306045013) (lf 1044925284241702948) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10478164980977407000588) (lf 1144006672784883747) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 9297996769550045495326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 9150539933640156676168) (lf 942187) (lf 942187)) (node (lf 17114833147) (lf 11006312484) (lf 17114833147) (lf 17114833147))) (node (node (lf 31339370061863) (lf 1008908582051905594) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306155323595) (lf 9371900844932887904296) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404841) (lf 14966620196) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178773) (lf 114361155321906) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205152082650513412) (lf 3359067) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133602810945683) (lf 136350985551900) (lf 133602810945683) (lf 133602810945683)) (node (lf 8117540287063797563540) (lf 105565599039546) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718439) (lf 97865930522636) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 136352529055779) (lf 12013707411) (lf 12013707411)) (node (lf 139100905971885) (lf 1135039055815114780) (lf 139100905971885) (lf 139100905971885)) (node (lf 1728715) (lf 9298167921729048674362) (lf 1728715) (lf 1728715)) (node (lf 136905641205973) (lf 1310768) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12953329823) (lf 12080144436) (lf 12953329823) (lf 12953329823)) (node (lf 15503794375) (lf 9371846796239801221150) (lf 15503794375) (lf 15503794375)) (node (lf 8929278100447367282850) (lf 9298113889528636407886) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1711436585663037532) (lf 103365233541158) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 11342758052) (lf 927853686511222860) (lf 11342758052) (lf 11342758052)) (node (lf 8707854107422429315212) (lf 1116991675178090548) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150634525732254580904) (lf 116011227922488) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3260709) (lf 15838576696) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 8560226103384309628990) (lf 1106053)) (node (lf 103915460059301) (lf 1080987063388209219) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434573) (lf 954873083708735560) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930661) (lf 16376389748) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 42333143932939) (lf 3309929) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702859460787) (lf 16643981340) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023641) (lf 123158724870216) (lf 2023641) (lf 2023641)) (node (lf 132507192107241) (lf 9002866869972572291086) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 756694358199435294) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 1080958479173025822) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980386013) (lf 9371864829330008408128) (lf 16980386013) (lf 16980386013)) (node (lf 16712130791) (lf 1044949473497514064) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274414891845003001860) (lf 13826023502) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044949476249747652) (lf 9371756729744811786280) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547813) (lf 14965669896) (lf 16443547813) (lf 16443547813)) (node (lf 1148555360443678942) (lf 458800) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 130855843250256) (lf 1409359877)) (node (lf 11476983951) (lf 864777994168942620) (lf 11476983951) (lf 11476983951)) (node (lf 132505178579145) (lf 102266661453876) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127590573) (lf 1044926379994693640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794823) (lf 3506545) (lf 43432789794823) (lf 43432789794823)) (node (lf 66524816023593) (lf 1144019866924613660) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967257) (lf 139651802185806) (lf 8120967257) (lf 8120967257)) (node (lf 16577880243) (lf 936830091722686484) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 11274616867) (lf 1269787) (lf 1269787)) (node (lf 12953551008) (lf 112160789856286) (lf 12953551008) (lf 12953551008)) (node (lf 1585320401457348696) (lf 9372026958916594040896) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1121531563521933528) (lf 91270471270436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1324114368224616482) (lf 16644595832) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928551710789) (lf 9297996775047603634216) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129454243913) (lf 122608298491966) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227913) (lf 1071984262045827120) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 1369155863667154984) (lf 1008898681950502940) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1728659) (lf 8855301945472603127860) (lf 1728659) (lf 1728659)) (node (lf 69826438291535) (lf 936853181466918920) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14027071631) (lf 3416479) (lf 14027071631) (lf 14027071631)) (node (lf 9224227824150619963546) (lf 1080977167783411740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007699) (lf 7379562422871689527354) (lf 1007699) (lf 1007699)) (node (lf 68727329169461) (lf 93469226172458) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279072873654419468) (lf 1409187) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111478853765) (lf 7600923336363444011038) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 9298276015816687157320) (lf 1990885) (lf 1990885)) (node (lf 17114816755) (lf 104464611000356) (lf 17114816755) (lf 17114816755))) (node (node (lf 57728185999399) (lf 954868685058244672) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510062301381) (lf 9371954888128416448552) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803301) (lf 1004410480452206634) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 107764756545592) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 1089970077883973778) (lf 900818886352863260) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729171) (lf 116560715481146) (lf 729171) (lf 729171)) (node (lf 1974385) (lf 9395699724) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 107214463729692) (lf 1220629) (lf 1220629)) (node (lf 1135012671898730668) (lf 1144052852273938460) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1663131) (lf 9372062984415078187066) (lf 1663131) (lf 1663131)) (node (lf 139104664461493) (lf 12617777208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1581217) (lf 1008905279020490804) (lf 1581217) (lf 1581217)) (node (lf 8486430125394151096454) (lf 8265069173412979130398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 9298276019115222040654) (lf 7047258181) (lf 7047258181)) (node (lf 139104664395965) (lf 134151559610406) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15570641062) (lf 1117004870861127756) (lf 15570641062) (lf 15570641062)) (node (lf 61028197556295) (lf 13423181896) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 114361826435152) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 936853188714823742) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 8560226106682844512324) (lf 1597573)) (node (lf 130303739125901) (lf 1135030262339436640) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 1117004869317623884) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148749317144652) (lf 10737877000) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1207006483456303114) (lf 3244397) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 103915996881045) (lf 900822184887795740) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827015) (lf 139651399532616) (lf 1827015) (lf 1827015)) (node (lf 132507124990184) (lf 1062937482922655764) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1302679) (lf 10603749406) (lf 1302679) (lf 1302679)) (node (lf 35738356228145) (lf 6862999530218191224862) (lf 35738356228145) (lf 35738356228145)) (node (lf 1135030266232471756) (lf 9150512907644345892928) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2039929) (lf 1071984265401319528) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 14228676692) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302231115) (lf 112161460944936) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 1004380791624548364) (lf 7449927719) (lf 7449927719)) (node (lf 9408965512754617893054) (lf 130854501072944) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 130857453863016) (lf 2483134469)) (node (lf 16040419471) (lf 954849988058529820) (lf 16040419471) (lf 16040419471)) (node (lf 16174948557) (lf 113261777895476) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007368016167084) (lf 127550328537096) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671480971) (lf 3252619) (lf 10671480971) (lf 10671480971)) (node (lf 34638576115755) (lf 1080973869248479260) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 138552693194836) (lf 16711885013) (lf 16711885013)) (node (lf 68727597867123) (lf 12617678868) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671579283) (lf 837761893560287267) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 131951999451166) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 7600977402648716738632) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 8523849851) (lf 90163711967268) (lf 8523849851) (lf 8523849851))) (node (node (lf 15503532199) (lf 17046986878) (lf 15503532199) (lf 15503532199)) (node (lf 44535388872717) (lf 7600923341861002149928) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 1826976) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195149) (lf 15972810800) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 10134610055) (lf 10134610055)) (node (lf 1369155863667154984) (lf 1144006672784883740) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 102762089264516544363790356) (lf 8855392017465150701620) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175194347) (lf 13153894408) (lf 16175194347) (lf 16175194347))) (node (node (lf 13959807116) (lf 3359103) (lf 13959807116) (lf 13959807116)) (node (lf 106115557187757) (lf 1080980466318344220) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608356753915930) (lf 7822320309438543102010) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641320661) (lf 882798996190953514) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10551960982613777399822) (lf 116561320181844) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 9150449838557864919070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 9371900864724097204300) (lf 1990887) (lf 1990887)) (node (lf 16846250171) (lf 129753378816036) (lf 16846250171) (lf 16846250171))) (node (node (lf 57727649128485) (lf 918844288233209928) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306960629957) (lf 9372080988917983051816) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108474212521) (lf 14965735472) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522845) (lf 12751192120) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033517067) (lf 3473761) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579237) (lf 1080962874132037660) (lf 31339638579237) (lf 31339638579237)) (node (lf 680007) (lf 138550948364346) (lf 680007) (lf 680007)) (node (lf 62129856913489) (lf 114358605185036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801187861) (lf 1597468) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244511) (lf 7379454321087469649950) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 7822320312737077985344) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040563618513076) (lf 114361827065936) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 303139) (lf 1144013272338382900) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 9298113863140357341214) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 9150666041026793046100) (lf 7315693605) (lf 7315693605)) (node (lf 1139548161054572732) (lf 11408965674) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1342130966965346338) (lf 1135020366734786638) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 100949364644900102929465358) (lf 15033794656) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255266859) (lf 1827004) (lf 8255266859) (lf 8255266859)) (node (lf 3162411) (lf 936856487249707076) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 129755526299716) (lf 1597575)) (node (lf 130304812884109) (lf 1117024662070427760) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858317001) (lf 1080980470345105492) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127639725) (lf 1310728) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 112711552835723) (lf 3244399) (lf 112711552835723) (lf 112711552835723)) (node (lf 846776247694688404) (lf 900825483422728220) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1630359) (lf 136353133035596) (lf 1630359) (lf 1630359)) (node (lf 132506990739664) (lf 7674584206371291693076) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10805764245) (lf 900827138461597726) (lf 10805764245) (lf 10805764245)) (node (lf 1441187619047669808) (lf 7822230222052832739358) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 9298113881832055013440) (lf 778271) (lf 778271)) (node (lf 13872496543863466033208) (lf 1099008062188847212) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125906229502117) (lf 15033983072) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980235) (lf 131952670539816) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 14966423564) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 1062953972912341040) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3424585) (lf 10000375941) (lf 10000375941)) (node (lf 16040583311) (lf 1134993975837704220) (lf 16040583311) (lf 16040583311)) (node (lf 16175079633) (lf 136351522422836) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007367613317292) (lf 127550328602632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171591) (lf 3449251) (lf 1171591) (lf 1171591)) (node (lf 105016045559987) (lf 927853678659469340) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843417) (lf 138553498501216) (lf 1843417) (lf 1843417)) (node (lf 68727329415221) (lf 134150351650836) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550627467) (lf 1080956277062393896) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 7084387480700872769566) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 8265069196502723313736) (lf 843877) (lf 843877)) (node (lf 8523833459) (lf 7674647265562168016932) (lf 8523833459) (lf 8523833459))) (node (node (lf 26940786663461) (lf 900827140340645946) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344237589254090412032012) (lf 9150449844055423057960) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487591464) (lf 122606552809508) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162383) (lf 11945836594) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357093109794) (lf 112161729380380) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 121510330671253) (lf 9371954894725486215220) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114734831) (lf 882793497290637324) (lf 17114734831) (lf 17114734831))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 139100906021037) (lf 1080987063388209180) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810587) (lf 8855392020763685584954) (lf 1810587) (lf 1810587)) (node (lf 134706483601589) (lf 114359947362352) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 8191210140627843104910) (lf 138551552737404) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 7600959365160463040542) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 9372026965513663807564) (lf 1925315) (lf 1925315)) (node (lf 1711436586065756268) (lf 936839987327270950) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 57728186064937) (lf 1080973874818842696) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707854109071898132676) (lf 918833291573428276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835670185) (lf 127558314950704) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522847) (lf 1062963868517138488) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 12482723868) (lf 64324987412517) (lf 64324987412517)) (node (lf 778263) (lf 113262583201856) (lf 778263) (lf 778263)) (node (lf 62129722695729) (lf 90169483231246) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925139) (lf 116559171977244) (lf 12147925139) (lf 12147925139)) (node (lf 12953575611) (lf 8855193846986918133790) (lf 12953575611) (lf 12953575611)) (node (lf 6241820749) (lf 9298059838636526469184) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040562678857908) (lf 134153036365940) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1351843) (lf 12482797626) (lf 1351843) (lf 1351843)) (node (lf 99135164195684672269221896) (lf 9298275992726942973982) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 9298240000213807661152) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 134151828045866) (lf 2089087) (lf 2089087))) (node (node (lf 12550774955) (lf 1080980469741125716) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125297862) (lf 17047060606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726059) (lf 13154017348) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 13960183888) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3260721) (lf 7674728344649111994430) (lf 90117)) (node (lf 12550758539) (lf 1144030862041055299) (lf 12550758539) (lf 12550758539)) (node (lf 1712209) (lf 1080966176693944378) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 1099008066416705644) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3178857) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 14227767324) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777875) (lf 138551351017536) (lf 1777875) (lf 1777875)) (node (lf 13577312605488510795824) (lf 97866064740366) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295670933) (lf 136352529055772) (lf 14295670933) (lf 14295670933)) (node (lf 140200686117023) (lf 11544018974) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369885) (lf 8855355995265201438784) (lf 8389369885) (lf 8389369885)) (node (lf 8523800679) (lf 936856485370658884) (lf 8523800679) (lf 8523800679))) (node (node (lf 10773132748219717271556) (lf 13087801408) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128107668906181) (lf 98967321215016) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 122604941836296) (lf 15906676933) (lf 15906676933)) (node (lf 115457101795695841518534718) (lf 114354578456624) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 127557308317776) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 810734797835190300) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448521) (lf 1117024660526923888) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091565) (lf 11006148616) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891447050372) (lf 3441009) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953542185) (lf 1080969471201902620) (lf 35737953542185) (lf 35737953542185)) (node (lf 5973385289) (lf 131955220676686) (lf 5973385289) (lf 5973385289)) (node (lf 16846332147) (lf 7674647256766074994708) (lf 16846332147) (lf 16846332147))) (node (node (lf 14496743572) (lf 1080971123556745246) (lf 14496743572) (lf 14496743572)) (node (lf 106115624304800) (lf 102265185058846) (lf 106115624304800) (lf 106115624304800)) (node (lf 1843297) (lf 9371954901322555981888) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933528) (lf 747687701855387684) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8412526040113556504708) (lf 16643981347) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 7527109343968265453608) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 14966439950) (lf 15503777959) (lf 15503777959)) (node (lf 3514795) (lf 1071971067906097200) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3457357) (lf 13221798021) (lf 13221798021)) (node (lf 130854635749518) (lf 918826688060915740) (lf 130854635749518) (lf 130854635749518)) (node (lf 1745107) (lf 7600923348458071916596) (lf 1745107) (lf 1745107)) (node (lf 62129856897103) (lf 127555966140424) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 13892837519) (lf 3277179) (lf 13892837519) (lf 13892837519)) (node (lf 7010609527555859234970) (lf 1135019264605519900) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007709) (lf 138555109113976) (lf 1007709) (lf 1007709)) (node (lf 66528306044981) (lf 1062939682751217700) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1279072873654468628) (lf 1144006672785104936) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111747322053) (lf 9371783745845017919518) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 9371900862525073948744) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599027) (lf 855787294299766820) (lf 16980599027) (lf 16980599027))) (node (node (lf 26940786663433) (lf 1008913531397734458) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871749) (lf 8855446054063609479208) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915977) (lf 122606686961702) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227925) (lf 130853829984306) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740205152082650513412) (lf 3391835) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133603213598867) (lf 139649520484380) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406036) (lf 109963645616186) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16040911055) (lf 882782497342423052) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 107212987154460) (lf 12013723795) (lf 12013723795)) (node (lf 864795044787683500) (lf 1144046255204073500) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 2056403) (lf 9371954898024021098554) (lf 2056403) (lf 2056403)) (node (lf 136905641205941) (lf 855781796473192498) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15100813471) (lf 13087703092) (lf 15100813471) (lf 15100813471)) (node (lf 13490512007) (lf 8265060166213724373022) (lf 13490512007) (lf 13490512007)) (node (lf 1876069) (lf 9371900865823608832078) (lf 1876069) (lf 1876069)) (node (lf 139105067245757) (lf 936839987327336486) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 127554691580068) (lf 954875284275494988) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898083468) (lf 1144013272942362676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579047833768) (lf 122608297689144) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3309861) (lf 15972810808) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 114361960628286) (lf 1138821)) (node (lf 95119232770189) (lf 1080987068958376032) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412361) (lf 1008916279237279816) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722662989) (lf 9395339272) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 42333143932933) (lf 3342697) (lf 42333143932933) (lf 42333143932933)) (node (lf 99517816152213) (lf 16912449564) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 131954818023496) (lf 1777815) (lf 1777815)) (node (lf 132507192107217) (lf 104463134605326) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080563219) (lf 810737553727979550) (lf 2080563219) (lf 2080563219)) (node (lf 17114325151) (lf 1116987276192055326) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 7822347334334842257472) (lf 14832804045) (lf 14832804045)) (node (lf 17114783987) (lf 1062963872007028816) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773348927598900822020) (lf 14227767331) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044953874296258756) (lf 102265856147496) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15369543845) (lf 14965735432) (lf 15369543845) (lf 15369543845)) (node (lf 1148555360443547838) (lf 107764756545584) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 134154378182736) (lf 2483101701)) (node (lf 16040419495) (lf 900806791724777500) (lf 16040419495) (lf 16040419495)) (node (lf 14027432137) (lf 105565196386356) (lf 14027432137) (lf 14027432137)) (node (lf 130307497500845) (lf 11140382728) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1215988393071165446) (lf 3178869) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1405158271937314856) (lf 918844280247222300) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 8120901705) (lf 123159530176596) (lf 8120901705) (lf 8120901705)) (node (lf 16846315699) (lf 9932570644) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080612379) (lf 11275624488) (lf 2080612379) (lf 2080612379)) (node (lf 1597507) (lf 113260301500446) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 9298276011418640646208) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905708339416) (lf 7674611236765148987428) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10847144904496058220550) (lf 16912769148) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 42336231399437) (lf 9371783751342576058408) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642313) (lf 114359947386960) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293449) (lf 15570108464) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3440975) (lf 2617319431) (lf 2617319431)) (node (lf 167133284016168) (lf 1080956277062172700) (lf 167133284016168) (lf 167133284016168)) (node (lf 1744981) (lf 9150449850652492824628) (lf 1744981) (lf 1744981)) (node (lf 13503584177088541573222) (lf 1044939574134423560) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 14027071629) (lf 3441021) (lf 14027071629) (lf 14027071629)) (node (lf 9224218816401005428890) (lf 1117005965339246620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007691) (lf 7527136375461634375738) (lf 1007691) (lf 1007691)) (node (lf 112434676557187077582389300) (lf 801734202898137130) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1302559) (lf 1409091) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 7822284265248361283614) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 9372062992111659581512) (lf 1876163) (lf 1876163)) (node (lf 17114816747) (lf 107763145932836) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727112241161) (lf 954870336271843392) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323589) (lf 9298239969427482083368) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 1044957720505810986) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391773) (lf 127555966140472) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 8929061900174174208146) (lf 918833285130780700) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729159) (lf 123157785346106) (lf 729159) (lf 729159)) (node (lf 62129856946281) (lf 12617613324) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190509587) (lf 286748) (lf 46731190509587) (lf 46731190509587)) (node (lf 1135011022429913260) (lf 92369580261406) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056347) (lf 9372080998813587701818) (lf 2056347) (lf 2056347)) (node (lf 139104664330421) (lf 104464342564920) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1843361) (lf 1008913530995081268) (lf 1843361) (lf 1843361)) (node (lf 1646665) (lf 9150512888952648220702) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 8855446078252865290324) (lf 7047258149) (lf 7047258149)) (node (lf 139104127525053) (lf 103365501911082) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15570641060) (lf 1135019269370642508) (lf 15570641060) (lf 15570641060)) (node (lf 61028197556239) (lf 13691617356) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742795) (lf 1540179) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 1044939579771912254) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 8707800059272789360708) (lf 1138823)) (node (lf 103915460010125) (lf 1135030259721961539) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418185) (lf 1144026467081896012) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 12617777160) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1207006483456303108) (lf 3309933) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 134702859460773) (lf 1080966172666970140) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023647) (lf 116561923440716) (lf 2023647) (lf 2023647)) (node (lf 1085498367919587536) (lf 10738630676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1237127) (lf 13087522846) (lf 1237127) (lf 1237127)) (node (lf 1441187619047669808) (lf 7379508364282998194206) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 9298086860234290741312) (lf 794719) (lf 794719)) (node (lf 66528306077753) (lf 1099005863165591656) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99517145063557) (lf 15033172003) (lf 99517145063557) (lf 99517145063557)) (node (lf 99740291179273090748661770) (lf 113260972589096) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 122604942131212) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 134153036005424) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 134155988795496) (lf 4630618117)) (node (lf 12819161231) (lf 1008893184392282140) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353737) (lf 116560312827956) (lf 132506252353737) (lf 132506252353737)) (node (lf 8855504637150434525356) (lf 393224) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1171595) (lf 3375481) (lf 1171595) (lf 1171595)) (node (lf 11585104751532957909018) (lf 1117002666804314140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777877) (lf 139652204838996) (lf 1777877) (lf 1777877)) (node (lf 66528306159701) (lf 104463537258516) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671579275) (lf 837761894164414504) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 136350046027806) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764448) (lf 8265060189303468556360) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8389615731) (lf 936838887815643172) (lf 8389615731) (lf 8389615731))) (node (node (lf 15503515783) (lf 17046683715) (lf 15503515783) (lf 15503515783)) (node (lf 59928820162573) (lf 7822284270745919422504) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751488355205487820840) (lf 1004393987374891044) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244301) (lf 16375513136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 98967589650460) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 9371900851529957670964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735783) (lf 13959299080) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114359947870348) (lf 3383707) (lf 114359947870348) (lf 114359947870348)) (node (lf 139101174472891) (lf 1117009263874179100) (lf 139101174472891) (lf 139101174472891)) (node (lf 1810643) (lf 9371864826031473524794) (lf 1810643) (lf 1810643)) (node (lf 136905641320629) (lf 11409817642) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10551960982613777367054) (lf 123156846370912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 9298023791147809767454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 8855446073854818779212) (lf 1892547) (lf 1892547)) (node (lf 9372081034555501134010) (lf 130852890460196) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 31338833158153) (lf 927851487487967304) (lf 31338833158153) (lf 31338833158153)) (node (lf 121509793800333) (lf 12081004596) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 122608297689136) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359007) (lf 936856480001851448) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 1116991671687872540) (lf 31339638579221) (lf 31339638579221)) (node (lf 974931) (lf 139650460008506) (lf 974931) (lf 974931)) (node (lf 62129856913457) (lf 130851279847436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801122309) (lf 109964249595932) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823350956091) (lf 7527028273677414498334) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 8265042170506912530496) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618382004) (lf 127555966599272) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 319523) (lf 1144021519816441908) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 9371900839435329765406) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 9298239993616737894484) (lf 7852564549) (lf 7852564549)) (node (lf 1139548160517701820) (lf 12617859114) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1342130965958639626) (lf 1008922871206674467) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100949364644900102929432590) (lf 16107536496) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 14161526846) (lf 16040960235) (lf 16040960235)) (node (lf 3195179) (lf 1044942878306795588) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 130855037943876) (lf 1204363)) (node (lf 846771849111306380) (lf 1135039060579942512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 132505178595533) (lf 1117009267364134996) (lf 132505178595533) (lf 132505178595533)) (node (lf 130307900154029) (lf 747687700647411720) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11610988677) (lf 3285391) (lf 11610988677) (lf 11610988677)) (node (lf 1098981675319574692) (lf 918839882200645660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023575) (lf 138552156323916) (lf 2023575) (lf 2023575)) (node (lf 8255348851) (lf 90169885884436) (lf 8255348851) (lf 8255348851))) (node (node (lf 14563942549) (lf 918841536971112478) (lf 14563942549) (lf 14563942549)) (node (lf 175926222979120) (lf 8264952079822667284510) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843423) (lf 9371900858127027437632) (lf 1843423) (lf 1843423)) (node (lf 13872496543862660726840) (lf 15839002732) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6641602578041397330052) (lf 16107044899) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15772278987) (lf 136350717116456) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 122605076348942) (lf 16577847527) (lf 16577847527)) (node (lf 3260675) (lf 1071961172301299760) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 11074117765) (lf 11074117765)) (node (lf 104465014505614) (lf 1144001175226662940) (lf 104465014505614) (lf 104465014505614)) (node (lf 8855446076609906966728) (lf 138550545711156) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1957999) (lf 458760) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3473785) (lf 13892706439) (lf 13892706439)) (node (lf 105016045559979) (lf 954875276826345500) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885001) (lf 139653010145376) (lf 16711885001) (lf 16711885001)) (node (lf 68727597867109) (lf 90170691289124) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 837756402512576650) (lf 1116985077504344104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 55530505183301) (lf 7822257243650597011486) (lf 55530505183301) (lf 55530505183301)) (node (lf 876645) (lf 8855365006862502707272) (lf 876645) (lf 876645)) (node (lf 8523833451) (lf 97867541135396) (lf 8523833451) (lf 8523833451))) (node (node (lf 31338833174565) (lf 918841538850160698) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827885064449117683724) (lf 9371810772940340330536) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751488355205353373736) (lf 950363985986175012) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3211535) (lf 855787295239290930) (lf 3211535) (lf 3211535)))) (node (node (node (lf 891803995751956615) (lf 3539285) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11289920812058490978322) (lf 116559775957020) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134705007206549) (lf 9150666023434607001652) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194319) (lf 7674584201973245181964) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (node (lf 106115557138605) (lf 1135030259721961500) (lf 106115557138605) (lf 106115557138605)) (node (lf 1827019) (lf 9150539925943575281722) (lf 1827019) (lf 1827019)) (node (lf 139104933028069) (lf 127554087092272) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8191210140627843072142) (lf 139651064365182) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5302198343) (lf 8265042151815214858270) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 9298276018015710412876) (lf 1925283) (lf 1925283)) (node (lf 1711436586065756252) (lf 1044926379994775590) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 57727649128457) (lf 1117002671837872200) (lf 57727649128457) (lf 57727649128457)) (node (lf 8117504253868195217548) (lf 954862088592457780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063176) (lf 1826864) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3178789) (lf 13959299128) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10403045515) (lf 3195235) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412501) (lf 12885426204) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 116561118134336) (lf 974919) (lf 974919)) (node (lf 62129722499121) (lf 6567806580245934718990) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408787) (lf 116561319460892) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405471) (lf 9150341752166807830558) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369941) (lf 9371846814931498893376) (lf 8389369941) (lf 8389369941)) (node (lf 2023543) (lf 1540256) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 13087752250) (lf 1368227) (lf 1368227)) (node (lf 99135754527523827993837576) (lf 9372062969021915398174) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443580645) (lf 9372026976508780085344) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529118) (lf 97860293378096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11611234443) (lf 1080980471888609364) (lf 11611234443) (lf 11611234443)) (node (lf 8191291231262545068174) (lf 900822191598796858) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846282987) (lf 1062963868517163088) (lf 16846282987) (lf 16846282987)) (node (lf 3326251) (lf 15570796648) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 8560172060188781084734) (lf 90119)) (node (lf 15772115115) (lf 1144030866671910996) (lf 15772115115) (lf 15772115115)) (node (lf 44535523156041) (lf 1116994973712973882) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930667) (lf 15973736558) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11363716797751741530148) (lf 15033171996) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1827033) (lf 139650862661696) (lf 1827033) (lf 1827033)) (node (lf 13577312605488242360368) (lf 9529917454) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136283269) (lf 138551552344092) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819325087) (lf 837764099294576670) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 9150503900445091135552) (lf 15101305045) (lf 15101305045)) (node (lf 16712130803) (lf 1062957274937262148) (lf 16712130803) (lf 16712130803))) (node (node (lf 10773348927599102173218) (lf 13423370312) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8560262142083443769540) (lf 6862999535715749363752) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 122606552645640) (lf 15906676901) (lf 15906676901)) (node (lf 140204578889919) (lf 127550328602672) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1089541) (lf 3473729) (lf 8781713142954398154832) (lf 1089541)) (node (lf 1062952877763625100) (lf 10603446300) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206735) (lf 1144046258291196016) (lf 15101206735) (lf 15101206735)) (node (lf 132507057627309) (lf 91262686642184) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (node (lf 66524816023605) (lf 1116998268757737500) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901717) (lf 136353267253326) (lf 8120901717) (lf 8120901717)) (node (lf 16443662515) (lf 97866467393556) (lf 16443662515) (lf 16443662515))) (node (node (lf 14496825494) (lf 1144003926154002462) (lf 14496825494) (lf 14496825494)) (node (lf 106115624304800) (lf 105563719991326) (lf 106115624304800) (lf 106115624304800)) (node (lf 12986944728738600517712) (lf 9150666030031676768320) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905708437736) (lf 7674593222366639472676) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1368103) (lf 16644333688) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 7822257249148155150376) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870068535266164902) (lf 12617777235) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 13959299120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 882795696851353733) (lf 3490125) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 62126769446953) (lf 927833887449874460) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728707) (lf 7822284277342989189172) (lf 1728707) (lf 1728707)) (node (lf 69826572574799) (lf 1540104) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10805698701) (lf 3375485) (lf 10805698701) (lf 10805698701)) (node (lf 9224227824150620029098) (lf 1144026463994478620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761883) (lf 139654620758136) (lf 761883) (lf 761883)) (node (lf 66528305913909) (lf 11007164452) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1279072873654468620) (lf 107214464712756) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125907840344261) (lf 7379562407478526738462) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 8855446071655795523656) (lf 1892581) (lf 1892581)) (node (lf 16980599019) (lf 1098981674178215972) (lf 16980599019) (lf 16980599019))) (node (node (lf 57727649128487) (lf 900827140743299136) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713566560397) (lf 9150593959243499175976) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915945) (lf 122606687027238) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277077) (lf 134152364916786) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188989886728839174) (lf 3490139) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 837768498751226002) (lf 12080021532) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9002984002601856041108) (lf 112162668904506) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114718415) (lf 936825693676175372) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 92369915805724) (lf 12013756563) (lf 12013756563)) (node (lf 9298023808194401697964) (lf 1135043453861691420) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1728667) (lf 9150666026733141884986) (lf 1728667) (lf 1728667)) (node (lf 136905641074869) (lf 1062947379332612146) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12953329823) (lf 954870335466537012) (lf 12953329823) (lf 12953329823)) (node (lf 15503843527) (lf 9150503881753393463326) (lf 15503843527) (lf 15503843527)) (node (lf 7315726437) (lf 8855446074954330406990) (lf 7315726437) (lf 7315726437)) (node (lf 139105067180221) (lf 1044926379994841126) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 127554691580068) (lf 1008918479804039244) (lf 127554691580068) (lf 127554691580068)) (node (lf 1695823) (lf 12483657786) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 1826872) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3326245) (lf 16375513144) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 127556100358206) (lf 1204357)) (node (lf 130303739125925) (lf 1117015865977405536) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434569) (lf 1117002670294368328) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930637) (lf 90170691190792) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1206980094170578948) (lf 3178861) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 134702322573477) (lf 17046683676) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023635) (lf 136352864600136) (lf 2023635) (lf 2023635)) (node (lf 132507192074449) (lf 114358739402766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080563207) (lf 878300893987373086) (lf 2080563207) (lf 2080563207)) (node (lf 1144019871287689374) (lf 1144008873956327454) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 16980353237) (lf 8265069192104676802624) (lf 16980353237) (lf 16980353237)) (node (lf 17114783975) (lf 13959954512) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517413531813) (lf 14228414548) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874766045382) (lf 105564391079976) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7449944167) (lf 122608297689096) (lf 7449944167) (lf 7449944167)) (node (lf 1148555359906676926) (lf 114361826410544) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 8781713156148537688168) (lf 4630585349)) (node (lf 12819193999) (lf 918821190502694940) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353741) (lf 109963242962996) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127393965) (lf 3758489608) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1216014781350232070) (lf 3228021) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1405189058262892584) (lf 927851479636181020) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 15101272277) (lf 131955623329876) (lf 15101272277) (lf 15101272277)) (node (lf 9224480056519836713138) (lf 855787293226024980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959660571) (lf 11274838056) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 116558836432926) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 9372062987713613070400) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 136905574121688) (lf 93469494558756) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10847144904496058220550) (lf 16913031292) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551710733) (lf 7379562412976084877352) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642281) (lf 134151156957267) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 1071986461069115440) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3457359) (lf 1543626759) (lf 1543626759)) (node (lf 167133284139057) (lf 1116985074618007580) (lf 167133284139057) (lf 167133284139057)) (node (lf 64327135043605) (lf 9298023803242437673012) (lf 64327135043605) (lf 64327135043605)) (node (lf 13503521126143666995278) (lf 1098982770468175880) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10738581644) (lf 3506557) (lf 10738581644) (lf 10738581644)) (node (lf 9224227823600260169882) (lf 1135020364117164060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 614427) (lf 8265006138411358617658) (lf 614427) (lf 614427)) (node (lf 112434528969722038816768052) (lf 103365502828586) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10551960965571011592206) (lf 1597612) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 8265006123018195828766) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 8265069198701746569292) (lf 1876131) (lf 1876131)) (node (lf 17114816699) (lf 114360215797796) (lf 17114816699) (lf 17114816699))) (node (node (lf 31339370061861) (lf 1144019869408149568) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912724033677) (lf 9372026945722454507560) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835899593) (lf 1062972119015325738) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440925) (lf 134153036005432) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033271307) (lf 3408225) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376418857106) (lf 927840484519739420) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 974937) (lf 131953878499386) (lf 974937) (lf 974937)) (node (lf 62129856946257) (lf 104463000387596) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 29139004465157) (lf 1335324) (lf 29139004465157) (lf 29139004465157)) (node (lf 1135012671898681516) (lf 6862945487022662680606) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9224371956932425629850) (lf 7527172407557188288576) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 134705544077493) (lf 1310776) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 15101075617) (lf 1116999922052169780) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 9371873817837565493278) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 9298167936022699835476) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054703836) (lf 11408900138) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1400875) (lf 1144026468625399884) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 13825835086) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315742763) (lf 1728700) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 1098982775300456510) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 114362363281476) (lf 1204359)) (node (lf 130304812884133) (lf 1135030264486920288) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 1117005968829251662) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873069) (lf 104464342564872) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11610988683) (lf 3342701) (lf 11610988683) (lf 11610988683)) (node (lf 134702859460757) (lf 1116994970222805020) (lf 134702859460757) (lf 134702859460757)) (node (lf 1826967) (lf 123158993305676) (lf 1826967) (lf 1826967)) (node (lf 132507124990160) (lf 738671705970737172) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10671546515) (lf 837759151492251678) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 7527082316872943042590) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 9371873836529263165504) (lf 778319) (lf 778319)) (node (lf 13872496543863466164312) (lf 15570567272) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125906229469349) (lf 15033720928) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893214411) (lf 116559507521576) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 1004410478438940684) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 1540144) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 130857722298476) (lf 2483200005)) (node (lf 16040583335) (lf 1080950779503951900) (lf 16040583335) (lf 16040583335)) (node (lf 15101206729) (lf 123157382692916) (lf 15101206729) (lf 15101206729)) (node (lf 9298240007368015970476) (lf 11945787400) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13892706443) (lf 3408249) (lf 13892706443) (lf 13892706443)) (node (lf 11585104751532957843482) (lf 1135017065582231580) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272265) (lf 131956428636256) (lf 15101272265) (lf 15101272265)) (node (lf 66528306159669) (lf 127553281785876) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12550660251) (lf 864783498371137576) (lf 12550660251) (lf 12550660251)) (node (lf 1663171) (lf 138549069316126) (lf 1663171) (lf 1663171)) (node (lf 1013431976714698912) (lf 8855355999663247949896) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8389615723) (lf 1044925280483147812) (lf 8389615723) (lf 8389615723))) (node (node (lf 1035920284480454790) (lf 17047249022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551661581) (lf 8265006128515753967656) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 90165523906596) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293453) (lf 103366038847538) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 32439150206995) (lf 1409052) (lf 32439150206995) (lf 32439150206995)) (node (lf 102762974726246480931749908) (lf 8855446060660679245876) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194343) (lf 15838576648) (lf 16175194343) (lf 16175194343))) (node (node (lf 13959954574) (lf 3408255) (lf 13959954574) (lf 13959954574)) (node (lf 103916399665325) (lf 1135023662652096540) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810635) (lf 7822347331036307374138) (lf 1810635) (lf 1810635)) (node (lf 139104664576213) (lf 10737877040) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191075032088930599054) (lf 123158389948512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 9371810767442782191646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 9298167931624653324364) (lf 1892515) (lf 1892515)) (node (lf 2072701) (lf 134151425392676) (lf 2072701) (lf 2072701))) (node (node (lf 57727112224777) (lf 954873085252239432) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 837768498280611892) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803241) (lf 116011630624816) (lf 136905372803241) (lf 136905372803241)) (node (lf 3408159) (lf 1062957271447273528) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 1135006070465789980) (lf 64325255864371) (lf 64325255864371)) (node (lf 679959) (lf 109964048269376) (lf 679959) (lf 679959)) (node (lf 62129856716849) (lf 134149814779916) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182836931262867980292) (lf 112161125400604) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823350956063) (lf 7822176178857304195102) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 8855337980866691924032) (lf 8389402717) (lf 8389402717)) (node (lf 9150688575524852891828) (lf 129754989854828) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 352291) (lf 12482723875) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 9150666011339979096094) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 9372026969911710318676) (lf 7852564517) (lf 7852564517)) (node (lf 9335178535360133824700) (lf 7674728333653995716650) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10994736881380117200906) (lf 1008922871206674499) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967695) (lf 16644407416) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846266603) (lf 14966833214) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 13154877508) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 134153572876356) (lf 1335435)) (node (lf 1062952877763674276) (lf 1135043458626453624) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14027448525) (lf 1144030865128407124) (lf 14027448525) (lf 14027448525)) (node (lf 139104396091621) (lf 90163174998024) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758472325) (lf 3342703) (lf 13758472325) (lf 13758472325)) (node (lf 1098981675319574676) (lf 927847081589604380) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002143725928598) (lf 139651667968076) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7852679219) (lf 747678905762365460) (lf 7852679219) (lf 7852679219))) (node (node (lf 10738647188) (lf 927831144039825438) (lf 10738647188) (lf 10738647188)) (node (lf 106115691421857) (lf 9150395795362336374814) (lf 106115691421857) (lf 106115691421857)) (node (lf 1827023) (lf 8855446067257749012544) (lf 1827023) (lf 1827023)) (node (lf 13872496542763149099064) (lf 15973220462) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8412526040113757855906) (lf 16107462768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13893197963) (lf 138549740404776) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 122608164126734) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 13153894448) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 130854635782310) (lf 11274616860) (lf 130854635782310) (lf 130854635782310)) (node (lf 696403) (lf 139650057355316) (lf 696403) (lf 696403)) (node (lf 69826572574827) (lf 104466221613064) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1302671) (lf 3506553) (lf 1302671) (lf 1302671)) (node (lf 105016045559963) (lf 1008918473160097820) (lf 105016045559963) (lf 105016045559963)) (node (lf 1777865) (lf 136355548954736) (lf 1777865) (lf 1777865)) (node (lf 68727597867093) (lf 90170691354660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944730714125) (lf 1116999921246863400) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 8264979101420431556638) (lf 55531042086981) (lf 55531042086981)) (node (lf 876647) (lf 8265096218100487585864) (lf 876647) (lf 876647)) (node (lf 8523833403) (lf 103365099323428) (lf 8523833403) (lf 8523833403))) (node (node (lf 22542605918217) (lf 954865386523361338) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 9371846801737359360040) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803303) (lf 1004407181514620964) (lf 136905372803303) (lf 136905372803303)) (node (lf 3244303) (lf 12617924658) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188972292462395396) (lf 3359063) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 102816485367955) (lf 123156845821980) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470204565) (lf 9298239976024551850036) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114718443) (lf 8781388846397831544844) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 139101174472885) (lf 1144037459110920220) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056415) (lf 9371900854828492554298) (lf 2056415) (lf 2056415)) (node (lf 139104933028053) (lf 129753110380592) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8191210140077751713934) (lf 12080021539) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6912860231) (lf 8855337962174994251806) (lf 6912860231) (lf 6912860231)) (node (lf 1990851) (lf 8265096221399022469198) (lf 1990851) (lf 1990851)) (node (lf 1711436586065690716) (lf 11140464678) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 57728185999369) (lf 1135017070347386952) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707800064226900869260) (lf 1008905284121002036) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063144) (lf 950363986925699122) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195173) (lf 15570108472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476787339) (lf 3228003) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 13422362652) (lf 31339638464533) (lf 31339638464533)) (node (lf 581655) (lf 123158187999296) (lf 581655) (lf 581655)) (node (lf 62129454063665) (lf 765690005736996878) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283283) (lf 123156241842204) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200686117051) (lf 9297915704756752678942) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820701) (lf 7600977398250670227520) (lf 6241820701) (lf 6241820701)) (node (lf 8523817079) (lf 882809991307231294) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400995) (lf 12885426211) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485877768) (lf 9372080983420424912926) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 9372063005305799114848) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902398014) (lf 936846584397054000) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15772000427) (lf 1117009268907638868) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297806) (lf 918836590108311610) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 13959323728) (lf 16040943819) (lf 16040943819)) (node (lf 3178801) (lf 15839232108) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 107764890763326) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 1080987063388209187) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 1144016571477246010) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792478797) (lf 16376291444) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 16107044892) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777863) (lf 116561655005256) (lf 1777863) (lf 1777863)) (node (lf 13577312604388730732592) (lf 12617629710) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 954862087049461892) (lf 139651063988252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325179) (lf 954857689606422558) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 9298077853035035983936) (lf 15101305037) (lf 15101305037)) (node (lf 17114800375) (lf 13154648132) (lf 17114800375) (lf 17114800375))) (node (node (lf 10773348921001831055364) (lf 13691805772) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 972891882211819716) (lf 8264952085320225423400) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16443547845) (lf 122606955347976) (lf 16443547845) (lf 16443547845)) (node (lf 140204578824383) (lf 129749620293680) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 872488965) (lf 3506497) (lf 129756331606096) (lf 872488965)) (node (lf 12819194023) (lf 837756396002066460) (lf 12819194023) (lf 12819194023)) (node (lf 16174948559) (lf 1144050656337707128) (lf 16174948559) (lf 16174948559)) (node (lf 139104127590605) (lf 91263223513096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789794827) (lf 3482023) (lf 43432789794827) (lf 43432789794827)) (node (lf 66524279119913) (lf 1135012667535654940) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510288969) (lf 138552290541646) (lf 6510288969) (lf 6510288969)) (node (lf 16846348531) (lf 103364025581588) (lf 16846348531) (lf 16846348531))) (node (node (lf 14496825492) (lf 1144021518340046878) (lf 14496825492) (lf 14496825492)) (node (lf 12953567392) (lf 109961766567966) (lf 12953567392) (lf 12953567392)) (node (lf 12986944728738600517712) (lf 9298239982621621616704) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905708437720) (lf 8560036937906308562980) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1324080283297005574) (lf 16643981379) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 44535388921869) (lf 8855274917277769089064) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 104464342736958) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 1062977062656868400) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 167130062790696) (lf 954855485616750620) (lf 167130062790696) (lf 167130062790696)) (node (lf 1990867) (lf 8265006135112823734324) (lf 1990867) (lf 1990867)) (node (lf 69826438324303) (lf 882809985133166600) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14026924173) (lf 3391869) (lf 14026924173) (lf 14026924173)) (node (lf 9224227824150620029082) (lf 1008919572671741980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 680011) (lf 139654889193596) (lf 680011) (lf 680011)) (node (lf 68727329300565) (lf 11141382182) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10478164980977407000588) (lf 1409059) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377215173) (lf 7527136360068471586846) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 9150666034429723279432) (lf 1925349) (lf 1925349)) (node (lf 16980598971) (lf 12617809956) (lf 16980598971) (lf 16980598971))) (node (node (lf 31338833174537) (lf 918841539252813888) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871693) (lf 9298167911833444024360) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608430249) (lf 93464058789930) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293461) (lf 104466221613112) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188989886728839172) (lf 3539291) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1089973376486105250) (lf 864790088797028380) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 9003002017000365523092) (lf 113262180548666) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372026984762366017742) (lf 1062926485121597452) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7748434236364146507923) (lf 13087637532) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898730676) (lf 1144050653250650140) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 2056395) (lf 9298276008120105762874) (lf 2056395) (lf 2056395)) (node (lf 139104664461525) (lf 11946688562) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15100813471) (lf 1008905279020367907) (lf 15100813471) (lf 15100813471)) (node (lf 13893165191) (lf 9371864810638310735902) (lf 13893165191) (lf 13893165191)) (node (lf 7852597349) (lf 9150666037728258162766) (lf 7852597349) (lf 7852597349)) (node (lf 139104664527037) (lf 12617826342) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127554691580068) (lf 1080976073842098252) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028331806735) (lf 12886310976) (lf 61028331806735) (lf 61028331806735)) (node (lf 1925227) (lf 122608298721342) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 882809993186279486) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 134153170223166) (lf 1335429)) (node (lf 130304812884139) (lf 1135030259721961507) (lf 130304812884139) (lf 130304812884139)) (node (lf 62128917192783) (lf 1144024268058640456) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314408036) (lf 10737811464) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1207006482449645572) (lf 3195245) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702322573461) (lf 864793387331960860) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728663) (lf 138551887888456) (lf 1728663) (lf 1728663)) (node (lf 132507057856721) (lf 134149948997646) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237139) (lf 10940039198) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 98966650126366) (lf 1581121) (lf 1581121)) (node (lf 16980353229) (lf 8855365002464456196160) (lf 16980353229) (lf 16980353229)) (node (lf 1144050661371822310) (lf 1062977066146562152) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 95119098552453) (lf 14227767363) (lf 95119098552453) (lf 95119098552453)) (node (lf 1044953874766045380) (lf 109962437656616) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7047274535) (lf 1826824) (lf 7047274535) (lf 7047274535)) (node (lf 1148553160883421374) (lf 127555966140464) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 129757942218856) (lf 1409392645)) (node (lf 16040583339) (lf 927828389891653660) (lf 16040583339) (lf 16040583339)) (node (lf 15101206733) (lf 112162266251316) (lf 15101206733) (lf 15101206733)) (node (lf 9298240007368016167116) (lf 12616859656) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1216014782356905994) (lf 3277173) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 1531963) (lf 1008916274136809500) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 136353669906516) (lf 14564368585) (lf 14564368585)) (node (lf 2007157) (lf 1098981673104474132) (lf 2007157) (lf 2007157))) (node (node (lf 3959676955) (lf 13087604776) (lf 3959676955) (lf 3959676955)) (node (lf 614467) (lf 123155906297886) (lf 614467) (lf 614467)) (node (lf 1013431976714764496) (lf 9372081002112122585152) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2056315) (lf 801730896981262372) (lf 2056315) (lf 2056315))) (node (node (lf 11342766215) (lf 17046683683) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162629) (lf 7527136365566029725736) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129453998121) (lf 1310803) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178765) (lf 15838576688) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3490127) (lf 2617368583) (lf 2617368583)) (node (lf 1369155863667154984) (lf 1134999473395925020) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 102762974726248130400632900) (lf 9371810779537410097204) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735787) (lf 12751192072) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 114359947870348) (lf 3539325) (lf 114359947870348) (lf 114359947870348)) (node (lf 106115557187765) (lf 1008922871206674460) (lf 106115557187765) (lf 106115557187765)) (node (lf 1007643) (lf 9150449853951027707962) (lf 1007643) (lf 1007643)) (node (lf 139104933028083) (lf 855777398426681386) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10551960982613777399830) (lf 112163273670732) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 8855301933377975222302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 8855365009061525962828) (lf 1925351) (lf 1925351)) (node (lf 16846315707) (lf 127554355527716) (lf 16846315707) (lf 16846315707))) (node (node (lf 26940786647049) (lf 1144021520621748288) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 9298275998224501112872) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899561) (lf 14966669354) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490077) (lf 1540152) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885804043) (lf 3440993) (lf 2885804043) (lf 2885804043)) (node (lf 1482805) (lf 1008905279020367900) (lf 1482805) (lf 1482805)) (node (lf 729111) (lf 136351925076026) (lf 729111) (lf 729111)) (node (lf 62129856946225) (lf 7674728317161321299980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46731190509573) (lf 548892) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564735) (lf 7084306415907579953182) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 7600959383852160712768) (lf 1810525) (lf 1810525)) (node (lf 9298276040563618513108) (lf 104466222415934) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15101075617) (lf 1135014320561684532) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874309) (lf 9150539910550412492830) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 9371954912317672259668) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703804) (lf 97867943788586) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1342104577679573002) (lf 1008919579315667022) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 100948774286038799349235726) (lf 14228488276) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960491) (lf 1540191) (lf 7449960491) (lf 7449960491)) (node (lf 3326247) (lf 12752224318) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 127556503011396) (lf 1335431)) (node (lf 130303739076749) (lf 1144037463741677664) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1008922876307046484) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 127554087092232) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472331) (lf 3162479) (lf 13758472331) (lf 13758472331)) (node (lf 134702322458773) (lf 1144016568389681180) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 131955086458956) (lf 2023623) (lf 2023623)) (node (lf 132507124957392) (lf 846766899831537684) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10671546503) (lf 878304192522305566) (lf 10671546503) (lf 10671546503)) (node (lf 175926223028272) (lf 7600869293167915466782) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 9150539929242110165056) (lf 1040479) (lf 1040479)) (node (lf 13872496543863466164280) (lf 1071986464424575084) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413499013) (lf 15033172035) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 123156577386536) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 1071979316256817164) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 1044939574134423600) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3408201) (lf 134156257230956) (lf 4630814725)) (node (lf 16040386703) (lf 1116979577059786780) (lf 16040386703) (lf 16040386703)) (node (lf 16174948553) (lf 131953475846196) (lf 16174948553) (lf 16174948553)) (node (lf 9298226494919463764140) (lf 12616925192) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480967) (lf 3424633) (lf 10671480967) (lf 10671480967)) (node (lf 11585104749883086422042) (lf 1144024264971190300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711950553) (lf 136354475212896) (lf 16711950553) (lf 16711950553)) (node (lf 68727329415253) (lf 130851816718356) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12550627475) (lf 1008898686447255592) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 139648580960286) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 7822347338732888768584) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 8389615675) (lf 11006246948) (lf 8389615675) (lf 8389615675))) (node (node (lf 1384489) (lf 864793393975787578) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 8855301938875533361192) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751456828358694338600) (lf 122606552743972) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326221) (lf 936846584397103154) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (node (lf 11289668610479358230546) (lf 109962706092060) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 134704738771093) (lf 9298167918430513791028) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203907735759) (lf 16375513096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13959954572) (lf 3441023) (lf 13959954572) (lf 13959954572)) (node (lf 139100906021045) (lf 1144030862041055260) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056413) (lf 8265096210403906191418) (lf 2056413) (lf 2056413)) (node (lf 139104664576181) (lf 12617777200) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140627843104918) (lf 136352529481848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412670172895966150788) (lf 7527172388865490616350) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 9150666036628746534988) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 91263223595046) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 31339370061833) (lf 1008916280780783688) (lf 31339370061833) (lf 31339370061833)) (node (lf 130306960629901) (lf 900818893063913524) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789159081) (lf 122608700391472) (lf 132506789159081) (lf 132506789159081)) (node (lf 3490079) (lf 13153894456) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 1144013269854748700) (lf 29140480991253) (lf 29140480991253)) (node (lf 778311) (lf 112163071557696) (lf 778311) (lf 778311)) (node (lf 62129722695761) (lf 10738581518) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981059645083369476) (lf 112163272884252) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 69823216705567) (lf 8264898036627138740254) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 9150485886046581620800) (lf 6510321693) (lf 6510321693)) (node (lf 9298262528114529304756) (lf 130854501482606) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 417827) (lf 12483584058) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877828) (lf 9372026940224896368670) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 9298276022413756923988) (lf 6778560549) (lf 6778560549)) (node (lf 1139544861982818492) (lf 114360618450986) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10994736881380117200906) (lf 1008922877850550356) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717255) (lf 16912842876) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726091) (lf 1099000917779185732) (lf 15906726091) (lf 15906726091)) (node (lf 3260715) (lf 1044949475376562256) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 8707908152260916215888) (lf 1597579)) (node (lf 1062944631225090188) (lf 1144052856904466556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573321) (lf 1117015864433901664) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057823917) (lf 90163711868936) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734477) (lf 3375473) (lf 13758734477) (lf 13758734477)) (node (lf 1098977826827436180) (lf 954868679756480540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 116562057658446) (lf 1777753) (lf 1777753)) (node (lf 7986896947) (lf 801722100888240148) (lf 7986896947) (lf 7986896947))) (node (node (lf 118757994446996) (lf 954870333990141982) (lf 118757994446996) (lf 118757994446996)) (node (lf 106115624304800) (lf 9297969747952281223198) (lf 106115624304800) (lf 106115624304800)) (node (lf 2089183) (lf 9150593972437638709312) (lf 2089183) (lf 2089183)) (node (lf 136905775554793) (lf 16375873652) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8412490009117514285188) (lf 16107044931) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772246155) (lf 139649252048936) (lf 15772246155) (lf 15772246155)) (node (lf 16040911015) (lf 1004407180038225934) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 1044949469739221040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3375437) (lf 11074183301) (lf 11074183301)) (node (lf 130853293572238) (lf 837761893560287260) (lf 130853293572238) (lf 130853293572238)) (node (lf 942163) (lf 9150422829054728552500) (lf 942163) (lf 942163)) (node (lf 62129856929871) (lf 107764756545544) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 13892837519) (lf 3187075) (lf 13892837519) (lf 13892837519)) (node (lf 103916399648939) (lf 1080976068271767580) (lf 103916399648939) (lf 103916399648939)) (node (lf 2040025) (lf 138554572243056) (lf 2040025) (lf 2040025)) (node (lf 68727597867061) (lf 855774099891798052) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1279038238836817932) (lf 1135014319756378152) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 9150422816960100646942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 8855392028460266979400) (lf 942183) (lf 942183)) (node (lf 114248139091603013227069498) (lf 936838887815708708) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 57727112241189) (lf 954870335869190202) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114897932) (lf 9371864816135868874792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 14161313828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293455) (lf 104465550524466) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188989884648439812) (lf 3424599) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 133603213615283) (lf 131952938975260) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002018649834406084) (lf 9372062981116543303732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16040943823) (lf 9395634188) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 1597475) (lf 10403094675) (lf 10403094675)) (node (lf 139101174472877) (lf 1117024657037197340) (lf 139101174472877) (lf 139101174472877)) (node (lf 1826971) (lf 9150593969139103825978) (lf 1826971) (lf 1826971)) (node (lf 139104933028021) (lf 130852622024752) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319071) (lf 12080930868) (lf 1319071) (lf 1319071)) (node (lf 13893181639) (lf 9150485867354883948574) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 8855392031758801862734) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347548) (lf 801731996895559718) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104447402149) (lf 1144024269602144328) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132620) (lf 1080962878159061044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 14966734898) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227941) (lf 1071986461069115448) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624270987) (lf 3309923) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 13690830876) (lf 64325255864357) (lf 64325255864357)) (node (lf 974871) (lf 131954281152576) (lf 974871) (lf 974871)) (node (lf 13577312605488510992464) (lf 9002776797980024717326) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925125) (lf 123158389325852) (lf 12147925125) (lf 12147925125)) (node (lf 12953575583) (lf 9371702681051725103134) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 7822338327135587500096) (lf 8389369933) (lf 8389369933)) (node (lf 8121147495) (lf 936853186835775550) (lf 8121147495) (lf 8121147495))) (node (node (lf 1466531) (lf 12886237248) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 11544100904) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 9372081019704308629600) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544365527102) (lf 11945787440) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 102815948431499) (lf 1135023667417153620) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125265038) (lf 954865387127341114) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 14966980688) (lf 16040943787) (lf 16040943787)) (node (lf 3211569) (lf 15973449838) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p37510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec3ae51ab810e05128d4c145234f021c06651a58886117a8d1c87510e543fe2f9868921fd46860708264a33f04b40a1519d85de0c5a8cdc6590f1d466628f830b0f1544be2e4912ea32f1f4c8cac8d32327207c18b50d18b2615e4868519188de14a28c7cfbd1e8e09c47e7518d8da21b848c5c65d0cc215828c4c6d30dc615828c3c6590f1144e621e9138a30b15ec37b51838e6e1d6a329c64f0ca615828c0c4bf024145f628b917ca2ff234c43551418a2e45028bec52910d6234c8a0c7d311a245028b0c51722c1450e2819142a2cf146c8b3517b826602c40aa5179a07e45de18a917590e621d441351738976174c395517190d645be46988d0a2db03c48a6516b90d640fa8b4c2050ac1450e17a9142a2a3050c8a887cea2cf12c42828532a2cb1df446888d3103e0c528b1c2f50a32458627a911b228e231c23688c910da14a28afc51b227545761af838ca2b7232446351598a320bc4097814ea2af232c42a8452a2ab21b481f515390b2454643a88cd0eb5214e4298837919220da8a7c75b20be40fa89ac4bf2269215645c8854a29b13f48a4c43d2291452e17486df05c54526250845320ca40fa8a3c5170e62446c3be9145918e232446a51438a2e1cc488d88c711921f5446a9141829e11fc3be513f860e1e2a89ec74d0e0e147c17e878aa27712dc892513988a644de42a88b90f9a050a89ac16102220482899c5930f1144c63ad852920bf417c463512f8e0e147c2de85610e96193c3c4512d88861b848358560a2571b3c36d85608faf21d43eb5129a0c2050a893c8c90f9544962848532a2471c64890c87310ea22f288fc315223b1f4c469881ea2371cc43ad51198286445e3e9911591a61f22889c111208541f628d907ca2231c1c372910f89621c9a0c3c037030d1f9e285834308c1168e03087e7117e1e922d0c5a30b421272836c17b0b4641b2886c0390145442e0fe8560a21307e417651078b0e117437c51058af21772881c57b0bb944062be837f0bc143fe2bc8632a1fb17e403b8211040d43ee12388950fb943e63b385810c6d43de24d8122a1df05fc87750f58b0e1bc2879c5ef21d943c6028849ca1df0384147908890231f744608810a1db01bc0f950eb8a0a118a874c4bb0bb21ca2873c3e30fb520ce4348832878f0f1c1eb84eca1cb0f4c27647778cd61dda871c36300454386196844d06811f7e0b8806f03de1fd445887df0315437e1788b0ea1bb1f7444a8248a07705fc81d50db80d2023286cc4af0939435e2bd85dea1ab010422e8106a1a70dfc2ef50d18d12177a836c05903691cb6020906c8e4b1c94244872c910f22c444350cf827204dc01150cd85f20b0a3d8c8c10f61432e28787708f271e4c00350c9826e0b1a863c7e7117e43163fe82468f2b1e5400350c38b0a18c2860c58d0ce616ca456c8ad116222421abc33107aa0d5a85fc179007e0a440d147c38f8622c43d950bd87a20f0c27650bb8f82201e45f8806a173139c1ef50b7901222c43fa47778bd216343078543111a22fc43c476f8ede135c3bb50b586620d5a859c059093922be2c985de906320c444d88aea163183c1248895111d1e6603581f30fea1e64404825aa15f05e401d8213033542b63d8889591821ffa3d0c7a1112941fe45f87e683eb01ac1da907f03e942ae0bc80430b160682854c88d0c211fae3cc87eaa14f42942f687fb1103150c3d08880a14b17b40f850a38c5e42862fa85f709d9427e124909d8fce22fc3fe509b8d4a1bc284cc06b03dd425e0bc86a50b12068c00682688fd31fa484ac8c10fe5424e40388bf101d42461f187aea11f0cc4021858b06a51fc619880430b160d520d4c17303511f1e07b879f8f3e1f1a1f1c8bf0fe1011e02381b487bb0f8c26a83dca11b0e641ef47b590d21ed2845c7b3105f22c441750898d4a09aa843c1790086162c0cf50859122420e45887dea10315c401a818a90fb1e6443e8542a0ff18443f888bf111941f628284ad0a6118e610c86358c6a151c31c41ab82ea013c0d5507b91a61f4a83cc57d0bb541de2c1876ca0eb1a9414686f4a0a7104c2d5901e871f012c1c74b81970216bc6064b5d83d207842bf85da8107020c2764af180fe13b22f2c5e515e22d7c2d68b5c917722ec41dc8a710752bee28d84b5086a14c22f2c5e515f616ac57c45e58b5e16c45ba45e38bca15142f14e21838a06e47104dd78a3612dc29943838a3a414a1bfc38306fe12726eacdd71baa1272839c2cb20e31d443a78560a0df04cc011438f8b1e06b21c4c38f090e0e22836c33108ba161c1ab506b8bfa17ec2765069897a048a833c4bd0249419643685bb9192214a2dcc5bb0a7216e2831c85511721f32830c7cb20bf2324436505d996a183465c484f87220ee23c2c51f093a1e1427647a38f46213a82dc103024511e623f84790ef9416628e835f072a10641fd505783f2090282ac74703f20b64164505386be0ffa20fc35f0a36107c1fd50518e9a1e32827c7470ee941367128e2d039238c2825c4bf02490b163be87d710ea236a093c12d05650476093848b02390b0e16284eb058541262f6860ea08f15ec2ed4627854a0c5230bc6170c4e1582822c6190c521582821c13502ad410624b8489071540fe28984a109e214a203ac07500f213b281ec55b0a8e00fc0d1503b81c209a281cc171030d) (ReplayFast.packedGroup 6 0x307c61085b109560aa437e873d05e64ade38d88b3256b234c28b88d10ef949fe28d91248f33144c3cc851f0e8249fc6069253855247ac4398875104e494c18a527f8a26129c88686fb17ea0aa48f585b12561443628f91868f331e646068c0f17f612a434f47998a26129c959869f184e0aa48f5887310ea209c18a82f1161a4434951469f825a13dc289873d05e614a4435886d10e6234c4648875102a23443e5882705660ad43be877f233e051493f817701b61a7c2f78798901322c440452b3894e144c6028c07055247ac2d886fd2563448438d52af8e824ab628f8707230d4aae27b873d255304b417b917da2fa4a9e237846d05894a9636f8724a21b10c40af81110a4202f40aa8133023e443406652a382be4a8605e80d4a53f044429084d9017a055294ec4b325014a6e04383bca533148426c830b02ad4a5e04e802288a310f422852958a42142425c81630a654a4e05e815aa5230a8c5e9513b8a3605ac89d511d8a324472270c4e109394a3e28c8319103e208c46988b90fa622dc0a7847f0e35134e269928d89724a2628d92658a124992943c339202d49061ad837c914722dc45c88a2a3fb05ac57d51e589624742269c4d317e144e627e913889a747f426984a116fe49045f39287251212fc5e991e517dd4a2636f86dd17b5134e8fe924117ce134c5bf523b8e56165c24e44d3897e4a1c944874717a60b5c8f28bef09a62fe491cc7070e4d134e27b85191292253491c8bf30a5221bc45c883910e621d4454886b11a623443e9824502560bd40a78151021211f423f80a50f0218ec3228bed0a3a48ec269849707fe100426a87750c061a1c2d7842317d1134e4a4894d24722fcc39485a709a548ee20184172475134e28e86870c061dd4269850f093a2fac1af8be925170ce41bb52898dbe2f4a943d2870e8e2fe41839242a50f13dc095851905ea464493f528581e2050a941c0f1227147f68fe8bf08f3b001c434879ca4f71d1c93d51fda3fa2fd2940c6eb23c949fe1518314a4431974330922088c7110c2868462a4fb0bd418a5277886e03528fecbe7248214648f5887310ea22f43a38b7f24ee49f428f82a909522fcc12285ad23fa1c6c17786fb0f1549f61548bf317f2091417a91fca4ef49045f38b7f0a3247ac43588d310e621d445e88d109521d1c93b8bf924f70c1c92f525385de494a93cc6890edd49de15485190dfa0bd43c0871b0c76169c2d88697086e2fa293ac2a91dd949ce21e80e908a549c643688c90f960512937c2ef24bd49b616b8efaa4d712f406b80d500e6028c01e8039070e126408f441f8182107a42cc87510b149a62f18f14a4cf146c25c926582d614ca423c8d3108d498e3a382d70dbe1dc2930c2a917e946f628d81632379497e28f9252a4bb133c2618142a4b709ec0a151d18886474292cc43d094a03c436284fd08a546c622191b08fcf110c3f352578a2647ac8ba8626a4ab0d141ee52538cb21e32452c8a711494946245849b0e4d493e28786210ed94936384924b8b7a1c8a924c50f0ed9491e8f58245246547f628991fca48b06f4716445f868e117a921c51f0e0e1e2a920d23f160548e63b792390e4d474636e91d0a47f0c1491851e5888614348f2523d8222057c092523b87062fa2826cf5b03ba413291cc61d0c26472291bc50f0ee548d68f5923390e621d4413831aa46314840af9112884310841c151fda3fa47aa88fc519223d48be22191e4a45b446c38c921ba436231a915d15b104148a617b82c58a2e0b12904d2090e31459628b91648db31cc4913410581fa0a7436c86ed0ac103f608280fd0045489e35f9204a44b0e54276522381f6008a910c6e7243f1b542b05123895240fc3629122a3d3144c27a873123d1487607884fd0d8a44e277bc6451ded486e46488b4a2a31afc8a852198f9e21d446652178e6e225635f875a858b0b140a747f38fe622541235215896604828f9c51f23e5484e21e86bd08a5484637e82f322c944760a7911d0631483e0748142a41b12cc8da51a7814a469a894c513225247aa905c8c90f96050a8f3c51b23cd48262dd88b4a40f1bf48a352058a2612a427a9130902f232440b5203887a0ce422752018cba47fa42ec8d310ba12028ffc70b0e1a15828fed1750631118e2598462a3f7146c21984b50a5d47e64158828a3ef2364426c8a7109947d6310843107bd47ce3a0878aa3e31bac2868770a3df1afc38c51ed85ba0ca28f5c4a909ee14a28f4c77d22e214a28f3c4390a69410e2908309208547960818462a3c712ac8f0c5ab0e35149625384170a49477e22384eca3bb01d401151db8e861dc28ecc42707fd10b6283842d0a5d475e2e491d50ac1470e16991c2a3ab184c3a2876ca28315fc0ce511582561cc417b8143222a45028e9c143222a234217dc52105f6410a8e8c50d08c5473e0609058a323207c41388d310ea1f4c4399191029d43ae22190ea8fb320ac3ec51cd8a0e10bc29851cb89d61dc28e4c7090e0a15828e3c8d32281471646488c70eb9470e3a38770a383207c41388d310ea1f4c439814f098a14a288fd11f029d46fe29091bd860a444a8ddc51f0606055c275878aa2ff45fc3e951b98e961d242b051b7888e1d2435651b58886142c23151b38886118a8d8c34308bd46be20e839507b546b627a8513103e21ac46283170a56)) (q (ReplayFast.packedGroup 6 0x22e42404869917222da3cdc8c90f3521064648840901b2324406483d91a620f240ac8d31029207640e889c90cf20744454835903a20d23dfc8690f7d1eae43487aa8e7f226c39f47c591361f122a1c8bf0a850e4e45f83928f2722fc3c94865917e225a3dcc8bf0f711cfe461873e8a8721e42a1486390fe150a430c87b0a85134643384d090bf2194268483d90c213423cdc86309a1120642f8480872720f41c940078f36001a3cbc797000d48a637e873d025e48a2944c58f035b05cc0d645258a2614920a7c519029d149e2898526a5031a94071c0e304d146c6257850b236149e608881568f03145c3c0445f8a1a117a899c51f2265473628d91cca4cb12f48fd52618e82497a8d0c17f2341444e2909112a24b147c89250f382ea43ca83ac58920e942260bf9088a12f0a3484b50518a3e41420d1c179034506860bc81a0869f0cc41a7435586620d52356c4470d59039e22480e6833b05e40ce419f82f2067a0cdc179033506d60bd81b48a6b146c29a45338a3614ca298c51b0a6114be28d852e88cf110c233446188861182232c44308c90e8619a83a086a30cc41a8435386620d4a1fdc51d07f514de28d853686d30ccc1b4420782fa081a1fec51d07f90fe628e83f887ff14741ff44018a3a10023c8c51f0f211e2628f87888f1b147c3c6426b82fe09aa136c17f04d909a60bf826884cb05fc132426782fe099a0adc52102b50556290815482af14840ab41598a4205623c5c51f0f151e3e28f878ea49b1d0492151b78e1646da87ec17d21f9491e087811ea3af1c9c392924d0e0a475a0aec52102b9466e28f82ef233549061af8423071948d631a860d1e35474625d85d30e4546562a885dc88bf110c373845ea2671c3489946538dce1b5432951878c2647fa8bdc5950bc1455e28e835f0939450614082831e7944fe290917a98131b2460451318a06307a821c503233d2fee3648bfa984f2334422c8751089302621e85031811308e42c88cc885b146c2164837906e2102610c44d06ed307e0958142981f1c1c6014c0d8e62140c3ad4c0b8a2644c2604c75b01e2455a603c7070e4e1cac369912e9807147c3a6913e9803214c1bb40b1816202dc0114bfb8a064a0a5c0c111208514a62898528918f1cdc902487382c604823e5c51b02c6444a3ccc6fd0e62140c35f8719116a2324463875a8d3f22d438a44d38816490224fc69f0f322f9c26987cb0912127c25f84b9097a2fc43a0851f16fe144c27b8bfb048a14a44398875104e22a418b831b05de0aa43c88c0d170218ec20b868497f7308c60182a917f63002602c17922811f2e34f87cb0e0e2f9c5bf84d3184230141228f94980b1e645f94bdf8dbe1c9a3e5cbe709a61e6434f87cb251a2fc23e9c5ad251d1f2e5bf926109ee144c28f8bdf17f6300418d881f1042209c46988c910ea1f4c3e58873233e14a4074846f23f645645854c018a2648d25fdc513048a308c8f5887310ea209c18a82ef05e22c24088815f25252f7e2898c05248e300a46ec0e923651a7e5f384d316fe1a7c46e84bf097212f460548dd8d3e4a245f848d181d20482414c2f1223e11bc947469f8f322f9c2698b7f105212fc25984bd18021a7c61382a9180d20a65f3879909a62dfc5fd82a317ca20a49408bf90d3f144c39e82f30d3e11b4250877d1832234412291949053144c5ef8be3048a1cf4179869f062e11b4414877d105623725fec7450e8615825fdc4f717ce148c3cc84d316fe2fec6038c1f17fa461c61282450636208441388c910ea1f2c439919f207e03a48e84bfd8a46301c60f84f70a26300c122831b104e21d4439903f0a562ffc20a86dd0a1a46c45fe4c078a2612a48f5887310ea209c45e8c07230e0c6c1228c24980f300c60385ad0dfa1c6a5fdc4f717ce144c3cc84d316fe2fec8c38c251812303a5fdc4f70a26300c5fd8c09848a48cc29247998f3212fc6044839917220e28a5d2790e4930263cc92af181130868a587269813302461087990ba62f9c2698b7f254a4a449328bf0a5234a445bf52658ba64a941719265256547468e88c1ca5672f541518fcea30f0bcc8c34c0996fe134c5f38c0925762fc2604cbe525660a8c604869f17f1302625084a718124a045eb52b397ca4996932918717f149961798bf8a30f1cf434f846d22c91e665f384d316fe1e64242848924ca1d048c35265897a4992950c877233e1f4641587d0a4cb127c25c84b31816144c27b8c010d3e309c6078c1d055247ac2d8886d10e621bc464887511721f2c41388bd1072467c950871b0e3a113423d837724a7100c9514c0ba572302a600d2b317f51e665f384d316fe1e64600925318422fc2929cbf50a261d0428f9252a3f704440af811e98032dfc6008c218a1247ea600cc1f0552499460082a90a2612a48f5886b10e6234c43a88d1104e22f495082a9086e3082950c69f062a0bc45864c21980e2c1417a86fd0f021c6c31d85a70d2d307e60f8c05184e1cf4179869f08da12848b28c1b05464a045f04c0198024844610526582be10dc9504799a57a147c9328798a4df1d0493752c18e8244323cccb7f09a62f9c3cc8bf0a57f0a5409052bd96fe134c5f38799257a30346078bfb0552484628b9210a5734ae460052bd96fe134c5f392bd25764ae2908c73d24214af660092bb8a36142421c852ea573) (q (ReplayFast.packedGroup 6 0x15ec9f7542d82ea061aa15d0011f7a09e47a35429a80a149aa13c585042e068aa12c33908a1508e611911aa8431bf4659541fa242149aa0ec6a92075506e03781eea8330be4a0bc1f9059150560fc821aa82708042b0541198721af461d540f86e63c1aa06d0950ffd502e09685030289307e27b8c1ea7d713dc9f5888ea8131ba43b75407825a05128a2c73105ee4b0c8a2877ca80b4ad443554038f9e2062832d06524b150068bf93dea7ff449c8aa53fd8a1e18841ec53fb8976174c1c253f989fa4fac81f53f78d7a1d6a9fac43101a14b7e25192dea7e70b745e953f180fa008a9f7c5790edd4fb63988c08a18717e486153eb90da449c60f441b88360ff29f4c33509d94f9e35e9204a7cb19643c753e38cb241429f0c2f906414f7e2788526a7bb195c1fc53db8d92460a9ecc3010cca1e3a9ebc59323714f563c5878f24721cac3a587490b2615ec2b053d3a3721e229e8c12f05ee1cf48be53cf8076068a9e6c6fd0e314f2e2e385d10ac14f260d781e0a78f0c043c5486390c620cc19f53c58bb21caa9e1d15b09f61d6a9e0c60d14b14efe0e78f88a77b20d43f253bba36646943b681012773160c1a953b789561bf428b839106b619141f6884b109a120446c84c90ef54ed6095814ea7670da424e53b1918a1d5a9d7c73710794c7e42588d7263d1206240810902494eb683d884726934d240a653ab8af6411c9d4c5510de14e9e2c3834ea74b0acc40d88cea747129435e9138a74312945fd539f983e4e768308528a73722f49ccd1a30a514e5e35186f0a72b188430e8352a6e7143436e9372a72721a438c53918e9a1e429c7c49707194e3630b938b97fa1db29c4c113023d4b46893915b25a14e1e28591b508c21abc19b9292a70b21a441c9292a70723348d1852aa703044c9aa51878c3a461a9bfc39110794de62449378a6fb18842188698a6f700f41a85379893604829bbc4e907bd4dd62ea92a4a6e712fc8eb53718b0e0d529b7c35b25054db625f85d50e554dae27884a108220ce496d40bb8176008a9b4c5d50e494b86970845282bb02c40ae5367846e03529b2c74705ae1dd2854c5432151225e32d8896a6c706bc02d5361a2fe149a9afc74126bb1c1c3c4535b890e126409153598b9e15829abc10902994d5625f8122a6a7175c21b838903d601049a8c58b21694d3e24d8124a69b2134438534b822204929a4c47d07dd4d1e2039282a68b08ac10181e10326008a9a1c2ef0f154d06330865d22554cfe2f98632a67b0cdc35791a4a6770bbc0a75339807a0d4a8fbc3ed23ee1dea99bc6590f210de641c8378a66b12bc370834723494cce04383e0a3331d048cc53318bb2173c1a953298dfa4ca2997c74d0f1549ce3579272a65b1cc43bd532b88fe1c62994c6450ef54c9e24b872aa64b0e5c2b05323a4b21b1490453218c2e0e5c1ec531f87da4c76265877aa637133c3be531984060b2298bc349070d301e2568c06a62b1cc4989c6fd0ef54c4609a815ca61f19941fe485390a6113a986c44d0e294c2e39e93098dfa1df246ec6af11b94c1e1af83faa60b2ff43b8530387320f6a980c6fd23d14bfe1ad83eea5fb11ec38a52fb80e6028a97cc4b70a6d4bde25b852ea5eb03041fe52f381820352978c4f10d7a40fc977d065089d4bb627b852902564bae435907b02994ba688b814ca5cf45c429452e58976176492052e388a24b862dd886d0a514b7e19c8451076e210e4218856a5bb13c436292c8a5b711442dd92d990da149a600c4f90672300422847a387da19fc3d188a8a5af0fbc8d383bc906f0ddc41b83b6a5ab1bf4969c7310ef94b4692e875aa59f0c2c92651eb897617648f5838a8df3161c1a946f38df2152437952cda1ba40e2965c56b20714b26293906508a54b1e3ce8862a58b15f41a952c38a06460a949d2930e294af64028246a5771e4c3e052b98086162c0d152b3a242096a949c47b06ed4a462d5871ca51f1d043c4479f8f3e2012329c6530f114a0e1c883eca3d7125c39451d98e520cdc2d38376a3830edc265875ca32301041a950a7a14e023a8a7c0690f26203a8a4c4cd028544b632283eca22b17641c450ed8afa0d3a0cac195032642d2853c7970f65429607491b4a1330d2c8d2508189ae4692710c0e908c9301e282852e91a71abc3018756907f102430683b707da211c41f48c98da244b2461c4b3024923060ba90a683eb15bc0fa48bf897e301a45cc4fd250522de27a914e9163140c88a48a78a26470244ec5132321011e0bd8046913713c48a448978a3a47620c3c577030d223e28991ea911705cc876487f838638821c7c1cb071d21ee0ba909890eb05d4852482b82e24202296c4b320b5054628c8150834f05cc0d3425b8a2614b20bbc17704b509660bb825884af05dc12b41f382ea07ca0f7c17503dd07c60ba81f083ef05d40fb433f865a0cfa1a0c32d068106160b88184831705c40c543ef8a2a0fba229c43d08a5113e21e844e88ab10f422a452b8a2614aa3bec5170ef9053628c814c82a714640a9477f8a2e1dfa3bdc5170ef51e0e28b878287e714541f943ed8a2a0fb21f8c51507e106260b88188830705c40c1481b9056206a42fc87510bd1f3e43a87ce8f2f22c43cb47a991621ea2430c8c110c11e564608794905b230441647dd91821f7243cc8c1111d210e45388428903) (ReplayFast.packedGroup 6 0x1374ab3828b2abd559e6e295659b0a2dfc11981e0aa930c3caa4555f8a3e1484186822d05955526aa48de69b3336646f8955f2aae0c3c28f8521061a0abc15d8dcf1b1e21ec013804900ba558e3d487f4aac30a543935553aaa60622aafcdf11b0a557624a84850522048a427c4ab109d556e290851f061e0c32aacc495090a048aaabcdf52aab376c1888de4aaa701243f187ab00b95546030954f8f561f8a6e8c7b9015936e626f84dd282d36de11d859f0ccd362e2cf81b49b0b362c6c28db703a636226c2c1d7039a36126c5cdd11b72073c6c5554d89ba136c32886009bc7378c0e68dbc8367154c0d98022aa9716640da4dc59be20b6c16a8dc52a9354e428f85212a632c9464282f718c1371616a82db2a61370e3ed83e321e536ce6d98dd11b6e06ec6e14db3aa9236cc0e68dc4aa9307040dc8db8aa8f42dc0bb55458bda07caaa1c5e90c215506024805caa7f0e8c21d553d86d610eaa6dc17f035e536c2ae802299e3129c67855398a4254e4a9dc2f505e62c8aa9cc51f0a4231cc1788b36a87f50fc04655378f6a0232a9ac73122f954ce27893d0aa6337d428f8521061906a612488010fd606a2a97c2f117154aa628187372551547e025951eaa5b1ffc125552b80de07caa94c04b0359549e2f781f2aa4b19cc2c685b4aa470bd45d55521809e06b2a5ad4b50fb5547e2c881acaa3b17bca81551b8c361582a8cc04f2511545e09584f70281545639587270b7a46229efc4a127bd544e5da8bb1080e2ebaa88c8670fdd540e0379503048d543e0188182aa1b12e4299550b897e1caa7a2c27d1e8954260159038aa0b01aca825507806240e2a82c5ef0496540ea0681f2aa03013ca8050ad849642b404755018b1e092c84e81aca9ff14e429e8610906b01843d6c8350f5953f603581f2a9f712e47dbc16b23993ce61ad840b07dd3cbe24d8ea98f1208d43c54e998d4a09a26a7ce991d523cfc13b8fb69a77154436890469a6b34ec69a840b1a9d3a8e13e82731e5d3a6674c8ea304fa3ce274cc27104e63a62698c4151a6134ce204840d1a6534c620784171a6134ee20384111a7553e62f9862ea9ef12c428686dd234953d62bc85810e4553ce253840b0a4d52c625394b0a9e3129c12d47778aca1ddaa77c4270d2553b6235847d0a4e45fc0a754eb895616ac9c248d9881e1914426877b08da11ec293934d07d9213646c88db109a468c1f6846b0a4d53a62598101023d539e27b91770a51539625384172851538e2e787289e2f17e42c2820d0c653b7e78b8edf0cf23c42a70c20b0076028aa6fc9010b5623ca0cec20d033947ce286850f21693c868f983209c4b160c2c3876e909f10444274e1d9c3a07440e281db1c35387670e81d5037e389270ecf211c39537615094db81c209b2a6cc97712f647faa6bc6892209535600f80110145275e50685ab13ad534e2c2819e93df27bca6989d9082a2742a69c4170822279a4f7ca0b13ae10344f752c989424b22158c2b11ee553460b08156a8031284a0054cf82da49faa66d361029941de28686e720ee46928f9c32705be47cc0b68bf0a99704b445c53f3a4e2149a8f9c2df249a2fd416f8a5509524fcc16982df09ee14a443691270b7649648f9812d17c947ce16f814301d225344a491f317dd4fce16f93f2a9930ac476954c784e23b12a0fcfd104e23d22958d41f0e353c860e58f209dd712a42d692b10a513afe77582711d7d531600d8106833b16140ce54c38072041a0a4d43f207104fe09f84c5029153062548528a97f143430e86e70ed952f62798526a97713cc20a8526a97307e40d154b782f605e40f252b3807e010c2304347868e0e2a329c7730ca61dc28f0c4a9082e4acc8f054b587c607c2a17d42f10d952ce2e086550d2d52c627a8526a95f199482854ad895a141429954ab89960fb2a54c6a5294f160437854a5a08a1dcaa51c6f10b0e1182a50c4d709b20b22a4fc1f9043947ce28691f30e8212243c691b30cba1b9c8ff549d886e526e2eb838ca93319643c7878d09121c3426b84612366161c8dc54978e8213b2a4ac39d00451f9e25787e6a92712bc1c65491807200f423054838172033208bd483022d194e3a091870ca541be2bc81e482b306bc11d41178162520c0ad8159022e41baa47d1ff0f1d523605980b90045509e01d9426a8c346e4900c78b24021e3296cc8670fc905960b29460909f0ce4278884f10824b62a45c73d2851522627383d8a90f122c24c838aa90b155c37a5483826204540ab54818d92226a970c4f125c151fe9de833ea8fb10dc06b547b83f20882a3cc50f0c5a1dcaa3bc5b500c251d63d58888a8e704c42765471880e51be1c883f0a6471294991546d894a4872a35c1f9058551a609b8268a25b104c1c8835b2259514e2839452a8cf330c3648c38a8cb109429a54638dfa2a32a30c2ff28bf02f40ad545d85fe056aa2dc6590d21516625a84350a6d50661689418a8af21a438d54558c461dbaa29c42f0a69514630687370eb9513e306875ca89b0ce47835209a412113aa25c5570c655126180878ea88f1afc463544590be2332a21c4fb0d7a454e8a98452a8831d2c3c84fc1a0563f0413c8f4ca87f420c3d9543d8bae10dc1c4543b8aa21bd2a1cc03f286f16240d15435898614a2a19c5970b2a1272a18c4f108a550be42083bca7df)))) (q (q (ReplayFast.packedGroup 6 0x512e2a4944aac5b05e40be821a877f07ac9e5962487770eec26083beac5731ac17b8cbaac5302e40d7823eac4f063410d562583d607842cc9046a58b0e049624fdf894a484a7c3cf871fbe19d47ec56238b0617dc31756218b0a0682b0fc6351e3558762fc862eac3715e42ed96198a9e18bab0bc57b1a761bc2b0ad60d294d55d63989574ac27085c31a55f9ac1a57e29d8c737275e4ec2b08cf891fc619cc7ee5575aaea4b52b07c6a52ba958362a485570c5d4ebe28c93ae9a7b12942558d3cac17101ca5e41a38b0a068ab04c3a51079581e0608382817702d405d56058182034ab01c1ff059158063018220abff42ac1c455fd8b120682afdc0a5019957e62c086eeabef1abc129829cabeb029482b55f3884e196c97a55f183f208f2af7c4a909e61b1497755eda0be460aaf5c3a911aa4b52af4c6bd0d7e30caaf3c6150ac1579618093e4abc70bf419155e185ee4c2aaefd1870ee557761808320abb7101c68755d9933a268401155d7867240521d4d15b0b7613fc25286bd089e0ea447c52ef88220ce49778526abab16243785441a9f251043174c518a3e1d3404182c88eaf1af435f8c5087530ea43ab54858a8e5212ae9c179053157461788c72aa7754ecacd8b42ab9f0c5488f8821099e57368ad8894a45748ac18b4829825e20a2ae5c24516fd572617a911f099e4592ae3c60d0eb1571683d916f02a2133c98455c38b82172c8dc4c4d8dfa3212622cc4d0d7e1af46224c4d989a1b1468c55c18666111424e436786ce101c55655bf8a9a15542ed94b6ab7b13cc29255bb8a3e110c286874100e956e604a809b0045491e25980fb248d06560ca81ea86cf10142088ac680b702e40d780d500b60d9c21d55b79fae3f841da8e68ab6b097407355b38a8e153c2f040e7821e039aad8c11300b556be05c936386c64d8aabcc42725e5482637e9208aabb55e4aae559b85e2566aad6c38d070e15f485a48f9887a13e43cd485391f223ec011460b91e223b4011406790a60dda032c10302390006032800100cd0cee209860b06760eda38bc71708da1c729d7c12f275d09b615082990d4a09b2ad5c90f1226008a904c4ab09f20ce43629208ab531bf417a9146ab4f0304983c423260d41de3a0878b2402122483b55a58e1609a2ad1c60d0b56104c1c8835b0f4556861798a8c9ba7030433283fe917746cc6e986af066e1c7445d8376ab3f19142048682ab3b1094298848709160fec2748154a84b13e4a12559b85e62cdaa80c1c52a01566627f9450a5bb12a496e4c0189463002948c4a7252122de36488b6836705ec0d94d359a6234d2699c40f1a654b2627892c8a5e3073ca844f4585023d121c9c4a125e10cbe1978392a28704ac8a1557f8a3e55fa6e7c2dd2aed161e2c38dcea9af164ca6b54d182225342a70c07729c1061e25b923882e305c40c352db894213c496d42fb82220bea6e9c4ad1ba5533e25c94cea8730a5ca1c55978a124bda22fc4af08bd565639e82f32611564e3a382d723e1564612f91b6850f094c15b81ed04420a1c10f558f894a5602ac6c64529561dfa9fcc0f127f1562e39882f522f955661598819102e1f5c46a9558a92b0ffc1fe836729291a1e292841710e22294343558982da52b217dc16105f5436622190d8ab0f102c1ad83ecab0b41ec28c873722b204bc23a883ca45b1bf4916483f872213fc41f558385420a6435286eeab032fec2678c089e730e4479c557f888a0ccc25f8707093955f61808f20aaf7035c06680c1087555de36f876e92cb55dc4b286bd12dd55e62a9854b0bc238742ee55778d8a1afc4ff51538d92454aa21c4a1288555d646a915b0ead55ce177831eaae312b428291a4aadf0cd419984252adb03041fd44b586620ccc25a8435070d55ae35e9032aad30b6c19451cd896e4732ab3c7072a1555961808326aabf10aca695021866215742a584b308c2469408186f0a03f308c3ac47538ea613b279ad01f1f3e19bc8104f2789d61dca4ebc9d71415387621b94d290ff387479a887f1e4e073c714555d86620ccc25e838aaab7521c8335559825e555e17b95558efa554e23f814eaa930b7c19453fd88624ff24f0c40327f64ff44e9c9e1080e10444e949e193c2102c4e853fd86620cd49fe54d386620ccc25e8386a7bb109c19a833327b93d6e31182e10edd3cd670e8e311e6a06f47ad53fb86620ccc9fd527189e249c49ef5401896211829acd401029d45fe36f9125897e48e2701c9ed13be0ce45024df7831a0a6a6f3d4f90c5e17d43c44de385aa07e410e828d0585374e28284609b9f11741aa4dc585aa07e40cc821a9b7b17149ac45fb8b2617ec2b04da9896e1c1c9ea47598eb2130c3b04da3897244926cfd2ab17e13676095917c9b1f14ac8bf81509b1b0be487e4357807a160c1ab47df8caa19442b0428b851637c22b1c17f02fa0b2a145d55d1b1a0abc145826f092a555c15d8db11b82373c06295590a5a363c6d182950056158c3ef438f82e60e3a6c6c30f0a3e14841868d8c9b3300eca694d8daa920a2c13795392ab20a4414a81032ab636f46cc85631b5203146c68d9f0056554a2b1c5630aee15d42b88df71c0600f41ab4d999bc6374a0cfc57f0076067a242d0e72a1d0a2e14595551b32368c6e28495090a37d409182912ac90a2eaaa8d99061e3674aac8de709be) (q (ReplayFast.packedGroup 6 0x4e4437d848110963ce2b50c0650695597618393928f8f1f1c40554518d7a56a291acefb1aea0b5491a539385aa51aa022c34929224acc0225197a32e053a9b7c50302560bc4a2888c5119a41ec3e78151028a029404380d29e733ce421a8afb090a13542049211883e327a79ccf39084a12142098c86890b3bc42428f0a9e733ce420984091a6d3ce66438c9f06b60e4462c83ef0c76029482b8bee98b310149b7448585aa18d21a5c485187612141a596a72cce236c8d18c3518a712a4b464a7789f63f7a1a5c34b090a29dc1a594ad0e221bcc6298f1e94ef316427a8f3914ed469e0a28ce1a34e0532242d65d2d420bd424296a505ea3c0415292110dfa338456d812b0c4e3bec9c9916510420ae4261912724b63b9ab50c34b198e121635f834b061e597424282a51df6597c17382ed2d6a12a4b46920510da21bc43b873522b621a48fc87590e2e0c6c2b286790c2222341f181f12d415ad6b2a95ceacbb514cb2e56b3813e0f7290dc71724361d62b48c4fb23050d2eb48834b18755abe04f80d686975a441a596af2d6630a439b8c352bd24812b59d683186a12cc25484f52d1a21ac436907b224e5ab453256b181d24faab57c711295a1bccaf48f1ead5b04ac0a781432d570424468434b86960c1c78056a9886a41f21a5c74d2d22121417796a90d5e30bcaf4896312be142c6018489234a0d2c90056a9ad4e5a4461a84a909ea5a34601886d224e48149bc84cf01d2050c53256a7ad221214a7d8c2e86f30de443756a5a4ae2a2ab51c397040a1802b4dc72f24095a461528eecad1b13d4294565dacba121464d56658eb20c6c33c8716ab9f1afc1528315104621a499595cf098a447a995c46f2655597635f8711295a5a42b02d665223d42de0bb90b703e5515e23f945694df0c3c53755f585e231c287ac46121ea46ca242c30f090a29be1738efa890b1214afa965d09fe5a34a568a6f1e7304ac61a958b187929be53784a90a5221ac8b7966714ed121624295f514c91216afa965d09fe5a3409594ad186a12a4294886b10da211c893915b028a021c044848528fa2f4c6168f391862109cb024f399e720e44ac380a50c760c1c82b448589fe0abc77d8c3717a618343ae8f1b0e6a083c10a8ed31dc23b140fb82450909470627f91c0ac9348640a255f5abea597427f86bf2b520a94b2484a90a524814435886f099e41ec434871908fe0534b4d8a8cad4307e4769569d886e1a62b4dc0a5095214a4436912723515926b2e96492bea5a34a569654aceb3b8470c81cf1d8922ee2558505095a1c7445d55f5acba1afc15284ff2bea12a4294886f10d259d438c55f58e9a597435f82a509fe5924177969b150a04ac601848909361becb4e86592d3e1f243e6907b10d21c642378bf12bea0532b4fc8d102855a764ca899920ba480478f85811e355a6ea56968cad3307e410f56498d7e0a94b2483152ccb208c2379664acbb30ecb2e8a8b24ae4fac17a80e9198e5a569bc8c02acbb5a34a568cb8917722ec3e6920e8d8716ac25588690e3a11ec8f146b5848a0c6a076c50102560a9437e82f52726597431391650d6a1b0c085810d103e2084411873b22de449c43487810286051438d858d01da5a52b4bc4390a6d20ee209883aad2b0224963568f894a1b14b47568dad1a30ccb4a87110de61afc78f569599625a36b4686bd0e225a463798f1ead1b1c44b469690ad2707e4a50569198761294545968f825622e2b46c6c528215a2e1548eeaad130bc431356878dfa3baab42c2a917295a0e1788c28ad0318349f19450acff0ce4b3f483b89f20ce42d5883aacff129427c844ea68b1d341839391268a0b22b3ec11321b159ee1548b96905309142d682a9105159e680896778b060d3a41dc4ab107559d637d8c02ace70d7c21195aca7270bd437e95c9062a11bc9c98822ace30c34780566f9f7e3acc13b8f48acdb1ba436b8560acd712ac27c8339089e1c4c1bb565f854a04bc178965f08de447ab2fc2f1025e0a94313911f2cca208a94dc2a524214a4e10e821b0c064a6a42bd08f2cbe0d4a41dc44f10ae16ec41d88b5252559a62d68716accf0bd496a566590d24caab31c1ed056920de1ad8836a7c70d6c1c88413118a233496bc847108a4b5a6b9c30727c5317625690ea8eaf35cc3ab8c5ca1c70ccc8715661a2b61d62b2fc5830439314e35f8c529a472ff4691565d8dfa572299ec7b10f4d1c7643488390e3a4cf41bb55cdab9a22d29d8c3912761596e2bc85daacb3196411f5657872223e2b2ac2f51975168e1c7804b0b45594e1788c6aaca30a842c09582ac9f0c5488f8821099e471287ec0b9035e520c87e823eabbf1d04aef92c0ac9b1ba436b918aac971b9c8d9564989fe573ab23c4230705348e3b987710daa4112451c717114619fa671c391108e20f42389282999b348c66682f519c5348e17882f71a4559162a6855f0de1590e01d95fca75315149d44fb59e7a3ed413b8ea6a74b4e948c156418a9615743784d738eae1b146b9563f8b4206d2b0cc5452c3158f62a9855d0e1e57023a9c55d0ab20cd43a9563b8a96154c2ed4c538d7a314ab1cc10f00454d460219350ac6f0d3c847857d03d558d601f81a0a5e7108c97941a3807e068ab19c18d05415376a6e829aac630384135562f8d521c3ab0bd2c52c2e55c286cc36321b1) (ReplayFast.packedGroup 6 0x47407496df1882117c2868045034259545c390671c223af408481cf22392e1e5c3936f179156d607c95b49dab4844b6c911918824d1476a96d12b5e5bbc4cc89952c2d5b4616b83072da25b9a76ad6d9242244649a293c318823b54b77ccab2ddb5a3c61a4ed588be3b545cb55bb8a1a110c28f8747219e008c27695bb00fe0332b0bc50d248e0114b028022a68b2a14908d6d9268a4844b0b96eb151a5b843138a64add70bd454656e189525b82b0bcc41253a419c5468a8302120bd481f886b20f645bcb0b5345a4224d12b74c11f0212469ab52c1f904754d1688c96d918824d14b728eeca68b0b5cb7396a520ce23b447891310936044c08790cf26895b9e16b8ee8adcb0a945325605ab765812022c4bd0202011276ac1b70552384408e810103423af40e78ed4adc7483c8d956e1903e209cb33d16f2346599aad7c1132b5d46a606680d7014a100c1f75119adb246a4635812f18822a14b7096df20ce047494e810901d232ac8ac84fd22315b86178812f097a447c18a81091042208c08f912710d203a48cf932b09fa14043578cab236232529b7c6270dfa45949abc821224e49728d4d6d918824dbc09782f12dc246a4b2f968924ae1abc362889d150613cc9ab51a9895246a427b8a64a3530bc4097852910d621b483d912702a2299405291a8adc34a74833810922b241ec435888f207e2a0ab6fc2a51869574617a95d0adbb196431084310d295b6e44e8314adb304740748a7d27d632228f3c50923cd5b5e095911e8dd71bac62e56d581de4b1ab69c2d917e1547e0e1951eada33bbcb67c3111dad5b3683d9158a35313dc8d456af8b5a09143425617a612133c0a74dd386be374aafcc17f02fa0b0a9e1d26d18814d5e8d88a7ea42710acb5748978182225a670c4d70f15310607a8c8301ea3104a7d8c7d19c2129427d903f10da16ec79c9212a1d71cdc9e142ab901e0aaa670c0f518f63104a7d8ce0a03f18941124f138d5e5ae48da4c4990da449c60f4c4181ea31dc07a8c49188213fc63f860d023a129435e80e9203e484a620cc4101ea31ea624c48526ad310e1538798988303d463b80f526ae1c4483e8403086a10e42128c4100ca31d463f860d0b56312408096171885312625690eb2756310e78996151e1d310627f84ad0d5e1afc8759571066e040c6208c491886183425585ab106f0e4441b535781ea31f407a8c7719c24d5c38880f52d9a3c7cafc8f1b0c1a31fab66c0f50d7a31ea9abcce101ea31dc2548a7b2d1a5b2c43685bb09ea12a425e935701d2484c63d56cb895213d463d86bd25de31d2b64c30720a15b1e12096c580a606d2b5bc5830b024692670d6b701ea31f409584a92d1a21ac436907b224e12cc08e812501d204246709516ad7303a460f535790da449c435907b0a0604acb5c811f014a4d5a781c33908263c0ab61c60d18ed5a5eb4b853509125b0626b910cad7f06340fc82d50439526e24b848929355af6adc821aad7710dc1c656b9886e033e8d580cead6f03d453d56b5814a034a69bcd37082e102c6af4d379a7e103c69b56ada91a0332878c6bd118d06562eb81952879015602a90f0ad5723348d18524ad4f1af441d56a5855228f2b50c437070d5a5621880d6ad2700ac0c4568195aa2ad419c8ac2accf50d498455b5826e56d21a5c2a9173903d607a834b1dda0aa44d589ad173a44c45fb811d031a03e49e49661804656e4b02c0b3019944c607f811c9157150c455428985e2539a07ac34b04de03d4144966711b636bc8d18c53150a599c46d87d711aa456c893873105ea146409591430a060514898814f02a21e6c35e875d005e01a408583ad0f8703dc3e1808ea8a304bcaac4fdf89f61af48c14289851203d41a58fdf02560474074810327474e8c65553e3ac0a0c527efc28901ea2a12144c34b04de0a247ef8c731df60b545fc4fdf9fbe4fac07493e28f8f036c3e34fdf869612a4b46886d0b7613d49f180e902063f7c54153e3ad2a4f8aa27c307216d4f8e1a5826f05124dbe53c92119e724faa85dc54b004542de16a9692851312a4b46886d22b621ac40a907b09ea04bc1444f198862034a772c395083a0f7a748d66110d9095e3068c2481eb03d4b3388d50b76095c7488ec389f63ce47ef4e918972599c46a912711b61f5c76184391d213b0e17a85032d59095e07a84b9295a5434277850728a2599c46d87d711aa456c893873105ea5ab4568944f157503d625c80f504ae3b0c53c86bd09f6460c46288cd20f621648ac96ab1fbd3b0e1a5825700ca2a0a748d07d1505354627f8c9284af03d412b848589725a5a144c2f10e6e460cac29159056a0544159875d0d6217ac085806f216d095ea7d92110696140c12b907d18d2324c9b78cac84af10d4212806518d2324c6568c872d02327a07ad3e301ea35cc54640f5a8a612149f1844b0d7a0abc1a587111aa209bc53f8a870c1a3bd478c829505120a4c7488ee51d8600d406d8257217603d29f1c485242304ac908523586722e3a908c6bd094a44e479cc0e902393546afc863505aa3be2242d4ad1506514cb5084851ae632ca242d6a10696121491a8d50890b12e41a58c93195a183479c8531090a135420984092422321a79cc34b192632b43068503097214642018435084a321c64f84ab0b560e441ad93e30f461d7431d83070992))) (q (ReplayFast.packedGroup 6 0x100c21286fd19fa0d6c3228481263d469e8d384b915f631046d185090a62100c212805b24de49d4642526fa34e310402d91e718fd20ee362883a95f7016c62091a70a122bea8eec48f02264772934c05b18ee49a4620805b24de469c83e842520fa100c6d184b3190a31fc93ad3b718f149be77e8c4100b6479c63e52699882016c28691a715f72bec63a5065a0ca40fa8f0c0e9273d469e02d8c7d1dfb016c77e8c76a26f13dc9cf4efd823a03a427984a900b64e7c53d4ed5882a576a70ac489269d2e662d3867e829b0db40a68b989793433c98c8022829b016c0a68c7c823f043c07c811e829b04ac27b805b12fe260c254852910d641ec5f390670212044c087814d2b7257ea5e0c087027d2e6602d8c74970f0b84b19414181d2050245dc2e117cd171e287842b23620d0c36a83890b8e4c849e54467a366119c257908e8e3b205c15a46c38816343a22fc58321690db602d8a7a819f3b140dc8ec680b7117c5e085ab06da1c7409584ab1882016c70a850929f612e42988403084a033c17a9211054a30bc9db8c30819f04ac61e8c9d19520a94b47850106b622ec659405b8e3a117c5e085ab0cd20db4067812b09560dac620851f0e82368c5e48b99242226644ca96ef2ca6110c28684b3248e2e1c02d8ed501d20404add94830172021c06a813f08061b0c3e64ed589664e24230834d00452f061b6871d08be12ac6208bc11c2a53ec8f38c97198230dc4cd899f01d938560958bc91c2a447c18a810908fe209c8d1888f2dde32ec25988d11801385609582f52caa30f427b888f27d65a3c435886d01d232cc83d912709665ba2600d16526ae0c525e0c0cf0e3a0db46208da31792117c255836b0e222f0465a95bf186e268414493eb2d1e31b40748cad0a1a12cc923805b2c0a4e24230834d2bb12f0638e836d1882368c5e4926f17812f26152811d2d6230d25e0c71d06da04ac22f84ab1882484488f83150b4e0424410882726fa449c8d1888f2dde325425985012d3d0db622f91370b562f0438e80cf023a03a4620871127d619a408e80f901d244c494e828b06d656fc76a850929f612e4b1b8531024a100c247811306da1d1c16b8ef32c762f221b6c14b2ba20c347778e151dfa0b841b68bef18022faa76ac14b2caa3b5289bcbc108be1c7408e80e918824a7409584ab234e53ec8f38c97195a140489b9424a34f4fac09584ab2caa32ec65a8cab09fa050c3e487cd2b8a2154052942501aa10c464a4bc188be31046d1871d023a03a494e812b09564fac65584fd02861f243e6907b10aa509464a8da32da2594c0a880a524d22fc25ccc12b09ee223c8f0886b10da11fc83d9127234d1c76620845f17321c745438bc124ea1424a7d84b90a62100c2128a8d14fe4edc54052758e3a2a12936c3071c230b64a35405ba48e12cc2868da32af65244add811300b52f066d18a848e3b117c620814b0e3a0a945e08e112dd6299476acf0124da0c32708ce1109562e8c435907b023a03a476a8a6514f24a740978a8302a229549b580a514fe49a604f80cca13b56e4066471d9732117c2558c41213a2a1c2d591e1082e2e8c23d886f10d21c7494886c51505427622f84ab18822f048f08ba308fe1bf4435907b22b22a3453c8e11ada2299238ec4ab0a1a12cc38e4bc197322a1a2c3c0410b0d2efe44e83169747105c12d4b9997320a945328c4123ce2a146208ba3253a117c08e80e915064dac44d8a7f0d5e143c7084ba398824a7422f80cf17320a945d191e7151a2a0c542953314f12e8e08e8efb14ca38643a0836b253a44c4148829503d607849278f2f06a20494783848906e21e243468f0c973331048f38a8518822e6493d96eb1d7a2a32459c8b32cce22f25cccb991882479c5424b9988be12ac0a58b992ba20c3470a8a8d24160dd4a78886b22de565453c4b9988be0dac62085190e8236bc70c92c109121bec9bc8b991e0e01042c39395249e1db42868350973312ac1b8836d29e212044374b89a13a069a40ec81d0fdd033e067927508be2e242d58b989713117c1b58711019e49a25c2c2f12a45033e0678c4123ce49d45cb40cf819e4dbc095927508be310427b888f10d621b4437907b224e16ec41c8eed054a49ec5cf8b8305ea571494e814f014a5a1423e94572a5a2e4237cc4610df246ca067cc4123ce49d45cb936f025649d422f8c4109ee223c435886d10de41ec89385bb10724e6c15293c3170a0bc4955915902a22e2423e80a5253a033c5e0843128ae2efa5c2d3c31882117c93a936f27360a94447886f107221b42dd912710d641ec27b812b170a2eac94e82f52b8a2e940a780a508fa515c5d1952d8862033aa2bc4112cd54f0e620927526de223c436912709ee2e2c960919f01d24de29cdc4ab05122e2a430c8612a594dbe93a8a3ca68b0d6ca78886b108e4d1a908d21106294ade9cc8826a423447ca2b8822a4171bf488e871b09864e6a88ec6fd256d2a5e17882f5152d4466287809f0c5a3b9276ac2f114f13af6b7083149c2318849b2445f9882117c25c8da30a122bec708812b023a0494074810919221bf417a814f058a1f54261920a9c23117c620850915f629f222fcc4122321d1cb6c92111daa117c9e193452dde26544cc8c410886143492380451b6256bc5e4c023170f02cc03a80cc88bf4f0c54296ef0256) (q (ReplayFast.packedGroup 6 0x5c007955d11ca044c08795b90ec2035c2118403019a0294a3e811102121554293886b10da211c2dd8abb15ea533492c816923da2c3a57ac0a5150e2a0453f946f0c8a55f45464abb965a5d44541476189e213cc27b8aba8aab12a406b84030a4e339459a80d7080612a4293886f10d221ac4238b310aaa16b45958b2d15f22ca22aac4a90a4e21b48ad8af50aaa1af43b04ce5895203340529751150e21bc4348a8b10d6211c51e8a8114fe2a0c2d68af987221af497e91a89213330c6bb81692e9e2422579c12b25d614aa484c0a5022204244848af915e62cfa57cca890e6e144c0968af916ca2dac5b79599072210f4a224af9a5da12846574af399b62a5425092ec921335c46728d671aae2dd421e93df07224ebc43548e582d2419a2aacafd15f21834579454d8942007636494ca801f005c0b492130a9a1554007893b216a12f4833955b09325a842ee401782d2491cba988e528fa49dc04380a51212419c08e9577021203a400b92e911d9005e007801d002e56aa484c1692ea65aa44ca48e5aea624ec0b496a911ca242249dc17902f60782484c17902f615542a689370bba21fa472c1652ea605a40bc817b0aaa153425e9067023a078424c80e90bba0e3443f8403121224ec1b688e4aea705a4b54975329a6419cabb81092a924084277899902d2100cbab8087019a029448988f1299a26a2babc1692e9e0474074840311e25d5460f8147025a245aaa7d54f02e15d4e0b492472ea656e40899066aa2f14042818d54a56312a495852e982564ba4a8b5755a24e21b429554cd825612a427b94ccaea705a40669247023a0404a46436d89520db2ba8c4a925d9363e0958d8eae9f0b44194574d82d20472a17c391080e1834a17852a8a7f41fc40395290a7e05daba5c56906e600043d6833eae935884110819aa0c341848215747895216ac2929121a2421c52ba2c8cd23464f7a8ddc16102221c1c8dd57438f2208dc3308b5ca17705e485d81a0ae8315fc0d0573f823a42fc0f0573d8892110c083573bae763eac3388fa4ae7719d43399022a8bb04440b0945cae731a9413341658222059290fc50d297e487c3b65635852e58d2b9bc0492e6b009c0305733ae6608b410d5733807e58841168220ae631f4409f572f88de11f41be522f896648bab96d72b22e25652b6cc73105ea04ac8cb831708fe5b62b95c4a904b50fc6423916f07e1528e259850b294646d2b94d03f20be4b0aad7c7090e0a158489595aeae4f12fc39357258dee5004378572383a2541ab90c069011d5c7e2d093b2ae3b1f7c348571b85b251eaabbc11102c2419a454c2e12aed227e44f88a9108e468c295825b098211ac1f6537f8a2a13cc9bf57198a1a5c5e3a0876c9d733ae47f2827d1ea95c5622184470ded5c4e187805a87d311c41f4879a87e30fcc1f8847b2639562e05f958b02ce135426c83fb09320552b88c373067d470e28686dd23855c3e21c92f8ae1b1c1c9b6570b89463022b84c46d228d5c1e27b8528ae0b04bc178815082a70bd40a9431385460c4a2e6c5cd0b8646e2953c12f0e7a4a9c12d4153a2de41ec0a9562389ea14aaaced1ff2581426637084b1213154eeae8953aab17059cace525f8602497aa18c4a128614c662509318a93710dca4d4d3d895234f21e1c3c32c4550962519424890312ac240538789564e1a9ddc50d2775536e27a958aa70b0384a6d41f589564e120bac17503e95c0e46491b0abcb1c1caf25701872e1802af6c4f52bda5a32b7fc28d2dfb1a9437b5327890e4c9aaabc12f22de41ec39e9556adf71b2466d56f985ea1914b6856f7860e4932b7ac47f26b15bce17a8cb2ade31994b7456ef8b921ca28e3c2f5238d054e0a88153099e11e21c2c5c306c20e12331c66308015ba61839390adcf103c29556d9a56a207ab68d07b22de1dfc3c084cf2aa55a7e31d83fca86b162437b48a785ea207c41388a722de468ca1a84788d0f180c2d78686a2a713d42509152ad0b21ac29556699b7a07aab33c1b103d158de2c086f6ac2f1d3c3a88dbd20e21c243945605866a0cc41f055fb8e621d72ae9c449088e09a292ac66507f922ae21592548d9722ac3654cff840602120a6ccff029a33d267fc41719fd35de27a84f11aed56fe25891b4ab77523406855af8b921c92459c4a91165374e2118dd2aaf73f5c1b98fdcaa6716140c686328c93029c32492c6aa5b12f4a438122aa4713d490b54eb873202129f4c44527d1520e27a875c8837195c20d53c3855259a29dbc6bd19b94e7e20b94eaa73b420ca83539b89ea446a9cac4470de94e260bf95d287fb030420e839507f94dbe3168774a6af1cdc9a7c4f52d1a4d2682f875ca6430bc4ae7531fabd232c43628c3aa63313c42275291a6b649d60d795b0a3df0a948f7526f88521a4a20dc3950835489628e9224a4d3211c83d84cf09964d22440c34d08c116961b285a48d631ac444051f5860e48028efc56120e2477a843c5d7210d469e1af889695f72e742d68cbe8d87143c8fa437988160de4a79436d89ee3124293414d882e1b0a02dcafb29f6016c63e814d09560db409584f70a5221b4893920f02391c7638e88d49dfb13dc9ce9516829b2beca7d814c99ff103c6774c41852a047257dc05b1882146477e926915f612ac8d38d0119fe142425c8da323ce14c421e8d091a06) (ReplayFast.packedGroup 6 0x5e649a09238816b31fcbc88b31016a32fc9108a8709ee04acbcc866519460d2465e917f23ca30dc65684a101e24a143e6912710aa21b422893df066e100c2038bf3192e18b4b5943498cca328c31d8a8709ee04ac254888f24ae21ac436889d186e41ec4239127253a4ed40a88349195a11f40538c6d268e0a248cf82a9062e051407790acaf331d0454384f70256267c4cd935d0f2232f418384a9111e495c44e8c6d10d621b461b828920f6449c94e82a927d60c5c0a293b502a232b407780eb00d20434bcbc7971002092abc7d64d251d5ac69a0935ea4431d04543899d13420bbc7cc924d0f2232f4447886d0b760d2461b9259195a12cc286922123650d26330899d13425934ac8918b17e60b5c8228199293d02d663f9791166202d41a482ef265e3e621a4ca87207e21ac83d93b502124d5465e8c030d7a5ca463640b598fe5e445988cad2d6232b4bc78cad09662a1c27b812b133a5e5c3ea907b224e21ac0a297072c46021c25384031916011464b935b0246034420383870226043c6518349016a5762bcbca87195a12ccbcad3b52f270424091578f89662a1c095899d13420bbc7cc93910c761994651918d236646d42328c97080e588c2038391066e2a1c27b886b10da211c8938841028a021c62c8bf3076e322c0fc944f0c06087c87490aaad6331fcbc88a87166204ac65e888f10d641ecb589159029e31b4177932ead6312cc084847f09522a1c447978f10de31b443497930e321abcb5891b30a1a32fc35f8bf3289e30dab58d6b1150d5e4e1528123020630dabc8cb310e0e126c2448123150e5ac465e56b990da449cb5c578f950e223c436912709ee467cbc6c0e902455e2e300966ca7371abc9cd53af87224ebc42857898afa1c8abc3c497070d5c4625d838ca74b04449d256358b1258d2670c70719c2375a445c5692e2106ae83f83e3035614f44455511835a54442d957858c461f62bc1c5790c5d5e06285834307b1424e13a9092aeff13ec35e9206adf7043c07c91809f37086c5f3419383d607a40c981af1791339e1788c6e96df5bec6734b1f96de2c7a6c0c17f02fa0b3258ccb1306722c62135c44704d5345e1db866b06ed2c765b78b1c963f345c58f4b7192ca36025b7cb7116f21b245b74b718d7e1b145b84f9985e231b27cbcf971f3619ac7cc4d178d7a2c625e7c6c9179d31166228d2b1a2e1b2462556938aea5a4a6c0c9fd12da1b2450e4c5b82f605f411f47578eae360462d86c91ae1477608791dcaefb0bd4095873122ca5dee23f911eadc35b8418b57798d7a4b0c6118a76a2833f3c7a381bb1ecd04ce09981549d4f3a9c8a08fccac070bf479054098046433cb01461d8c3a5022bbbd50b0af64492affc4370ba657fc43f577582562fec94296cd88de5b343e4528589fa4a12bb9c15f17014f1625f93c4a1270ab4849955aaee315c4a83576f908e45bc941847b0ef55d1e37e9746aedb0b3c9f054bd882a14aa613c6f70e511d7e613875ea0bf417ca5e55598e7a04bc17b9558aed71cdc0935765826a5d92454c62311514c062549300a56f4adc18b539988da4e62bb4d2c301d2094c357829eaecf058c94cc11125325432bb2c30520a94e960b184b9024944be897874926b94c6e0f6821e8d6b0a8c35a52e78e6e4e92953c4a925ce5652453c81f114e22748b7846d263543ce3b887250e4e16545fe481ba54e555c43547d98e8e0b643b944d185e20e44280812b0a3220f4268879b0f921f6440d8849028a467cb829159056a3164017808901b202a4879879d8f3a1fe2bb1c2f52da2464abb0c48f0906048a1bcc4a706b60de2bafc5790e49026604c80a10045218e20394bd26fe21aa196c32d10c55b3e77796cf1dd15d76383878eaeb70e7c30084eb01095d662be8354aa5717b4a955757875e0dc419f50e187020d3a29bc4b90a6d20c622690e110621b32ba9c48b00ad5cce2a785dead5301ac2f681f6ad43166402b558b8c4a0f7202bd06d036a015c24e482b850620aaabbc66f2a8555763369542aab71a740bb41898aea0a0c01a8188aa9f00b4aa78060a99b01bc87980ad0ff71efc3fc47ef8fde1fec0d6800503e553260b39458a7a7195c8ff93d2a90f05a400b926aa60715f42f052fd897a438c1c352eb86063c82974c13102a944b630685030e6244b48e288489e0305b4a864ea5884a562a05bc11302be02dc0aa4045897a142c1a187e7085601141c380fb21c6025c9814d679e0253247734d579aae09f413b8fb89aaf3aac1388ea499cb06f40e78f5c96f73d1c75882771f792be672283731fe90a3e147903a95eb15ec38f86f095e70e6c2004abb8ce619e481a48e581be04ea007c00f02d2484c833811d021e044c472955d2b7251f4066948d01fe00fc0209487121208b4b99821f05be5864882490982d20c9a472c16920ce044c0878017001e239406680d7016610d4484818f1332008a472c16920ce044c0878017001e56e42aac4b51331005e00b816920ce04740878555013655a408345558aaa05a400b811d20ce043c06688e512130784119832691cb06340c781068aab003c00b81692426557447281090222043c08995b928fa033406b80a50806108c3b0855512122a2455d8b7516ca2dac5b784a10a4e21ac423946f0c8a55f45bd4abb81ae100c06680a515e5155625481692426))))) (q (q (q (ReplayFast.packedGroup 6 0x328e98e95869917143c31687d8986f13dc8cf4b318d7a4b82428c851108e3162543c253031a0a7a4cfc2db063d0ea62ec971081eb1c1c87440b58a1a13b2026ca87016a33041d4804d186e03d465f899f196a3024598815f1915325e4608f7699170c3c77d82e722260bbc15c916118db3b9c13a8eec981304aca6d499f933e32b45f9c16b2959267e05a8cc101ea32fc39883a9150e140c0268c3718121b242369143228e2cc417782f30f9631b24ced2191819226625c85090a5e1b74a7b91e502025c9c3928709258a15f41e5938a81eb2a1c1d4804d186e02d466080f5227632d427b889902be2cc417a812b27f232b48f280e9183e1f24893907b10da053c237852891332a1c1d480f5227632d405a8cc1097e013461b889916620bd49fc8cad23ca03a460f81250f9204244cdd07b2769226654383a901ea44ec65a80b5198213dc8df8c6d025a0bcc39e915701d2050c43ec7c9224e45bc436877d08da14a207accbd10fa03d465a487d809a30dc1d480b519822a1c92b929b05de0bd4636923116611346088815f02ad03d61d48cbd097205acb89934b1661013605a8cc110fa31b439e8a87025a013465a899d080603d41d480b51982013465a899d084a328c21a8c8b29f6325c0b58a8710fa31b439e82f3061e267c4cd8b31061a369c268487d950e0ea443e8b310256013465a899d016a330428b94fb02d6109464b9713194614041c88cbd22be32fc39893a1010e2fcc16a8da5107a51ec46286032bf521f602691bd1969013605a8cc1133a100c1d48a8709ee14ac435804d014a054c05e8b30809b2a1c1d480b5198221f4636931116620bd4095804d29b632fa43ec0b519820ea454384f7133a100c295886b2aae5cb459893af1979013694e8cad094202d466083a9150e13dc4ce84030a5621bc434886d0b762104435907b133e266c3a382d726222cc40958153238e053cb68804d09961cec39c810908fe042caf180e901de4d5465e96b90e2a4c642c6856910fa192444c864cad731abc22687710ede143c30183b7192d578e25084f7229a3bf4228803300d215cc32487978f2e1ef405655738df65c9aa60c2e105394c4608883052621267654383a90a6e32d427b80b519822674598815f275e32f495391bf18d94ebe25f923c933b2a1c1d48537196a02d4660899d13420bd409592ab29b631b465f95b5253a0b5c656903f10d6054cb6880a50c764ebca4a8ca307ce3fe29d7c537196a2a1c1d480b5198204aca6d8cbf275e4a74656903f10d6054c052809d01a14ebe05a8cc1075214dc65a8a870256536c65f92ab18da0b5c64b8bf3275e065c04d9414a75f2a1c09583a90a6e32d405a8cc129b632fc94e8cad207e0bd443596d10c76054c05292ab18da0b5cada899d1342525465184071ff114de0b58536a74304ac17a81450f9241ec8b793b508fe4b4a95ac7c90df64ad2408c811055946a670a972687532fcc05a8cc118fe48cc65a94cf197e1cc40b68a870752459c656956928b230dcb858c8a875332f48d483a9195946a69d08087197a2fcc63f800f191648cc65a94fb192e2a1ca678cbf0a0605b405a8cc120fa4ebc2128c3719461afc88d839106b6231442391a8a74331fc65e9233196a2a1ca678cbf0a064e8405a8cc1075232b49d78c370d7e592488d53af82da01921d4cc7f17e648cc65a94fb192e02d466094cf197e1cc40b693a10a2e2a1cac783a9186e235416d9573261148ce9198bf2a6f30bbc1935233950e13dc63f92332bc6449c9bc8cbd298221ac0b493af05be45bc05a8c7f19820c7c17793090e7a5d3c63653af997a05a405a8cc1197e1cc49139569186d4de60b4937918da5d3c5f95379897e05a454384f727424ebc65f814301d24de48f28bdf195a03c461b56b38dca48baaf1c16910da2a1c27b852b080603529d7c0b519822a1c82192ab01d244d459853a1950e04ac0968b3105f631b29c8c2c327220b22919d23318fd4e4609b8e98a467029454384f7246602f45988d8f259f0bbc4845233880648cc645840b0182328a919c169133a268425e9067023a12640878387008252323e6c88f055248ca05aca87272232d427b80b502225dcc636812d22ae03a40a1912710da223c65e8707097e4b3c3e68cbe82ab02f40aa515782be04723e6c99d2d1a588c81f84a7195a322c22191571946101c3e65391aece02d29a0c737087a1af442f88cd2d2103d6a7d8c971d4a328c1c8851502c6044493394ad28b213646568c8b02aa23e41ad80a510920fba05aca87133e266c59880b5196a4d0463f939118da53ec0b58c971b4632fc39b80f5197a4be4a569459084a32b46458ca3087a13429c8cb31268231fc05a8cb502d6368c07a8c0f19794d0605a8cb5150e2cc409594cf02da32fcac4950d0a6e32b42838c97268230dc078939118da44f49d08cbca72310f4543850328b210946458ca3275e50929a0c0b5196a05b4ab48bf2a44319943c64f99859e578a05acb312f223e6405a50ad821204827ccc9a1133a0d2465e83011e4232fcba68a872d72314a1a4c301097e4f5205ad791150e2cc427b812b133a31fc05a80e906920bbc7cc93910cca328c0a1912710da40fc29594f3195a101c64587cd808a325a1a4c0e9150e13dc095899d13424fac0a18cbd0f92449c25f907b10da4ed4237968d197e) (ReplayFast.packedGroup 6 0xaa4085824b0f3e03dabfad60b10d645bc39e82f30efa11cc43157f39312266420582af0662261c9fe84312b160ba47fc57ed861602f4120558b8862027cac557e78a164082bd6c4b30a1a1182bd2c11128bb12e4b1e469f8eb6456c34f54498a3e14243a092952f3146a64fd97ef13a92786435960a90bf1c1ca24469d90be1a744c4898313c25174bd296e71212013417780110042007c00c8e1d130a182c253840b2352042408895ab26c34d849da51a99c3a26142538553003206d44978169065212fc008854b2afe46044da873d235206846d995c10df650a28d4c29523515b9e91984bf26da126cbd0545daf5a23fc28184fd2fcd27864c4945d10d65e9420796e727be2782b73d45d10d65b9c4c457eb930a557c4c349e189ea2782bf4c33113aa53dc4ee545d90be51744cc57a590be2662a2ec9890d3a260c207945d2f495eb627a97f6a8bb45bcbf5864505ee0fc405280110042007c00c945d2b555e9634e8983136a50160b495649ebb075c0e38f5c9f3313ac3b6485f8d3a260c42f8f010a0e261a42fcf0109de533c4c4851507225eb421e97a52f3650147cc812d10be23344d6959900995eb6ac48990a28f0bfca684f99920e24141d189890ab2154c2a586670c5e5eb448047538c8a20fa34ec7530d3a44ec4d647538d3a451c366898905e20abc0088021003e006409d860b0a061d4cabf8109276a1f548ad81870d5e4b0a3a9c7370eaa146c09782af0a2a11143a989b50a0e3e641c88986afcb1cdc281940b20861d74017806b011e4244aa2469d8d3a26628a3c69d228e2664bd5804ca80b1cf439b8a1ea28f1a744c4899927f6058c8af80110042007c00c89b5135a182c28197b529f6261a456c66f0eb91a768a380110042007c00c95ab1312451c34e8331115a26d4383957f0212456483d886b207e2784bfa852b29ee4b04bf649e189ee5f92456c2f11312451c34e881b27a2103c4f084f12fe51a7639b84f50d3a1b34178812f22fa26d2366c0110042007c00c95aa8d3b55fc08487110022008400f80192b5613d439b82f1025e447c8ac87d520f6205c8ad886b235a0acc15a875d230640fc295869d04ea17b42b684070d9a22b43085147a7f6451a9bfc40726fe21acb1151479312501439b8521097e0444ae091472fd221aa8a3c4bf0a420444ae08737207e451c3e497e9a2de5fa28a3c4bf2fc613d4a7985210222570437d8331233e14ac07484032ff20bcc8a386af08ca2642bfcd4d313bd5016a0289acafef13dc27897e4afeb2624a7989dd0a56100ca695405897e148408895c10df60cc4a7b89b513221cf41799405207d4fee088957e93c32624205840313c24fec4ee57f3866227eca7b8a1a9f330bcc6d28f990f355fc625b842cafdf10dc9fd540fa81e3c52bf6c40f13f55fae39e86450efd5f9e19897e6afd31bec4da82f30ef95f9e50a94f713ed5f9619880110042007c00c885329ee2412bf1c0110042007c00c860aafc31d1cbefc521026a4fa2598c4a916615f762829020af6f12ccbdb512981d204b427b9128afb7128c5fd508589c6137424e44d3894e134a307c5e90ae2183c84295089e4f136479357d9a5665d028eac50d23aa46941988560afaf14348d255e78c3e579a0cdc03f0522066ab49c27f2d2520fe1ad8339107d5f567fa83b51cd55bfe2c496feafa708b419057d18bda53f2ba2c4f52e8a4f6abe7c21d0d1221fabe6d1a32c4548560819214af970bbc98057c9866253dabe3d68d08da4b4abe2c6451e395f0e3128694af8305acbe0544ba8961c92be0cbf7097249faa55c2f517f14c4e1ad840d0c8a52ac98957bf8e7a5142788c5ab1e215ef637e82a518011b2e2b986caaf7710e483e57b98c064ccabdbc10308c945ae8c9916a9e0f14a423791589dc75e747834ce199c23bec18382e89d7f3afc77157b58812183439895fb2f671914bb788c4a88b5114acc415582220552bd8d45917d15ebea22875caf5b19143069034af57059cb8757a988663d8abced79d02395e9e2838f00ae3f109429b5437a56650da859d0b32e3d019e2518339080a0d6c03357a582da0c046704f638ba63d8a88bc12b183e445c0a757598942532a04ec09d2eb13d8e25f938f2a153d7e17c83269eb33c8c13b8f5e851f1a941474f258e1216f439541bb83763e0c7b181b91e7d06ee0dd8f3303823c920ddc1bb039a3d62a25c49b20821cb48344e1f9c5a389c0dc8e1ea2d345a412050cb8e86432ca2557a382d20ca2445c02d11155e860b481248c9f193c300579f89621caa2e6c7070976173439553d78e0e5d749eb878aa25f1c1c897950a86931c1c1a4579d80820d42bcdc16b2e1d521e21b9486816312cc290811128ba53a4b1e80b0af33007c010813b27d15e462a885e0a8cb05bca3246538a1a1d0432946318af21a24318572d80920dcc03094750b715ae61e692c480c715f499c40298052018aaf1c4b3234914fe06d853eaa23163c0279510a77b163ca88538b8e0a09a298ec5570ded4b8678f8f150e263bb2918c16b00b548663da808ea3270bd4b684f9988ea11cc1624da782da3e626d2c8d50faa1cf423c9158998315dc1a093bd02e121464289424997f0bd4aab9192898312a437e84cb098250a265ec2ef22f132d60959197062e11fc40f882122de449c92e877c995b07e4a3d80c50481)) (q (ReplayFast.packedGroup 6 0x5ba24a8c9bb181e27b249fc4f307222134bb7877b10d611b4293493daeca2532471c8e313510cb61ae832c92474524ac3491f8c8a328a47dc01712f5238e00b897b0022008400f80190c16303c4c485590aa623ec4da89ad27fa199c1988011004201344d6864529ee143c9318991020e238c4b148fb91f6303c4da8c091306240e17c890891f748fc36648e381e23ada34ec50b280106161d1855d004226b4bf59587129a132c0fc895109b242dc0c245438e9a5f7c18481350aba008485b81f9030b09a416640178a865f8c48188fb0d3a248c481895b1312061447d869d002e23ec27b89890952256c207852710da449c471401789ee12a4207852710da0cc400b893f1279005e4f589ff0b52277400b891e927b43c44f148e3896613dc096814301d2238a481c989030a23ec4ad84f70952103c293886b22de275434e8169120612f4aaf801729aa419c066934b02120294ba8957d124d240e4eb8989055e061448188fb12b613dc254840f0a4e21ac8b789d50a4610ec287893d13b2277a49ec51f127927660c2890312b616ac34e963b02d23c524ebc185131223ec4ad840f02d23c324eac73d2651256e481804c91f72664481804d030a1a744c4895b11f525b607486af088923eea6797dd11f627fc0968503299e27fc0b68f010a0e36bc78889e292b706144ad94cf1359256e225855d0d3a152c0c294cf0dde255e35e816d1e3d25462818331066a449c8ad81452f721d7249fd15b224e13dc09687372816218c3ae83b51bf124f697597f492075f8c4818185280a24f44da80110042007c00c92ab2b5524f60b281849207240c4cc4923935a5f9c8788990923f2fdc878895086070c0ca684903830a24060b6848491d3281435e8a1e91c70cc423084650a1a1abc46389ac8aab1af434f41858a8606144c180110042007c00c85550c160044010801f003204b444784f710d621b483d9127028603a493290692b5604248ac45558aaa061245ec15f022224fa3cfc39113c91c4e0af811120cd111628190430fa2233c8c141858d3a1e7c4918185088a143438988bd141a276c25383310966240c23084f701d24a845d148bd8d3a260c3cf8923030a1114389850d066212cc94e91a50d5e238c45e88e90b562612474c71711cf0a944b148bd8022008400f8019117a468c447860a91c7248c4cc47138a1a28645058331096624048948460888b248c3cf844513de10ec2a18d3d0d3a58ec19888e313b2282c4fd89e709e20ce497790110e263f4a471c9230f3e11144f7843b0a861a74b1d8985066216ac808898706722642470d4bb269a3162222c79f0a861a74b1d89890ab2154c22289d513f616ac4708667127a2812470c983124606143cf85430a1e11144fb8d3713f6238429089d50b560abc1988011066a008400f80190ef21d049f488530252223c27b886d10e2449c452814511c64cca470c9f7055e247c178881b140a147cbfa4445930a248c4c1879f030a150c69e898911c2255c278840b0a4e21ac43888a5088a24048b795951312102c28782af06620cd42d588e307c2027c47348e38ab2007c301862d0cfe081c31d97ed12b511164c18923030a150c4c48957081634f4293886b22de565443b91f90a1e238c1578335088a008400f82f10c4e23a4483813b0516525a4abc92311fd23860c2892311c124fe185945e927b191481848e1933204b42878989081649c404396050c5a2532302c15f28bd16a620793df10de20e4436884109e2129c1ad83910672345c9a245438d3a26a20c2c9230d3a1e7cb1d8989065627a450d893f141a23844ed8d77143a27f420794b10e6e5d14436896d224e456c8c1875d0d8e1adc302895713ae16bc2d48679127a150c0c687db030a3cda4ebc331202e11348218902927f15742a589230d3a1e7c4f486ef2c7624fc4eb8a152ad627da49fc55d0a96248c4c4869d13061e7c4f48a1b0dde58ec198840f1c0627744ff85ab27be405c819886f089a2dc441c8eb509a63fec19882912af60aa40f5893e9c07262434e879f124627a450d840f1a7a13d4293886d22b6460c6fec6bd1321286e4ec8a191416286c4fd840b27be1af4875886c93d3013434e89891bfa28344ed8a1d081e52c439b84f510da456cacc875d13d2180c4ab850b013e58126fec69d1c065f9c096869d2c76262421d89ef1bfa408c4eb85ab13ba274439b937e9c071a74b1d8e030a1623fca6f89d30876408a701c69d2041248e34e879f2c76248c02682af0aba152ca2497dd0dde380c4d44f118e6e14541c894449c0726142d58e032ad62642701c2af289226b2491c69d0f3e380c50c8f112462248a701c69d1c0626a2788c51b2f49380e2ac879f0aa6199c34e963b1312380ca29864502d648c47888918a8a748c44934e038ab21e7c2a986670d3a58ec4c483312ff2277c2d5901702ce514ca568e02aff319140b38f1c8f3f5fcc3cf57f58e825e62bf9c4390a6d5ede3aa97c08f3f26144c1869d1312266425397f32fc604b4bfa89b5094e582c205886d135221bc41c85bb06b60cc43cf97f905de49844d68737118e489c87886af12c65edc4c857f9894e539c92b966b12c62644bfbc15f00c91e7e33489a90d9a129cb05886d224e13cc0968145233e00bc43b91f910de20e42dd886b20f6102c1ad82f105125a248ac83172cd6) (q (ReplayFast.packedGroup 6 0x834861498983a65a4a318c5f30c61261e3508af4930b13dca8b4973aade005a4b7c2171b3125ae28590988c934f7400b46478c8e19221dfd669077d259628a8ce292b712cc9dd4959827231421b3c52306cd255e27c92de82eb17b40ba4951813e407a4a2c4fb27b524f62538ba292370c0438384bf2eba199400b895f27a9246638485992a15241e2a285510e121714bcf86f6920b3bb477081d71c31240e77681c11d8d23ee27b936091e704bc27a8bbe91e315dca3f817091d300f41ab83d529264ee23f9c5ef0fe607c2473c571207122060e181c11c3d072e2858880839307240e5904d03b2075c71441cb8392389c7ab81db1ec907260e481cb0386071471c41cb839238b40e58f84839307040e481c71c61238e2a3931c91bf15c4a8448d79dbe235c33786731e1d235e76e866b1db522ce0278b89048d214e3f581a6909f2d4c5a586bd16a120c62a491948f3f13dc6c74007909e32cc09684f71316263c4298b2d05e2227418a879f10d621b483d912722b25c148cf81450212042c086806901d200bc00387c501ee0a949aa8cae8f3f13dc447852b195e20c43cf804c90a7213c45e8cb2909f13dc95392ab195e4ebc596484b902a449c8ad82b52b325f92418c40f082a327c92a8c928f9701a405490a68f3f26344c887072e1a22fc5ca8c330546466c18a470f995e489c6194543897e05849a5432b820e008c08988c286131f249424185831a078200bc309135a0cacbf18989002e0c242a1870f11f6260c9f580e9181226d43a683070f1a300c24d874d0256223c435884710da18ec32c804d081e061483488308e1f266419580172462150e00b97e306120cac4c485430e1e212c4d6812b02d21e7c388964112c6223c436912706624194913873124ba1f2c502479f8e22590428a8a15142e25ac28187312b1e1afc4fb911b1b5a5f9c462879f1079212ebb688fa8f9712cc710470f91f60bf617e89088a871574184854b06561c442a197dd0ddd150e198957113220c244d6895706550c2647d83090a86260c4a682d30e8e188c79394188a870c2447d87550a861b36be085092f09150e195801711f60c242a189990d9a253447d8309065626249fe82d70c46261ca3d929d1c3a021c4c8884f13091b364cc83310d9a25cc483906527d6281407497ac8d9b0bd43e586cd05b21c3a3e5c2f50c461c3e4a282a51d791b3617a88b30dfa12a43a380110042007c00c86cd0a1a258c15292572246214a366c6fd0eea1abc47387188a8723ec93d830991f6150cb0180170612016c19545438612005c1959713009a15642a98667061226242a197c5139d150e4c488fb061215642a9866705a63bdc4da4309802e0cac0b4830924622662184c04d061205a419588fb131226d44c1830720a218ec254840f04b621c4452886d10825abc49788f109ee25341838c030ab20084708905503f20b6464595a51e4e261ca99839125250c260b48017065612a44c489a1081e096c43596f91305005e366852106561c44088801728ba150c4cc40178d9a005c2a183090f96266200bc6cd0222150c29080170ab2152c4e184b92b82536419581110a4212e4ae087110aba154c38748499096235c98945438a861b32302c1110c09150e47d88490a8614841958711022212ccb1e484990925f7c39797e1135a26449f3832a9093150c195893d1092238c46f890491c7238c46f89fe91c7223c436915b0b76496447188e9060a42dc4ac48e98d7a3032471c965181a25ba46fc7311bfa4812424c55d0e22152c37788e902be3c7a2a1c543129920c64c3934513090ee61348b7a827b316442488410a020e4428a833910a223e409e83b88d0705bcb8743eb82de5162195c9a90656005c4c480110ab2008400f8553003225ecbcd95d907d626d4333864502d63c722dbc12b02a10cae195899888d713fcbda43eb981e26a2195c01712f648fc1954377880e13cc236847b0a4e4d34941432b91c6261c00b897b1352238c195804d07d61c1c4c484070d9a0cc4199913d2dee5ba431d89ad0c1a12fc9a2889f08d60ddc4e2446b8c1a101c44f867f072213cc295886d10820edc2b4942f006621ac423934706ba11aca3780a722b6449c34193450a2a09142db88850f6220b40468341025623e45fd925d0eb21ccc41843eb809a15642a98667136a262432285231312101c1988333113e3c7480d9029019610ec73984bb076a0dde5cc838a86570044010801f003256ac4c480171352238cbf789d311e62464481897b12b6260c4da88e313525fbc4c282f513125fbc4e9833106560d6c25394f110d621b4437916f02a6210441c83eb130e237c279891b08fe11e49698739135a53dc4c88339076e1ddc1bb491ba9e221ac83d80110042007c00c93b50c15240e481897a92335fbc4dc895b1232240c48d89d113be271427989bb0a55246e9a289511396271a48cd7ef123123cebf789d3002e262431d89b911e6246648d9345123123cebf788f313a218ec4e9801712a2272c48189c6939753c44ddd19310d523cebf789d31312240c31d93452fde26ec22588f32fd22714604865913bd23ce9a288f2937718ecbf786691376272c423886b2c164f7c25391a8939718ecbf7866918b246a432c916b13bd26ee4e289cb18b24d349ef49b9937626e44eac4a718b2211c4f0495b8e0e) (ReplayFast.packedGroup 6 0x1d3463043038606217e3a68c28860722b43c385030e921d043a684eb0e5e135c42f83031e02337c59e86bf02561d6c46687cf10b2496466b920f0e1d217e3a68d3718dd1e1e3a68a791b1e299467188ad0f0e217c6bb47878f0e363c4c783269b334d24293498f94ca338c456898f1aef2a24a238a84931f1d243a084d7224a559c2bd86f71aee3664476898e9b330c046c74ce399c6363e0de8a7a9a6f1afcb4d4d17ad6e2324348498f8e925d74ab3898f0bf522b63a08a8b09d622b41818d36915b1d0445681bd19061d0426b8f01197122b63a088ad166923262be857b234922b646488ad1a6e0c04bae87411a2e449c43697070952330a68bd75d0e921d0426b8d169a7b21acb834d178256307c94280e90e1e32c2464cd370e921d0427584d70a3e345c8929567131e164c37b8d3d1aee26ac4644d77866255fc08c94009a7b1e1c1934d178f0e34dc27594d11a2e22b43a4874109ae32e427b8b35198604ac254921d196247843874d37837a1d046414d17837a1d046418ce389ae3c02660c659009922b63a08c3a837b1d040de88ad1875328e08080fb02b922b645e88ac97c3058ca864a0d9b7a542a456c74d037a1f1c3a0830f05ce1cbc5f08fff141a338465185030256257c61a8963115a01348978cc099c3135c9334a0d837a2c3a456ca0d0a5621b48ad88ad1f29330661c9205111e4c7c268c4d110d9328e0de8a64941b19b433a922b0eb91f1e86f96831621036e06d802f0f8e556a268c4b311b906f63a0874d061e0b9c50684d103793146339804c98371c1c25b81870af61caa5ccc2731d61134638387490e9a138c28f84bf04ce134408c97272a1655fca19857b237205e48c744d18e9a1d2413387070e961d0426b91252a1615ecb92833116f605e466041bd973213440de87410e9a0c3c1738a891f9e1d04397850318361d6c46687cf18a21bcc8004c518e921d043a684d70e1e03a48218c6e98371d34140827518de1e1682194032ed51c3e25990f489a30bbc0de87410e9213ac39784d70f0a134460d870f24f2289459986bf240a563c2228b2f165a03a425c90f48e1f306c0de82ef09a21e14397816b19463144670870f01e21112387c70f1955338635f86c9195d328e3a0874d061e0b9c0de874909d6135c22584b32042328c87a80fb0202046467182a50d7e3382671c15d1665338671b8fcd220e1bc4aea857b1f923cf47e5837303aa26ea628ca85116e2a0a60dcc1b097e1c1c3a487410e5646143934c1b8e821d3418782e70e92099c3c28c51183533066de90aa98370bbc2588ca309ae46941988c1b0b1650aa628c78505de328c62893fb1225328e302890e98a31b8460dc2ef0e92462cbae41578222058c0ab4895846e3d9a268c78505de1d3459184eb09a11e163a682f114f204ac4bb897b05de06f43a4874109ae1e1463197db18d212cc60d8c6b112a43d48d9918d2eb9225609585030e9a0bc44bb897b05de1cbc07481430fa2233c44a8da919cd2376281872f09ae449c8ad88dd0285306e281872f09ae129cb46886d224e456c60f88dd91ba1d6a3c2c74d05e225dc4bd82ef0e921cbc26b878518d622dc9138c6919ce1c1c99a8ba3a3161e3a3c2c4d723f906f63a0874d0f0a06f4afa8ba28f0b1d243a68266837b306c25f87070e8206f439589ab173a1d243a58741135a36f20decc1b097e1c1c3a68741061e0b9c3a484eb09ce138c26b81b705463ba47e3950b2e4e15ec37b97d91f6a3cf408c8e370f0a06f48368f60984b42ac2c49724983b00fcba04c1b8e82330c5ccc7410e9a0c3c1738b9897c31e1c7f74ba38e822e8c59a4bbf8b0a41ba5d1c15f14192e661528fce941b1d343a08a6e84d7112413542e5861e5f043aa816b19c205ac50686af2f820b945fc8a5522862f948df8b0285cb0b94a7d97c10a0613fc52c42e5af825e6c50686af230623141729557143f4ebc58142e5af82460c4668859055e1d54a7d863502d65ec41878c13184a18344ee8ffd183a01941724a19825a3c42506ca19143e2dfcbe08755061e28340b594fb2f3655c483e810302025ec402692c505da16bc7794b7185ea2bd6aa992d2943f2dfc62e8a0daf821d545f7816b29f65e6cbd88beb0c6a01342d7860d08260ce47878f0b141a3c1250cca19143b05ac08e4a1981d229549d7818726d25f045818a192f82140c09581430f921f444678bf9009a52acb688a1b8cde271250ccbf92db22c0a50bc31522ca4e644134a0d8afa4382505c66f0bd20ed43084a0585aa2f9a4ffd2750045273e3ed83e303dd1fde3fb81ee91274244047485390a61fd2241c48f09065e32419c3b5139d16d64198893111253fc2da49fd80c227de3d592bc93df19d412549ed8af21a3c2ef49eb8d921afc60d49e997c21af45ed49e7809201824f2c0392e7927863b389e093c70aa457549e18b025c524efc997258d2776251920293b712f48ae41759ee23f5c7f081751cd10ebe73283af1ccd21d67538f451d2e09fc75743af875e398a3f4c1a70fd221d24ecc34f274e5e224ebd1712629274e35e967e914f0bd445349d189365d4a23bc74d23e90fa623b83e8939f00b4ba5481b85e2206a4e5c4a9241523c601b88f0938f009caa049c58a0657ea033c4f900cd193e3a5864e937700dc66049b982d203324d0c56f2ead263e38397769317)))) (q (q (ReplayFast.packedGroup 6 0x2f5c5ecd1a11cc52f5e16f8bdd17b22f6c9b58bd69cc7398c7dc8f3b04fe3f12861cd8b047540e62a497909ef741345bf40cf82d251f47bd809f23da10dc9be85d72072033a7bdc4371ec605a40078f7a97332e647de4fe59e3e0a0c7494e639cc63d0413c8fe4a17f005c7f6851d017e5e62854c04b0b1e51da853d09f2a31074e0e98f4f1c46076c79b50998dea3c942b050958e8e0b2a83ec02d2e593fb619a8feca0df135426c8084a0c7077c82fc5992d8941360e98f411e6e075c71141d383a638ec0e68e3283a7074c9df50398b325b1406a43f986660cd41fc801697bb0b745ee503384ba4322810c6550b7e1a5a80fd01b0ac1277627c89dca03714343a186d50ee13fb61998fed002d405e37a876e9d8f196c00b87de980b188ca4f45158a2a595a5f1c0d104621a525eac4371d2902d622180b4819f2dfc7708ec7019e07146028f14819f033c7704a5397ba2f8c5298bd525562c027f6c42707f53dee21b926a9d7312fc792912b2b5e5c9a751c0150012041a750c4b31b3d3a7e75c88e48337066cba643bb88260ce41dd4e9b886e56ca6cfc50d257250dcbeb4d57a6d21d9c7e44a0d9aae283474d431d85be3fb474f831d299e05845fc8d9f16053a7e16982df17c93a56a1985e084ef3a5474f8ea104ee3dea74fc27d04e23a7a74acf311d463a5275cc00b29893aae75c8eab04fe0a0474d4eab9d560a0c7a050118afe42fa7f6c2df14a93f2636786db0baa5c727ddc6610e1a5ba27dac0e92bed3d0e3a3850f26dd3ab67e38f431f6a09fc13e8fed21de3ab27dacfc71e8609c47dd4f85825a4b9a7b2c17717393d86286904e9eab534426c8be09e8b1c1c181878a9e7b044c8344b718e8e0b5c5e446ad84be1ab24e2c50b09624692239c2f525a61c0438184730e62145c281812b22862dc49d087d522b61e6c4e285eb0ada0eb48544b7182562dc2787d13501d24ffc821417782ee2baa76ec4f52b3210549c141778eaa052c0bb8a3d172e2e6c5c5850302563b7439b8c5310d621b440a912722b6502c3ae8f0f171a0bc4ac282b5075a5f92787cb7f1e0b05a4ab44edf8a1648ba0bbc177147a2e5c5c592a9173e1c1c76f92a9173e44445ca97290d5e449277bc2db2bb93bce3838edf86064f1a0bbcef31dbe1c4451e8b97125e24ac5c58b8d0a0604ac39b82f127a22e7c71488bf009a46b483d88152b0a053cbb582b500e2042c0bb4ef397063b7e1378a3d172e2e2c5c6850302562cf400393d1173e0c0c76f4ee9a12657b276fc70726ba199400b892b231a5c9a76ec7111dbe3b745cb4edf97062e745c58a3d15d6140c90b88cd10b249645ca85051e024c845c64edd97362e0c5ce84a90d7e57b45c54ebd897a490275bc1692e7e07842bf81e89d6b099cb9c86a92e4d3abe3a682cc9d4f0c5c40f88271d2f45bc8d197c699cf339c5994e73996e2a246578e6789ee3996950903e9cc709c413a8f54863b0c747904e39983e4fac8939155195d38c651e82a9151138b6286964a9c5304bc17896da9c4f123483591c89c3f36f43924e1d8a064b42701c0f1250a37f683194249bf312fc5ef4daf851a57f2404c66b2a851ef62b78033067d05de156880f07c6201c0bb45418f7a1eec404909502ef05dc2a081f29b5b15ac0ea90389b531b3c3564d8f8a1e0f7a2d1c0270b4535de25883549a6f142c9124ce389760e1a66fc01728c2199a612d52b17475034125499b89ee5d5409f491b884a4bd248bc7490e9647fc5d14915825a140cb2492c2915b21d4b18942a85633fbc1588fbc90bf05ec0be823c8f0f1f24237899a89a3021c98d4037806e4b32181c787115a0c0c0de8915122e1344096872f244e2cf448d95e5134a217c657491babca26a2268c8ad0f0e0c0c0de8915122e57940968c39118e314c26895e8922f135c0de8f01122e30d242fc4b310bd245e0de89152bca135c7808787060632dc48b8cab09ae3c044cc84b309ae3c044ca885e922f04b4a364915837a245c48a84d71e0226544cc8348922b22b43c38303037a246c48b84d71e021d243a08c25122a1c3a612ccab01e22feebbc8cb6922f22b43c38303037a245c48d4a0d9e8209cc79d491782d204b428187490e9a013448b91250d5e3bb49618267119a3b9c3e782730285245e0968b3d0e5e489c4d28caf0966245c20b8415191a011464c498f882a417cacc491b837a135c7808c35037a05a4506804d037a246c3a6874904ce1e1c4568303025a1d043978d671df60bac61c820f1dc2481478d95e90cf6263a506c3010379263e2598916922b140c07490430fa2233c48a49178a0614ac46e886c922b485c65b41bd99c2245c4c784bf0e0e1d043a682e70f0e22b4181812d037a1d243a584d712fe31f44c18b3d18f624542b08c25210a28345c6925112322fec8a04c258e0e165c1b0872318ea1abc25395ec97f758d46124b3d89422fea4c7c787115a0c0c0de8c2b0a061d243a084d71902485cac788cd0f9e410c074870f18f5245e0de8c2a922b12c44c7485f8e96135c18086591a2e523a181c85f122e135c78083030f0e245409588ad0e9a2cf44e093f9137a12c446e87d510da5a3423792cf029d2cf61818707167a4f6400b4b3d86920c0a4c7c8c90dc21c8a48ac1bd122a263a48bc1bd131d245618191bb06061d3448b891506910c0e0de8303131f) (q (ReplayFast.packedGroup 6 0x212e39b812d062e207c425882087e7303c61089c1142a0bbc92683f2942b1284b83886d224e307c074886b20f612fcbca44d389a602b24e0c24513822e5c4e1d35f0cca005c9268235097e1c1c39381e102f25ac24e0cc21181e09141f989c115fa32e24e0c12b097e1c1c27e87270e561abc37186d31386270446288cd20f61f3c9da814314230424bc649c38e0e284450a918b0f122f1c3a58dbc9383303cb48875b1382270c3978b72984322f425f870719b230848bf935f0cca005c39386af2d62226c078890a9843303c45e8c2119a9336645e8b2e95fb30d4bba8c6a92f305dc5e3497582ee2bf21f9c8bd07e61f1c66a82f127f231aa1f9c2ef048a1c1c27e8c21025654bc1788c6b18e225e44bd8be512ea25dc0c284a10a5206340d8886b10da07ac42391270bb2173c60f814518c646e407580ef0f2218ec33283f318cd308612288bd09fa2c8c5978b3516062bac76e84a10a520634594886d10de07ac92a912722b620e42d385d91656467cb488b27081e0d6c61043f3907e0d6c20687cb07e5335e65c93f9187533565978cd1961e2cd462cc0f129013066316924897ff0b545eb47858f92449c3e888151042233cbb58315062e2ffc8c1444585e204ac0a184450f0a1f24893907b1042456418a831702162ffe122909296e7462c9ae491b8cca246c273935c96775dacbb49042940718943494a018fe23e2a268c4d1009927ee0c6816b143a4f2489880f92cc1134665784d1067648c425c923d165927e625c934a89a3134419d90c9137926fe0fc95b505aa4552268c99f09a2140419d89bf284226f465586c31f8a5a2c4c689912b6a0b5c5ca8bef03f245524dfc9bd1956300c244849b202112168228484937b31a486f8caa933f0cec63d48e1a24e211640b90ea87370e6c300433b86762a0a169c2d327c118e625e9672890b3a74827433b9ea20cea238c11302490cee0b2833a87df03fcba6433b98d20cec48083ef224632aa1f7c33b02d21214a0290f91add0ef617f8f54867705946348b2d077a0cec95594cf19550ef60268c69165a0cec0b48fb519260ef4a2c83ef25f210946588c87225a327a1f7cc93195e578446a915b2b3232c21ded2ab19550cee8c28cb107de05b459d8fb519260cec4de89bf19b233741a48f010602336c26b878d077a18ec66a95a328b2334221fc4d7077b0c04910433b82da3ed4a2c804d2e3e324cacc88cd108a2314423860d0a0211c45b98a011406358c6a183911e22102462c92ff077a0cec21f84410c7e190c05380a901164b1a238c16d2ac90fbe65881691f6a0fbc9798c9318d214042388d6b13f227ec6ba8349060235c44638c19133e1d5a238c47106021994bae9599119a468c655898f2b7a12a46a044719ade350cb55959887df324c1f78d5d1abe335476e8d6087df32c400b8b3b19260fbc23889bd19ba0d240078bfe88e3463c0b48501061e18e41c8860d2b323c4446288cd08e24b5a31cd2331ad50fbe649918f002e05a459d843b07de26f466b8cd919ba3344253860d0692238476c8f0b2c3619cc78443ef9926463c280873707de35ac69f84a71b56218a1f7c3910c1a566478888c508e237a46fd88470c725ad41f7518f880e10246b55185aafa32ca8b8c70722bb53d46f34b3b825604b459d5155831a4f24b5e514989aa139c3b851358e4a1c1437b51298b261caa7dad7a7074613462688caa9e0f3f3c7588b99050242248004d9989ea1cdc6cc44d1852a2a0a1ecc60309a1035e218809f02be035a14ac3d9052a437a40cc7c9224e41ec4368f06852b0f6489484f7052a55f489a914910322fbc16d8caf111e21b47da8cb0a293468c4478cae852b3bcc89281691df60a54ba65135995e223c98f9134a2830c0c92f513590da456c9618cb0a2530f640b290f8a2474aac59650e1850e0a7a405d21910153ed68ad91270e6e410c3ad8fb5025a438415b50f9965a4aac65950f590d621b440a912721d7456c06d50e183da3d6286fc00718f50f6654183d918d14336181935c873310c49514097812e0e6409c80b319fd0f661ec90c9a47e2cb2824c2a506353d0e16c8f429f7315fc2c4872887b3324c7a88c7b1f720f643618c030912126c6579011af1a4faa7e2d6f3195e495c6194fb987b2303c361ccb3181232c21eccc8b17dd0276310850f08621b0c04e83d892a3562c85589509ef7100400b4f59a24e456c0a2875d010e58027a8c1692e9e2fba79dd7cd11990fc620783f09d6f21b4b834e9da0ea087273cc7070f212f7604f947a97b7025c94b4bd7813e3714a8d947a93d70f3411244c983f2027cb1344c78992131a06dc12d2ed6140c96190432816496c06d48d191a2410a4f4c22504365adcb0e44c7898e47da4adc17d02fe43323b2c03b2e81183e4f589e8845b3d6474e41a387660eba0cdc4d90595033ebd1816905be5d34067843126fa188434a9011064e183c7bd40cfae9a0b7c0678755034608b40b4832703465d3416f901103361a44307c2351d6d08b60b48327061e19a47bd81b71d6e07ac2e591910c1e3d2c7a88f371c4615bc128802d10021ffc3d4887900ba41240248f2d045a39e2307c60f04a2200484181711ca2237c80c460f9f5e38cc2b888df0c1e1f947d887a1045641247b641a385a61d9430982df21f2033c4ad816923da5d340d180e9299e) (ReplayFast.packedGroup 6 0x19141229762889b32ec2f8903f10da449c36f95b505ae112c5fc8c8b03f21a6c59b8b9f193a307c122841501d23e4c7c682a1089a108c500469b970e32d40748c1f124d17c625086df2b6a0b5c1578755087a005c5fc8c8b03f232d459b8ca9173e3274095840f048a218c9388f6b1f2617c434d873f01121fda65ac93b22a904f6322813c96e70b840cb82a096df0b846fb4b198a1e46ba50ecb191629286e16c8ed69433415458149fb85e627ea468c8d5224e23424fdd1432efa286445848078e621f243e88806868b3b641ee83df068a4c924b9c2f501e232d2425d27305311b2e16a818d2829154e81f886d0b76128444d86cb08a1107e09a8305282d030e061931084b306f412c8553109605ac4b9830f275e0c34a9d8cc713f62cd420f804c93f705ac1878eef05ce0ba449d89fa909728740de82590aa62dbc17993af02d625cc187830d1dde0b9c174804d05e6212c1228a1b15d624ec5b94b6fa75e05ac4b9830f061a54ec77782e705d225dc5b94a1d837a09642a993af18e601340de84fd166e11143c2c0e91439154e12c85530f0a4ebc4bacc7110232cd49558cb88f0b154c12c93af009a1e14179884b048a286c26981bd061e0c344ba8cd51fde0ba47278fd1031a3d24015881103051e165918c0918d5154e0de84bf04b213f42a98ceb1afe40fc9d7886b10da2df483d912722b228448cf4553837a096463993af009a06f427e8b372eea0bc422280ef01d61e14a038cbb094240fc4c7855310d9286e179873109fa450cbbe8445143351440759092938328646544807a2de233c50d877e8eaf1c9c86b872a8d6f1efc05544d389fa1b24b8493ec85cb508c229425984b206f42698973198e53ec64d804d02d646f459a812b05ca30ec9428e030f92323cb7c92f3194d0b968de8b35135601340b582e5083f2e7412282f50256270465a42e5937e0b9212cc4d3037a46f412c80f10d92560470e846d0946208446a841f0e62450c3bd804d164e191435a8b2b25ca2baa20fc6c929f62cdc0959285009a32743e888cf2b8d096626982af09fa1d5c0b5841f05ea450cbbe96d92742013435b8245055a0b9440781f907c6201c43d82591d9a3b3c15c8eca883f01340b594fb237a13f42258b292f6a2cac212853509aa107c593979d1e051d5e26981bd009a30f4a7d8c9d0c1a1d5c16a82e48eaf26c40b594fb12e63bd431a89fb0eae3b5a269c1bd09a609bc5b793f919ae32ec364914296df09bc91f8cd489a7134c5b78d49987a30d45ebcc0919ad2dbe02684d309fa2dbc17a8bd70942302495b89ab135a09145fb89bf17392f5e65c899513325b641228b97137e2fc25b7c9b513622fe416a89bf1f2a1d5e1228b9e89a748fc0268b0f09fa2cbc59a8913166e243c81f886d22b657ec606860d0d5e2c0c594972705aa1c243828bd6837b3ed4bf98f55037a134c86f8fb508960c3ca7d816b1b461bcc1738ef90d922dbc3ab8d5b025a380c6a484351de210246e98d68a1bf3d547da816b1b4653ecbf98b8109a606f486f812b250a1f444678cc328ce0134ae38c98a1bf112c26981bd1f6a05ac6d186f3163a3c7a864c2d928a93ed67aa8fb5037a22f4808d3f916653f162878c1905c61dc27dac1bd196d3e2e2eb969c9eab06f42698c389ea3057c537480ba8ce30e48b68cb68843195c21045538e6e04ac28c84fd087a205c8ad879b2ed6460c036880b2ab5134e269855302d6368a785c2e12f8136ae17094788aa736ac0de8f0b1986134c2a98f2fafe601322a9c1bd18de134c9d28ce70cd2269425a8f09109512d64fd818d0a96154c25a85db03d53c2e6d584d3037a0b541838d732bf201344d4816b13f63b5c784c24517353b66315951a9703058c5c04e9d970e5e3c739c48921ed37a636b95909ad75934bc544d389fa06f445e8dab196e1284294886f107221b4893886b20f609bc2258dc519ce4adc8bc89a7134635ac6378b3301d203ac077940722b25c146f48109021a01a40ec81d720d21e5464687bb09a537163a683071f760b54b2e81f92bf2097c1648129028a021c6e2821b184206346fdd6c72be137a60de84fd0256307c9da85b7028a03ac07789a713460ab4086914e9b5706f45fa4d759fde0c447e74d7181fe048a6b7c583071135ae7398c6e9ac74114b5f4d61a51e18648ff4d5f89aa1802189c30b048106f618997f30379336e1518aea837b0c4c1878cdb037935767938562963713f498c845501e22c6a6a1c21d0eca08826a0c015021e4eca69fc21d2c86088266dd17f0e0e5c9c3578c0f0c9222fc4ca89772e5226aa0dec1bd25590c4e189913b19b51e1e095878699b70c4c60dcc0f183633660b58a6e8f0f4a143c388b89843199400b918a98371c1c25f872b1836061c0b5926728b2135c89985df023a049414b8f2f03c12f1e8dc935c95fb180c87049f18d5e1ca24e1c0e926a927068cb80e902124602189c31300991e2e2078b2a87e704ac27e81432d9a44e2189c4fd07e60c4c250852910da21dc438915b23f222943c5919d1e891e2e25f87071bf21c9c39586af0dc6169c18b82ef0f1e1e2c31d86650cc21974397868519be1d6c20789f0862722f44e08f4505de303c66c812b186a2bf49428cb9224e270c4108313172d27063838df9181e2cbc4e08cb896e75bec8259131022659824e0cc6b05e2))) (q (ReplayFast.packedGroup 6 0x4fe461446cd899a0bd4095830f186a4a143e4907b102a45bc1868c6b276a16dc39e847f014a0ad43c181ed0c760902293c071037a02bc9d7832f099a149c03882f514291906084886d224e12fcbc68c1e8a4f149c26682f5186a1e1c35786408d8f188cb8d4611897e43dc9b64527899a2f5c17a8d4909a632e2266c6112a7613342938b2f0d8e45e2308c611099a2cd45978747036e112c187903f10da16ec24f862319160b648648d5d0d5e1b6c367914d163603c44868a1d0ba65c72363c2a3161d1a6e21b97108c231334293cb3515d64da4357936d093612fc2ea94b703d6048c0749439229a188c4908fc8899b1d5466a432f815e5e6c2938071275e02bc18784cd0c220cbc42d8974865f01c40578669065d184626693af0a4e01c405781b726ea25d40388c090e6227ec63544cda75e149c1878071015e184426688111681184603893af037a149ca9d84bf015e1cc427e844b16462cbc250903f22c221f48f4886b10da21bc35786fb102a456c41c91d116062cec36687f12b15149e057979b00e202bc9d785268bd702e4a4695b9032e5052293c52705ea19a41978a1517ba32e2197c2f50256145c27e843d1812450c39886c72742264c4cb847311aa236c893915b0f361f5c0a195fb00da17ac2db80ef01d60eb430887cb065e2232293c4bf1e4a2f7427e873f0d36244c4878b35207e149c436915b181a57ec35786030e4a5c9c2e4870523921f7c83896a28e7f2f7459a8b2f094245848f486af2ae5149e27e8b2f207e21bc41c886d22b62f7425f8527166a1b362508c0d23d22ca435786fb08f645cc3948b270b4e184e208928a8a4f0bbc489890f166a57ec3018b0305aa07e49c9825f2d9e08740cc87df195902768b08b3480e34ebc05781bd00e20274bf897a9166e04ac5e0409d8a4e2dcc65d84a1166e04ac639809d187a532c64e86af1c061c942e98c90813b12fc218809d0ba64e3c8b9409d88960c3c309809d0e3e4df204ecfc50e4a139c04e4613a7fa12fc22597272a161abc36d86cf013a532c1cb8971213101c6057830f099a02bcbcd81bd015e4ebc30985272a7632ec09584fd207e21ac4368c73198e26cc4d7907b102a5614893915b0e6e4564b8282b500e2410c3ae810d021654ac077879c8c274ebc0de8b368a4f28443aa86cd142232ec293812b09422f743a384bf187a22e44da89b10d5e3ae48eb8613040a19446af452794222f743a38925124e2c8475c80f10c262d9c2878527249e0e5c20186af07be1cfca184b6781e22d9c9b58b61086e3d8a5eec7470dbe37e495282d724c617248a5876f09b2184c347856307f247225b9ccbb16e62df462c8b2094232cdc0958a1116e65fc4bd48bc1993a32447018c3c96e7331c65d8c591a912846bcd8a10943f4724a8a4a11998e2cdc09584bf09fa112c65d84a12d1a21ac436907b224e307c0748a112f26053a508c12b2d1a21b48938145010e26c44da84bf05de2fe416a81f92726088410d825f2dfe280492595e694031c2438295e692e718945ee48d9a91a27fa34dc2f5165d149e25084fd0a4e4b2496d886d0d5e0cdc893869a91830a8c5cf4863972e0a8c61a485b9152127a409c12d102e598c7ac45b98b7251d400047fb8e625c2a3fbc0f11bfa04fa3dfc2c722120b3234dc50f0c421a6c927473f90b6021cb98469b89ce2f041f04641a1922fc22a9c30f099b1b7c4549369093d11360fc82d5032e08721aec0f11cc90a2e287938c815f02bc0264259825a4a12057c25922760964057828b037a11349d7903f10da449c1ae8c73025a4a1461e435d86ba4fe42a9444da75e13f46358cbb06ba555c61a87c901e2467a145c25904de02bc0de828b089a154c266463d81fe2dca2a9d03f10da449c435907b094213f409582f52df2054c0a292b722f24ed40348245021a0ab405687bf102513369d7903f10da449c25086df09fa54ec95b8245143e13340748b8715d513368cf8b22889b0a2c81f886d224e21ac83d844d183e03a425f95d12f2911369d78b3685170c3c27e828b199a1b7c65d8c6b1b4a1cf48939451233e094c07494c117e10a2e9d78b2e815f096491f80af097e1d540de84fd05160d7409582f5089a12848b593f9256e45f431e86410cea25744b087390aa628449ac444d825630d44b99285048a1f245cb8bf12df2322c6508c9525ca380c644435d89fa2cbc250903f10da21dc89385bb23f22c3c07892850d6a226c92e813f08a2133457586af010e0cdc46c91eb16562c9c58c936b16510a2e59b8c3d27f232ea057c259247e06f422685f10dbe56d416b828b055e12fc27e835d01821a6c0fc873f094240fc435886d20f6449c057812b22d60bd460f81450c764adc9da80e9010e5d8462d823f048a04245c3971b125e168482240af81820f944898cb515d609147b58e8100de506c3fd80ae8e7f07e41ae80c107ca0b5c597812b2caa26544cc89bf172e0914bb191971ed63a0408694cc8d3706f422684bf17e240fc435886d20f6449c58182f5183e28449da45f18e8e1c1412f8da886bb56d416b82af09fa005c2f884a1207e21ac4388847114a1a6c64581f9196a0d7417a96f9256e09145c9435d965624445758b29081e1914122893f2506567c7b58f930e720d742b688c08d372c0cb7c8bec8be3005cada8bf103f232d45978ca1172e) (q (ReplayFast.packedGroup 6 0x2cfc09382810efe013427b88d908e6190461d8cc7173a229c35a46419276331c17a8641191e01149e285d9289519062538417127a190447d4473896230243c38813187a26c464e8b9f008a1ad42398c909027302449d89b5193a25ac2858045012e204c36889070ac20e5c4508bf88eff013459f83030e0e25d43618127050204ac27b84b11e8a1e2460782ef0cca227418b8017048a48e47b2893b23191b36084935485030a040268b3511b213dc258878716521dfc5878aeb0d6a209c8d1852b127a103c36691cf164d236618782e7061a54ec7f7477f927612c43c38b29008a23643bf478789ee1e1a46cc0c1083a0e5446c833307f51dfe27b84b1002e2364698852b10da449c420915b0efe2ca246cc93b061e25ac285809710261abc36889070ac20e5c45082ed1f9e3e5418891611619228604b893b1db2027cb4c83e1031e161c9aa93812c71204e49d84b10e4e46d424b80fb02022362140c04d05022cd20e5c10103951e8e1619469059111ce8ba893c85030a0427b830f181e0b9c2398f650d6a209c8d1852b127a105420786cd24aa374c5ab46cd96b22ca448e804488e70c0c49d84730da21b84610935c88e712c4590847324aa2ca2239c44309621c1c49d90e929c61ca42e284730a3e005c6a08265236e50ac6de81df0d9a56fc59d84648d9b040481e948d03fa08fa239c51f0cca30846a08265236d111649d801708860404a46844521660784a5c823a888b0c3c08c8113019a5b3cadc82ec8503242c38384f7061e0a04b7482e716221f1c39b8edd162a01145808b13102621b449e42819216243427b84b10c7619948c68b171642103c58a852b008a46d4435886d162603a442391271245049e59f8975024e2cbc1408c5508e635e2140c975167e049c597812b2caa32e42818c3519765df48a196d90502201c0a14127809a25d43618b3f165e049c59f8cb90a0631ac22280e9197231ac39b82f10a060c3c173935517e2042440987d522b1049e65c87072dd2199400b812b0962140c61a8995194246340938b970d6a2084893884122b6050c07495bf0d9a3252093c7072dd2199400b8995231a328431d8fbb060e147c258844321d21ca46a08c890b4e10341ad87a320ba32545f88097024e07e4011948d02b11b3620486cc8f4719fc3d188a109964712503c1df047511ce5038a0908e635ea590c4f716412d0636886e114392cfe36189c18dca270259dd0e9211e0782590c4150a5621b4893884122b61b324e0d25113812c6eac88a1d98425ba250dcc1f222e449c2378eb688e7140c095977d228611cc14091d2942b0d7c67146c392ea01c418789bd181e32ac3618b2c9423058c8b349fb82fe4e4c4a4415d826a0c140ae49f989621c8a4e0c10326a9269e8db8c2082bb36040ae479d880e1e74a3849a38a165c0a4bac80f096e059c9a5480f80e2203c4b8c11102be230a43ec2f309ee1cf443e919e924f057c77d49218e6213dc17988f9a1ea21f4be3884511a922e621b8c6290b7136409496e290a31cf464a93310a021ca495a919e9097032434948118bb242ca407c30f247e26f20aac15f02a9202e2808c73138201323f8c4432d6e428a3ced34d0a55039e07d80e68f27070c7b34787882a14ac43691271082456c3bfd5c70d5e1b3630686cd0eb91df61fd80168d9b470492e83371c4114c63f3896d2361134e0bd817d04750e1625886dd24710d362158384865f1274156c05903c106f6038830f1379054e14a8caa824f0d348c689c481a70c347f740afa2de4b4a038c0d3024e05ac25c927f015e054c17a81bd015e01c42698cc2837b01c461c4153824e05ac25c927f02a63364093413d8c8a2142069c13d024e05aca7d80af05ea04ac0a5851700e206f427e830f01a60c34156843923ce3bfc6378c9919861cf46d293a1074e23e2156c071015e034c1568c6f0d9a32fa069c12702d656d4197843923ce02bc03884fd1352330c4d293a1010e2fd406984b585aa17aa1aec01729190cbe093816b055a02bc03886cd2db2330c50d8bf4855b049c038893b096a2fd209ec153024e12e4038816b055a04f421c91e70a624a7c5bc413d855a049c0b594fb097202bc038832f167e2d945ba8b790e7a14248fe853116be100c212813d16d50cbe9d28126855b049c0b584b9015e01c427e82ad087214c426c815516650ab60b589f929f62d945ba97b52e3e2daa0a9c12700e246f4599412786ba054c038877f024e31ba0a9c32f06ba01c40a9877f055a30fa093c73d05e603c427e919f0f9220540939127104245bc3be831508da09d4a65435d80e2054c3bf81bd09fa35f462f835d19d11dfe0a9832f0efe01c48088c388eff1dfc0388783aeca2fd23bfc15300e2202a380c4d923951b36784804c8a4f0bd459944cd90960a6a156d03f10da449c435916f102a13f4096873d05e6501c15a82b3233e1df43bf806b0bde07cc07587012a8d054e266832f015e40fc437883910da449c435907b094209bc03884fd08962ccc4d389a31c7204ac17a8153276a03a407780eb028a4adc8bc80690212043483487930f2a323440787bb055a02b40eb81d90f96101cb9744cd865e40fc436912709fa48fc266919f01d2455a266c07118dd0cbe0388cb6815f06f46628071815e5e6c1978071275e02bc0de84fd099a149c36693d10e7f) (ReplayFast.packedGroup 6 0x12cc18786b905ce22f4673813f0dda142c3bd87e7236a11849d58ffb1f2a19f433c8ff907963ff23bdc0e90d87286c59946b980e2027426881030c2222f4673813f18de330c76e90f5193224f43f38c8c8d37245c900461180e2027426886c30d361434259861108c20cc418386b920ed184607d8101060e14343a6851f08861ae430881f905b249b43d189592b4a3a642a4855d2bc63d0c011967d23211b0e0268071013a1344259869b027e1bb42858c030d861c2c38746ed813a330c3c38c988d870c1c828866501d25dcc09f809d09ee2ccc6528c1f081e5d5235cc09d13491a6e09f830718064144026870b00e202742688103253a12cc04e89a5198630843c386ed236a3262343c09d1665184604e8bf48b4b02746624553813a31ba09fccb7013b0274bcd813e88f3140c7c2413f813a2fcc09f44459f2e2aec806413f813a44ec09f425585c23fba09fc09d12ea01c45968c1b2de604ac658804d1966140cb6c88070f0a050a04ec975013a04fc12a91e501d2111423c83850b4a26c42394479921e11cea7b833126e511168f280e90dba4a749b4838510c62cbcb2a84791975095604e813f12ea01c42a98cab09ee2cb495796f3186609544538a1b062a03a41518611172909569578cb2840b0b640fc8d3e827f25d404e8071040a111409f825523ca03a423985a585ea286a239c4f7070a4794074804d187a307c893882110da1ad4295893d173e103c64892e5195109561c291e501d2095459b887d16450956026874723ca53dc020833101d21b7428684b1121e2c0c7a182d903f22ca43ba84152d6e18649dc899b2392021c8749749282904fe1c291e501d22cbcb2a94f700820cc436e84b1061e32ec07d804d08e60c3423c88631276264c4cb8c3517e231aca4695570e7a514442887c904aa09d41d19119027e3a247268ca1004e1f2a239c385197659548f280e908e6218c23cc12b2ef63002239c38519764794a7b804101d21b7425884730a022fc47a18c9488e704ac0a18bf10f923d0c16c81f92df24cc442b9241194111162228cab09ee0a5459696f3009a1054295886b10da41ec8b79127276a32cc084847913864972222c30f181e26f2102d29d22fe111436f8205165a0134b7984f7052a0c3c20a852b0f3e127c43580a50c7a41ec9da89bd132226345ca8cb3021a56d412296d12df218ec64f81f9292a11cca668ec888e7032c211971b0d0e321a102c44522fe2cb402696f309ee0a5418784150a5621ac4de8991131a32cc5f785f12da25be431d8205193d111694e8caa840b358c38481b10b8a16920cdd12722b63c4c3ad41278d5e429204ec09d12ea1b0c0938b3f040a066c24d904a833711cc0cd844508e6066c65d84b10886331c4d889b5173e1a6c3bd8c91094e5a34436915b13f21abc36886e110951a6e2de8db11dc2015c481419b861e066c173830d2d9d081604e82050fbe1a6a222c2f50256111427b8c09113a1ae23efc49b26aa03a417a8a1b0df60bd40958cb90a06474c969469b813a081417a812712ea1b0c59f8473061e1a6c173830d1f8e1f7c7b288630546302461d47df8cd2230234dc30f03360bd434d84f71812229c35ccc3b062a0a8c5ce469b861e066c222c8632efa32e2102c6c3024e1ae422289750d86049c2398b3f013a0c3c46c88fb0e0a1c2424b82050d3622843ef8813192225ac31d865b193a275465442058e0a1c242e4820491f7126ca4d935501d2307c6489127094e3ada222c9750d86049c59f809d0d7211cc187844511b30b9c186953b0cd22284460c1b70baa07ac71e8feb0b720dd41b9836b1fd23f9c218908e840b228418782ef13620812222c30f0336111488786af0da2230445082ef0fbe331c5cf86550ef63244253970710da456c3ac86030d262fe40649056918316f43ef88a189ee04ac45042059d8e1c0c3bf856120e20bb410287a28fbf204c4d889b50fbd228644e8315118230f2409c2ef0efe2fe20cdc4b1088617540f5893b03d2111439481af03621b44763870320e21584102819b031e579caa6869329de180421b839f1a82008a0cdc2ed212e066ca1b4703802e109c1fc46b988e632ea222c4b10dc25bba101cec722d102764ba8b3f0d86049c2398b2f0406228404e8b3509ee12c44098aeb05de566ca9d86b90e061dec59384a70a5221b48ad89f11819027625885d5023a412c70a81eb092a12643948fb90d361abc04e8e15248e0bbca9d9579088922864ba8b3690971d64301971c8ef71a6c83695fe8407080c59b877b166a204e27b8b0f0e62336c50b477b966e080c27b82ef2b3654ec59a890f0d721c0c4fc86af0da21b846068ec7119a468c29484a7164e2c0c34d906d2be11c0e39884f7092e1bec384869b164e129c294886b22de1dec31d877f16051ae63988911161e13dc2de85d3164e129c294886b10da45bc8ad95fb181a15b435c8b0303f21dfc31d865b0d1a1dec59587030816325a3bfc1f91bf5080e2588b3704062cd42ea91610d5e1ca437d949b23d2129c59342038baa07a40f5893b061e0bbca9d81b11226080c36886e11d8e41c42b082050f46090417682151095080e2ea81e9035e07ac49d84b10e52126c382949b024603ec080903b0046433c04b8203211e420416646418ba64d6c34d4473a222196486642818ba61a6a093c6c312ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122409580712dbe013461a899519421a1c3eb86bf184203a465594a3192a102482e95a311460d1c6444285824201c4b298284901b19640388121060e3eec60184890936125c37d8cb9186a1afc3df949d191212ac8f788b52f1a38723dfc77f17e10d1e2d38346850b30d4ae78cb8830323742819127101a456c0a28759010e180cb4c818121560a14230825309b21efa46acd6b26c91bb61838c35133226543eb90771955121e0908b2f028301c4376814109ee4a9c91f88d512d625ec4bb848692d723544b5929d247e01c427b92a7171631a430282a9197925ae91f807109ee4a9c63897cb0c09235691f8f5102a201c491f886f10d221b489384f7254e12a437e811102420c3c614897b12ee0a943e19323279a0bbc4de86af09661434504451585b2188c82741418dda0484038814111aa1454b3d8999132a121a46ac60505de0484038830f12a625542438971093e305cbbf8bf68a2b0554094860505de02f491f815f00e204844cc899518d6121c4b8873d2b2a2e5c0668cab11aa027c2528c95223a14542d385b119423af4644414182aa04a405e923f02be01c437e8121061e5b7c5f88c3518d64c8caca80cd137a2354043809f0966449c64a91fb0a020502493c12117e1121e0aa8131017a057c088913f247a44c424389fe8ddb27c445e86ec91e70544436912709ee501c043919f01d204b48ad886b102a01c44b58737118e2fac5c8875d0d5e063457e46eda47e054443685bb00e22fe437688f3142e496461e82e1124d285e0038cdc91e71bb494e8c3d11e61f0a504c85b194646ca376c07114121bb450b800721e2331a50bd3b719d528260388c73118e331a4fcccc7187a316465949f1917a26424e8c62524dd26860908c6a9323048465d498da77208924bac501192925ae0a8886d224e13dc8cf80e900e2456c090830f1fbe231c4de86af241925660a8887723f201c43e690491705232646485dc927f140c90b43f18c8a0fc2491c6232d7d248616c86231ec1240e35793c291f749ec02648d19f7619643bf47d385521f4a34fd01526f639c2090d28d024110b616c87d92bf24112090c121120601c2090c121274a2cd2090c8fb024212e4398850300e21bf45f98b2d094a1af448b8c0d0d3e03a446685a710b2113c19b952d164e16ac4e9804d085a2ca2090c4b911f62fcc0888163237a140c038812101d2245c63488d12b29245e25286bd05c923ee038830f246223ea1bdc4a50b564c341bd48fb91f62cd4bb38cc711f701c447d8903861e48c247dc8fb120653ec0b597f3117a01c435e8b29009a571c46688591d8524466b9804c921b30f45cf8bf905aa5afc0c6965092171bcc1739000920723ec5f98071013a1af459b84b90222058c78f8efb257e1bca47dcbf3013a5fcc26848f385de181246dd4130591236617888f29183101c49f464d8b221932403c80716390fe61fc949491431b8ca7147518ea25a8a404c5651011071e13981c68f9b1f34038487d891e2742431c02b1b591ef61da87bc8d5b1d3c35648578e0a36a2146c28d2c1d214601689a0903315acb9147d7ad1e01c23e1d25700e11e6e19d8a9e839712cc0e542c5807a5ae20a8c88f00e10276388809c81b31cc4281807105ea4b5446a915b0eba206428c812b0dfa0b1423a879b075a236c3eb8151224e050c017806901b2573cbbf87c2832724ec0c940b182c202c2323c0a90c8d0efe49d83be909757e45e44845861e5b9a40cc503274114fe24a91dc838f071c29f4813a1961dba407c2f71b49201e3888b1e8fcf4fac03847dfa4622cd212ec63b04b91e16871838c8e1f59f486745eb8d4a1c3a12ed39305aa07e412e85eb04811dee1768fce8ef30a94587437b8b5612ac1bd468780e21afc1528503028638743e88821116a233cb3246118e2e19e43ac407180e21dea2d2c70b2219154e185869a837b14145f0413f82d65eea038cbf300e102de3a683071d5e44241634071813a32dc05b809d101e339c0de807109ee18442a9868727a21694960849b027d01c60de80b70dda1a1c3bc80b7013a339c27b80711032330c87a852908de456442287d48f07129c6464779813a02dc63746ed82be5fdc53741bd816e06f2293c111118504fe259978d143504d6a4892b3043d02de04e8783016e149c3bd84b30dda184409f84f7166630e44538a1b062a03a41518b9b02464d6c084949d276a1e1464640b78f061de43bd84b3013a1484088813502be44fc8fd963d016e53a407d89a500451e1ebe688268ddb1e0c04e877b253a48fc3768cb68f0702743c18cc48f0b41ec2538d3c8f0735cc308477b813a01c465746b9a3721e421ecc12d0a061cdca0582b507b21d72308c6b9013a18443bd813f0b4a13dc59993d118dd1dee04e86b90c221dec2d28527027e13dc03884d109661e0c2868b331872286c45380e9062a46cc5fa86d505b2048c0718b988f071bb409f477b8d7202743088cb700e20274268929d0b4a1bb604e8b331812330a361c333066a3dea35cc09d0c2201c426884b3027e1ae46628c6f10fa03a48fd46b98d7202743c146b98d7248fc7a846b9813a184403884d1253a04fc91f8cc518de24846614611809a0274308807109a21ae428684b3117a1b0c0748e2d23661b544d28c210246126c94746c3827e027467386c28d731844038809d09a2) (ReplayFast.packedGroup 6 0x2cd205bc0ed036e01b40a8886f107221b4893886b20f601c427b84a9016e04ac3f3814501d2021c017812505ea471c8c995c50f86053c39c80a500d225744b0810908fa042c08690690f2a30b43d387bb01a20174056840306fa0de42b48646824b01b40a8886d224e13dc05b812b028a021c3f380e901da049410182b5187a258c4af8bd3060e0b6493681f920aa086c0728139031e008ca469290856b01b40a887e701d221bc43480710952027415287c30fae0bbc26884b30a1a118c71684610d5e1b54198932b0e324bb437d80a509a628745fc842d03625a92101c12500da02dc3f380e902a203b4437886900e212a493d89b5136230f415287c30fae0bbcb7984b308c638b435786d526563b1c97680a5048606c4101412580da02dc3f380e9024a060461e412580da054405b8125009a0274436912709ee04ac0a280870fce03a4076887723f221bc434915b00e20a943e187d720920bbc26884b3028626b44d58cc717ee1a6c2a481912d32529c2c1846482871afc308412580da054405b87e701d221ac83d8125187a0c0c601848902850496076866900da02dc3f380e9036e04940c0ce7318050496038806d02a221dc8fc9049054a21b4437886922b612a44d789b3198e489c8f786bf0e6a1ccc37f87590e2e159443040b780da054443b91f910de21a443685bb224e01c427b84a902821de418a82ef016e4f3458786af24b21e645968b350966216c50c40b780e201b40a8887723f205043bc831505de21b42dd809d016e049459b8b0f1226243c92c907709a1049605b814124f62cda05bc06d02a201c40a0877910de21a4436912709ee12a404e830f166e300c24486fb0e161c64357880710b602dc81d8e7281db03b4036815110ee47e4437886910da16ec03884a90282256415a82f506222bac58793cd0d6a496462186af160601345968921166903b603680ed12b20ad41888181024a0134ae582d91f9d049693d8c3d0fae32cc5fc850d02490606036815112b221bc4348071095206040268245173a2e7c5c18c03068f1bec8f7418180da0c3c4ac82b506221dec036815101da256415a831105de1f9c074812b10da01c418788d113f230f466384b30d7e060215ac15110ee47e403887c3062a0aa45c141438246042424d9343276903b618780ed093e01c40a08779061e1dea076c06d02a221dc8fc807102821de418a82ef013a21b489384f701da1d1c16c81f920aa52843d18129024a20c40a181451f9603a404385e5282a42aca9640ed80e205043bc806d02a221dc8fc831505de0274187886f10d221b489384f709522cdc60188d109361bec385871b0e3217943579069207602dc244885b100d01b60368487068e03b422782f501b204ac09083f3253a268439e9557101e1f2440b8cab056a13f40f6940717e2021c1709626889f03b41a38121089e249a23cc50f0c424fd48278bdb279249d4a1c935a889f24ec4cc89be81db01c409096df00da03b4243434780e20d1c090967a868f01b4243807105ea04ac37e812122ca0c54ae48c0127c6130c39d8739103e2084237810b021a464cae29127242205142b3858d005e01a41a343f3824232e2076c0ed05ea04ac03886fd0242459418a95c918024f8c261873b0e72207c410846f0216043407486af2326571489392110b1a05142b3802f00d2118c1f987d712d2259c96343f393e627d496343479326277a076c2f501b204ac0388121141e284c62b87d72dae5ef49f18d6d08de03a435784b301da46d46aa4285848a1f4a102c51f0cb24b04311861d0d2a122424d848d17aa516a092c623040a1452036c06d0242121c4c88125253a0a144cc899519560d1c6358bf1073e1abc1f980e91d390e7e170818516de18f45c3938501f207ec65a4347824226544cc8fbb1bd2358c5f842e39bd23eec287861726ca59343a8966c850b049494e812100e202741428999132a2e5c6358829009a1964960918728b61a5421b917b0dd23d6c5f84285824201c4b3d812b013a0c1c6f4927b05ae57e426884a509fa2e5c343804d0b5a0c6c4108823104a449c43488a5028a1c6c04386fb2dd2287431d86650d0a1a04650840d0c060ecc64488ab19290496095812100e2027418796df050a0d1c61a8999132a31ac3eb82f1195612cc2868125009a5a24b2f911f1042208c357847f224e21a48d991e301d232248cf85c712e9049628684b30e82498496096dd024a194ca5f949b230e06bc11382e32b3a193c09a839f24461be2092c6490cb24b04244849b0e16461ca2d86950b96567409282e30ca6405a092c1fd047e0324092434782421bb2142c12100e202741878285186a26644ca8b9718d61f5c4148cab009a12cc28686530cb2345c1718d612b3a516c74d8694850b027403881212dbe3eec93d804d186a2e5c2d687d709a212cc28688c92da63f2a036c2850242121c4c88cb900e20484095851904de140c4c98997068e31ac17887370f7e32ac25286bd1fbe5de49a08479122a231446680eb01de01b483d881510b25c148ac82b5089e04342a083ab0f9602b23dfc2f1089614b4084915911c21f521a3c121068d1a1e7dd8307172e1efc1228cc0868f01c4601849b1ce614b407493a281b701c47ef80da850b04844c88487050a203465c809d02420a1418390510cca18ec601870b092e)) (q (ReplayFast.packedGroup 6 0x31cc17883d9061a095466340ef80e2050c03684f7028203bc9538b2281df050459b40d980da0544435907b0302050c038819505522e142db84f701de03649539193126224cc5d386450405036605b80d9253a027407784d1030201b4095815110d641ec0a18071032a0aa45c2814f021611f408485b710de20e443685bb224e13dc5d5894112862f34a03919f040600bc074840f0f9641a4b358bbc81df01b40c0814300e2065415480b701b24a7427b866904ba4a9c498893301de2e9212ec18100da04ac0a8886b20f6050c038819505522e140a7810d021616dc43b91f910da449c27b8bab1282250ca03919f062e00bc1bd419581b20c3c24f806d030201c4254828902a221ac0a1887723f2065463982f52326272c6288318832b01c40a0806d02a221ac0a1818109520a2406c86232a762e2c6399193139618ec2d385b111721a4a06cc14300da13dc0388181032a0aa412e92a701b22ea212ec181028601c40ca82a9170a01b40a8886b10da456c89388151756036c5e8419580e201b40c084a90512064e0a1806d028201c4a9d8c73260231c20c0c14300da13dc0a0807103260aa40c0419395fe4a9c57641818282050c036815110ee47e4a9d8314828701b412e87e701d2060404e80b703260bbc0a18195295609760a1809d028202dc0c982ef16060656ada81f905aa1b2cb67837d196a03147f6414382860654036804d2b961f345bf41438326097417a806d02a2065417780b710de21a427b807105aa4e4c85b89fb009a097c0a1905509d20a14171892f05520b5a171cfbb0e8e07e482288d485af3bac9e186fb0d5e2874314904e850b1c044818b9e82870654036825d016e01340c982ef216e0b5417a814318061bec14283111f290a1605b806d02a221bc43480710952027438d871915f61abc35e922f09a1050e0a18b9e84bb09740ca82852b9601b40a8887723f201c40a089e306350a160a08b0884bb06540c980b700da0544437886900e213dc0a0809d05de4e4c12f82d52bf2278c254825d1806414424484970df6308438d81990b4e17941c58583293d09764f1804d15d65a1c59b4195832a01c41f9806d032a054412e819305ea2fe4437886900e212a46018489092e1bec38d85a72d762dfc2d88be884bb12140cac19305de02dc036815110d645bc038814105aa234412e8195025610b47e7425d8c46121a0cac2ef05aa57e459a8913166e097498a4193816e56d4036815110ee47e4437883910d221b42dd886b20f601c42548285032a113c2a0929d05ae1d1c260812b029e16dc026810908fa11fc0528949129a064c1fe8bf9060e0b8c15a84bd26c635c45b843fda3265be431d8bed07fa591c15a4193929a0134ada83190e36169c339819323260c1c5fc4195850a02dcada806d02a221bc41c886d0b7621ac83d8071089e150494e82d7098204ac0a785b708fa02947f6893b08f206542a582b5856a2fba2a5c06d22ee05422a0c0b7089e06dc142826f00da0544435907b013a1304095814f0fce04240748e730a5a300c5fb94db12191306142848582822c0a227c28500da054443b91f900e20c541f9c2a916fd0a1605b95b5013a07e416a83f3050a3bec1bed627031a032c65a81eb29a658ea142c3f3013a02dc1be929d09a20b540fc806d02a221dc8fc886d108221ac83d807109ee12a40a085410256053c2db804d08fa0294142892f1256113c7dd8de92cba513c242444f809a322c5c8841522de211c5cf844f2326563426086030c762e4c1db9647246915064f18319099301341228aea889f07e4a4f876f1e4e41d484a437d87e602dc1be96bf05aa07e4ada8cb50992152c2ac862e86fb0fcc05b806d02a221b489384f700e212a41be812b009a0a145ce94db1b8a2e7a1f9c0b705aa07e4ada806d02a221ac83d8071013a0c3c1f985b7014a113c94e86c7180a248c311803b02f2066402d8c8b1fda025406593512b724bf42438541047e56c432a86511d8e125cb3686ac8a8306cc11a85e10d25121e6f180ec889f01b41f9812b02a202dc16a81f910da449c27b844f2356589a227c3f300da113c18388d0889f04ac0a8887723f201c418a842d85520d2ca6d8b9e87e702dc16a81f92b6a0df40c696bf196a07ac344870286fb01b40a8887723f201c40a089e3062903be095815110d641ec17a814f021a042c03895c510da449c27b87e7028a5b84077837b80d25e5a1bcc5a90f950ad65f5945717d1080e095815110d641ec0a7810d021621b489384f70fce051401780690f2d050e12287cc824b52a450640ed85b21c0482a40b780da0544437883910d221b4893886b20f601c427b84a9016e03b40928143185225744b092ab0512501c8cf91592e0a30f4154802f01d2042423e847f02160434034812320d21e5424484b3185a1e9c9608007138e0dec026414380da054443b91f900e20504090830f0f861f5cb4482ef2a7626f44bb897b20ed0496036815110d602dc436915b224e20540a0812518521f1c06d8c3a824b02dc036815101da21dc8fc886f10d221b48ad80710952050415287c320920bbca9d95f5060647bc0a186fb266e0132076c0b700da054443b91f910da16ec0388141013a1de418a82ef2a761f1ca9c830324b203b493084d10a1a5e64487907681db01b40a8886d22b605040388b232a46) (q (ReplayFast.packedGroup 6 0x1c1c25b830913b23ff47fa860d2d010c5e31a829f1ff90c5651a8a2d147228c4515860d2d4e3ff451b83098e0e12dc8ae427b94522a6c5538aa3151e09ec55442ff89fe57ea16fcb470c1a2d4a16bc2d71a120bc466942d785ea0bdc66542b58c1a29fa14fca5f27825f02148c2930522119a144c6fd0e621552142cd2b00b62d4a13dd5992aae231212ecbf52bc22c0a12ac4b9022221ca101c45b2141064e0e18f288287001c5c641319846274a06dc0e1298502d625f91c30dba367c75a8e62815f0c748af407180e22fc40c980b501b601c40578cbb040604c47e78eb51f7a30d413a90010dba31ac0a1833a826304c465d4203815e01c406d819319760b7c098419583f6430c1204131997258ac61a813118d5064e06d815785a24f8205ac071016a2fc20a3cf39284902d606d80b5067601c405796ed196d02d606d8071015e02d42598cb7197631ac91481092f4102d606d80af00e2051a03fc07f0169051e0a3874705a20be40fc895b02ae15743d1414799760b440958cb7186a0be40fc94a10586051c0748cb90a061cc48a841478966051a0abc7470a1a12cc1688192828f17ac8d941438256065206dc07101b504c645895572f7e231413d8c0c81df027c78c4071815e03bca6787552f8201c400381571856457c25b85090a3604ac00381310286051c6308c7b032b555c1844147af922262098c0070e8e0b643b886dd12fe260c63d80f1026104f60038c8081df02bc101825502da06548b3833b04ba05b48b3833b239a03bc61d80f107d62404b8f804d194e326c09e8c8e81df03bc0b691670676375c27791cd028e1a0c1f5971f185e0134616912d1861051e398843d0256146407893ed0d9211b46069145118a233441e87cf10b2051c22a83ab18c906560b680af2b120cec0ca825d97ee5ec425193ed17a506560b686f3067604ac0ca8c3b28da330a0cac12b032a30e4a0886fd228a3be41688c2884ab02bc101816d2b125e9c19d825517ee5ec460983eb12020ce412b979d0c6a406212ac0ef198e562419d843d2f4e2404b8f880b193908162d593868407001c03881572f36320c003804d29f605aca2c971f18ee31d40ded12d18f10656364899d2509055e0039231190105461ca978081b341c446d40af815e03640a88157165d064e0fc82f91c2241546dc87a30a921aa436a8f4323665f5c080870f2321055e0b08bf105be0bfc18f4151815e036406d41318e8e0b643ec87711bda3ac431486190232472491d912a81b3533c94a80d88243001c63040b18dfa1914058835b098d02c637e851710920d6c24040af815e2fc40578bf7000e2f9cac48f0102da1364bd8914716022c343fd8b06815f02bc06d80b10a862cba058c0db165e451c098899501620cec65d8cb9186a140c0788917196d036e0038c7c815f036c090816d02a2459c193833b05de0bfc59b8b0f166a02bc5914151877a2c3c59a8b33164624fc466885924b2562419d412181b603640b1812100e20504508815105de055c26c8dd682a3001c615800718c202bc63d4143800e25fa0a0c0071905048600381bd188a242a06dc0db01df0be4168816d0649036e8de80d9800e2c92057d3ed128a11b405788c4816f34943068d04813b140c9034071800e3212036c741258252fc244870d0e164752003c06d02a221b489384f70242467c0749407005e01c405b886f107216ec435907b0952027406d929d000e03ac06c828905e24564b82810908fa251c4a59069056a080c1d187ca81b70274036815110da449c090915b10d6205406c82f101b62fda06cc485013b01b40a8886d224e13dc090919f01d2501c0438143016e03bc0c6893b030a06c404e82e1170e09b411286d70042411204ec0b701de06340f58185127601b40a8886d224e13dc090919f01d239cc09680d922b621ac40a907b013a3aa4397814105e2456406d82b3021226b412990692b86589414f41418282050c06c80b701de0634036815110da449c27b8121233e03a473981eb030a3aa449d81b712262cd4ae188f303033b7402640ef80da0544436912709ee04848cf80e9280e00bc03880d9016e21ac83d809d01de4a741708205000e0134075818105e24564b828829021224a4496906904060de45c7418180da050457584c90f9903be038806d02420544436915b224e21ac40a84a901de0a2417880db069503be038806d024203640a8886d22b613dc254814115d6278c59a87cd29ce1cdc26482ef0eba196430180ef0b4e16c43498437164d04860c0814301b2064c03680b712f60504591893b0fce03a474e80b7032601b40a1814101b201c40a8818d03d62c8c3f380e91ce621b427b897b030a24ec8ad8121061e31c475484d70e5e1d243a595c327ee0efc91789bc832706040a18b8b00e20aa406c814300da054443b91f90f9a0c5412282ef009a19649308c7101de169c2d881db18c6469c4e8843718ce31942038e5281df03640a180b700da0544437886900e212a4090830f0e361c5c37d86af0d7a1e444de84d7245d036603680ef03264aac06c8bf8832703640c0c14317c90366036807102a221ac077818105ea571405280d9232618ec62d84f7254e02dc0a18141061e0c340c9897b048609040d881fd2cda0e7a0c0c0d9016e0634036815110d603bc0a1886d22b6449c40a8141061e) (ReplayFast.packedGroup 6 0x1e47fc80a31ff6076c33e808d06d600140c440a380f23fe47ca837d014643fc7ff86751c8a02fc0318e6b011a121c52f90871fe9028e72280bf00c639ac03c8ff9011a009c1be858502f2083405184871ee61ebc7fa806b07c60cc49a895271ffe1a242c994f920364112046d08f1fea0ec41b88aaa80f339147ca80631cd6009c05f807906d602341de40d38e5a3ac2046c36b080639ac1be860301a6169c34783811e2e3fd47b9806b011a1ecc3d7882f07c653f4a93853b06824f7c43888a50cfe013203cce451f2a018c735802706fa02fc2c2908f1fea01e47fd8af90ad213043d980a30ace3ffc339831681470834046806b1ee501e6735837d01a6148c3478f1708763dcc035808d0f5e0f8ca938fff21a20fd40db81df06f5018e05f8f951c8a0df4a7082170076509c4b78f7329aa4bec7438063085a3fe403c838911d24d441b080a30be617d434b91f12c25028e2c28179203e18da03cd0ff03be3ffc7b386750bde0f9c2a14063817e0df410b803b014601e472280d3085a3fe40318aab082a0d9caf98ab0817f3e547228f47039e02fc1b583b91cd611e40028ff50fc6541c242950e8773391405f83b91f2911f6521840714890ee61b58f47039e00ac23e8ff5077254240c184858aea40043968eb104fa3f3a1dcc7e30f5613ba05fce451f2a3d1c0e783b91ff2121473580d1017e3fec1ba8819000a1f8a05fce6b1f2a3d1c0e780d3017e2aac00284150313201412540bf86fa15e40e7802b01a61044205841706e223d447b8a430126296455c8abf1fea1ecc3da86150c4602fc2e085d52322420c40293d3158628b45608eb10312094456284f52b5112161dc8ff91c8a018c53e43b99c8a3e547a3802b06fa034c29184851cd60ee47fd85e510310ee6069852306fa12147358e451f2a3d1c0e7802b0af21a3c2f2950702e2060c2ba8ff504de4004b3b93b9232234ec00683b8890b391424080c71d0e12142ac8ffa890b01242408ff51f2a3d1c0e7868f0aaa10ec10883e502e23dcc3ed806f1ba10f661c0908e86fb15047358ffd1f2a0df47fc83b314b208941ec86990afe1a5472280d1004e08dc0498f670f66070c4178a4310a2063c2eb83531fe90df672284030a8239ac7fe8f950bd60df41b584851fea0e041decffb03b6152c2648e8686fb15047358ffd077a0df22f5ce6b004e3ff47ca8f47039e5dc42f2c7e30f6a436c743854b81923bea2a0cf951c8a0fcc7fe8f951c8a1504a708f73085a3fe433d8c251d0e179411b8f670096152c125836b10021ff43d483e300c2000caa245e59ffa3e547fc867b01a61a5455f840701822b222a0ce451f2a3ff47a3802b039e237c3f187ab085a15041b584ee8b8f19f485345a99c8a3fd457c855c8acf1a2c99f455d805a15a44f394752a4911f60e7954f009211f22accf471c8a01247ca81cf1fea2be4aa745559e8e3e542bc868f058a18cc99f8ff50bf23ffc2bb8f731b864bc22a5d08f00c63fd4016883510a1150ea8f881d0c9915067fc806309df279c23e4005804e0012264c02721b64cf44f340058f6a1eac046800500c1131ea7e8f728983076c44387a92a4a01844f38fff093f012c44a8e86890f0dac2428ffd0b0a05e401983371ff20e241d880930f661ebc41783e3067e14ec2b9900129fa3dcc2fc8f17041a18dc2df85d7129e59b40ce448580660ed43de908b012511e67358f9500663d1c0e781712a9e1f8c002953688db3dcc0359526829339ac0138f951e8e073c2bb814901250ef67fc802701a6148c2b783b501261ecc3d787b7105e1ee43d0888b14163fec7ff868d08760f941fa8e87009201a4056431783b654147b9802706e615a4a9290a911123d9c3d5973704523a1a069c47908da10dc7ca83bd062e23f447f80d31c8a121424385d7287a1a5c1ab8583007a23a42f9836106c6158483890cf203618dc10895b904c60b2a243ca4912de073c7a344859c8a11e42368f95062e3e2c1f98a488903160c99c446d9c8a0ef418b8aaf08da018e1ba83711ff6018c7fa4479877a10b47fc8e4508f20dac18b8ad91f2a0ef406982af0cf619f433a8ffd1ff63ffc2bc933f0422085c7b98f47039e00ac1fe847d9d0e031477d4479862e2b641de8abd155e104c236c42d1ff10ef618b8e6b01a629741de8e44862f5fcc18b845582d65162227c62f2f0635ba1ecc3b30cf62afa18bce45062e39ac7ca83d9085b032c77d43d9980e3fe49bd8ff506e22ac433e86750cf63fec7ff8ffd0af2164cb2d85f32b2e18ba18bc3d9062d0ff64f3956328350fce0eb8fce87b3391406983bd804e0abc0fc8f7300d607bc848808c8757021c7fe8225076a0df218bd7b7062d0e7e1188e8686fb423c7fa437b9d0e06ac7b34379871e3912069c0d3150a058c77d434b94f6568453c432795f23fea18acd331a72104c6a640d381a65fcc54243098092533213dcac506722ada069c0d3251a2a12069c0d3150a05b477d40d384f6034c519926702d65164282831481a709ec5148a3b144e0bcc069427b950a12e413d926702d6016ca2c850506122afc5688adf15620ce438389d91fe90c26933850502d6516402d827b064e2b0c1848ae4864f499c28284ef2e3e05aca2c805b04f637ac53f8309064b2a54565812f1e210c7e55286bd0f350c662358aca84f709ec54b80d28613)))) (q (q (ReplayFast.packedGroup 6 0xa40e081b7038e077c1288e87046e0014003869118fd071e0028007043a2f9a0e0cf73000a001c7fe80291f2a070411b8e872a560f8c3fe824c838300140038be704423f3c00280071f2a07045db81d71c890706216869483571a84aea41a983823e3c7c081dd1c5d06267519380805300a47b3818903523e540d58005000e06dc45941abafa63a1a0d4cf671f2a062400280071ffa00a40db8e45064209441558e8704723ffa0c4cf671ffa00a40db81891ff6163c7ca8679000a001c0d44189800a001c7fe8029036e071c2ec8f95031219bc7ff81ab1cd62f9c11082311c8a3a1c01382470ffe1ec4b9083a3075506ae7fe8f95031219ec7fc866f1ffe00a40e385cf0b8a17540db81ab06ce09442634367a9c217fc20e837d0ccd09467ca8005000e3ff47b985ed2a0506260c48028838f00140038029036e3e540e38801048d071e7b381c71cd600a40db8e45004e012c3d4805c838f3e5400280071ffa00a40db81890cd219bc33d8fff1ff2164c1628ff51c8a2d741b584c7005a27dc4f341ab858a3fd47ca8005000e00a40db8f4721f605c20c4cf671c8a012c7ca8005000e06dc5c4824e82e706ac8624047868641e2014cf67031200a47fd8f95038a3ff433c8005000e39141288b7f05563ffc0b98047044105ce0e28b7f00963ff433c89390aca163c0b9803b0416071c7b9876f200217b43f78bcb0d624ef2128ce451ffa15947ca867906cd00a67b38e45031200147ca80291ffa001c1bc82511ff20aac7ff846d06d60e047fa84c91cd613043d687bc899309447fc800700522dfc1058f730bda540c263c0c71d0d094601480070cf60c5c1288fff100211b43d4836b00010de67fe8f95000a00a40038f4721f6237a155c66f062d06267ca8ffd0cd2062438882ab1ff6163c2b281c50b66220c83f837885573e547fe8005000e39142e980290cd20c5c7ff868d1ff2094440087ff21061fac417887911be21447a38ff5211e0e8ca7f9528831319a40c48ffb1f2a0714722804b000a001c12888010fd64a220e3d6351b5e3ac47e78fbd1732071c1554367800a001c7a3802b259906267ca8ffd000a001c2638e4516fe19a402583171ffe094440087fd21061ea41f188df1e8e0d9c1b5818900c239ac001820b2a8a3dca263c0291f2913060259734893f135c85c448789b24dda242cbb7000e292a23ccd1d000e2b621e2c3c521c911b62bf88ae87534c9c1d443e787ce3fcc1ba8e3e87cf0dbc1b88e42877b1224bc343b98b1e15ac2d992d92a0d0e7e117869a86fb199400b817d045e4f5a1bdc6d1221d0d9e2c9857f0bc1024e0bb8a4e812302440018092868312342718788867f4d441c08c06862f427ca8f41c18382390c0eb8fca8383076c0ec8e36834f0dac1a9419f86e615720c4c36b0f525cd205fc049015901e633a804c80ef08c47b9404784625404743402983823f3a002c02900f239147ca80050746011c7fc80771cd6009c04987b30f5e1fac3d483e3017e06247fd81db06ea5cd4264849e8313001403c80291f2a391402380771cd6009c1d180930f661fac3d783e3017e06247b994fd0a7a067c7b3804b038606b20cfc6890b2617cc2c28179046e077c8689059033b08d466f41898052001403c8f951c8a011c03b8e6b004e0e8c04987b30fd61ebc1f180bf029308c406840bf9cd639147ca8fff2a3e3d9c23680a38452034203bce45008e3fe400283a307aa085c4b78ff506e201dc1c48a5680ef00b40db81df1ece012c03087a50f4e41fc416833f0a7206b2023c00507460f2c1e78ff51cd600b404987b30f5e1fac41783e311163fec0238f670096070ca8f8fff01463dcca7e853d0359011e34783cf1cd60f2c7fa8179074616640ef89ed220a0dac20c833f002e14ec2b994fd20023dcc2fc9189033900a603c8e451f2a00141d18ffd00ee39ac01380930f661ebc3db87eb0f520f8c3d097d11ee602fc1ee858b005239ac01380050746024c3db87a10f5e1ecc3f583e32fa23dcc05f8ff90cf653fc1158f67038654841cf40299ff23ff47ca8fff0d2a5574a8f88090ada3d9c7fd90010b32077cb1a85df1f9e3ac41b581d7008e00a205fc3a3011a3ffc051c2311d0e01241158f670386069a046d5772a3e20242b7856d1ece3fec7fa90010b32077c0218381260657f4372937080ef3ff47ca808d1ff219ec0518a5f0d2a1a6403c8f950afe067c9e781b7017e01dc7b98c2504723a1a046cffd00f239147ca800507460f347fa856f014602347fd867903b62be42da888a811b3e547fe808d1ffe15fc0cf93cf036e077c7b3804b00ee3dcc05f82391d0e214ca9540bf9f2a35d41908be680ef01dc2ff8207045e5db46ba8be68147027c002408d879a3fd42b783a32aee2234448907f07c620bca8f888b1ece3fec0ef819f04163dcca9590631d0d01e67228f95000a0e8c7a3802b039e01e40468e6b02923fd404983cb0f661ebc3da8ff921061fac1f188052a1214e429d89ef1ffe131c118822b1d0e54847b3408d9f2a3d1c0e783a3079e0f547fc8ff506e223c203cc00507463e547fe8f470ae2391401581cf11ce1f943d095771ffe1f6c1f1907f011a3a1c024952b00f23dca046cf471f2a39140e7802b11ce1f6c83f82371ece012c0d340798456069c7b34063805650fc43140059c8a3e5405f80631cd6) (q (ReplayFast.packedGroup 6 0x4fda01bc4fb0d7a1294916402986ea55444314005806e3e540308e45000a001c014804b1ece08dc7ff80771ff6076c3398bb680ef00a401b804b20be3d9a025c061000a001c01b8e451f2a070c5da8bb70052152c7fc840f01822ec2014c0371f2a01847228005000e00a47438049009601dc7fd81db176e19cc7ff85f30456167c0e3858512de0674735866707ca02b203bcf951c8a0fcc03b8ff9009600dc7ca8061000a001c0148bb7176a19d420780d11ffe02345d84077806e00a42bc804b0b32177c7438f951c8a0fcc7ca82071c89012e7228e8700923e5400280071ece070c02580791ff5012e7228f951ece070c0308005000e00dc7438935005215e40ee85f30b26535c8688173045e0b141c78cde806f00dc0558ff91f2a3fec33e8061000a001c722837519ea0e2419b8d1d00520ea41ec804b1a1e101c681834309a22f9c1c9862d1a4d012e7fc8f951ff619f4002800706ea276c67a4037806e06dc02581df1f9e08a47a38f9500c2391400280071f3643ec015802902e2060c4c48ff504fa40041ea80d2809702ac7fc8037036e3e540308e45000a001c7b383171ffe2f9c03b804b000a001c0148247035a20043fe85390a7a420c1f192f129fa3d1c10b8e6a8157152c01bcf9500c239140028007005200dc7fd80ab1ff219f41ba8d1d19ea03441c483d511d2340c1af95da815700dc7fd8f951c8a3a1c02481b700c200140038029017e3ffc33985a90b1a347412783cb10021ff484183e30f7221941288f730bde01bc0fb864b255602aa05fc2f91c8a3a1c115859f005217cc02481b7038e161405f83e5033a199a17cc0371ff63e547228e87009206dc00280071ece01e62c781ac806f3a1c0db8f951c8a00dc7ff81dd03be0be403c8ff885f300a40e385f90af20be41e782110c650be67a3802b1f2a012400280071cd601a412380ad10021ffc1f287a90f620be4a9f808e83bb3e547438fff1c8a012400280071ece16440d640379c8a3a1c0db80371ece077c11581c79e8e3e5400280071ee6540c123853b03b900de2c980290be615e47ca8e451d0e01240db8037066605cc0be83fb0ac218c487f8813038e411c82c839f0ccd05ce0b98f94806f3e542c980290be615e47228049036e0b142ed83f502fa0fec31890ff0a1e0f3c1e580371632005a1fdc005000e00a4108820d035a091c7358f470a724e7440043f59f2a06dc0b943e786d61782128c0291e2e218c7a340ad80d202b205fcf95000a001c7b9806f015b02b43dc90c480c33e5472283f300c202fc7438233064102fe1288fff0642089c7ca8005000e54747b940619ece39140308f9507ea070c002800700521a243478fff062e3fe2030cf671c8a01847ff859107ce3e52030cf67017e39147ca806107eb3fec2c783e78386012c0028007035b431c0d640619f2a070c0258005000e00a4868836b13ee00a4b9a80611cd600ac4b78f46871f0ccc25d85f320b20d7c1fd933f29f20e1c8a4842d0dba0d5cb1642c58386081e002800713ee0be205fc0bf036e39147b38005000e3e541038ff9062e3ffc11c8320840f02fc0db8f671c8a081c7fd8f95000a001c863838e840f3e5401482071ffe547c83f87fd000a001c7ca81b7048d081e2f983f50b26577433340bf800a001c7b381b71d0e3e5472282c51ff2171c7fd83171ffe00a45df8207017d0c5e33a8316817f17ccaee85930cce176c1f2836b048e20043fe87a90f72279c00180be85f30dac1c089e7005a3fd2162ce87058a3d9c7ca8e4500522efc0db804b000a001c10382f90b26176c1b583811fea00b44fe42f99d0e3d9c7ca80291ffe08fc121951f1b1a1fb473587ab138d0b167b38f951c8a06dc0148ffb03ca0b1473581730b463c5c1e58af8840f3a1c7ca81b71ece00a40f0893b03d20c842e282f902e617e41068207003e11b44c54173800a001c0b98f7286f30f9c1bc44c78912345a216d12b229102362f98579085a167c0bd94d721a2108c98384bb066613540464249849210442038cee89830164474419d8b3e05ec332819c88db071c8958e1e885b17ccbc1809f0c610f66692800715bd0e7e332801702fa0e7a1d5cd351a8a354c2028d6486fb4e248c443799fee39041b98ff0862b34c418a436789621b443914335822a4ba2199c333066a1df2162c1e912dd092667984051a19071e367881283831604baf408da25643ca02fc6291ac100de8959304805300a402f822b1ffa017c01b8f951ffe19bc0268ffd1f2a3ffc3378005000e1a4434a8e45049a20043ff87eb10f202341d194e107b25f5201bc05f005208ac7fe8f951ffe19bc01b81b71e8e00140038e4521ba237a01bcf471ffa3e5402f802904563ffc33781c116fe089404380371786001427b8f9516fe15c41158fff0bd219bc0038deb1bde092485881f910021ffc5d3908310f204b439b940b122a20acabb87c92c12266a01bcffd1f2a15c41158fff0cde00140038036838307047a340378d221a5416280371fe907060e38f9480bf3ff40148f73038219a41558f950cf619e43378ff91ff63ffc0ef846d046e39141b583811d0e01247fa952b005a1fd43d4805e8557070400280071ffa00a47ca821d0cde2f9c7ff8251846a0c820eec80121064bc20e0c1c100523e547e783211c8a08cc0eb82511d0d071e0e78e448383) (ReplayFast.packedGroup 6 0x18205bc1bd2fe6018401b94fb02d6499cb8f84550a6e52b426b8403016e31040c340b7800e3494682854b016e344467b84d1072220fc4ab863b01d239cc3c441bda4621c44bf98061037a2fcc26841bd8e225fcc0308007006e53ec22581bd08aa05ac6d1809d813a14f20ded767006d027617f8b4e80c300dc04e957d00c1019e2a2943a80c30274030803729f63bccac4833b07d65c7cbf981bd14fe29f40268a890d8a5a9c2d58067159906f65398a6b14ea29a4b538a70813b4a3401b806105ce2e0404e9231144902766078a8880c315540b59459048e00dc030853b25f210946eb84d726ba005c8998707096e5c9c3ab86d3052619741df4061848e05aca2c94ad00c212ac01b94fb038e0b3c16d833b053e06f404e843f28c9027627c843d013a0c9456f409d89f210f435e809d2d4e2a449d88aac813b2ac45648a9306720e442028737013906f6255816b295a071c19d84f929f6091c16d829f0c6a516401b856715c22ad4b4084a5082616ac0de8837159906f62099465084a135c0de9013226641e20e3c16b038e0182123c16b006e10e4b4b4207859e28120dec5ab082659e48294173860e52ba0b1d04d147901860308a25253200da069c53b26be1b7c87f876c815f29e47ef8a8280c3058c51240378a46093c03881bd06d6018401b8247295a0ceca7d80d3015e0b6c0b9970f0c6a081c19c8bf704ae40620dec24f0a4601c403082470379081e0698206849f2a34069c52301a601c412a824f006e0184a7d82db07f605cc19d8247289a5ec212ac0d30a4601c403094fb05b62faa057c061015e00da069c24f006e0184a7d8285048e4be4a56915f067629fc148825501a653ec01b8061049e0a1412392f922be29fc14894ad06760ce416d81730c6a0a7c80c429188062ad455884250e620774bd98aac81a710940698a710ea629b2142c0370d06018212ad15f1515093e1f58060848f05b403041838e6e060a103d4fb193906f616d97b0830704b441e4173a74e43b4392406180c213bc0308007190a53ec0308007006e5e6c0b5971f28b231dc0038c83000e31d40de804c80c300dc89d8a8d14f653ec0b597f3295a51640308a8b14fe29f41238a7101a62b42030d3a502d605cc16a806082e705aca7d97f30c6a0a7c78d40d389fe060a058c30d2015027627f875f076d02367288e0b076a3952030c0612ce100de01b852300e2034c05894fb006e0274ac4816f07d6023416d97c102e60cec19c8ee282e705bc1f58d4b1a8e0e3c29b40d392020272058d4fb011a326204ed28d006e001c04694fb1a0a34b4695800702d65fccb8f945907b234448968cf6811b00dc29180710aaa148c01b807129f6023404e82db02de5f0405897f304ae587a058d589067605bcbf983331ab102760468037000e53ec64e8d2f013a346c0b597f328b234a4b538cfa813b148c01b8071000e53ec6038505052210d421c904d01a62eea046c037011a05bcac4833b01621af49bc809c816300dc27d808d806e53ec04680b102d65fcca5684d081a7589414240b18e62001c225816b04aa5164069408d806e001c0468bf31a31023601b800729f6112c0b59459274a034a01bd4fb016200dc9468ac115ca13fc5398ae7011a0facac48ab303062b4a046cae506322b9a01bc037299e00dcac48037016253ec19d83eb011a2b145748ab72d4e5fcc571408d82de0fac19d84b915861594bf98ae0806f4a34a7d80b1006e1f7c5f984e3058a02349188a3a811b05aca2c805b02e500de05894fb151a53240b394ad252a11ac2918a7f006e0c7c046403782ce52b41278207006e5fcc568446b94ea2a9c55a8ae915862b541529208816302c45444319afe65c7c18c83d8816353ec23582dd05b602c40b7958914c612e6187879b0d7a138c398911b118a45bc9bc930881630fac0b784b92fe614dcb8f80b115c111ae5f98569274a53ec29b97f3246210d42358a348ad34e9478587de8acf0b7457244fb8a4613ea255d4fb14fd02360388a9b154e1e6c27c9423011905ce0038a2b144612ac0b94565956a20ec53a455d825e2a3a2acc2d514a9155617097b68a972b940038d2a8a872b340038d128a83349c0038ae08a7b2d4c0038a388a771c1c25b872a8a7354eca9844fbaf820b6c03844ef800e148c45d807089c713ec6a843178c1a0c5a269cdb7048113260038a5a83071b240c1911a88db001c546977f1505095602588cd10b229dc074825488d70ea41f996a714590bfe17f8b46885b01e4640419589a6065401143fb8a0a5aca1fac00714f10fce5a5800714610ea65a2800714550cce19997b0871f1094bd88c15225a3042199d6a7182502c62018ae515d22ad40588acc862f13fca12895710aa132c465875c85ff2d145a896a716950be60958b3883ab383c76d81d51d750b9639e871c858b48c45144285aae207ac0f083810b3241e213ec00714f909460038a64849f001cb724061800e0182123c1c3000e11acb8f8a80840f3a94003846b150107de00396ea83bb183417f41c780b62a220e1c00714fd06b65028cce833b098c16640d380b60a145a28b4b168e1cc40694183984627720b9c7310dfa57348f74131800e2892069c131009502fe27d82e4815b001c54640ab800e2952046ca9b13a62a6203cc007151101de0038a8a80c30bd4512404b89f6))) (q (ReplayFast.packedGroup 6 0x138a27cc2e7000913be0038c7889c7138c262811102be1c4427788c309a113be003816509ee13bc2928c7489df001c43685bb24b230aa271c13d0a460012266c7411b55131e0bf8179053513160b28007275e3202261d4c71dcd12e661e9447198d12ae3358fa28903110c69b41dd9e76077223ac0f11ccd095612a8469131d11b6b55921688d702f4182824088831cf427b88f8887f108c50a4425886e174c19995e70d310fee847898c87e71abc129c25305390fae0d8822b0d710ee635780e90541060e2818182848f13d412341bf837e0ee21dfc13d29b909b609e826c875700dc7e74315862a0eaa1dbc13d00e1067e0ed819e867f0cfc847438f827a58ca1bdc13d2c4d0d3625d834c865300dc1944367800e568219cc33b07e50cce3828366864b4a7475043198e0a0dea18bc49510f90bfe09e91f0853b04f414e42a1827a0a8214dc13d05350a6609e829885d704f417542ed827a0bb2173c13d05cd0bce1ea848085d31d0c42b42e1827a278216ec13d13c90b6e09e90ae85ab04f46f84105827a0412162c26f1e0d0a7e09e84cc852711246a042858926389a017c02f2b05081e279879c83e70b6460241c5838a54420d2c9072751062e0d2888082ef001c718416194fe29f44ea8a80827b04f401782e1015504f601782dd117502be30282ef19ee332467d8c4d25461cf4057413185ea062a06bd2ab18e100be06b8007005e2a2a06bc02f190600bc09840a9815231f2069c17b027900be01b802f150a00bc06982fe80c328ec0038b54805f00bc16a80ab00c100be01783f500c3081c03040b786b601da030c02f05263182017c061005e02b40178161190a018606b84f5016e018206bd3af00c20bcc003817680c3058453d806102c20a7a030c16103e604445f3806102be1c4c90a80d718ee5b2c64041f382c204440af871300ca46040d682c482c300bc16d81f317f213d49e8816105b62c0a0f9c2db005e05945fc82db0e6e0ba40f982852e990ba625f8e152ac20472127c24f2bf50a262cf8696849f231474b88cc81132d340038a3280c30224127808905fe0b6c04480608317207c453907b22de13142619554811302240c581411515062e044813185b62fda057c4032851022604480af026105de9808a888263001c2ac8a78815f022401780ad005e02bc27a93d1000e4ebc51240af815e13d405bd3d1026102be179800715125fdc23640898112062c0578089811202dc0bb828905b627041748a5482ef00bc0bb42e99e1e0cea162c0e905674184b4640b7805e02dc642829f964a4aac53d40b7a75e0226044818b016d0a4e16d8be4816f02bc044c089005e02dc0bb828985b6095e52a92ab160507ce58592ab14c105de16d8bf8816f0abc01780892a6232149808c80811302240c580af01131cdc017804d01120b6c5fa84a9131e12a45f5825701ed022627a8a7b190a320425487132fee02dc14484d0805f00bc02580888153001c542402f81520224003802f0c9223b445f402f811202ac0448007117a00bc54582d5000e29e4098804d09ea38a446c812f05e21cdc8d6824520f620548ac82b308de042c77440a98112001c0178a888113501404480a92e1a1c1cb938649117e24d4149904c81530a7c502897f130602240548c83097e1c1c39486e502ee07cc63041ad894233c20bbc4a118f502a605480890e0e164c32e91892e4d02a60448707097e02a445e851f006e5d74177972713824d741a086e3052617348dc923b021205dc6938cf9082e0c5a0bbd04d02ed02a616280a9140a26da054c0a9058a06b438384bf11420b3c1744317954e14f468c812b26b10b3e3838a1d0da62c6a054c2c5015106b601781ac858b0abc16282e9031a022438384bf114207ac0f0893b0b8a08d411986c3178d0b1615782e9031a02244bf8707097e2284162872903c61b4c0d88c2113061ae2162c08912fe1c1c25f88a113064f5a0f9c4bf0e521abcaf6418b85b60b3c5f240f789ea302a057ca0518c102a616a8c60811300bc6404077896247644e2402f8e2222f401780770e2222f418c802f811204c40174089805e012c27a800718a621ac436881522b6295416a8a79015e1cdc09782f11c52460c08182b31c621abc543404b800e093a017c2c509ea144ca028be705aa09bc629886b10da449c0258a291672231c878940b20861cdc35d8317005e091c5a382df0c0e02241d68183088203dc3e087c507c61f8440181f3031609346e382091b69012e162940517ce0b546308c5310da456c893886b09ea144c13780370e6e460c123804b0d5e29ec4c0897d137a502c8218103096648bc01791b509aa31dcacc8089075a01340c195f308ea110463c975101ee02a495d431f88625f0a18cd40519050c5e3578edf109d0bfe003829e858b501414fc03718f9095e35786bd04ad0a460748103183e4ffc19d428581d2040ca21833a84af3b7c19d425589fe3c42127c0371509091e9a48c52838f1964180885f037b196492f830127ca1a6c26b84c6827b21fc49b40d385b601865f8803780c205bcab2803680c34a3403040b7809a31d42d58c80813b30ac92c8c8080c3018401b80b72fe653ec1738c0f1702001c93384550a6e141420184d1013a48c46928c4b1a0a152c67b80f1062d02de05b813d05c200dc3a0850929f6034a09ec1bd027a) (q (ReplayFast.packedGroup 6 0x5e92a80170602059400781692f4604f416880370bc6024c08e80e90a760cec259850b039603ec23a8471032a21fc0bd948c8a775e8c16880370a762a145fd8c6a8a775e8c168813d01ae142423691530e6e2a5229bc50b2bc510ae1a1842b22290d76060835c8a6313dc6ce4527809a105c53e44e189c21002284c0d714c911b6545804d14f229f427a846c89ff1714b3344ebae72476c13344c58e1244a225cc50d1a4512d65fe94a488eb12cc85592b32bfa578a0a8c41902a10ee64ee83b926d5110606b8a8a87f715442e28709184d0fce33b8f8e87df01c453242c7a26a1caa06cd071219e008c163826301b10d6e15080e10535055e0ab8a8506b628921d9cef722810eb61f992c286b72a341ad84f515150e9e25f82911c2a1c9a1add3d114f1024e4bc80d701250d362cc8192864302bc038426985ee28920eac1d504d238340ed8ec0863f030400b84b4837301041fd419383720c7c67281928477574c120823b0b3e362c02b8015271506e618f8e23037238aa18fce3319ca3cda175c3cb13d509ce4eb888e83032f140578a4c8027007c009800b00360602134c1d503a2073c70b41c784d250aa0dec15701ad0606afc940881af060406b84f7111e21b489383ef233d035e06b81271985060663880d7838e06f40c080af01ae511c58740d7837a060409380d7015e2d9476e8b75290e2d7c25383ef0565071e0de818101ae071c09e8c5310da449ca05851310d61cdc12382eb075a37ac0c141c78302049c0578f05161506f60578b23030309cc9548065024e035c00e8181288e12e461789631dba071c0264181a55200740c089a9134a06f4662418183023262139c12718de314c436912707de307a10ec3b3074e5eba093c01d024e081610280af1646081410e8eb5185205a44848eed1dce0bbc1398a1a843b270400e41dd882a0772102c205043a0c84102c0af0a460814334884502d224147b2420581ae0814955818119390bae0578b28840b02bc59b801d08964b3c22040d781ae0d6c10284a92e0e21b4893812b09ee05a41a6420581ae0d6c18f84a92e0e21bc41c886910da449c00e84b30e2211d41758c1f009a318c0748417040911d60b484a92e0e21ac83d801d0966040c856937927690d6e262831f81ae12a427b812d2e0e21b48938169063e0d360a280872d290c7e254970710de20e4434886d224e007425980ef0e2213dc03282eb009a323c2d58417233e03a49c3406582d2019400e42eba362591402240d781ae095c6378cc3003a12cc298878301dd095e00e8127a2223bca077d5ed024e0aca06bc0d72f4605a4175890901de08e418f40d781ae331406b8509255631ba06bc0d718e613dc057801d04ae035c1a6821d003a14c423a80e92b7e1abc1ad95ec88eb0acc1adc4a719210d362858b7716862df4492809f02d201145b084a70a4a105c6cc886d10de180c8ad88391dca460c5b686af06b6385403b40d784ae0d3406b92ab0e6205a4909801d096213dc63184a701ee1abc8da80e9009a3124292434d898a095c0578b35003a02bc275804d003a02bc27b81cb0962142c04f8b27094e149420b886d1b32456c30191832c0a1abc8da80fb121e52344dc4345868646c41a6842b0da20d1212bcbf908ea02bc58280af04ad13ae487804489c708941108199221511d69558be4843b4aac663411f827a0a84469821c803b11d419d93f9003a047c0b4974f17a511d600e82d3023e0cec0578cd088a704f48194399a0b218e2190c0af1669047ebb6801d823e00742719140803b00742628527003a047c19d84c5019e0e6481f886b22de41ec09e812b02d20c8c1778af518e5007608f80cf09c6007423a833a803b047caf284e3003a13fc19d401d823e0cec271801c852358d408e401d815e00740678b34803b1284057801d161d047e19d84530522047c614906518dd047e08f82910641114e08f957d09ee0cec250811f052240fc43685bb08a611d623a94112e5230ea229d1250d5e114c1f7c1691e710c867a28301023d0a4608f8301027a0c820a3c1692a91047e19d84eb023e0a440a383ef20ca30a21f7d3f9187d051e08f8c73009a0cec275811f052231bc09e903f10d641ec095814702d2419c084933b0641051e19d903f10d621b42dd86fd027a45bc423816918c6247c0a3832105de319c632969f2da10a46262811f89d60cec08f84ff015e2cdc0268509052202bc0b492f3161e03c43c592dc8523142405784f7164e5d1c3628b0e823f047c148974c823f02bc59b84eb0676128405784f70a121bf41f781690e7a04f419082ef2916013420186fd29ca103c59384bd25e6534c08f80d5123a5232284c0af16650cf619e86c1263113ae27184eb0a12149e39f833a8a1313ac271833b015e2c4407881691d6a31b444d44eb89c60cec27584ffa55611d461e44eb867602bc23a8b0e89c704f4bd144c5815e2c8a1ccc0d719d50276003809c822f03c49b540afa47e001c0b280af18c103ae07596d4815f057c2938713073222f408b8165000e31ec26284a90e220abc0b284f7000e18140579253189a31dc17795ef2916313a08bc165000e25fc45e8399098a12a4388815f09c60abc0b284f7000e055462684d909d642fc8ab80e901fe045c17780af24a631dca45936b1a3513ee2538c7487330e64271c04d0e26) (ReplayFast.packedGroup 6 0xf2c29b82e70e9e154422186a508c613b418882e7055e0af419882e0808f142c173813d072a120416081371cc6435420e83da808b004400782ed0432095c2bc80450b2617cca7c8561034a199c1ca80610a160c6402383db0832596a030c011008a164c2f981a50cce003c12b85790ac253e4176821500c2398c35497271062596c0f0823720b1018600880450b2617cc0d28667027a095c2bc8561001e0b9c06194f9074603a417682150c061abc3798061209a13220d2c011008a164c12b85790be6158400782e70e16300a05fca7b054628f2022c00f05ce04f413f89872dd2069413f86a5001e0b9c3a782ed042a083c10c84c7060a04f400782ed042a0694b06827f209a1abc1d1855101d2095c30184c900c2411c02286f280c304f401b83190bb201840388adb15ba2b3c55784a3017d018603081ad052a226c56a42958eb2233442c943115ae458c19c41ad8f3606b455480bf154d0186003829527f206b45a993ed00c11326007960d07461544882846d063211ec1db44c786220b9c157813d059a04dc86a904d05c10c4679b8f8904e23dfa170c2e11e823dc47348fd700d607bc873942c85c3131c1388fbf1f860c447b7427f834a58341d18551001e0b9c15782ed042a083c09e82e1036e398c1a482b901c21aa4b93965b06d646c4083804104fe3d044788fd684ff131c13f88f12039131e7968f4906223d4a170c5510af2177c88284bb0e0a1c9a0d2c00f05da085409e903b05c2069473144ab839a075c70d447b800e0a549fc8aee834b004400782ed027a095c76c85950b3203a410a820f05ce1abc0d296e9209a08f4177830508da001c1db8a1b15dd11b601b8a2114822944527916314910b86008813d207615e400782ed042a083c17382572c3241c417082cd09be398ca5396370e3e1c84080846d219e59f42ef446d8022137c2728101219e0cbe089832e85c304f481d800f05ce0bb410a82bd08d9080e09e82e1040658da236c13d1cc6529cb1b872108b61fc4231cde51b8209c46ef4441876613b4703827f1b7d0ece6e0827f1c110dbe7a6827f20550d2679b8f8904fe3eca188c3110fe50cee25f8728866306dcb63887e864b04f453243239b7e3cdc7a784ed0cfa0f047a642fd80223c94af342fb88b6144217bc62300390b4e7628ee704f23c7a167d26d0039095e12b825d801e25fa12bc00711d9088eb16801c84431bc473142059e8600720fcc4d7291105b6008817d27e105a6454801c82630dbc72540118022003e007801c804312fc87b950a803f07e400e401984420072008c0110042007c00c8983000e182a093c7610a55035e111801c816b0b3c3718fb9054102ae09882f50c4d0196098927c803b02ac5f88a55000e2f9c0b48a55000e2f9c0328257003a12c422180d70662081436e850d016a04f45ef8dcf1c4a1c0426384932142472205aca55000e2f9c00e806504ae081405780ab016a294a06bc06514aa001c5f380d7227a05b400e94f7024d05b652a800717ce0194055895312aa0d2206bc16d14aa001c5f3801d01ad05b606b806529ee29540038be7040a05a67af8a55000e05a45f340d797e202ae52a800702da00dc77d406584ba019452a80d70156001c5fb816d0de6183c78f40d781ae2fc212eca55000e2f9cabe8a5501ae019403840d794aa02bc5818a55000e2f9c0328bf504ba035c5e98bf70db20bf45fc425d800e2f9c00e8bd3096612a4b83886d224e21ac8b7907b025613dc057832505a62f9412e919f17f203a4790846305de5ce40a78b7b063a42b2169c00705a62f9a032c2f714aa001c5f3806517e10bde52a8bf505ee001c5f3816d027a2f946d382fb17f22c0c09597c10e62145c19d97a706462fac17795ea85ef001c19d816d2f821af45f392c3119a0cecbd897c110b2274cbd38bea85cb0bdc172930a8637103c3c3831a868b13d4714416d82da2f9a19dc33b015702acac48be686770cec2648be682df05bc0de43299a02001c55e4303800e2ae2180cbad14822bbc5da8bb9082e0db2168cc47054e2ed2134c17d282509565778007144107feb9d8fb1206219f481441cb83963e7c7d3866d1f51072e0e586770ce23eb20e5c4ab1f4106f679a86750cf640b20b7c6730cfa40920b2c2a3054a29320abc65f15e5051e1ae824082731cc4460400f9e0a003a067c4311405003e0078139028e01c2007c00f019e06f409cc165001e033c09c8157028f0ecc007413982de0ca2069c6c5179d024e09c81ff2129003e0a3800e802f027c2858344801f059400780172f4601de01b83b71509003ebd182d101ae2a2cbd182d101ae04f453297a3002e0b4406b8a790126003c0268077025e289203bc73702d213d4bd1801705a2035c54680d30a4e29f4ba284a72962539419d898f10da21bc37d847b14fe456c41c939b00ed034e90992f314fe0954540409384d22a32007d7a305a2035c007846d1511005e00b97a3006e32e400b97a305a2110200bd7a3027a3bcc00781692f4604f41818037002e0c040498e150f221994330843b26ce2d72049c0172f4600dc09e800f0126266418081690bc60474074853b067612cc07d810108e20654059835d2176034a049d7a305a204f406b8093152a2b7c5608ab3094e263a049c46d0a11005e00781692f4604f4181809f0602005c4dc8e152e85))))) (q (q (q (ReplayFast.packedGroup 6 0x4adc26780e90cf61b349ac40f58e0e00dc18780a904ae2d0405bc04d0e0e001c07a8a7d0a4e129c49e886f10725ba4b78863b150202dc0b041f7806e0c3c0548007064a2a340fb806522c6093c3988ea7017e1abc1f6861b00990fb62ea87290df647a4253949b14f90d1e0ec83f485eb0bd4055c007061e0c9401b80a9151a02ac54442f587ea07641fa8007061e0c9401b80a915162a242548c5310de300c4348346849f13d417a824e865b561c19683ec8c430c3c173461f8baa07a230ec0fb004518661809238857708fc15d8242864b003c192861889931964264461ba35a19bc8c94325800e0c9230cc13d1855185e2b6876e8397072c563840d155d072e20b840f155906f62788a8282df072c0b786790379185605780a8833b003c173820903390bf681f86c91d21007617e801c8127024c00e401180220072134c2690039033e067801c802f005c00e41b98372007206cc0d900391846a35801c8133026400e42eb85d6007208fc11f0039004e009801c899b133400e4425884a00720cac19500390b8e171801c81db03b400e45158a2a0072307c6c700390e3e1c7801c8c171dfc00e4607ad4a0072302c6cb003917eeb4c801c826b04d400e45558aaa00721bdc37b00391136226801c8a97152c00e45418a8200722f6c63d0039107e20f801c8bd725cc00e431f863e007202fc05f003917a66a1801c8bcb34fc00e453f8a7e007229ec53d0039178e60c801c8bc351e400e45db92a200720f9c1f300391736b8d801c830b061400e45c7af9e0072272c4e5003916d6645801c8b67527c00e45a9a82a00722d1ce110039167ea27801c8b2b5afc00e43c187820072143c287003916467ad801c8b1f36e400e458da0aa007214ac2950039160630d801c8aff186400e4215842a007210bc2170039063e0c7801c832f065c00e421984320072109c2130039082e105801c8423084400e40a181420072107c20f00390836106801c8413082400e41fd83fa0072100c201003907ee0fd801c831b063400e45798c2a00722bac62500390896112801c843f087c00e45738c5600722b8c629003906460c8801c8adf187c00e41998332007210dc21b0039025604a801c8137026c00e43ad9162555caac80e9118a0eb22b6c62d003912d625a801c8ad327a400e409f813e0072271c4e30039159e27690a1074104ce0998022897314dc39442e5825e0b92008c011097112d600884b484d3004413440178022005a06cc01101b1138e00884e28177004405d4099802202622b2c01113450fae00883ea884b00442124195802206521bec01106f915860088bc68ab3004450f42e380220b8a2a9c0110aa51556008909c82bb00440ae454b802228022a0c0111db1017e008805e8a7f00445ff453d8022358a29dc0111f9114de00891c88a2f00446ab428580220a12284c0110d350cae008832a89cb0044af3428b80220a2a26fc0110ca51326008912e898f00448c64485802259b223dc0110a7d11e6008884a88ef0044b8e44418022487a20ec0112b751066008961687b70044b2643d980225ab21e1c0112bbd0f0600895b88767004483b4395802217ea199c0111b790cc600890ce86470044a4c431980224f2a180c0112d610bee0088bfc85db00448c442e1802244aa07ec01101f90416008810485b300448ff42c7802246e2160c01120e10ae60089072854f004430b42958022411213fc0110ac1008e0088022840704ac9f941d985b200720e0c2a71901069602696c3190505365a38007145904961b585de80a3004424a848f00a2433c5788022808f05346798d0d081a3472022c047008a12c40e04045834a011400782ed042a04f409241c1801e069402282ed042a283409e928102450696022800f05da085475540d3828628f2023c045001e0bb410a813d1d5628342c096fc808b003c176821505ce04f401b80e9008a011c0d28489097e046c25e86f303d64134731848505724cbc8898301000e11b40698a46834b011c022800f05da085409e81a503b2070416341d9827a1bcca0e8e62834b011c022800f05da085417381a5027a1cac99786f30572398a0d2c037001e0bb410a8047027a011439586f3209a07ac1738349055e083c10c81a52c1a0e8c0d68177017e2ed4190847a834b085409e872b0de60182023c045008e12c40d284930e55069600881a5008e12c4022800f05ce0abc1768215041e086409e8257006e5e7c382870920763b6473183110e5a0bec3f881c11fba3d0415e94f903a20b820d2c011008e12c4022800f05ce0abc1768215041e086409e82570e4a0ccc0e0872b08ba124c8e4903b0be6080c18882bd034a0b82023c00f05da085409e80472c1a585403041ad9fba3d047b88e69103201ac4e741a5839a07647a740c387663792023c00f05da085409e8047294e018681d8e62808f004400782ed0c560b9c12b8477001e0bb410c8215006e186c173874f008e15442858045041e180c333806101861abc352845d0622118c1ed84e9059a0bbc0d281ad2e760c8c1388fc2835b11e42a083d909ea0a94aba8d28834b58447ee8f411ee239a47f181d12a09030e00782ed0c36085431582e70a16095c73182c101860f0c29b40c380221d3c2a891df08823792030c551001e0bb430d8219042a0b9c3a780470cce142c022820f0782) (ReplayFast.packedGroup 6 0xdc00e82570936043c1e085fb031e0cc41ae802301a20214a75839d278a10ea04bc00f097e1abc12b83250baa5c340f582090426063c0b882e7019e1264087811902260a04011841d06ba025c201906f0df2067403b8761024e226c436886f01e221548ad93192d02446c13d419d8672012c63d417184ae145a067c13d0baa07ac0c793550b12007412b80cf020e1b4423b40cf801e0b9c157813d0baa07ac0c793552e7a162410982090c3e19a425f81b70e22007400a813701f61bdc1fd86a30d42067411a8233019e53bc396935306d242cc0d681711b22365c6ca8d93033e360a0d6ce011b9636846128dd882e305c403581ef07c61ff41258d9b1b1241f46ea41719b9a37244198d8682730b1c3c84031806215dc1d88171259a1f8c00387b5012102a65548aa715362a8409c8a9c80db062c255822c808b28840258a40803b00742b68575037900760ea804500da0854192813d01521a3c00e836f1fb500762b782f704ae5bf4352909b09620072054c1d5008a15bc17b813d048e426c10a81eb001e011417b813d03aa091c82680a905ce08541928eab01d20d2400780ab00da083c10c82af035a03d45208bb906da2bba123c56f05ee095c2a5872b0e4a12c4b7e41d583aa0854110ca0d0649075610a832503aa0c420f8c539061a3afa0eac0450ade091c21b9191084e07c417b800f05ce0abc347868b0cd2083c10a821903aa032411041d583aa092c40087fd21060f8c0b88ed110f63962110c2570ade0bdc107821504320c9411f80cd0236046411084e5088e398c23186a121650886192813d0aa2246411041f1808a02a42b7843723220bdc00782e7055e1a3c3458669041e085410c84371e5a07c41f187fd049a012c1d48f4b1e9e0dcc71141f190f607c42f78e5c848f011417b866900da083c10a8219001e091c17382af04921cb412d8e5304ca396c7958f3f10f6075c5d14265839e092c40087fd21060f8c0b88f7510f639ba12dc3251e663df41388f82849308540368d4f0649091e03682151f820c92022c0450379017e0ed83fc808b0114054821504ae0c94007876703b2017c29c830d01cb403c7a482791f7d017e2b889a700bd01160548215027a095c192800f008a09acb9c82652342099c00d80e52c1a1aac3b582490a720c3412342498a3e017c3328566848f403c7a482831d65011619281d9008905867f28ec4815302f4054800f26220b9a079c00f05cd02a610a876703b204f419280a923423aaa054ce630649022600780a880db03cc09e8257006e003c12d806d02c2022468085730b022a8417382f100e1022612d806d02c203cc107800f00960222036c25b01e600dc00783a3048e001c0258249009a1024209806d017a2b1cb238aae80db100c01b806d2c0e2d6a124c2470096096c079820f001e0bdc044c03705ce11ac04442478806086401b800f056a091c12442b584b603cc2018037001e0ad402684092c0e343215ac25b01e6100c3018037001e0bdc6908697064a04f401b85a70ba6175c68f86bf05a2486a12dc25b056a013212dc20f01e6003c12d82e708d6100c10c82f5080e091c17ec4ef153a012c51742f58aea003c0a6804b18ed0bc616c96e8856b0c9412d86690089096e079840304ae003c0ec856d00be072c20a841702ca07dc0608383155503ce201821901e6091e06080d083ef001c0578ccb1a124aac0a641bd808a0c920b0c037001e15b419440f382c203cc0de81cb006e003c02686550152095c00784030c060c940fb84070816096c54d8d091a0e33b462c87311926091c2128d0484b7001c02592a3145907de007854303ee0c0c67e41f783ee093e0038a8083ef095c1928037001e092454e8d1518b21cc46858425048e34420e5c2f7009906f600781bd02cb19a420a840f060605920dec03706520edc2048ac681e7100c10c80f304720342079c575041e05842f984d30cce16742c9800f080602f407984bd071902ae01b8af700962ed2023c047000e072a036c06d081202aa0b2ced5081e33f20b0c6590cca17cc2018037016e1964332800f02c2013401b8c7d081e31e20b0c6650cb2095c2a98037009601343c58b2e81e700dc023804b009a00dc07980ab081a2d6a079c417081e2d6205bc5730ae2113c18a40ab806e2da40258d0c80db00dc5b1804b1a01019617783b28097095c03680ab01e60e14239804b015601b405b8007061e0c9454693d1103601942798527017e10ac53f40ab81e6012c05b8007015606f49e840ab80da001c12b8a8d097e1862036c0ab009602dc17882af000e0c3c192825700f20a94b2f84a92d1245e471486af104e13cc8d1825b05ce29fc541806d2362149a094c659048103d6003816481e702dc1578620816f0fd400382f5097e0d1c54581f70e9a4ab417a83f5097e001c1a38a8b03ee1c1c3a68037061e02a44758325009a03d417787912de218ec540840f2c4621ac4368877108e16ec8fc86b5147a02dc54188b705fa1b24a4084cb0e6a1ccc304860d263203cc19640b7806e0c3c0548257098e02da07ac04d07ea0bd425f8007068e2a2c0fb874d006e0c3c05484f5064a03d451e80bf048a1ad48bc831b256e22745418a8108de04a424082b52c9d03d6003804d006e0c3c0548347151613d41fa82f5097e07dc19280f51506128445b82fd2902)) (q (ReplayFast.packedGroup 6 0x110c02e8220852316643b1801d027a095c881954b1d4607f42204135803a087a07ac0c303b201dc192813d17b1036e06d812d05f1036e2ae8a28818701dc00e8325027a03cc07a8e63057e030c06d821e818703cc19280f51cc60afc0618077003a04f481d86a90886038412b821f078212cc08990d9093a0ab481c40f580ee04f42bd91072e2a4e5c37993a9130e426c378845b08ae03d409a42218202187207ac32508c6112c03b801d04ae03d481c805d020203ec197802281eb003c192836b0bae03d402b8193044104d6192813d0af6426c23180770de6115c22d8987272e5c54079801d04ae4eac00f805d026a03ecb3e802284433d044dd8fd680ef0c9475582210af604f403b909a811f15f4869405d80ea020410f4027804e01743d387b1011e5c840358e7d1cfe09d473d405d804e017203cc07914f50a3e12b80370bb20cccb80839b08750a26003804b144906061908073030228fc94d8a50850b012c53d4083873e1e22040c08101050a0601b861484f7013404b8faf1f6219b47d2423984720d7406f82cc84f33aac19240b7976a001c524405f82f205f4155402d860e04f4afc874d08a63eec2cf801f0c220b2412f84e905c65b2461081990a7e0c7c2d485b3010e032c32e8659089e5e0c00f8665055e300c24496b70a5e02dc7d2869f20463a347298f7706e600b402f40bb81760fe212dc2990491071e12d81c7049109de163864f04d70b643c4402f805e1bca0eac4bf0ab1070614d824881eb03d40e08b8c80e701cc5da418797722eec57782e51741047679892451ead00ee5f984b704d63edc13b9171006e00ec11282ab023a135c921822f26b9047625b8dd7019614ba01dc18704ae1624284803b045e33849ae403b830e162425b826b1f6e09dc8b882570e0e00dc28f801900761b4c610872b26ba0d042b085c52d42135c11f8dd7019214ba01dc03b123609dc0c38707096e147ca1a8551012a05ac22a811d0526075213bc18704ae0c02138c5ff0be60aaa135c70708725b0497b426580865d84132973c84cf54ac02486b70ff1099609e8dec84b709441ad80e128560922128c2a110ea0922126c25114cd0926007824884971a3c112424984a230aa123c0870bf508b6a1288430775086627994bc842b095c20c420f894e184a0fac257097107c613788ac83df5d2410d4079854a01e20acc0b902b1014e0bd80528127076404941dd82fe1a9413f41d584ae0caa0d6c13d06f9067e27284e2833b16641444073815e2902029c07300a6008a0c4c331059505ce63e80af14f505461518b24828715ec74a41298eaa007400782e7028605440b9812882a313d41928189009a02bc62c84d1033a34b45a8873103ba3414259819b10da14ac292840f19ee0544688419b89ea066a0cec19d0649050e192800f0286063c0cec6d91909063e0078c8083130c9455286d91551050e0a18129801e29ec0948c788287003c27a801d064a195c53d8c810286223c91386bf014a21b443784cf08361084893915b18ee31d40a2875908220ed40fa85a729dd050e0078325015e2c940958b3d190231ec44786bf2ea221b470e810909665e32094c00f02520c940578b2502562cf43aa82e7027a320463d888f0db2489c35f886b10da32149348e1d1806101c074870b294631da094c325001e02bc592812b167a1d54173813d014a007c6408c7b111e1b6435f886d190a38748ad8307180603a43ac81290e16528c0d2413b828611b2036c051027a01b4148800f05ce5ce412b8325060207c2036c00f05ce1b6c3b4813d097e014412b806d041258d40d0812700420024005800d091e552c09d8301061a14e40c4823c80db003c357805105ce1b74055813d2e720c940c7849b0232044ca8582772a9601b2055c325008a02ac0038ba12eb22eca0c7c13d2e72003c1738257064a0c041868539033a59bc007813d04ae0b9c180830d0db61da436e84bf00a23a7c751818f2a16124c29b82852c7e07f411e419d9bba37841388dba831f003c17386dd027a3a8c028954b1d3e095c1808539061a1b6c3b486cf097e062411e81fd04fe37d4a1941898b260b846fa906a824f58d4091407783b25ce2028c127009a014403b801d1e2a3c6c33c8ee0824f049c03b810f2095049e0288127042607aa093c077003a095c007853b05ce17ec0c7825707b1014603b8051027a0a3c940918080a301dc09e8325023a014436e812680a304f412b85c50b9e003c17382c10e4201dc192805108b6049e093817189863bb2093c18f020e033e06e904a80a311c400e82572096043c2aa83c100a200fc2fd4097812e19d433d9034812f409c042c66f205101de04b800f027a095c27f807703b20c0436e87690ec60b841868539009a07f404280cf1d3e4d52067c4bf003a126c087872b024e04ec10f807b140d021600e8df31bea07f425f80cf20d6043c0428127043d033e6fa906b088a0e6c11e871f1021021622281df047901de007803709fe025c00e825705ce007c03b86d10dc209fc042810101f60d7409380cf2eb608fc0d78022819f117408086e109fe1b4413f865f0bfa033c2ec90412789049e12b821327920f02042d381010a4d52067c0fb08b611741ae83e10876034203bc00f05ce303c007813d031202149aa80e90d5e01dc44d819c810b003c173801f012e) (q (ReplayFast.packedGroup 6 0x2c20f42998016176a111c00b04450a4e00584ea83e3002c0f8401180160042148c00b096906e600581b881b3002c06c428f80160baa145c00b2721004e00580128513002c8a441a9801606a2142c00b0e010a0600587a284f3002c2f4427580161792134c00b0589099e005901a84a3002c2b4424780163ab20f7c00b03dd091600582b08033002c00c42398016171a112c00b09bd087e00584788437002cafc42158016158a109c00b07850826005858e83c7002c9f741df8016086a0ecc00b057106f600587708347002c7fa419b80161dd20c7c00b0ee5062e0058f90830f002c7a3418180160aaa0bac00b1d6105c600582c882df002c7e6416380163e320aec00b1c25056e00582ca82af002c1614155801638da0a8c00b1cd5053e00590008297002c743414580163f3a03bc16f00ed050e00582fb054e48da090c12114f105060058fee827b002c7ff413b80163dca09ac5ad09524484b9541298016185a06bc00b0ada027c06b41278e92169207bc0c300161e4c079c00b1c89030e0058f94817f002c7b3404986d6161a014c049005102c60058ffc812f14bc06585328107002c1bc406f80163fe2036c00b1ff50196005876e80c3002ca1581c080a3002c77d403780160892002c00b0009009e0e7818b1e45007685e845e8017009c028800f064a01e401b814b003a002c7f08e3b1ee202f4742806f04cd01460078281006f009c007803700a20a245144051801e0a1401bc00f006e001c63e8007001e2c940038129001e01440ec814080a30144192888f10da16ec92c8007001e31ec07984a9226e03a4095800f111e21ac83d800704ae12cc63092ab190a5e4c032814e80a3001c0c7404b8b3658ba022d0891419002e05f8045004e0824005887f04560182022c04b004e030c0ec800f03da01440c380070089014600780c3006e009c02581d9064a04f40c0404b80a2012c088815f046208bc0ad404b8162025c2a2806d0106082405f887f009502fe05880830412078a058c22b00a1025e1cf80508097009c007832504aa0114025812b177251b45d94083804e0824005406d80a217fc061801d04ae03dcb8c4051804e082400e800b00a1018600e80518d220134015c02b206240bc3378faa80572aec7d7866b0cf23ec2014c02b005100fe21a842f06a500ce13c8250804f009c60793af00a1009e25f8027247a0142013c03f0d5e009c91f800f03b204ec00f801d055e12fc09e825700c20b6c8558589024e0e9cb1a97150212125424c849b0042169cb50806d009a00cc12280830c7613144578387087e100c06486670c0e238c17782bd0aca04f401b80a900e2261417e852b113e21ac33f907b276a0b7a041c01d012e032415d406d827a009c25f803f024e1264b1a90ab05b61abc91f800f03b204ec00f801d055e0c943348641112e05d405f82a302a20edc63c80831905018601f86af004e48fc00781d9209a04ea028c06d007d00ce7d78e5f1f3a3db4019806b2d520ed4449404f8a7218541a5404789b23e6201fc027097e04f419297270e4a49443828123183a0182013c4bf004e04d49288122804f12fc0a1802709fe095c39285cf05f600fc26c801d0ed900fe39285d904ae051438284ff004e173c14582fb06661c1c9b48e15063a125c249848d006e4ebc027803f0192055c21d403f8eda13540268037007e55b4023404f8ed6428201fc1d90a7202c2013c0f3028a1c1409e903b09fe12fc12b83251c2a01449b48725009a06f42e78269042a398c01f81df0426055401380c90472025a013c037097e1c942e782150e0a13fc1348257066617649b482af036e0c94068828f0cbe10ec1d1815d009e398474180271c6905761928e851cd238ec013c049004d013e1928275206e3de47b48e8f009e1fa20aac3251f123dfc13a8fb280a305140798705093613fc09e82570e3e07ac01f94350b1203ec02882c102b9051625f8727028748f40284135a75e0142098c57b072904060808e4920060dcc80441018202391c1ba900482030dc409840f78daa1b9c13f40f581ea19ec1f940f59fee19e47c640c3803e03ca055c3af0762068c7ea4083864a4fe400e8007190a140c09580070e62020c63d8c750d5e129ca79913710da03a4893819b08ca0514847824681071cc427d80f680ef1a4c02640758d2a013202ec4432729002e12b832500ee030c0ec80f521de118c02e800b0106046408d80750886117407d81012866050c881843725f901d600780c303b203d403a805d0d5e41340554083864a030c03b81d9026a03d2005c0c301ea1d8c00e832500ee076487784630ed204f4005405d864a01dc06181d901ea43bc23187630ed2007409e80830017002cb9e805c810701dc12b829100ee01d406181d911ca0c9400780f521de05540f0811b0232118c3b187690af6007409e86f5290a111c35084ed093a058c10f8083044e14e4a0f8fbe82c700e404f80c501960e841fb83990d2a58920aac32503b204d6877817080eb058c19280770186076407a90ef026a0b7423187690ec601d412b815505234f24110415580ee04d409e94c301be05520b1c037001e18540b14135806e003c30a8163026a078419280770186076407a90ef006e04f4007861508c61d8c3b4857b003a095c14881af05261bd43509199044e01e41a58fd08527) (ReplayFast.packedGroup 6 0xf5c21d836b1cee3b147698e191d2600d41fe40dd87ca39dc78e8ed30612386201dc1810bee09c497a81df0302005401c83d7055e153c2bc804d04e2179c01d823f036a06dc06e850503be06041ab813a81bb0594037403b83be06041eb85f500720054006855b066205c42a78557052a15e402680c50466079401d80cf82ca3c3201dc1df03020f5c06a40398302077c2a7855b0aae0a542bc804d04e2033c1eb803b04620b9412080c7018a030401c850506ae040406ad2f928b2586a01dc00d002a045401d8004819f11240c085f50bee033c118852128e5033e0c081df0af209c412080c7018a030405e82e5009a14d40a3803982ca402a00dc1810aae156c2a7811b0892037c00d90a109ca146c002401b8ab6155c0c0854f03be046c272801b002a00e42fa80e10312037413880cf000a00ec1188241018e031497c40cf8ab6155c0c0854f03be046c1eb82950036139400a80390bea03840c4854701aa1bbc2888e630a460d6c1f7403b817a059c099401b8ab6046c00a81df007206042fa80e10312037c22480e90bee09c42ab854f0a8e021c301851f09da0f1c2728295009a073400d8241288239e406380c5017a0ef40b980d5016e016c0a6822d0671006e2a7855b0aae06040ef811b01be11242fa851f078e139414a85f709da005401c80e103120c2c00d80c500760354288403b807605cc036c05b04ed006e0c081df0236037c2fa84490bee147c276854f0ab6155c1e384e5009a0a5400a803901c2062400d80cb019e05cc06a8511086a02dc2d5965b00d9035628282e68037005406f85f5089217dc28f84ed0036156c06a41cd88b20d5a0dcc04d1bce0ef4b2d81fe81ab088406a816b0a21046e2ad8271030217d40ef803906ba08fc08d83c1035e034c9ae830e823709c40ef80390ab60d7411f818102360f040d781cc823709c40ef80390ab60d7411f81810bee046c0dc81af0347413406941878af206020a3c09f03bd046e0c0857903be00e4138855b028e08c400282710ab60d740ef81812f56059c1e080d521fa10d4069811b03a504ee0d1813b030e52d4a164311acea034a0e6c17301a609c42ab855b0a9e139402691050b5a3d3cb0881cd1f550c3e2ab855b0a9e074c2729104861b07f40c0430383d6074c0694277944a001c13b411d890a1642013c0270239040608081ac860312a42528ace85fb13c497142f9844e0faa17ac3190d4e0dfa16bc2d702990a8e1c580b682cb059417584090546001c5634281885202da0aed40f02b9062e3a3828082c7122cb504085810a19ec336818a810b02140b14025804a0a9a178c437016d04ce19a8132856300dcb0e81de83cf0d7c05b40ab8b4e079a027c0ab0561003e007804e81b7003c06d4079801e01e2126c00f049902a600780a8829b003c0a64165801e05920fbc00f03ed069600781a485d7003c19442e7801e13e204ec00f01390b96007853885c7003c1a542d7801e0b5a16fc00f18990b760078c8485b7003c4c042d1801e25f2166c00f1a110b2e0078a9c8593003c5a442c5801e31e2151c00f1a190a860078d1a8533003c4e44283801e2a6a13ec00f185509e600789cc84ef003c5924275801e2d2a12ac00f16a908c6007830c844b003c63e4213a00e0dc4805420382f605e40f2c87f03ca034a0f1c25f0311076e07d850b0442026484641d184be055a0e2c4bb1aed06fe02f86a30d320e5434a416982d2000a0dcc02306620f0467f4083810606b61c480b6831f1354273818e832312bc98b417585ee1964947821328b6049c38684d503c609fc0fe827682e7003c216405b801e016a0a8c2570449052e0078172827f003c630413d832e00da090c00f0241030e0c6837b09fe0a840fe81ac816f09f40078c74812f1754039c18d03d501ae0078c82806312b4282809704a1009634782c2800701ac14c80030b92095c2de802500e600dc0ef85f904fe092c2e982490cd2030c826815100de061c01881a321da06e4368819102e901ce001806b004a04f4826800f000e174c0438249175a2ebc039813f0fee2eca039c00f0a02001c05b80730822129c1018254827b01ac06980bf04920a8c0a240bf801e29ea001c00f029615d403580250cd21c44bf980c300da061c0e880b7017e04ec001813d0cb61a2c0379513000e11f20a5c0250e22052a035c5d5004a095c388806b02950646141814e800715ac8608883110a0f8c3ee952700064b2a05fc56b0422054440c81bf0fca02fc433822b218204f20a5c06d030e15ac061866903021a441158231017e07140a5402584ae00940ed86910ca209d40c8853726d909d601281db0d2219a413c82750e4909e61158231018601b405f95010295076e01282490baa09e460e9741003e0034134406b8a964db2012c2570a964db43889621004a42ac10682170cd2030c0a8813b034601ac0ed86890d1e04f403795270762224a0edc0f300da0a9c0ed85b88587068c079837100dd0afe1158180816b1c1c05a40d3801e034a15ec00f153602bc19442bb801e31da15cc10f01f2048a15ac00728c5035e0bc817d01ad0ac67e98fd9076a0eba08dc5472e6503d608d81e902321682005c00b01e9017e005805e838f002c0e34271801609c2125c00b0495067e005819e8313002c0c442ad80161782155c00b0bd50a9e00583268537)))) (q (q (ReplayFast.packedGroup 6 0x13415784f7208603a4049846508c21abc26a875b119a468c2958219080605940fb80c1261d024e07787370eaa013427b809301624d3c3ae8583094e2334a7c91a30a5607340b240938eaa001c0d2401389ee02bc00381730952223c435886d102a449c8ad809300d6004c09080db2bda0acc39b921728164d5c35780e9010e180c0a9c249003207b412982b68027001c0094093800e024c0a8c1210027004c4cf409382e6024c057800702a2134413a829902ea4aac1504151855e223c436912709ee001c286929d04fa467c07491b308c25ce40088a0c81270e8c0a980cd00260484287888f10da449c43784f7255602b40a88093233e013435780e908c20cdc9cf815c81df004c09080ef0952129c0b9815d138a25b434e4233897e128427b80f1022e226c22880d90d5e0cdc19d8497054508b6003822484434d6c05b421b807a087a0b0c3cb034d02ee32d80ba81c3058407082d284270a0c20282ca840f06041ea81de83c7056402641d79ace055c090415b83ce056c0b841d38c8a4d1a0e7c575093d073606081e702b60ffa0e1c42f258906b617881ac837b0bc40264195832e06340ca41b98cb601320d1c09f033900a60b48028816b095c05a414389420bf206bc0d7028504c63518130833b15b46c7419186d60d3a0c4c36b06a9061e1b58350816f0e3405b4171870e02da0b3c381016d05761a180b682b7108c05b41598bae02da0a3c5d3016d04fe2df80b68277174405b41378b8602da099c4af016d046e1b180b682330d8405b40fb84ae09fa07ac1c3057503ce1668007158902b605682dc81c70b6c00388ee80ff05ec17c406f86ca198a02bc01f02b5012e02f89c126a24bf403780f3016e0dc47ce81d71fad004e27b8443000e038c03f806b01ea04ac488804d023218ec32d865501f6046c09d8391080e081c4ea8377109a14ac05280b7265a21ac257843704f2211c4b2811525061cbc00f82ef06b205c400981570c0e08240c8949d026e015c3c285d30095046e07182ab00990466071807f01ea2444095806b09ee001c08c80f501c604cc07d804d09ee0aac09d84072d0a04ac1c88407275a029408d413b800e0aea099c0e300fe03d4488812b00d613dc00380c1022a0bbc08dc01f048104661778115aa6a0b7207dc007058901fe0718523019a23ec003804d02d205ccac9807f049103d629180cc81c719a42918004802f13dc2928017016d037615c802281b3176405b40d5800e0af40a640cf886602da066c007029609da049c50f0ada5c5a03fc07f0e8e0b7c254888f20ca21bc4cf88690a1a1454357871501260bbc00f828a81270b4416d82dd111e21ac17b87550a625b4439c8777016101fe05f888f10d60b74aab813e8017002c058407b9d8e0132008c04326a2423c2c591f30022119c36a929d095e05e40918f3d021e038c011809304d20922008d351253a010c2c591f308ea423c13281790e5a01ec03f8011033501fe08c84dd0e8a0bd403f401180f604643969351253a010c2c591f308ea423c257826502f203341c081e9002206f426e85a0819b4d440bc821701f6010c20e407f81ea0bea03dd351211e12bc238817926a20884396929d0086162c8f98475211e419c24a80cf01aa033403d807e81ab3854874817302f21d143a1831925c1033e9a88179012a0882063c16902e501b615a82de80d72a2c003806a803707f400d405b849e0b1201fc2f7031a17041868484807312f405b4035833215bc0c0403184fe0b040f140298036077c0c08031006a15bc0148039016e0bcc16140398006174c81084bb040600e2014c031006a00a4036803f00b501b60ce94b30326034a01fc173006200a410d830500da077c0c080c5007e316a02dc1df012a026c0c0856f003609fc160805b0346031c0c482630045031e0c0803f2c51016e0ef8095013603640ac81a2805300c4bf981df030200c401a805b016e031c06281a30bae00a434b8659001d00a60db85d70d2e00fc727900d1d163d24014900a818f408406392770bae079411b8696818f034c93b96c50325016e0c081df06d60bcc01a82c2807f1a2411a81e48077084c727403985da12e201ac1df030200c421b82f30d1e02dc065815c8063006c0c081df000a00d41e780cb086a5e0c01880b726f6057201ac1df013e060400d9783000a077c0c08c0706ae020a00dc1df0302151c2a7855b0aae09c400d84e50a820a5404d8035062600e40658561000a05cc026803128b200fc05b961b00b616ac0a69287067100e613881810036156c2ab854f052a1504272854703be1584002803106ae06e201ac181003617d4138803503ca08cc3c640358a9e156c0ef80c1018a031c0c0855709ca013414a854101aa033a00dc2710ab6077c00d80352c520f0201ac187009a00d40c085f70aae156c2a7854701a600e401d85df2b4e15040b28e531f4a073c7a640398072061c0268035007709c40ff4039830e00d400d85570ab6153c2a381df030244142ef84b70a820f0404d8363180e56b201ac27103be031c11f80cb0036156c1e081af0621006e0c085570ab6153c0ef8015001a11242bc804d00720cc400d90a10a82146c28e81651bfe032c6d8401b830200e400a800d055e077c2a78579003609c42f385470076032c063823f036a06dc06e8035007e04ea01ac1df0302) (q (ReplayFast.packedGroup 6 0x1e4042856d0182002e005804c810b0134060856d04ae021409882ac810b02147c34049813a02c4060856d04ae0ab40328745093e07e436e86db05c20284a618049038a14dc08780aa8163001c12680c10ada095c8f282ad00ca1d1424f81f90db6590c17080a1038a14dc5069281031202aa04ec1290db6027417480b0818310c42178004816b00e42598188816313fc06b40af800e01e2056c2fb05590276287809c8157046484240a7803e4222052c5af0b62031c026409d8b6a0a4a04cc499016d024e04d813c80e708ac0c94007800e016e0b58050808f00b409040138a8a15240cf4009803e0482003c0070296011c004806b0026001c04940478132016c0038225019a04ac023803900e602d400984fd001201ac81f811505de0b74398886d22b61284ada9355003e042408992ed023e02940ca4099801201ac003812101b6033404e83ad008e00e4090809d00b60ae4004806b0e6e001c12e8013044a02b4250903f2bda01cc264935710d61abc9aa8603034a205414e811301320a1a04ec00900d6004c003827d0a9a0892049c27d18b2089203fc0d9067501ce00980e902860cdc02d8047000a051c0d6405b80b60024035801302e61af42528047007213f421e8007019a089428c812b207e5ca4598839310d621b409080e9066e0144016815b2f260b7c16e82c510ba1cc41f4827280b7004c22580090de601ac0b986bd029d00c600f80350061011e004806b0026011c0b986bd09465604003822d207e43c4437812110d2016c38a82490b4e16c403980d280b71bec37e8c0305b9011e0038013001201ac251958104fa08b4049804d082e004c2258051008e027c04d80cb030e575c07a404780b6011c04e837a80b708b4049804d082e004c81f825710e2229425f80d30b5e0ae403f809d0032077c30185850cfe18ec05393550226008c05980d100b608fa053c093052e1c94b9387090249027625f82b9045a004c2518257001201ac0fd801f0046048408989c30565024e00984a3001201acac08249012e034c1168257097e0ae4045807f0046044c05c935501d24dac07a809f27e9022e0fd8095006a00642bc81d480ff065c826405b83521a3c2cc8124808f03fc04d80c28013001c11280090e82016c16783071f76007c0bf858d09d201fc6f48295008e0f6c300848480ff016c0048013207e21b42dd96f70139016e009903f10da449c0908259000e09f4066800900b6133407a405b8012004c81f886d0b76016c25084fd0116063400d829f077200e40c281eb057204ec13682d900fe03fc9c2809506f5022e004917f02e6004c81f886d0b760cf402b804d082a21ac83d80e3000e0b4402d80af01b621bc41c88470a3e13f406985ad012602ac3c782ef276a16dca76810908fe043408580a5041e04d401c86b301160b140f384e08117105400984a1250618fc053864301d64b1c0458efc8157015c02687410df61c343858135052a1abc03883bf03320b640fe86008127015c02685ad082a40fc43888a50c760f6c33f860300c9016e003825c80af0bdc02f81748013004c004822d207e21b42dd80d52b6a1d1c00f805b05ee07cc307803500be113402885b5018a025407a80230226024c142807100ae097c763823f0c0206cc13f40938d5e0a5c4ee80390245016e003809302e6002406a82df002608b481f886f10d2128402685b501ea105402d86af0dae1c5409a80d304ae063429e81b10155016e116800901aa024c2da80f5009a001c0b982df0e8e004c81f886b22de02bc1428065051203b410a80570afe15c4177825f04fe016c12a87810c8a0b24060806e80b71054009903f10d6211c83d84fd000e04ac2db94ed05ba02940e9806f00b5024e11680090dbe024c07a82050161024e00486df0bda004c1168169009a105407781090226043c04981210e8e033410f812b05de4d62077c013045a002412b86df097e0b5406a85f101de15fc2b8829503ea04dca19848326d503be004822d002640fc435916f10da16ec27e825702d2013420a80cd025617c400f87470dbe211c83d8007008e01c42c682ef276a16dca76847f014a0b743c081d30c76016c300806f080209fc0f381990771035611680b18242024e056801309fa4f44066407189aa139c0cd4059845e0602004c0710026002481f886d0b760272004c013000e0024078827c801301c4049805102d2013425f8013207e050c435886d066e449c2dd8c37024216d407a8415022e08cc05882ef02b603540528009026e0464151400982b6007c077823f036a01640048171019607ba077c6670a8e09c42bf81a10136173206ac0af000e1e7c12a83f1059102c600f82090b46062c11d85510aae0304333860a8127001c13e40878b2a048200bc6bf029d004e1168007002612cc4cf4013800e05440098007133e04b427b8257002e13240b4806b0e6e03bc0499043281603a404380b101aa21ac436881522b64b0ca4186af0c0600640a981ed24b60ada06ac5132d1a14ac234821c8163035495580f2812705a40358737025a0abc27b80af0a26001c3e491270fa221b4467968d0a56520c2348183074a035416b8114802f095c157804d012601ac1c291e501d230dc893886d002e08640fb4093809a0abc27b80ef0126449c436893d0a5608640b281f70cca0732049c0ef0e6e) (ReplayFast.packedGroup 6 0x3c026405780ae0132055c0bb0099004e009804c8117022c0264031824200c402640a7835a0132014c0290099028eb2c804c81430474026409f83a2048201fc03f009900d601a804c804b0094026409982d20132001c0030099025e093804c812352cc026408f83aa0132040c19f009901fe2a5804c800b19a40024071855e01c203ed593024101de302812080df04840f9804c80d308e4026406789ca0132032c2af077d018eada812080c315e402640558d120132029c5d50099012632a804c808b170402640438b7a013201ec5cb009900ce2e4804c805b0abc11840178182005a00fc2010241007601c8170802f005ca7d85750009005e04f83dd000200da008c6970099002e006800b0122003434b800b802206dc00680170002006c00f800b007a42d4221802d006605ec13f801d008612540b14043888606dc6c29100804f009c0aa403d801600440db800d002e00b42ee85750d29002e00080110016064c0008207001a08a404c400b803e003400b8011036e000400d90b5034e110c09b8147007a05ec29b804d062e002c047403d802200ce0008192803f00440068001003d00b60088001069900ae09f804c803f00f40c940118022034c00081e0803b1a84354806080230004006803d003a010c069800d000200f4113801b036206bc006800103be025400b817b04fe008c00f82630021007e11882c704d50076021802b02f6003400b80010036034c0d881af04fe111c016801d008a07ec00f8211004600cc06f8049078a0f4c0404049a16a091c07e8248808b005c0bd827f0482014c06281d703ba09840708248803b000400d817b036209fc22381af006e077c0fd801f006623949c2801d048e092200ec2d5020a0072019c03303ba59bc12d4043801a4a8a01ec03d0083028c0ef402d80021aac35180e5038100ae0bd800d002e000400d82ef005a034c0d8802b00e20b0414d402d805a06c4069402d85de05ec00680170002006c13f802b01a606bc172801f02ae0b04131821b03bd00ae16c8138802f160c2be8076801f025c124400d800200340b38302801b000401580510196032414781df044600dc2c180430322010400f800d049607941138323001e00b2006c0cb006e010c020800d0b06064411180c9002e54f42868267052201bc27382ff0492011475540438b060582016cf491cda3a2c8068e4f00d2018a015c0010872013401580370302026c0e180cb005900ae0158001051e160c0d38191001a00f402081df18ba1bac12480a7141900ae0158439009900b60f2822b11ad00ae3348001085e00ac0d38191007a14142568250805700042c1857d030200ac010c22b03c9005e06580370b060ac2008c33103b1002e6ff8ddb0cea3812000c021002e10c401680490022092403280490b16010c05a802d2156000406c807f092e02da000c02d002e0004024858b008602d40bc81890a1648340ed808100aa155c00540558b1609940bc853700a900060248017074600b4124858b008600448558179042e1604000818900ca14dc887406580ca01aa000c06b036e01f40b986bf1cae39d4000933d00cd01f629b807e8093005c0248575004300840024049805a004402486f303560a3400b850b0b16010c05a826500fa020402ac0550133027c068408189b6027c1ef407d813e05e4243807d0159012601680170086162c02481890a161b44005c09f0015012601690ab002e162c02180b5002209940ae80d9286a02dc351849126b6041c06f83c503d201dc11b80d0804353ec00b400b80160f7c1cb80fa802f008419f8021005a162c02180b500921cb400b872502e5005e016858b008602d4008806b00420124396801704910126124812309361cac05783aa804300b4855858b0086069c024817301b21c943968020809300b4855858b0086069c008806b049202d435f805d054a00140ac804902de1cb4091404985e20262008c049002100b60409351005a063406981030b16010c0d381330022048c05580a1067e0722050d54b036a362c04c854f019e0134317802a805b00b4040858b0086069c9a88103022204cc091402d80a2028404093510206162c02181a7026600440c680d302e600b42d385ad009a0bc4110402d80d605cc0c680d300ba0aa404484a918a621bc434871b00da09dc01683450241028604089c126a10206a7d800501420202056c0e7004502062ba80ad01021a54058809f003102c610581488103010c2ba858b016a0b541328179079a0a0400c8189010202ac06e40ad87920f4c1e880ad17c6006203ec01900fa0342056c507000902ae021858b016a044c82d40a9817205b2050c09f0862073a04ec17700b902460ff804c800f001c1094085800e0c0203cc0070151018e003806280e3001c1714067800e024202ec007017d002e005859300cd002e02e800a80cf017413d4065802e05ca02ec0850aa201242de85c1275201743b281c680bb01941ee40498ada0304024818f0339012602480c100e215b4050854502d2143c12b807900ce01740df847b0966195403b85c10b3250cc3b28db301a501e60248071018215b42f181f900f242ac2e080858caa01da03cc20500e215440f8824880e303042b6807900e2068a03cc56d018201e434c804880f3095c2bd80ac80cb42ac01b40498ada01940038049049a))) (q (ReplayFast.packedGroup 4 0x124021800b02d6001a009c01300be015462d40138006004c0c68045007a006c13f40138006034c009807b006a06640394013801605ac00180070086014c069801d01960314009817b02f205f40348c5a8027010c0198067002500761118080802b001c2ab855f000600cc047401380f601d2003c007037a078c0158013004a0344001809300be005404a80230236007200ac1e301a60054aa580f6804b000c049805f016602e401180390571004e069800300aa004c05e80c504460204b628193041a08f404b802c8027034410b904c800f00940098003000e009c0af818501a60314065802f00e200b401d402f802e028ca708192804f017c0018599002a03e4087802707ce06341c7852d007e00ba013c599007a06d2003c05f0026025404d80c50006008c01b8007035e0f9c2a481990af60192003c013018a026c04a805f006e032c0558003002e05cc0c280d307ce06640dd80270552001a01bc0490b2e1664027823e8027000c1118013004a006401b818d07ce165c2cc804d03f6024c027c0a92b62008a026c5990092000c01b818d01a605cc16a804d0806032412182ef02be11242cc85a7021e50cc259804f011a3d74adb404f802e053415d82eb192604bc15487612dea4ac2026c017013a013c07a4003800605140578248801f) (q (ReplayFast.packedGroup 3 0x1c023871100da12a4004803502ee034c38d85a70b62080c0de80a70022000403d81e5046a027a009c0170006003429180070396015c04c806f00fa021c0b980010ec202140bb80d300da14a443788690e36169c05280a6801b3cbc044400b803e018400c400782d6005c0068003000e15442af8557002a0284000800b0c76330402a81b900f201641b38140801b007400381e5001a010404d80950026079402080030406330415f822b046a0914130807100461304080400d801a006a00ec0010035001e00180070406007403d80350332008200ec0070016006e15380a68027002c04140078006004c06282230102) (ReplayFast.packedGroup 2 0x16c002805100ba005c001826f000e002401a800102e6003c069800d02f2065c04580630046044c9aa96352e4e023c03f800b0196012a006c173000e002401440018006001c000808700ee063403080cb0136024449d93c900610006009806b001a314c43788690006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37510 : (runProg 6 (evenMask 217) (s37510,get4 s37510 0) p37510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  intro h8 h16 h22 h27 h30 h64 h68 h72 h76 h78 h87 h88 h91 h92 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37510 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1077,Z4689,Z1077,Z1077⟩,⟨Z2048,(R Z5459 u22 22),Z2048,Z2048⟩,⟨Z2731,Z6676,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z237 65),Z3774,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1323,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1323,Z1323⟩,⟨(R u43 Z2225 43),(R (R Z5669 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2862 u64 64),(R (R Z7109 u30 30) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4176 u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u87 Z1607 87),(R Z5209 u22 22),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2338 45),Z5763,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u43 Z3011 43),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z883,(R (R Z4475 u27 27) u91 91),Z883,Z883⟩,⟨Z1875,(R Z5324 u22 22),Z1875,Z1875⟩,⟨(R u113 Z2553 113),Z5869,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3236 u64 64),(R (R (R Z7643 u30 30) u88 88) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7834,(R u65 Z32 65)⟩,⟨(R Z1145 u88 88),(R Z5057 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2081,(R Z5502 u22 22),Z2081,Z2081⟩,⟨Z2774,(R Z6788 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨(R Z1359 u92 92),(R Z5152 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2243 43),(R (R Z5688 u27 27) u91 91),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2921 113),(R (R Z7228 u88 88) u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4236,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5246,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5781,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3092,(R Z7399 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z933,(R (R Z4500 u27 27) u91 91),Z933,Z933⟩,⟨Z1939,Z5363,Z1939,Z1939⟩,⟨(R u113 Z2616 113),Z6152,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3328,(R Z7674 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5078 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5608,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2792,(R (R Z6850 u30 30) u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3868,(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1498,(R Z5169 u78 78),Z1498,Z1498⟩,⟨(R u45 Z2299 45),(R (R Z5704 u27 27) u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2960,(R Z7302 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z693 u16 16),Z4309,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1755,Z5266,Z1755,Z1755⟩,⟨(R u49 Z2499 49),Z5804,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u109 Z3134 109),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z994,Z4534,Z994,Z994⟩,⟨Z1972,Z5407,Z1972,Z1972⟩,⟨Z2661,(R (R Z6348 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3412,(R (R Z7722 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3733,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1290,(R (R Z5099 u22 22) u78 78),Z1290,Z1290⟩,⟨Z2203,(R (R Z5653 u27 27) u91 91),Z2203,Z2203⟩,⟨(R u87 Z2831 87),(R (R Z6991 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u65 Z440 65),Z3962,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1563,(R Z5188 u78 78),Z1563,Z1563⟩,⟨(R u109 Z2322 109),Z5745,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2986,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z809 76),(R (R Z4423 u27 27) u91 91),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u107 Z1818 107),Z5284,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2521 113),Z5841,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7522 u30 30) u92 92),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4624,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1994,(R Z5440 u22 22),Z1994,Z1994⟩,⟨Z2678,(R Z6538 u92 92),Z2678,Z2678⟩,⟨Z3493,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,Z7803,(R u65 Z19 65)⟩,⟨Z1126,Z4695,Z1126,Z1126⟩,⟨Z2052,(R Z5475 u22 22),Z2052,Z2052⟩,⟨Z2745,(R (R Z6712 u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨Z256,Z3799,Z256,Z256⟩,⟨Z1340,(R (R (R Z5135 u27 27) u78 78) u91 91),Z1340,Z1340⟩,⟨(R u107 Z2229 107),(R (R Z5675 u27 27) u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2867,Z7150,Z2867,Z2867⟩⟩,⟨⟨Z512,Z4190,Z512,Z512⟩,⟨Z1614,(R Z5218 u22 22),Z1614,Z1614⟩,⟨(R u109 Z2358 109),Z5767,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u107 Z3033 107),(R Z7383 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z907,(R (R Z4488 u27 27) u91 91),Z907,Z907⟩,⟨(R Z1886 u68 68),Z5351,(R Z1886 u68 68),(R Z1886 u68 68)⟩,⟨(R u113 Z2557 113),(R (R Z5984 u68 68) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3258 u128 128),(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R Z7841 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u87 Z1186 87),(R Z5063 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2087,(R (R Z5587 u27 27) u91 91),Z2087,Z2087⟩,⟨Z2778,(R Z6801 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z318,Z3831,Z318,Z318⟩,⟨Z1431,(R Z5156 u78 78),Z1431,Z1431⟩,⟨(R u43 Z2248 43),(R (R Z5692 u27 27) u91 91),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u113 Z2934 113),(R Z7251 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R (R Z4265 u27 27) u91 91),Z618,Z618⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R Z5250 u27 27) u91 91),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5785,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3102 u92 92),(R (R Z7410 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z4504 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1949,Z5371,Z1949,Z1949⟩,⟨Z2634,(R Z6264 u16 16),Z2634,Z2634⟩,⟨Z3353,(R Z7679 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5083 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5613,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2804,(R Z6857 u68 68),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z388 72),Z3875,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1516,(R Z5174 u78 78),Z1516,Z1516⟩,⟨(R u45 Z2307 45),Z5708,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2965,(R (R Z7320 u16 16) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4322 u22 22) u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1772,Z5270,Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z5814,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u109 Z3143 109),(R (R Z7467 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z998,Z4566,Z998,Z998⟩,⟨Z1980,Z5411,Z1980,Z1980⟩,⟨Z2665,Z6424,Z2665,Z2665⟩,⟨Z3451,(R (R Z7734 u30 30) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1304 u91 91),(R Z5118 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2210 43),(R (R Z5657 u27 27) u91 91),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2840,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z459,(R Z4140 u78 78),Z459,Z459⟩,⟨(R Z1569 u78 78),(R Z5192 u78 78),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2326 109),Z5751,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2990,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u76 (R u72 Z820 72) 76),Z4451,(R u76 (R u72 Z820 72) 76),(R u76 (R u72 Z820 72) 76)⟩,⟨Z1833,Z5293,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z5850,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3203,(R (R Z7566 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4640,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2008,(R (R (R Z5445 u22 22) u27 27) u91 91),Z2008,Z2008⟩,⟨(R u49 Z2682 49),(R Z6577 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3500,(R Z7770 u30 30),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,Z7818,(R u65 Z23 65)⟩,⟨Z1131,Z4702,Z1131,Z1131⟩,⟨Z2060,(R Z5485 u22 22),Z2060,Z2060⟩,⟨(R Z2757 u22 22),(R (R (R Z6769 u16 16) u68 68) u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),Z3813,(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1350,(R Z5139 u78 78),Z1350,Z1350⟩,⟨(R u107 Z2235 107),(R (R Z5679 u27 27) u91 91),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7184 u16 16),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4207 u27 27) u91 91),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1630,Z5236,Z1630,Z1630⟩,⟨(R Z2381 u78 78),Z5771,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3052,(R Z7389 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z922,(R (R Z4492 u27 27) u91 91),Z922,Z922⟩,⟨(R u45 Z1892 45),(R (R Z5355 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z6032,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3263,(R (R Z7657 u30 30) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R (R Z7847 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u87 Z1190 87),(R Z5067 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u72 Z2091 72),(R (R Z5591 u27 27) u91 91),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2782,(R (R Z6824 u68 68) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u72 Z328 72),Z3854,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1477,(R Z5161 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2271 107),(R (R Z5696 u27 27) u91 91),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2947,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u109 Z657 109),Z4269,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5254 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,Z5789,Z2483,Z2483⟩,⟨(R u45 Z3108 45),(R (R Z7424 u88 88) u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4510 u27 27) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1956,Z5375,Z1956,Z1956⟩,⟨Z2648,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2648,Z2648⟩,⟨Z3373,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5087 u78 78),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2177,Z5639,Z2177,Z2177⟩,⟨(R u87 Z2817 87),(R (R (R Z6868 u64 64) u68 68) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),Z3880,(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨Z1547,(R Z5179 u78 78),Z1547,Z1547⟩,⟨(R u45 Z2312 45),Z5719,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2975,(R Z7325 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R Z748 u16 16),(R Z4348 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,Z5274,Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z5827,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3151 109),(R (R Z7485 u64 64) u128 128),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1002,Z4592,Z1002,Z1002⟩,⟨Z1986,Z5417,Z1986,Z1986⟩,⟨Z2670,(R (R Z6456 u88 88) u92 92),Z2670,Z2670⟩,⟨Z3458,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3761,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1309,(R Z5123 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2216 43),(R (R Z5661 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2846,(R (R Z7026 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z478,(R (R (R Z4144 u27 27) u78 78) u91 91),Z478,Z478⟩,⟨Z1575,Z5199,Z1575,Z1575⟩,⟨(R u45 Z2330 45),Z5755,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2994,(R (R Z7364 u16 16) u30 30),Z2994,Z2994⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z5301,Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z5857,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3207 u128 128),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z4666,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2020,(R (R (R Z5449 u22 22) u27 27) u91 91),Z2020,Z2020⟩,⟨(R u49 Z2699 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3517,(R Z7776 u30 30),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R (R Z7829 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1141,Z4712,Z1141,Z1141⟩,⟨Z2076,(R Z5495 u22 22),Z2076,Z2076⟩,⟨Z2769,(R (R (R (R Z6778 u16 16) u64 64) u68 68) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z283,Z3821,Z283,Z283⟩,⟨(R Z1354 u92 92),(R Z5148 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2239 107),(R (R Z5684 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7196,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u76 Z592 76),Z4220,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5241,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5777,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3075 u64 64),(R Z7393 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z927,(R (R Z4496 u27 27) u91 91),Z927,Z927⟩,⟨(R u109 Z1925 109),(R (R Z5359 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3322,(R Z7663 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1194 87),(R Z5071 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u72 Z2095 72),(R (R Z5595 u27 27) u91 91),(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2786,(R (R Z6843 u68 68) u92 92),Z2786,Z2786⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3861,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1493,(R Z5165 u78 78),Z1493,Z1493⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z5700 u27 27) u91 91),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2953,(R (R Z7292 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R u109 Z664 109),Z4299,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1742,Z5258,Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z5797,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3117 45),Z7438,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z990,Z4520,Z990,Z990⟩,⟨Z1965,Z5379,Z1965,Z1965⟩,⟨Z2653,(R Z6312 u92 92),Z2653,Z2653⟩,⟨Z3382,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1276 u27 27),(R (R Z5094 u22 22) u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2199,Z5646,Z2199,Z2199⟩,⟨(R u87 Z2822 87),(R Z6925 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1554,(R Z5183 u78 78),Z1554,Z1554⟩,⟨(R u109 Z2317 109),Z5739,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2982,(R (R Z7337 u16 16) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z774,(R Z4364 u22 22),Z774,Z774⟩,⟨Z1784,Z5278,Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z5834,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7506 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z1007,Z4608,Z1007,Z1007⟩,⟨Z1990,(R Z5435 u22 22),Z1990,Z1990⟩,⟨Z2674,(R Z6476 u88 88),Z2674,Z2674⟩,⟨Z3467,(R Z7755 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1316,Z1316⟩,⟨(R u43 Z2221 43),(R (R Z5665 u27 27) u91 91),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2853,(R (R Z7081 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z488 76),(R Z4166 u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u87 Z1600 87),Z5204,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2334 45),Z5759,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2998,(R (R Z7368 u16 16) u30 30),Z2998,Z2998⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4471 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,Z5310,Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z5864,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,(R (R Z7632 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u87 Z1070 87),Z4678,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2043,(R (R (R Z5453 u22 22) u27 27) u91 91),Z2043,Z2043⟩,⟨(R u113 Z2714 113),(R (R Z6649 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3524,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3548,Z7797,(R u1 Z4 1)⟩,⟨(R u87 Z1082 87),Z4691,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2049,(R Z5460 u22 22),Z2049,Z2049⟩,⟨Z2734,Z6696,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1327,Z1327⟩,⟨(R u107 Z2226 107),(R (R Z5670 u27 27) u91 91),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2864 u64 64),(R (R Z7127 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4180 u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1608,(R (R (R Z5210 u22 22) u27 27) u91 91),Z1608,Z1608⟩,⟨(R u45 Z2339 45),Z5764,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u43 Z3016 43),(R Z7377 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4476 u27 27) u91 91),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1877,(R (R Z5340 u27 27) u91 91),Z1877,Z1877⟩,⟨(R u113 Z2554 113),(R Z5956 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3237,(R (R Z7646 u88 88) u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R (R Z7836 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1146,(R Z5060 u78 78),Z1146,Z1146⟩,⟨(R u72 Z2082 72),(R Z5503 u22 22),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2775,(R (R (R Z6792 u64 64) u68 68) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R Z298 u78 78),Z3828,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1424,(R Z5153 u78 78),Z1424,Z1424⟩,⟨(R u43 Z2244 43),(R (R Z5689 u27 27) u91 91),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2924 113),Z7242,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),Z4240,(R (R u76 (R Z615 u68 68) 76) u92 92),(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5247 u27 27) u91 91),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2435,Z5782,Z2435,Z2435⟩,⟨(R Z3099 u128 128),(R Z7401 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z934,(R (R Z4501 u27 27) u91 91),Z934,Z934⟩,⟨Z1943,Z5365,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3337,(R Z7675 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5080 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5610,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2793,(R (R Z6851 u30 30) u68 68),Z2793,Z2793⟩⟩,⟨⟨(R u87 Z346 87),Z3870,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1513,(R Z5170 u78 78),Z1513,Z1513⟩,⟨(R u45 Z2300 45),(R (R Z5705 u27 27) u91 91),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2961,(R Z7303 u16 16),Z2961,Z2961⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4311,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1768,Z5267,Z1768,Z1768⟩,⟨(R u49 Z2505 49),Z5806,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3137 109),(R Z7453 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z995,Z4536,Z995,Z995⟩,⟨Z1975,Z5408,Z1975,Z1975⟩,⟨Z2662,(R Z6356 u88 88),Z2662,Z2662⟩,⟨Z3415,(R (R Z7731 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3735,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1299,(R (R Z5101 u22 22) u78 78),Z1299,Z1299⟩,⟨Z2204,(R (R Z5654 u27 27) u91 91),Z2204,Z2204⟩,⟨(R u87 Z2832 87),(R Z6994 u92 92),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4124 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1566 u78 78),(R Z5189 u78 78),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u109 Z2323 109),Z5746,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2987,(R Z7345 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z810 76),(R (R Z4424 u27 27) u91 91),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u107 Z1819 107),Z5287,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2522,Z5842,Z2522,Z2522⟩,⟨Z3191,(R Z7525 u92 92),Z3191,Z3191⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4628,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1995,(R Z5442 u22 22),Z1995,Z1995⟩,⟨Z2679,(R Z6540 u92 92),Z2679,Z2679⟩,⟨Z3495,(R (R (R Z7767 u64 64) u92 92) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R (R Z7807 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1127,Z4696,Z1127,Z1127⟩,⟨Z2054,(R Z5476 u22 22),Z2054,Z2054⟩,⟨Z2746,(R (R (R Z6730 u64 64) u68 68) u128 128),Z2746,Z2746⟩⟩,⟨⟨Z265,Z3800,Z265,Z265⟩,⟨Z1341,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1341,Z1341⟩,⟨(R u107 Z2230 107),(R (R Z5676 u27 27) u91 91),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2869,(R (R Z7151 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z525 43),Z4202,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1618 87),(R Z5219 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),Z5768,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u107 Z3037 107),(R Z7384 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4489 u27 27) u91 91),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1887 u68 68),(R (R Z5352 u27 27) u91 91),(R Z1887 u68 68),(R Z1887 u68 68)⟩,⟨(R u113 Z2558 113),(R (R Z5992 u68 68) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3260 u128 128),(R (R Z7653 u30 30) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R (R Z7842 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R u87 Z1187 87),(R Z5064 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u72 Z2088 72),(R (R Z5588 u27 27) u91 91),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2779,(R (R (R Z6805 u64 64) u68 68) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3842,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R (R Z1434 u12 12) u27 27),(R Z5157 u78 78),(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u43 Z2250 43),(R (R Z5693 u27 27) u91 91),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4266 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1678,(R (R Z5251 u27 27) u91 91),Z1678,Z1678⟩,⟨(R (R Z2459 u16 16) u64 64),Z5786,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7417,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4506 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1950,Z5372,Z1950,Z1950⟩,⟨Z2645,(R Z6269 u16 16),Z2645,Z2645⟩,⟨Z3357,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3683,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z5084 u78 78),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨Z2155,Z5614,Z2155,Z2155⟩,⟨(R Z2809 u23 23),(R Z6858 u68 68),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u72 Z394 72),Z3876,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1517,(R Z5175 u78 78),Z1517,Z1517⟩,⟨(R u45 Z2309 45),Z5709,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2968,(R Z7321 u16 16),Z2968,Z2968⟩⟩,⟨⟨Z724,(R (R (R Z4323 u22 22) u27 27) u91 91),Z724,Z724⟩,⟨Z1774,Z5271,Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z5815,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 Z3145 109),(R (R Z7473 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z999,Z4568,Z999,Z999⟩,⟨Z1981,Z5413,Z1981,Z1981⟩,⟨Z2667,Z6432,Z2667,Z2667⟩,⟨Z3452,(R (R Z7736 u30 30) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1305,(R Z5119 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2212 43),(R (R Z5658 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2841,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z466,(R (R (R Z4141 u27 27) u78 78) u91 91),Z466,Z466⟩,⟨(R Z1570 u78 78),(R (R Z5196 u27 27) u91 91),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2327 109),Z5752,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2991,(R (R Z7354 u16 16) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u76 (R u72 Z821 72) 76),Z4452,(R u76 (R u72 Z821 72) 76),(R u76 (R u72 Z821 72) 76)⟩,⟨Z1837,Z5295,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z5853,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3204,(R (R Z7569 u30 30) u88 88),Z3204,Z3204⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4644,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z2012,(R (R (R Z5446 u22 22) u27 27) u91 91),Z2012,Z2012⟩,⟨(R u49 Z2687 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3501,(R Z7771 u30 30),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,Z7819,(R u65 Z24 65)⟩,⟨Z1138,Z4703,Z1138,Z1138⟩,⟨Z2061,(R Z5487 u22 22),Z2061,Z2061⟩,⟨Z2762,(R (R (R Z6770 u16 16) u30 30) u68 68),Z2762,Z2762⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3816,(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1351,(R Z5144 u78 78),Z1351,Z1351⟩,⟨(R u107 Z2236 107),(R (R Z5681 u27 27) u91 91),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2889 u88 88),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4208 u27 27) u91 91),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5238,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5772,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3067,(R Z7390 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z923,(R (R Z4493 u27 27) u91 91),Z923,Z923⟩,⟨Z1913,(R (R Z5356 u27 27) u91 91),Z1913,Z1913⟩,⟨(R u113 Z2602 113),(R Z6056 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3317,(R (R Z7658 u30 30) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R (R Z7848 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u87 Z1191 87),(R Z5068 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2092,(R (R Z5592 u27 27) u91 91),Z2092,Z2092⟩,⟨Z2783,(R (R (R (R Z6828 u64 64) u68 68) u88 88) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3858,(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R Z1489 u30 30),(R Z5162 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z5697 u27 27) u91 91),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2949,(R (R Z7271 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u109 Z659 109),Z4271,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5255 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u128 128),Z5791,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u45 Z3111 45),(R Z7428 u88 88),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4511 u27 27) u91 91),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1959,Z5376,Z1959,Z1959⟩,⟨Z2650,Z6296,Z2650,Z2650⟩,⟨Z3375,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,(R (R Z5089 u22 22) u78 78),Z1254,Z1254⟩,⟨Z2178,Z5642,Z2178,Z2178⟩,⟨Z2818,(R (R (R Z6873 u64 64) u68 68) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z3881,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1549,(R Z5180 u78 78),Z1549,Z1549⟩,⟨(R u109 Z2314 109),Z5731,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2976,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z749 u16 16),(R Z4350 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,Z5275,Z1780,Z1780⟩,⟨(R u113 Z2513 113),Z5828,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3153,(R (R Z7487 u64 64) u128 128),Z3153,Z3153⟩⟩,⟨⟨Z1003,Z4596,Z1003,Z1003⟩,⟨Z1987,(R (R (R Z5431 u22 22) u27 27) u91 91),Z1987,Z1987⟩,⟨Z2671,(R Z6464 u88 88),Z2671,Z2671⟩,⟨Z3460,(R Z7748 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1310,(R Z5124 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2217 43),(R (R Z5662 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2847,(R (R Z7035 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z479,(R Z4156 u78 78),Z479,Z479⟩,⟨Z1576,Z5200,Z1576,Z1576⟩,⟨(R u45 Z2331 45),Z5756,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2995,(R (R Z7365 u16 16) u30 30),Z2995,Z2995⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4468,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,Z5302,Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z5858,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3208 u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z4673,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2021,(R (R (R Z5450 u22 22) u27 27) u91 91),Z2021,Z2021⟩,⟨(R u113 Z2708 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3519,(R Z7777 u30 30),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R (R Z7831 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),Z4716,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2078,(R Z5496 u22 22),Z2078,Z2078⟩,⟨Z2770,(R Z6779 u68 68),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z285 72),Z3823,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1355 u92 92),(R Z5149 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2240 107),(R (R Z5685 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u49 Z2898 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u76 Z604 76),Z4224,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5242,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5778,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3077 u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z930,(R (R Z4497 u27 27) u91 91),Z930,Z930⟩,⟨(R u109 Z1930 109),(R (R Z5360 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),(R Z6124 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3323,(R Z7664 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5072 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2096,(R (R Z5596 u27 27) u91 91),Z2096,Z2096⟩,⟨Z2787,(R (R (R (R Z6847 u64 64) u68 68) u92 92) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z333 72),Z3862,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1494,(R Z5166 u78 78),Z1494,Z1494⟩,⟨(R u107 Z2276 107),(R (R Z5701 u27 27) u91 91),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2957,(R (R Z7295 u16 16) u88 88),Z2957,Z2957⟩⟩,⟨⟨(R Z665 u78 78),Z4302,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1743,Z5262,Z1743,Z1743⟩,⟨(R u49 Z2491 49),Z5798,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3119 45),(R (R Z7443 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z991,Z4524,Z991,Z991⟩,⟨Z1966,Z5381,Z1966,Z1966⟩,⟨Z2654,Z6318,Z2654,Z2654⟩,⟨Z3384,(R Z7697 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3715,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1278 u27 27),(R (R Z5096 u22 22) u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2200,Z5647,Z2200,Z2200⟩,⟨(R u87 Z2823 87),Z6940,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1556,(R Z5185 u78 78),Z1556,Z1556⟩,⟨(R u109 Z2319 109),Z5740,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2983,(R (R Z7338 u16 16) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z775,(R Z4368 u22 22),Z775,Z775⟩,⟨(R u43 Z1789 43),Z5280,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),Z5835,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7507 u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z1008,Z4612,Z1008,Z1008⟩,⟨Z1991,(R Z5437 u22 22),Z1991,Z1991⟩,⟨Z2675,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2675,Z2675⟩,⟨Z3488,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3767,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1317,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1317,Z1317⟩,⟨(R u43 Z2222 43),(R (R Z5666 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2856,Z7096,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z489 76),(R Z4168 u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1601,Z5205,Z1601,Z1601⟩,⟨(R u45 Z2335 45),Z5760,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2999,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4472 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1861,Z5311,Z1861,Z1861⟩,⟨(R u113 Z2550 113),Z5865,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3232 u64 64),(R (R Z7633 u88 88) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z1071 87),Z4680,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2044,(R Z5455 u22 22),Z2044,Z2044⟩,⟨(R u113 Z2718 113),Z6657,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3525,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,Z7798,(R u1 Z8 1)⟩,⟨(R u87 Z1083 87),Z4692,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2050,(R Z5461 u22 22),Z2050,Z2050⟩,⟨Z2736,(R (R Z6708 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨(R Z1329 u30 30),(R (R (R Z5133 u27 27) u78 78) u91 91),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u107 Z2227 107),(R (R Z5671 u27 27) u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2865 u64 64),(R (R (R Z7136 u64 64) u92 92) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z505,(R Z4184 u78 78),Z505,Z505⟩,⟨(R u87 Z1612 87),(R Z5211 u22 22),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),Z5765,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u107 Z3028 107),(R Z7379 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4480 u27 27) u91 91),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1884,Z5341,Z1884,Z1884⟩,⟨(R u113 Z2555 113),(R Z5972 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3250,(R (R Z7647 u88 88) u92 92),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z35,Z3617,Z7837,Z35⟩,⟨(R Z1147 u88 88),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2084 72),(R Z5505 u22 22),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2776,(R (R Z6794 u68 68) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,⟨Z1426,(R Z5154 u78 78),Z1426,Z1426⟩,⟨(R u43 Z2245 43),(R (R Z5690 u27 27) u91 91),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u113 Z2928 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4250,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z5248 u27 27) u91 91),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R Z2456 u64 64),Z5783,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7405,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z936,(R (R Z4502 u27 27) u91 91),Z936,Z936⟩,⟨Z1946,Z5367,Z1946,Z1946⟩,⟨Z2626,(R (R Z6257 u16 16) u30 30),Z2626,Z2626⟩,⟨Z3351,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3677,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1219,(R Z5081 u78 78),Z1219,Z1219⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5611,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2795,(R (R (R (R Z6855 u30 30) u64 64) u68 68) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z381 72),Z3873,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1514,(R Z5171 u78 78),Z1514,Z1514⟩,⟨(R u45 Z2301 45),(R (R Z5706 u27 27) u91 91),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2962,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4320 u22 22),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1769,Z5268,Z1769,Z1769⟩,⟨(R u113 Z2506 113),Z5807,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3139 109),(R Z7459 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z996,Z4556,Z996,Z996⟩,⟨Z1976,Z5409,Z1976,Z1976⟩,⟨Z2663,(R Z6364 u92 92),Z2663,Z2663⟩,⟨Z3417,(R (R Z7732 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3739,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1301 u91 91),(R (R (R Z5115 u27 27) u78 78) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2205,(R (R Z5655 u27 27) u91 91),Z2205,Z2205⟩,⟨(R u87 Z2833 87),(R Z6995 u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4126 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1567,(R Z5190 u78 78),Z1567,Z1567⟩,⟨(R u109 Z2324 109),Z5747,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2988,(R Z7349 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R u72 Z811 72),Z4448,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u107 Z1827 107),Z5289,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2523 49),Z5843,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3193,(R Z7526 u92 92),Z3193,Z3193⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4632,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1996,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1996,Z1996⟩,⟨Z2680,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2680,Z2680⟩,⟨Z3496,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R (R Z7811 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1128,Z4700,Z1128,Z1128⟩,⟨Z2055,(R Z5478 u22 22),Z2055,Z2055⟩,⟨Z2748,(R (R Z6764 u16 16) u68 68),Z2748,Z2748⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3810,(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1342,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1342,Z1342⟩,⟨(R u107 Z2233 107),(R (R Z5677 u27 27) u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2872,(R (R Z7162 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z530 43),Z4204,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1621 u91 91),(R Z5221 u22 22),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2361 109),Z5769,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u107 Z3042 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z920,(R (R Z4490 u27 27) u91 91),Z920,Z920⟩,⟨(R Z1888 u68 68),(R (R Z5353 u27 27) u91 91),(R Z1888 u68 68),(R Z1888 u68 68)⟩,⟨(R u49 Z2576 49),(R Z6000 u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3261 u128 128),(R (R Z7654 u30 30) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,Z7843,(R u1 Z39 1)⟩,⟨(R u87 Z1188 87),(R Z5065 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2089,(R (R Z5589 u27 27) u91 91),Z2089,Z2089⟩,⟨Z2780,(R (R (R Z6819 u68 68) u88 88) u92 92),Z2780,Z2780⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3845,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R Z1437 u12 12) u27 27),(R Z5158 u78 78),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u107 Z2269 107),(R (R Z5694 u27 27) u91 91),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2942,(R Z7257 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4267 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5252 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5787,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z960 u27 27),(R (R Z4508 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1953,Z5373,Z1953,Z1953⟩,⟨Z2646,(R Z6285 u16 16),Z2646,Z2646⟩,⟨Z3359,(R Z7682 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3684,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z5085 u78 78),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z2175,Z5615,Z2175,Z2175⟩,⟨(R Z2810 u23 23),(R Z6861 u68 68),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u72 (R Z400 u68 68) 72) u88 88),Z3878,(R (R u72 (R Z400 u68 68) 72) u88 88),(R (R u72 (R Z400 u68 68) 72) u88 88)⟩,⟨Z1518,(R Z5176 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2310 45),Z5712,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2970,(R (R Z7323 u16 16) u30 30),Z2970,Z2970⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4324 u22 22) u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,Z5272,Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z5818,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 Z3147 109),(R (R Z7478 u64 64) u128 128),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1000,Z4586,Z1000,Z1000⟩,⟨Z1982,Z5414,Z1982,Z1982⟩,⟨Z2668,Z6436,Z2668,Z2668⟩,⟨Z3454,(R (R Z7739 u30 30) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3759,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1306 u91 91),(R Z5120 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2213 43),(R (R Z5659 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2843,(R (R Z7015 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z476,(R (R (R Z4142 u27 27) u78 78) u91 91),Z476,Z476⟩,⟨(R Z1571 u78 78),Z5197,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2328 109),Z5753,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2992,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z822 76),Z4460,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1841,Z5297,Z1841,Z1841⟩,⟨(R u49 Z2527 49),Z5855,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3205 u128 128),(R (R (R Z7577 u64 64) u88 88) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1042,Z4648,Z1042,Z1042⟩,⟨Z2017,(R (R (R Z5447 u22 22) u27 27) u91 91),Z2017,Z2017⟩,⟨(R u49 Z2688 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3505,(R Z7774 u30 30),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7822 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1139,Z4704,Z1139,Z1139⟩,⟨Z2063,(R Z5491 u22 22),Z2063,Z2063⟩,⟨Z2764,(R (R Z6771 u16 16) u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z276 72),Z3817,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1352,(R Z5145 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2237 107),(R (R Z5682 u27 27) u91 91),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7190 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4210,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5239,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5773,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3073 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z924,(R (R Z4494 u27 27) u91 91),Z924,Z924⟩,⟨(R u109 Z1918 109),(R (R Z5357 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),Z6076,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3319,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R (R Z7850 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u87 Z1192 87),(R Z5069 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u72 Z2093 72),(R (R Z5593 u27 27) u91 91),(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2784,(R (R (R Z6838 u64 64) u68 68) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z330 72),Z3859,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1490 u30 30),(R Z5163 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2273 107),(R (R Z5698 u27 27) u91 91),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2950,(R (R Z7286 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R u109 Z660 109),Z4274,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5256 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2485 u128 128),Z5792,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u45 Z3113 45),(R Z7429 u88 88),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z986 u91 91),(R (R Z4512 u27 27) u91 91),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1962,Z5377,Z1962,Z1962⟩,⟨Z2651,(R Z6301 u88 88),Z2651,Z2651⟩,⟨Z3378,(R (R Z7688 u30 30) u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),Z1260,Z1260⟩,⟨Z2180,Z5643,Z2180,Z2180⟩,⟨(R u87 Z2820 87),(R (R (R Z6880 u64 64) u68 68) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R u72 (R Z404 u68 68) 72) u88 88),Z3882,(R (R u72 (R Z404 u68 68) 72) u88 88),(R (R u72 (R Z404 u68 68) 72) u88 88)⟩,⟨Z1550,(R Z5181 u78 78),Z1550,Z1550⟩,⟨(R u109 Z2315 109),Z5732,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2978,(R (R (R Z7333 u16 16) u88 88) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z772,(R Z4352 u22 22),Z772,Z772⟩,⟨Z1781,Z5276,Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z5830,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3158,(R (R Z7488 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z1005,Z4600,Z1005,Z1005⟩,⟨Z1988,(R Z5432 u22 22),Z1988,Z1988⟩,⟨Z2672,(R Z6466 u88 88),Z2672,Z2672⟩,⟨Z3462,(R Z7750 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1311,(R Z5125 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2218 43),(R (R Z5663 u27 27) u91 91),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2850,(R (R Z7036 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R Z480 u12 12),(R Z4158 u78 78),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1582,Z5202,Z1582,Z1582⟩,⟨(R u45 Z2332 45),Z5757,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2996,(R (R Z7366 u16 16) u30 30),Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4469 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z5307,Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z5859,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3209,Z7612,Z3209,Z3209⟩⟩,⟨⟨(R Z1067 u22 22),Z4675,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2032,(R (R (R Z5451 u22 22) u27 27) u91 91),Z2032,Z2032⟩,⟨(R u113 Z2712 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3521,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R (R Z7832 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1143 u88 88),Z4724,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u72 Z2079 72),(R Z5498 u22 22),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2771,(R (R Z6781 u68 68) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z286 72),Z3825,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1356 u92 92),(R Z5150 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2241 107),(R (R Z5686 u27 27) u91 91),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u49 Z2902 49),(R Z7205 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),Z4226,(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1654,Z5244,Z1654,Z1654⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5779,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3078 u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z931,(R (R Z4498 u27 27) u91 91),Z931,Z931⟩,⟨(R u109 Z1931 109),(R (R Z5361 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z6136 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3325,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5076 u27 27) u78 78) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5597 u27 27) u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2789,(R (R Z6848 u30 30) u68 68),Z2789,Z2789⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z3863,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1495,(R Z5167 u78 78),Z1495,Z1495⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z5702 u27 27) u91 91),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2958,(R (R Z7297 u16 16) u92 92),Z2958,Z2958⟩⟩,⟨⟨Z676,Z4304,Z676,Z676⟩,⟨Z1748,Z5263,Z1748,Z1748⟩,⟨(R u49 Z2495 49),Z5802,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3121 45),(R (R Z7444 u30 30) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z992,Z4530,Z992,Z992⟩,⟨Z1967,Z5389,Z1967,Z1967⟩,⟨Z2659,Z6320,Z2659,Z2659⟩,⟨Z3385,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3716,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1286,(R (R Z5097 u22 22) u78 78),Z1286,Z1286⟩,⟨Z2201,Z5648,Z2201,Z2201⟩,⟨(R u87 Z2828 87),Z6943,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1558,(R Z5186 u78 78),Z1558,Z1558⟩,⟨(R u109 Z2320 109),Z5742,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2984,(R (R Z7339 u16 16) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z776,(R (R Z4421 u27 27) u91 91),Z776,Z776⟩,⟨(R u43 Z1801 43),Z5281,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2518 113),Z5838,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7511 u64 64) u88 88) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z1009,Z4616,Z1009,Z1009⟩,⟨Z1992,(R Z5438 u22 22),Z1992,Z1992⟩,⟨Z2676,Z6502,Z2676,Z2676⟩,⟨Z3489,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3769,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1321,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1321,Z1321⟩,⟨(R u43 Z2223 43),(R (R Z5667 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2859,(R Z7097 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z495,(R Z4170 u78 78),Z495,Z495⟩,⟨Z1602,Z5206,Z1602,Z1602⟩,⟨(R u45 Z2336 45),Z5761,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u43 Z3005 43),(R Z7370 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4473 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1862,Z5312,Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z5867,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3234 u64 64),(R Z7637 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u87 Z1072 87),Z4684,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2046,(R Z5456 u22 22),Z2046,Z2046⟩,⟨(R u113 Z2719 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3545,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R (R Z7802 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1093,Z4693,Z1093,Z1093⟩,⟨Z2051,(R Z5463 u22 22),Z2051,Z2051⟩,⟨Z2742,(R (R Z6710 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨Z247,Z3795,Z247,Z247⟩,⟨Z1338,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1338,Z1338⟩,⟨(R u107 Z2228 107),(R (R Z5674 u27 27) u91 91),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2866 u64 64),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4188 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u87 Z1613 87),(R Z5216 u22 22),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2357 109),Z5766,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u107 Z3031 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4484 u27 27) u91 91),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1885 u68 68),Z5347,(R Z1885 u68 68),(R Z1885 u68 68)⟩,⟨(R u113 Z2556 113),(R Z5980 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3252,(R (R Z7648 u88 88) u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R (R Z7839 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u87 Z1185 87),(R Z5062 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u72 Z2085 72),(R Z5507 u22 22),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2777,(R (R Z6796 u68 68) u92 92),Z2777,Z2777⟩⟩,⟨⟨Z315,Z3830,Z315,Z315⟩,⟨Z1428,(R Z5155 u78 78),Z1428,Z1428⟩,⟨(R u43 Z2247 43),(R (R Z5691 u27 27) u91 91),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u113 Z2930 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4252,(R (R u76 (R Z617 u68 68) 76) u92 92),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z5249 u27 27) u91 91),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R Z2457 u16 16),Z5784,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7406,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z4503 u27 27) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1947,Z5369,Z1947,Z1947⟩,⟨Z2628,(R Z6261 u16 16),Z2628,Z2628⟩,⟨Z3352,(R Z7678 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z5082 u78 78),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5612,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2801,(R Z6856 u68 68),Z2801,Z2801⟩⟩,⟨⟨(R u72 Z383 72),Z3874,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1515,(R Z5173 u78 78),Z1515,Z1515⟩,⟨(R u45 Z2306 45),(R (R Z5707 u27 27) u91 91),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2963,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2963,Z2963⟩⟩,⟨⟨(R Z696 u30 30),(R (R (R Z4321 u22 22) u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1771,Z5269,Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z5811,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3141 109),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z997,Z4560,Z997,Z997⟩,⟨Z1979,Z5410,Z1979,Z1979⟩,⟨Z2664,(R Z6401 u88 88),Z2664,Z2664⟩,⟨Z3418,(R (R Z7733 u30 30) u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3741,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1302 u91 91),(R Z5117 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2206,(R (R Z5656 u27 27) u91 91),Z2206,Z2206⟩,⟨Z2834,(R Z6997 u92 92),Z2834,Z2834⟩⟩,⟨⟨Z455,(R (R Z4132 u22 22) u78 78),Z455,Z455⟩,⟨(R Z1568 u78 78),(R Z5191 u78 78),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u109 Z2325 109),Z5750,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2989,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u72 Z812 72),Z4449,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u107 Z1828 107),Z5291,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2524 49),Z5847,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3202,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4636,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2006,(R (R (R Z5444 u22 22) u27 27) u91 91),Z2006,Z2006⟩,⟨Z2681,(R Z6572 u30 30),Z2681,Z2681⟩,⟨Z3498,(R Z7769 u30 30),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R (R Z7817 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1130,Z4701,Z1130,Z1130⟩,⟨Z2057,(R Z5480 u22 22),Z2057,Z2057⟩,⟨(R Z2756 u22 22),(R (R (R Z6767 u16 16) u68 68) u88 88),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3811,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1343,(R Z5138 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2234 107),(R (R Z5678 u27 27) u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2878,(R (R Z7172 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4206 u27 27) u91 91),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1625,(R (R Z5235 u27 27) u91 91),Z1625,Z1625⟩,⟨(R u109 Z2363 109),Z5770,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3047 u91 91),(R Z7388 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z921,(R (R Z4491 u27 27) u91 91),Z921,Z921⟩,⟨(R Z1889 u68 68),(R (R Z5354 u27 27) u91 91),(R Z1889 u68 68),(R Z1889 u68 68)⟩,⟨(R u49 Z2579 49),(R (R (R Z6028 u64 64) u68 68) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3262 u128 128),(R (R Z7655 u30 30) u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R (R Z7845 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u87 Z1189 87),(R Z5066 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u72 Z2090 72),(R (R Z5590 u27 27) u91 91),(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2781,(R (R (R Z6820 u30 30) u68 68) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3847,(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨Z1466,(R Z5160 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R (R Z5695 u27 27) u91 91),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2946,(R Z7263 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4268 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5253 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2482 u128 128),Z5788,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3105,(R Z7423 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4509 u27 27) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1955,Z5374,Z1955,Z1955⟩,⟨Z2647,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2647,Z2647⟩,⟨Z3372,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3686,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5086 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2176,Z5616,Z2176,Z2176⟩,⟨Z2815,(R (R (R Z6862 u64 64) u68 68) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u72 (R Z401 u68 68) 72),Z3879,(R u72 (R Z401 u68 68) 72),(R u72 (R Z401 u68 68) 72)⟩,⟨Z1546,(R Z5178 u78 78),Z1546,Z1546⟩,⟨(R u45 Z2311 45),Z5714,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2973,(R Z7324 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R Z747 u16 16),(R Z4340 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,Z5273,Z1778,Z1778⟩,⟨(R u113 Z2511 113),Z5819,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3150 109),(R (R Z7482 u64 64) u128 128),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1001,Z4588,Z1001,Z1001⟩,⟨Z1985,Z5415,Z1985,Z1985⟩,⟨Z2669,(R (R Z6448 u64 64) u128 128),Z2669,Z2669⟩,⟨Z3456,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3760,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1307,(R Z5122 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2214 43),(R (R Z5660 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2844,Z7016,Z2844,Z2844⟩⟩,⟨⟨Z477,(R (R (R Z4143 u27 27) u78 78) u91 91),Z477,Z477⟩,⟨Z1572,Z5198,Z1572,Z1572⟩,⟨Z2329,Z5754,Z2329,Z2329⟩,⟨Z2993,(R (R Z7362 u16 16) u30 30),Z2993,Z2993⟩⟩,⟨⟨(R u72 Z823 72),Z4464,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1849,Z5300,Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z5856,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3206 u128 128),(R (R Z7587 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z4656,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2018,(R (R (R Z5448 u22 22) u27 27) u91 91),Z2018,Z2018⟩,⟨(R u49 Z2694 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3506,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R (R Z7826 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1140,Z4708,Z1140,Z1140⟩,⟨Z2066,(R Z5494 u22 22),Z2066,Z2066⟩,⟨Z2768,(R (R Z6774 u16 16) u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z277 72),Z3818,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1353,(R Z5147 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2238 107),(R (R Z5683 u27 27) u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7193 u30 30),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4212,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5240,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5776,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3074 u64 64),(R Z7392 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z926,(R (R Z4495 u27 27) u91 91),Z926,Z926⟩,⟨(R u109 Z1924 109),(R (R Z5358 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z6092,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3321,(R Z7662 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3653,(R (R Z7851 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u87 Z1193 87),(R Z5070 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u72 Z2094 72),(R (R Z5594 u27 27) u91 91),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2785,(R (R (R Z6839 u30 30) u68 68) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z331 72),Z3860,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1491 u30 30),(R Z5164 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2274 107),(R (R Z5699 u27 27) u91 91),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2952,(R (R Z7291 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z663 109),Z4294,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1731,(R (R Z5257 u27 27) u91 91),Z1731,Z1731⟩,⟨(R Z2486 u128 128),Z5796,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u45 Z3115 45),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z989,Z4514,Z989,Z989⟩,⟨Z1964,Z5378,Z1964,Z1964⟩,⟨Z2652,(R Z6304 u88 88),Z2652,Z2652⟩,⟨Z3380,(R Z7691 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1275 u27 27),(R (R Z5093 u22 22) u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2197,Z5645,Z2197,Z2197⟩,⟨Z2821,(R (R (R Z6883 u64 64) u68 68) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R u72 (R Z405 u68 68) 72) u88 88),Z3883,(R (R u72 (R Z405 u68 68) 72) u88 88),(R (R u72 (R Z405 u68 68) 72) u88 88)⟩,⟨Z1552,(R Z5182 u78 78),Z1552,Z1552⟩,⟨(R u109 Z2316 109),Z5738,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2979,(R (R (R Z7334 u16 16) u30 30) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z773,(R Z4360 u22 22),Z773,Z773⟩,⟨Z1782,Z5277,Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z5832,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3179 u64 64),(R (R Z7502 u88 88) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1006,Z4604,Z1006,Z1006⟩,⟨Z1989,(R Z5434 u22 22),Z1989,Z1989⟩,⟨Z2673,(R Z6468 u88 88),Z2673,Z2673⟩,⟨Z3465,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,(R Z5126 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2219 43),(R (R Z5664 u27 27) u91 91),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2852,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z483 u12 12),(R Z4160 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1588,Z5203,Z1588,Z1588⟩,⟨(R u45 Z2333 45),Z5758,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2997,(R (R Z7367 u16 16) u30 30),Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4470 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1858,Z5309,Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z5860,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3210 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z1068 u23 23),Z4676,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2034,(R (R (R Z5452 u22 22) u27 27) u91 91),Z2034,Z2034⟩,⟨(R u113 Z2713 113),Z6648,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3522,(R Z7782 u30 30),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,Z7833,(R u65 Z30 65)⟩,⟨(R Z1144 u88 88),Z4732,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2080,(R Z5500 u22 22),Z2080,Z2080⟩,⟨Z2773,(R (R Z6783 u68 68) u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z289 72),Z3826,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1357 u92 92),(R Z5151 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2242,(R (R Z5687 u27 27) u91 91),Z2242,Z2242⟩,⟨(R u49 Z2908 49),(R Z7227 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4232,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5245,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5780,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3080,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z932,(R (R Z4499 u27 27) u91 91),Z932,Z932⟩,⟨(R u109 Z1936 109),(R (R Z5362 u27 27) u91 91),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2614 113),Z6140,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3326,(R Z7673 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3671,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5077 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5605,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2790,(R (R Z6849 u30 30) u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z335 72),Z3866,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1497,(R Z5168 u78 78),Z1497,Z1497⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R Z5703 u27 27) u91 91),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z2959,(R Z7299 u16 16),Z2959,Z2959⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4308,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1754,Z5265,Z1754,Z1754⟩,⟨(R u49 Z2496 49),Z5803,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3127,(R Z7447 u92 92),Z3127,Z3127⟩⟩,⟨⟨Z993,Z4532,Z993,Z993⟩,⟨Z1969,Z5396,Z1969,Z1969⟩,⟨Z2660,(R (R Z6346 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3388,(R (R Z7711 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3719,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1287,(R (R Z5098 u22 22) u78 78),Z1287,Z1287⟩,⟨Z2202,Z5651,Z2202,Z2202⟩,⟨(R u87 Z2829 87),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3926 u27 27) u91 91),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1560,(R Z5187 u78 78),Z1560,Z1560⟩,⟨(R u109 Z2321 109),Z5744,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2985,(R (R Z7340 u16 16) u88 88),Z2985,Z2985⟩⟩,⟨⟨(R u76 (R u72 Z808 72) 76),(R (R Z4422 u27 27) u91 91),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,⟨(R u107 Z1815 107),Z5282,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z5839,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3183 u30 30),(R Z7512 u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z1019,Z4620,Z1019,Z1019⟩,⟨Z1993,(R Z5439 u22 22),Z1993,Z1993⟩,⟨Z2677,(R (R Z6532 u64 64) u128 128),Z2677,Z2677⟩,⟨Z3491,(R Z7763 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3773,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1322,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1322,Z1322⟩,⟨(R u43 Z2224 43),(R (R Z5668 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2861 u64 64),Z7105,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4172 u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u87 Z1606 87),Z5207,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2337 45),Z5762,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u43 Z3007 43),(R Z7371 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4474 u27 27) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1866,Z1866⟩,⟨(R u113 Z2552 113),Z5868,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7642 u64 64) u88 88) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1076,Z4688,Z1076,Z1076⟩,⟨Z2047,(R Z5458 u22 22),Z2047,Z2047⟩,⟨(R u113 Z2720 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3546,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37510 ok37510)
