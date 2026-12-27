import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s25631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144024269602144328) (lf 57349) (lf 57349)) (node (lf 16308953267) (lf 8855392018564662329398) (lf 16308953267) (lf 16308953267)) (node (lf 8120901717) (lf 7674647250169005228040) (lf 8120901717) (lf 8120901717)) (node (lf 17114783987) (lf 1062977062656868412) (lf 17114783987) (lf 17114783987))) (node (node (lf 11476885643) (lf 1144052852273938456) (lf 11476885643) (lf 11476885643)) (node (lf 4362559519) (lf 1135039055815114816) (lf 4362559519) (lf 4362559519)) (node (lf 7852597349) (lf 882802288551657484) (lf 7852597349) (lf 7852597349)) (lf 141304359002353)) (node (node (lf 417827) (lf 1144030862041055262) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877828) (lf 1004403881503293454) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150666052578913616040) (lf 1153012775078117412) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3178821)) (node (node (lf 8560118009301034123400) (lf 954865381221548078) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62127843434569) (lf 129756532932668) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510992464) (lf 1044928579018129450) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 107214597963806))) (node (node (node (lf 2483101701) (lf 4295213080) (lf 2483101701) (lf 2483101701)) (node (lf 134152768077972) (lf 7527172404258653405242) (lf 134152768077972) (lf 134152768077972)) (node (lf 1827019) (lf 9002947931467330224136) (lf 1827019) (lf 1827019)) (node (lf 141303956283625) (lf 1153051260938453072) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14027202703) (lf 6442827806) (lf 14027202703) (lf 14027202703)) (node (lf 8523276319) (lf 9372081006510169096264) (lf 8523276319) (lf 8523276319)) (node (lf 15369543845) (lf 127550328635404) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 88859811120685952352403462) (lf 1134999473395974184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 1062965521542905892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930637) (lf 1153018272636338212) (lf 68727060930637) (lf 68727060930637)) (lf 3359067)) (node (node (lf 7315365931) (lf 927851479636181038) (lf 7315365931) (lf 7315365931)) (node (lf 16174948557) (lf 1099008065611399276) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856689) (lf 828759092486406192) (lf 132507057856689) (lf 132507057856689)) (lf 102265520603182))) (node (node (node (lf 2617368583) (lf 837769590141796376) (lf 2617368583) (lf 2617368583)) (node (lf 35737953558569) (lf 1135009369001033786) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 1044916484389896204) (lf 794719) (lf 794719)) (lf 16980599019)) (node (node (lf 1220755) (lf 918836583665713182) (lf 1220755) (lf 1220755)) (node (lf 97926681079912863791333380) (lf 1144046255204073568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1099008059235991564) (lf 1908841) (lf 1908841)) (lf 3178773)) (node (node (lf 26940786663433) (lf 1080956277062369320) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1004417077522071594) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 8707908128071660404772) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3228009)) (node (node (lf 3288719399) (lf 1144030862041055278) (lf 3288719399) (lf 3288719399)) (node (lf 134704738771093) (lf 7674485120582419595272) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 8560226095687728234544) (lf 16577880243) (lf 16577880243)) (lf 900819991971561526))) (node (node (node (lf 79791760605869319544422404) (lf 112155286831128) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1531963) (lf 1080976068271767616) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 936839987327189004) (lf 1925349) (lf 1925349)) (lf 139105067245805)) (node (node (lf 10330573028832560988180) (lf 954873077803057182) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4899528711) (lf 116010288283660) (lf 4899528711) (lf 4899528711)) (node (lf 128108608430249) (lf 6494019607249497178132) (lf 128108608430249) (lf 128108608430249)) (lf 3260711)) (node (node (lf 97318121824421) (lf 1144006672785342504) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 1062972119417978928) (lf 1695823) (lf 1695823)) (node (lf 1144046262788374758) (lf 1153049059096592422) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3424633)) (node (node (lf 35737416622121) (lf 918834384642506806) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827033) (lf 8707610875103090622472) (lf 1827033) (lf 1827033)) (node (lf 16980549875) (lf 140749836877880) (lf 16980549875) (lf 16980549875)) (lf 112163272884288)))) (node (node (node (node (lf 1138821) (lf 1144027568137027662) (lf 1138821) (lf 1138821)) (node (lf 12416606373) (lf 1116992771199860790) (lf 12416606373) (lf 12416606373)) (node (lf 6510288921) (lf 8707691939896383438856) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 1099008059235991612) (lf 16577781943) (lf 16577781943))) (node (node (lf 1207006482449645572) (lf 92363272028190) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8523358263) (lf 1144052852273938496) (lf 8523358263) (lf 8523358263)) (node (lf 7852564549) (lf 1071953475719790604) (lf 7852564549) (lf 7852564549)) (lf 141304291885296)) (node (node (lf 1466531) (lf 139646433230878) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 950352989795991572) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 7674611236765148987428) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 102266058326154) (lf 1135009369000722478) (lf 102266058326154) (lf 102266058326154)) (node (lf 62128917192781) (lf 134155384815676) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 140748897353770) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 112163272884254))) (node (node (node (lf 4630683653) (lf 131948911771672) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 9150485882748046737466) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056403) (lf 1153055654153191432) (lf 2056403) (lf 2056403)) (node (lf 141303956185273) (lf 1153055660864077932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1712305) (lf 139646432821278) (lf 1712305) (lf 1712305)) (node (lf 4362543153) (lf 1135019264605683788) (lf 4362543153) (lf 4362543153)) (node (lf 7047274535) (lf 17180360716) (lf 7047274535) (lf 7047274535)) (lf 3227913)) (node (node (lf 127005875298439) (lf 9371765736944066543656) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 950352991003951142) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 1153022670682914852) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408225)) (node (node (lf 7315267621) (lf 1144024264971190318) (lf 7315267621) (lf 7315267621)) (node (lf 942163) (lf 140753864745076) (lf 942163) (lf 942163)) (node (lf 141303419314385) (lf 8707691961886615994416) (lf 141303419314385) (lf 141303419314385)) (lf 13086752814))) (node (node (node (lf 10134610055) (lf 954863182198259736) (lf 10134610055) (lf 10134610055)) (node (lf 66524279136297) (lf 9298276008120105762874) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827023) (lf 792723697592205324) (lf 1827023) (lf 1827023)) (lf 17114816699)) (node (node (lf 1745045) (lf 1116994970222805022) (lf 1745045) (lf 1745045)) (node (lf 125907840344261) (lf 1004392885984198664) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129453998121) (lf 8707601871202370748430) (lf 62129453998121) (lf 62129453998121)) (lf 3408153)) (node (node (lf 57727112241161) (lf 7527172394363048755240) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827885064449117683724) (lf 140752455024682) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574799) (lf 1153052357497307172) (lf 69826572574799) (lf 69826572574799)) (lf 3285391)) (node (node (lf 61026184060943) (lf 1144050653250650158) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098997070630109332) (lf 6789140484234552836104) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528306159701) (lf 8707908134668730171440) (lf 66528306159701) (lf 66528306159701)) (lf 107214866481210))) (node (node (node (lf 13490004103) (lf 131948912050200) (lf 13490004103) (lf 13490004103)) (node (lf 138001260109995) (lf 954876376337989696) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 828755793682972684) (lf 1925351) (lf 1925351)) (lf 140754468946156)) (node (node (lf 3959676955) (lf 1135017065582231582) (lf 3959676955) (lf 3959676955)) (node (lf 13490512007) (lf 122607894986764) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899593) (lf 792714902304587796) (lf 136904835899593) (lf 136904835899593)) (lf 3178801)) (node (node (lf 97318121824393) (lf 837769590141796398) (lf 97318121824393) (lf 97318121824393)) (node (lf 100948774286038799349235726) (lf 116010422599730) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983758) (lf 792726996932493354) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3219847)) (node (node (lf 7583703081) (lf 1080963973643763766) (lf 7583703081) (lf 7583703081)) (node (lf 1728711) (lf 765686707470549000) (lf 1728711) (lf 1728711)) (node (lf 16712114405) (lf 8560226100085774745656) (lf 16712114405) (lf 16712114405)) (lf 13087014976)))) (node (node (node (node (lf 1204363) (lf 139651063988320) (lf 1204363) (lf 1204363)) (node (lf 16443138213) (lf 918836583665762362) (lf 16443138213) (lf 16443138213)) (node (lf 14564368585) (lf 1062924286098374664) (lf 14564368585) (lf 14564368585)) (node (lf 66528306077753) (lf 8707800059272789360708) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9961593105863866925062) (lf 1134999473395925022) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 3959873583) (lf 9150503904843137646664) (lf 3959873583) (lf 3959873583)) (node (lf 16443580645) (lf 101159096745996) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 11342749829) (lf 819747494782418984) (lf 11342749829) (lf 11342749829)) (node (lf 128107668906181) (lf 1004399484933111844) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846282987) (lf 1153014974101405732) (lf 16846282987) (lf 16846282987)) (lf 3375437)) (node (node (lf 3288686629) (lf 113254932676654) (lf 3288686629) (lf 3288686629)) (node (lf 114912858317001) (lf 1062965523690389572) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107185) (lf 8560226092389193351210) (lf 132507192107185) (lf 132507192107185)) (lf 131952334995486))) (node (node (node (lf 11074183301) (lf 92363272028184) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669479) (lf 8855355991966666555450) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056347) (lf 828740400519954444) (lf 2056347) (lf 2056347)) (lf 9187586568371679461560)) (node (node (lf 7748434236364146507923) (lf 954863182198259742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 581699) (lf 1135020364117311566) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 140750642249740) (lf 16577798375) (lf 16577798375)) (lf 3178765)) (node (node (lf 8486322021408760414342) (lf 8855274917277769089064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772262603) (lf 950356289807319082) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091621) (lf 1062939679261163556) (lf 139104396091621) (lf 139104396091621)) (lf 3514795)) (node (node (lf 4093943821) (lf 1080976068271767598) (lf 4093943821) (lf 4093943821)) (node (lf 1728659) (lf 828737101985054728) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014928) (lf 1062946276330930224) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 136352529055790))) (node (node (node (lf 13356032135) (lf 1135007169977434136) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023577) (lf 954873077803057216) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585320401457348696) (lf 936838887815544844) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 68727329366077)) (node (node (lf 3691192343) (lf 112155286831134) (lf 3691192343) (lf 3691192343)) (node (lf 125908377247941) (lf 122604673794056) (lf 125908377247941) (lf 125908377247941)) (node (lf 108807456308923179341512744) (lf 792711603769704462) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522841)) (node (node (lf 31338833158153) (lf 9150503887250951602216) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323595) (lf 116010288382000) (lf 130306155323595) (lf 130306155323595)) (node (lf 110620845065368920025317422) (lf 828753594928267302) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3482023)) (node (node (lf 61026049810447) (lf 7527109351664846848054) (lf 61026049810447) (lf 61026049810447)) (node (lf 974937) (lf 8560027915313891016712) (lf 974937) (lf 974937)) (node (lf 68727329300565) (lf 9003074054247129382960) (lf 68727329300565) (lf 68727329300565)) (lf 107214866743354))) (node (node (node (lf 13490266249) (lf 927851479636181016) (lf 13490266249) (lf 13490266249)) (node (lf 137451504222362) (lf 1144027563506122816) (lf 137451504222362) (lf 137451504222362)) (node (lf 1990891) (lf 1044928579017981964) (lf 1990891) (lf 1990891)) (lf 14093884496544902529118)) (node (node (lf 12550627475) (lf 112156629106718) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 116012436029452) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 936830091722719252) (lf 136905372803241) (lf 136905372803241)) (lf 3277107)) (node (node (lf 128104984289445) (lf 100062001020974) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125297806) (lf 1062965522885083192) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 8707655929791062081578) (lf 62129856946225) (lf 62129856946225)) (lf 3383707)) (node (node (lf 16174686377) (lf 7527172402059630149686) (lf 16174686377) (lf 16174686377)) (node (lf 2023647) (lf 1153014972222357512) (lf 2023647) (lf 2023647)) (node (lf 16443547861) (lf 1044942872669356092) (lf 16443547861) (lf 16443547861)) (lf 138549404860480)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144050657881211000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443187349) (lf 1080966172667019322) (lf 16443187349) (lf 16443187349)) (node (lf 761931) (lf 8707745983091911983112) (lf 761931) (lf 761931)) (node (lf 13872496543862660726840) (lf 1153055658179723332) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1171593) (lf 4295344158) (lf 1171593) (lf 1171593)) (node (lf 8523309103) (lf 8855365006862502707272) (lf 8523309103) (lf 8523309103)) (node (lf 15906676933) (lf 1071957873766367244) (lf 15906676933) (lf 15906676933)) (lf 3252619)) (node (node (lf 30239724216359) (lf 927833887449923624) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013001) (lf 950373881590972452) (lf 119311039013001) (lf 119311039013001)) (node (lf 15772246187) (lf 7231916400593078714404) (lf 15772246187) (lf 15772246187)) (lf 3211601)) (node (node (lf 4093992997) (lf 136347495432238) (lf 4093992997) (lf 4093992997)) (node (lf 14027448521) (lf 1062977070374420584) (lf 14027448521) (lf 14027448521)) (node (lf 141303419363505) (lf 1153049059365027882) (lf 141303419363505) (lf 141303419363505)) (lf 138551552344094))) (node (node (node (lf 1105927) (lf 4295344152) (lf 1105927) (lf 1105927)) (node (lf 9076626847213796245654) (lf 9371873833230728282170) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 140747017928716) (lf 8389402717) (lf 8389402717)) (lf 8523849851)) (node (node (lf 1243006692703223812) (lf 1135007169977434142) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1062977062656868364) (lf 16040911015) (lf 16040911015)) (lf 3211535)) (node (node (lf 31338833174565) (lf 918826688061112360) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 1004403883382341674) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007368016167116) (lf 8560172045895129923620) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309923)) (node (node (lf 26941189349415) (lf 1135020364117164078) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762089264516544363790356) (lf 1044909887320064008) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9445818464106941382832) (lf 7674728336952530599984) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 100059853537315))) (node (node (node (lf 40134926082057) (lf 102261024309272) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639145) (lf 1144024264971190336) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 140748494503948) (lf 942181) (lf 942181)) (lf 14020088513050138345532)) (node (node (lf 100065692762246) (lf 136347495432222) (lf 100065692762246) (lf 100065692762246)) (node (lf 8412634141899923931268) (lf 122606552645644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 140747018305550) (lf 136905372803303) (lf 136905372803303)) (lf 3309861)) (node (node (lf 57728186064937) (lf 8855392010868080934952) (lf 57728186064937) (lf 57728186064937)) (node (lf 114362968260804) (lf 950373882396278832) (lf 114362968260804) (lf 114362968260804)) (node (lf 140203907735759) (lf 140748628918310) (lf 140203907735759) (lf 140203907735759)) (lf 3277173)) (node (node (lf 1450033) (lf 9150422830154240180278) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 6494001586253917896712) (lf 581655) (lf 581655)) (node (lf 13724936103172250566740) (lf 882806686598266936) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 1144016570873266234))) (node (node (node (lf 2885787659) (lf 1135019264605519896) (lf 2885787659) (lf 2885787659)) (node (lf 8389107771) (lf 131948912312384) (lf 8389107771) (lf 8389107771)) (node (lf 1990819) (lf 140748897206284) (lf 1990819) (lf 1990819)) (lf 1153061709118554334)) (node (node (lf 10551960965571011592206) (lf 113256140750878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 129757338238988) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579048063144) (lf 6789149506826970382372) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3350935)) (node (node (lf 128105521225897) (lf 1144014369366392878) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535523156041) (lf 116012436029500) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695761) (lf 8560118005998136262698) (lf 62129722695761) (lf 62129722695761)) (lf 10939269144)) (node (node (lf 11289920813158002606098) (lf 9150503894947532996662) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023575) (lf 7674638242969750470664) (lf 2023575) (lf 2023575)) (node (lf 16712130803) (lf 1044949469739221052) (lf 16712130803) (lf 16712130803)) (lf 918844288233209928))))) (node (node (node (node (node (lf 155655) (lf 927853686511222860) (lf 155655) (lf 155655)) (node (lf 16308986035) (lf 9150539923744552026166) (lf 16308986035) (lf 16308986035)) (node (lf 5973385241) (lf 828737102253850632) (lf 5973385241) (lf 5973385241)) (node (lf 16577880247) (lf 1071984262045827132) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 92362064068638) (lf 13624500363) (lf 13624500363)) (node (lf 8523358267) (lf 1144046255204073536) (lf 8523358267) (lf 8523358267)) (node (lf 7047258181) (lf 936845484885409804) (lf 7047258181) (lf 7047258181)) (lf 141304358969585)) (node (node (lf 1351843) (lf 131948912312350) (lf 1351843) (lf 1351843)) (node (lf 99135164195684672269221896) (lf 116008006680590) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 6494019616045590200356) (lf 1925227) (lf 1925227)) (lf 3195205)) (node (node (lf 8560118009301034107016) (lf 102261024309294) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62128917192783) (lf 129757338239036) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 1062942977796046890) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 107214866432030))) (node (node (node (lf 4630585349) (lf 109955994861592) (lf 4630585349) (lf 4630585349)) (node (lf 134152365310100) (lf 7600959380553625829434) (lf 134152365310100) (lf 134152365310100)) (node (lf 2056415) (lf 1153035862943596552) (lf 2056415) (lf 2056415)) (node (lf 141303956283577) (lf 1153055658985029712) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1450121) (lf 131948911902750) (lf 1450121) (lf 1450121)) (node (lf 8523210783) (lf 927853679867445324) (lf 8523210783) (lf 8523210783)) (node (lf 1892455) (lf 129749620326412) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 100616656707719) (lf 1144006672784932904) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262138234951729288) (lf 1062972118612672548) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8389533805) (lf 828752495416639524) (lf 8389533805) (lf 8389533805)) (lf 3391835)) (node (node (lf 7315218445) (lf 109957605818414) (lf 7315218445) (lf 7315218445)) (node (lf 16174948553) (lf 140753327775852) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347153) (lf 7231952435987167510576) (lf 141303419347153) (lf 141303419347153)) (lf 107214866432046))) (node (node (node (lf 10134560903) (lf 100059853537304) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558553) (lf 1144016568389992506) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 1062930883167813644) (lf 778319) (lf 778319)) (lf 16980598971)) (node (node (lf 14295408787) (lf 954865381221548062) (lf 14295408787) (lf 14295408787)) (node (lf 97926681115941660810297348) (lf 9298276037806919712880) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273269289) (lf 140753326931980) (lf 57731273269289) (lf 57731273269289)) (lf 3195157)) (node (node (lf 57727649128487) (lf 1116985074618204200) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 1044951123436044330) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135039063399366860) (lf 1153049058962374692) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3309929)) (node (node (lf 26941189316623) (lf 131948912312366) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470204565) (lf 7674512142180183867400) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 8707800048277673082928) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 918841538581725238))) (node (node (node (lf 9740205152083657170950) (lf 113254932676632) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4094124083) (lf 1117004865827602496) (lf 4094124083) (lf 4094124083)) (node (lf 1990885) (lf 1044926379994693644) (lf 1990885) (lf 1990885)) (lf 141304224719085)) (node (node (lf 10330573028832560988168) (lf 109957605818398) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 98531217785703672605851654) (lf 122607358050316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136905372803301) (lf 765693304540315668) (lf 136905372803301) (lf 136905372803301)) (lf 3309863)) (node (node (lf 101716168335525) (lf 9150666016837537234984) (lf 101716168335525) (lf 101716168335525)) (node (lf 61028331806735) (lf 1098994319367241776) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796814) (lf 1153051258119880742) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3449251)) (node (node (lf 62125695688745) (lf 927841584031465526) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777863) (lf 1153012773199069192) (lf 1777863) (lf 1777863)) (node (lf 139104933028069) (lf 7674728341350577111096) (lf 139104933028069) (lf 139104933028069)) (lf 113262784528448)))) (node (node (node (node (lf 1597573) (lf 1080980471888609364) (lf 1597573) (lf 1597573)) (node (lf 12416606357) (lf 1135007169977778230) (lf 12416606357) (lf 12416606357)) (node (lf 8120901705) (lf 882780298319200264) (lf 8120901705) (lf 8120901705)) (node (lf 2039929) (lf 140753326932028) (lf 2039929) (lf 2039929))) (node (node (lf 1171471) (lf 954855485616750622) (lf 1171471) (lf 1171471)) (node (lf 4362461215) (lf 7600977402648716738632) (lf 4362461215) (lf 4362461215)) (node (lf 7852564517) (lf 1098975073886666764) (lf 7852564517) (lf 7852564517)) (lf 141304291852528)) (node (node (lf 1351717) (lf 1135039055815114782) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1004393987374891044) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 8560054952304818077732) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 128655344099490) (lf 1144016568389681198) (lf 128655344099490) (lf 128655344099490)) (node (lf 62128917192777) (lf 17181597756) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 7674728333653995716650) (lf 132507192107241) (lf 132507192107241)) (lf 113262784528414))) (node (node (node (lf 10000343173) (lf 139646432690200) (lf 10000343173) (lf 10000343173)) (node (lf 3825655847) (lf 9298059835337991585850) (lf 3825655847) (lf 3825655847)) (node (lf 1728667) (lf 738668406630367244) (lf 1728667) (lf 1728667)) (lf 9445854497302812360920)) (node (node (lf 114361021612168) (lf 837769590141796382) (lf 114361021612168) (lf 114361021612168)) (node (lf 35738222010417) (lf 9298276018015710412876) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449927751) (lf 936856480001851404) (lf 7449927751) (lf 7449927751)) (lf 3260681)) (node (node (lf 819747502366670982) (lf 837761893963087912) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302231115) (lf 116009617293350) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091627) (lf 882795691481989156) (lf 139104396091627) (lf 139104396091627)) (lf 3440993)) (node (node (lf 4094042125) (lf 927853678659469358) (lf 4094042125) (lf 4094042125)) (node (lf 1745107) (lf 738665108095467528) (lf 1745107) (lf 1745107)) (node (lf 141303419314353) (lf 882802288551755824) (lf 141303419314353) (lf 141303419314353)) (lf 109964249595950))) (node (node (node (lf 11208351879) (lf 100062001020952) (lf 11208351879) (lf 11208351879)) (node (lf 66524279136281) (lf 9372080998813587701818) (lf 66524279136281) (lf 66524279136281)) (node (lf 2089183) (lf 828752495148040204) (lf 2089183) (lf 2089183)) (lf 16846315707)) (node (node (lf 14295408773) (lf 1135009369000722462) (lf 14295408773) (lf 14295408773)) (node (lf 112713432342661) (lf 1004393985495842824) (lf 112713432342661) (lf 112713432342661)) (node (lf 66527500509225) (lf 1153011674090078222) (lf 66527500509225) (lf 66527500509225)) (lf 3424537)) (node (node (lf 31339370061861) (lf 9150485872852442087464) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947084) (lf 950357389721616432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 765703200144965670) (lf 69826572574767) (lf 69826572574767)) (lf 3342703)) (node (node (lf 3154468903) (lf 1144052852273938478) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 738665109706276872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 8781695110963702595632) (lf 68727329415253) (lf 68727329415253)) (lf 900827140340645946))) (node (node (node (lf 110512261111943) (lf 136347495432216) (lf 110512261111943) (lf 110512261111943)) (node (lf 102816283967642) (lf 113256140750912) (lf 102816283967642) (lf 102816283967642)) (node (lf 1990887) (lf 93462515236876) (lf 1990887) (lf 1990887)) (lf 139105000128748)) (node (node (lf 1269907) (lf 1144024264971190302) (lf 1269907) (lf 1269907)) (node (lf 15503843527) (lf 14160461836) (lf 15503843527) (lf 15503843527)) (node (lf 136904835899561) (lf 7674638249566820237332) (lf 136904835899561) (lf 136904835899561)) (lf 3162419)) (node (node (lf 128104984289447) (lf 100059853537326) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465358) (lf 1062965522482430002) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974385) (lf 7231916403891613597738) (lf 1974385) (lf 1974385)) (lf 3391869)) (node (node (lf 7583834161) (lf 1116992771199598646) (lf 7583834161) (lf 7583834161)) (node (lf 2023635) (lf 7231889363602151653384) (lf 2023635) (lf 2023635)) (node (lf 16712114389) (lf 1153035866164822072) (lf 16712114389) (lf 16712114389)) (lf 131952334995520)))) (node (node (node (node (lf 1335435) (lf 1117024662070427760) (lf 1335435) (lf 1335435)) (node (lf 16443138197) (lf 927843783054721082) (lf 16443138197) (lf 16443138197)) (node (lf 16711885013) (lf 1071931485487333384) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164312) (lf 1153035866970128452) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13892706443) (lf 1144006672784883742) (lf 13892706443) (lf 13892706443)) (node (lf 3959873567) (lf 9298077857433082495048) (lf 3959873567) (lf 3959873567)) (node (lf 15638241477) (lf 936849882931986444) (lf 15638241477) (lf 15638241477)) (lf 3195139)) (node (node (lf 15369314469) (lf 837761893560336424) (lf 15369314469) (lf 15369314469)) (node (lf 119310502109321) (lf 1004403882979688484) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 6567833613938326896676) (lf 16040943819) (lf 16040943819)) (lf 3391821)) (node (node (lf 4094042155) (lf 116553870213166) (lf 4094042155) (lf 4094042155)) (node (lf 132505178595533) (lf 1062965524495695952) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419363561) (lf 8707800044979138199594) (lf 141303419363561) (lf 141303419363561)) (lf 131954482479134))) (node (node (node (lf 13221666949) (lf 1116985074618007576) (lf 13221666949) (lf 13221666949)) (node (lf 828762948696850582) (lf 9298077849736501100602) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126021966727823514) (lf 78069352218636) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 9445854497302006923448)) (node (node (lf 1220629) (lf 100062001020958) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 9372081009808703979598) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1044949469739221004) (lf 15638257863) (lf 15638257863)) (lf 3195149)) (node (node (lf 1035927981061849222) (lf 9297996775047603634216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980235) (lf 1004399485335765034) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 1071946878650122276) (lf 132507057823949) (lf 132507057823949)) (lf 3539297)) (node (node (lf 7315365925) (lf 1135019264605519918) (lf 7315365925) (lf 7315365925)) (node (lf 1744981) (lf 74770817318920) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 1071953475719888944) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 139651063988270))) (node (node (node (lf 7305658333200028598407) (lf 1144014369366392856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279021593) (lf 109957605818432) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457348688) (lf 1044925280483049484) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347548)) (node (node (lf 3691241495) (lf 116553870213150) (lf 3691241495) (lf 3691241495)) (node (lf 117111747289221) (lf 950373879711924232) (lf 117111747289221) (lf 117111747289221)) (node (lf 108807751456828358694338600) (lf 882783596854083598) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359007)) (node (node (lf 57728185999397) (lf 9298077839840896450600) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 122607358148656) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735787) (lf 882796790993616934) (lf 140203907735787) (lf 140203907735787)) (lf 3506545)) (node (node (lf 3154436111) (lf 7822257256844736544822) (lf 3154436111) (lf 3154436111)) (node (lf 729111) (lf 8707601867903835865096) (lf 729111) (lf 729111)) (node (lf 13724936103172250681444) (lf 1153051258790969392) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1080971125435793466))) (node (node (node (lf 900812293645844612) (lf 109957605818392) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1126002723126591642) (lf 1080980466318344256) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925315) (lf 1062942977795899404) (lf 1925315) (lf 1925315)) (lf 141304358985975)) (node (node (lf 12550627467) (lf 1080976068271767582) (lf 12550627467) (lf 12550627467)) (node (lf 57729259987013) (lf 122609505796108) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789159081) (lf 1062930883168141332) (lf 132506789159081) (lf 132506789159081)) (lf 3309875)) (node (node (lf 101716168319113) (lf 1080963973643681838) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125265038) (lf 140752455139384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913489) (lf 9002803834970951778346) (lf 62129856913489) (lf 62129856913489)) (lf 3473791)) (node (node (lf 16107577512) (lf 900819987475267638) (lf 16107577512) (lf 16107577512)) (node (lf 1826967) (lf 6789194527430081380360) (lf 1826967) (lf 1826967)) (node (lf 9298276040563618513108) (lf 1062957271447273532) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 138551552344128)))) (node (node (node (node (lf 1089541) (lf 3087253528) (lf 1089541) (lf 1089541)) (node (lf 16443023509) (lf 1116994970222854202) (lf 16443023509) (lf 16443023509)) (node (lf 1007709) (lf 8560226073697495678984) (lf 1007709) (lf 1007709)) (node (lf 13872496542763149099064) (lf 8707908152260916215888) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 11879440521) (lf 109955994992670) (lf 11879440521) (lf 11879440521)) (node (lf 8523309087) (lf 1080973869248675912) (lf 8523309087) (lf 8523309087)) (node (lf 15906676901) (lf 140749836845068) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 88859811120685952419553314) (lf 954855485616799784) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128107132035209) (lf 1004417077119418404) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 7674638258362913259556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244369)) (node (node (lf 2885984269) (lf 138546787123246) (lf 2885984269) (lf 2885984269)) (node (lf 16174948559) (lf 1099005866588143720) (lf 16174948559) (lf 16174948559)) (node (lf 132507191877809) (lf 1153051258388316202) (lf 132507191877809) (lf 132507191877809)) (lf 139651063988254))) (node (node (node (lf 1006706695) (lf 6442827800) (lf 1006706695) (lf 1006706695)) (node (lf 1107986675685179542) (lf 9298113878533520130106) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6241820749) (lf 765693303332175884) (lf 6241820749) (lf 6241820749)) (lf 8389615675)) (node (node (lf 10182981044251920580612) (lf 1144014369366392862) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 46734412161093) (lf 9298276022413756923988) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1099005860212703244) (lf 16577781927) (lf 16577781927)) (lf 3244303)) (node (node (lf 22542605918217) (lf 927833887450071080) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 116009885728810) (lf 1679437) (lf 1679437)) (node (lf 1135039063399416036) (lf 8560226089090658467876) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342691)) (node (node (lf 3288719403) (lf 1144027563506122798) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 1062924286097981448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255348851) (lf 8560172052492199690288) (lf 8255348851) (lf 8255348851)) (lf 100066497396790))) (node (node (node (lf 9740061028098481635332) (lf 1135009369000722456) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16711622839) (lf 927853678659469376) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 792724797103849484) (lf 942183) (lf 942183)) (lf 14020088509751603462204)) (node (node (lf 31337759285257) (lf 138546787123230) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670170696942895236) (lf 116009617113100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789404873) (lf 8707908115977032499214) (lf 132506789404873) (lf 132506789404873)) (lf 3162407)) (node (node (lf 57727649128457) (lf 9150539916047970631720) (lf 57727649128457) (lf 57727649128457)) (node (lf 129756332400842) (lf 1004417077924724784) (lf 129756332400842) (lf 129756332400842)) (node (lf 140203773485263) (lf 1153029267886997542) (lf 140203773485263) (lf 140203773485263)) (lf 3309941)) (node (node (lf 3288719401) (lf 9297996782744185028662) (lf 3288719401) (lf 3288719401)) (node (lf 974871) (lf 747672308961034248) (lf 974871) (lf 974871)) (node (lf 139104933028083) (lf 936849882932019256) (lf 139104933028083) (lf 139104933028083)) (lf 1144021520219095098))) (node (node (node (lf 2885804043) (lf 113256140750872) (lf 2885804043) (lf 2885804043)) (node (lf 8389140541) (lf 138546787385408) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 801737494051029004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1153061708850118878)) (node (node (lf 303139) (lf 1080977167783411742) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 134154579509260) (lf 48933166948361) (lf 48933166948361)) (node (lf 8855486620552901755048) (lf 747687702123823140) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440961)) (node (node (lf 6789194545579406164104) (lf 102258876825646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750412365) (lf 122609505796156) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695729) (lf 8707691958588081111082) (lf 62129722695729) (lf 62129722695729)) (lf 13086752792)) (node (node (lf 11289920815357025861650) (lf 9298077847537477845046) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002143725928598) (lf 8560081958509419560968) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114800375) (lf 1062963868517138492) (lf 17114800375) (lf 17114800375)) (lf 927851487487967304))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117004870861127756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 9298113876334496874550) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288969) (lf 7674674271766769500168) (lf 6510288969) (lf 6510288969)) (node (lf 17114783975) (lf 140753058463804) (lf 17114783975) (lf 17114783975))) (node (node (lf 909820593553129611) (lf 819747494782369822) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 4362526767) (lf 1135043453861691456) (lf 4362526767) (lf 4362526767)) (node (lf 7047258149) (lf 1044931877552914444) (lf 7047258149) (lf 7047258149)) (lf 141304224751857)) (node (node (lf 1368227) (lf 136347495694366) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 122605076447246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449976939) (lf 6789167521225479897124) (lf 7449976939) (lf 7449976939)) (lf 3227973)) (node (node (lf 1400875) (lf 1080966172666970158) (lf 1400875) (lf 1400875)) (node (lf 53331750395977) (lf 130856849883196) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 1071950177185005610) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 13086752798))) (node (node (node (lf 2483134469) (lf 116553869934616) (lf 2483134469) (lf 2483134469)) (node (lf 134152767963284) (lf 900822186498523194) (lf 134152767963284) (lf 134152767963284)) (node (lf 1826971) (lf 8707908112678497615880) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 8781713156148537688168) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1712265) (lf 136347495284766) (lf 1712265) (lf 1712265)) (node (lf 4362575929) (lf 8855365009061525962828) (lf 4362575929) (lf 4362575929)) (node (lf 7449944167) (lf 130849266171916) (lf 7449944167) (lf 7449944167)) (lf 3178761)) (node (node (lf 127005875314855) (lf 819747495453573160) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769480) (lf 140751649669156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7584194637) (lf 8560118002699601379364) (lf 7584194637) (lf 7584194637)) (lf 3318163)) (node (node (lf 4094042149) (lf 1080973869248479278) (lf 4094042149) (lf 4094042149)) (node (lf 1080978823360118984) (lf 140753327874156) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347121) (lf 7674674293757002055728) (lf 141303419347121) (lf 141303419347121)) (lf 4295344163))) (node (node (node (lf 11208302727) (lf 918834384642424856) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023607) (lf 9298239979323086733370) (lf 66524816023607) (lf 66524816023607)) (node (lf 1040479) (lf 747687700647411724) (lf 1040479) (lf 1040479)) (lf 17114816755)) (node (node (lf 1220741) (lf 102261024309278) (lf 1220741) (lf 1220741)) (node (lf 97926681115943859833552900) (lf 9372081028500401651824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642313) (lf 140753863868428) (lf 66528037642313) (lf 66528037642313)) (lf 3277077)) (node (node (lf 31338833174537) (lf 1134999473396121640) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 1062965521945559082) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 8781713118765142343716) (lf 1957999) (lf 1957999)) (lf 3342697)) (node (node (lf 61026184060967) (lf 138546787385390) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098997070630109380) (lf 6125057697579801018376) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007157) (lf 8781587024572645507120) (lf 2007157) (lf 2007157)) (lf 1135014320695902262))) (node (node (node (lf 9740205152083657170948) (lf 116553870213144) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 33539064487979) (lf 1135019264605519936) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 792726996127137804) (lf 1876163) (lf 1876163)) (lf 1153060609606975724)) (node (node (lf 10330573028832560971784) (lf 1080973869248479262) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 13893181639) (lf 116010422517772) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 7674611227969055965204) (lf 132506789388489) (lf 132506789388489)) (lf 3326247)) (node (node (lf 92919941079177) (lf 9298275998224501112872) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197523471) (lf 140751649767472) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374734) (lf 6567833617236861780010) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3506553)) (node (node (lf 62126769446959) (lf 954863182198341686) (lf 62126769446959) (lf 62126769446959)) (node (lf 2023641) (lf 6494019600652427411464) (lf 2023641) (lf 2023641)) (node (lf 139104933028053) (lf 8560172056890246201400) (lf 139104933028053) (lf 139104933028053)) (lf 116559171977280)))) (node (node (node (node (lf 1138823) (lf 1117009268907638868) (lf 1138823) (lf 1138823)) (node (lf 16443187379) (lf 9298276005921082507318) (lf 16443187379) (lf 16443187379)) (node (lf 5973286937) (lf 936823494652952584) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393785) (lf 140753461166140) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 43432789794827) (lf 92365419511838) (lf 43432789794827) (lf 43432789794827)) (node (lf 8523358255) (lf 918844281589432392) (lf 8523358255) (lf 8523358255)) (node (lf 6778560549) (lf 140749299908620) (lf 6778560549) (lf 6778560549)) (lf 141304157634800)) (node (node (lf 6778331173) (lf 1144046255204073502) (lf 6778331173) (lf 6778331173)) (node (lf 128107132035269) (lf 950352990869733412) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 8707628904894762926116) (lf 15906726091) (lf 15906726091)) (lf 3162439)) (node (node (lf 128654337392778) (lf 109955995140142) (lf 128654337392778) (lf 128654337392778)) (node (lf 12396716465226540220488) (lf 17181696060) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 141303419363565) (lf 8560172049193664806954) (lf 141303419363565) (lf 141303419363565)) (lf 116561319460894))) (node (node (node (lf 11074084997) (lf 92362064068632) (lf 11074084997) (lf 11074084997)) (node (lf 101717107957927) (lf 9371846811632964010042) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056395) (lf 765690004797243404) (lf 2056395) (lf 2056395)) (lf 9445854497302812360888)) (node (node (lf 3422724115) (lf 100059853537310) (lf 3422724115) (lf 3422724115)) (node (lf 1441187618913452080) (lf 9372081008709192351820) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7449927719) (lf 1044942872669356044) (lf 7449927719) (lf 7449927719)) (lf 3293449)) (node (node (lf 1035927981128999074) (lf 7527109343968265453608) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 7181279307) (lf 1044957720237375526) (lf 7181279307) (lf 7181279307)) (node (lf 132507057873101) (lf 936838887815741476) (lf 132507057873101) (lf 132507057873101)) (lf 3473761)) (node (node (lf 7315365937) (lf 954875276826345518) (lf 7315365937) (lf 7315365937)) (node (lf 1728707) (lf 765686706262343688) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 936845484885508144) (lf 132506789224625) (lf 132506789224625)) (lf 112163272884270))) (node (node (node (lf 13355835527) (lf 1080963973643681816) (lf 13355835527) (lf 13355835527)) (node (lf 35737953443865) (lf 918844280247222336) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600517712) (lf 90163980304396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16846250171)) (node (node (lf 1237015) (lf 1144016568389681182) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 950352988990685192) (lf 117111478853765) (lf 117111478853765)) (node (lf 108807751488355205487820872) (lf 747675607495917582) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473689)) (node (node (lf 26940786647049) (lf 918826689403387944) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114897932) (lf 950360688256548912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856700463) (lf 792724797909237798) (lf 62129856700463) (lf 62129856700463)) (lf 3375473)) (node (node (lf 25841409253391) (lf 837769590544482358) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098995421161226388) (lf 7231862342004387381256) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727597867093) (lf 1153049059767681072) (lf 68727597867093) (lf 68727597867093)) (lf 918841538850160698))) (node (node (node (lf 11342520453) (lf 138546787123224) (lf 11342520453) (lf 11342520453)) (node (lf 137451504287914) (lf 1080977167783411776) (lf 137451504287914) (lf 137451504287914)) (node (lf 1892547) (lf 882798990016725004) (lf 1892547) (lf 1892547)) (lf 140754468897004)) (node (node (lf 1269899) (lf 927853678659469342) (lf 1269899) (lf 1269899)) (node (lf 13893165191) (lf 14965768204) (lf 13893165191) (lf 13893165191)) (node (lf 128108474212521) (lf 8707655917696434176020) (lf 128108474212521) (lf 128108474212521)) (lf 3195187)) (node (node (lf 101716705222821) (lf 900819985864507438) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092566125297862) (lf 116010825252920) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946281) (lf 7674638261661448142890) (lf 62129856946281) (lf 62129856946281)) (lf 3416479)) (node (node (lf 62126769446953) (lf 1135007169977516086) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728663) (lf 7674611221371986198536) (lf 1728663) (lf 1728663)) (node (lf 16980549861) (lf 1153051259327840312) (lf 16980549861) (lf 16980549861)) (lf 131954482479168)))) (node (node (node (node (lf 1597579) (lf 1144046259834699888) (lf 1597579) (lf 1597579)) (node (lf 12416491669) (lf 954865381221597242) (lf 12416491669) (lf 12416491669)) (node (lf 16711885001) (lf 140746615652360) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164280) (lf 8707908145663846449220) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 13892706439) (lf 100059182383134) (lf 13892706439) (lf 13892706439)) (node (lf 8523309111) (lf 9371864833728054919240) (lf 8523309111) (lf 8523309111)) (node (lf 15638241445) (lf 1044936275599491084) (lf 15638241445) (lf 15638241445)) (lf 3219847)) (node (node (lf 1026913085091496068) (lf 92363272077352) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595131529) (lf 116009483075620) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 6789194542823244169252) (lf 16040943787) (lf 16040943787)) (lf 3359055)) (node (node (lf 3288686605) (lf 6442975278) (lf 3288686605) (lf 3288686605)) (node (lf 14027448525) (lf 1062972121565462608) (lf 14027448525) (lf 14027448525)) (node (lf 132507192074417) (lf 1153035865225297962) (lf 132507192074417) (lf 132507192074417)) (lf 136352529055774))) (node (node (node (lf 13221798021) (lf 100059182383128) (lf 13221798021) (lf 13221798021)) (node (lf 1107986675685277862) (lf 927843784262795322) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6510321749) (lf 1044913185854963724) (lf 6510321749) (lf 6510321749)) (lf 9445854496202495295672)) (node (node (lf 46730922074131) (lf 1080963973643681822) (lf 46730922074131) (lf 46730922074131)) (node (lf 1630403) (lf 9150666041026793046100) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1062963868517138444) (lf 15638257831) (lf 15638257831)) (lf 3244301)) (node (node (lf 1384489) (lf 9371783751342576058408) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 950357389318963242) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091597) (lf 140748494700580) (lf 139104396091597) (lf 139104396091597)) (lf 3162467)) (node (node (lf 7315169293) (lf 113256140750894) (lf 7315169293) (lf 7315169293)) (node (lf 64327135043605) (lf 882780298318807048) (lf 64327135043605) (lf 64327135043605)) (node (lf 8892402629997261095088) (lf 1098975073886765104) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 837769597188259894))) (node (node (node (lf 1122313) (lf 102258876825624) (lf 1122313) (lf 1122313)) (node (lf 11511308769138242404392) (lf 1080973869248479296) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1585320401457315920) (lf 1062939679260966924) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088513050675347516)) (node (node (lf 12282159251) (lf 6442975262) (lf 12282159251) (lf 12282159251)) (node (lf 8412670172896167502018) (lf 1044957718224109576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 108807751488355205487591464) (lf 1062927584633257998) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3178789)) (node (node (lf 57727112224777) (lf 8855364989270316662824) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 950367285326413872) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735783) (lf 1044926379994873894) (lf 140203907735783) (lf 140203907735783)) (lf 3178869)) (node (node (lf 61026049777679) (lf 837769592691966006) (lf 61026049777679) (lf 61026049777679)) (node (lf 974931) (lf 1153011673687425032) (lf 974931) (lf 974931)) (node (lf 13724918087124272316500) (lf 1062947375842558002) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1135009371618508858))) (node (node (node (lf 1138699) (lf 1144024264971190296) (lf 1138699) (lf 1138699)) (node (lf 4362575931) (lf 1135023662652096576) (lf 4362575931) (lf 4362575931)) (node (lf 1925283) (lf 1071950177184858124) (lf 1925283) (lf 1925283)) (lf 9445881521099734106334)) (node (node (lf 1269909) (lf 1135019264605519902) (lf 1269909) (lf 1269909)) (node (lf 40136939708425) (lf 127557509644300) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835670185) (lf 140747420958740) (lf 136904835670185) (lf 136904835670185)) (lf 3326259)) (node (node (lf 128105521160357) (lf 1116992771199516718) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092016033906830) (lf 116011630624828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856913457) (lf 1153018273038991402) (lf 62129856913457) (lf 62129856913457)) (lf 3506559)) (node (node (lf 11289668611578869858322) (lf 9298059833138968330294) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2023623) (lf 792708305234821128) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 1098986069003108412) (lf 8523817079) (lf 8523817079)) (lf 139648916504640)))) (node (node (node (node (lf 872488965) (lf 100059182252056) (lf 872488965) (lf 872488965)) (node (lf 101167016476820) (lf 1135009369000771642) (lf 101167016476820) (lf 101167016476820)) (node (lf 614427) (lf 8707800026287440527368) (lf 614427) (lf 614427)) (node (lf 136905775554793) (lf 8781695128555888640080) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1450127) (lf 113254932529182) (lf 1450127) (lf 1450127)) (node (lf 3691372575) (lf 1144024264971386952) (lf 3691372575) (lf 3691372575)) (node (lf 16443547845) (lf 107756703416332) (lf 16443547845) (lf 16443547845)) (lf 3293443)) (node (node (lf 88859811084653856798556166) (lf 92365419561000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 1044951123033391140) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 8560081973902582349860) (lf 1941613) (lf 1941613)) (lf 3391829)) (node (node (lf 7315218469) (lf 139646432968750) (lf 7315218469) (lf 7315218469)) (node (lf 132505178579145) (lf 140753059438696) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 1153055656434892842) (lf 141303419347177) (lf 141303419347177)) (lf 92369916002344))) (node (node (node (lf 2617319431) (lf 131948911902744) (lf 2617319431) (lf 2617319431)) (node (lf 1107986125593821334) (lf 9371900854828492554298) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8389369941) (lf 792714901499052044) (lf 8389369941) (lf 8389369941)) (lf 17114833147)) (node (node (lf 1243039678052057092) (lf 102258876825630) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 55531042086981) (lf 9372081013107238862932) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 140753058463756) (lf 15503777959) (lf 15503777959)) (lf 3293455)) (node (node (lf 57727112241189) (lf 954855485616947240) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710789) (lf 122606955495466) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080994218402152652) (lf 8707800041680603316260) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3178857)) (node (node (lf 26941189349391) (lf 116554675683374) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704738771141) (lf 140746615259144) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852679219) (lf 8707746005082144538672) (lf 7852679219) (lf 7852679219)) (lf 100060054945846))) (node (node (node (lf 9740205143286557491204) (lf 1144016568389681176) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16711622825) (lf 954875276826345536) (lf 16711622825) (lf 16711622825)) (node (lf 106994141370981130044981282) (lf 828753594659684364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224768245)) (node (node (lf 10330428896601853558792) (lf 139646432968734) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8412670172895966150788) (lf 116009885581324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404841) (lf 6272631656766815633428) (lf 132506789404841) (lf 132506789404841)) (lf 3211559)) (node (node (lf 57728185999369) (lf 1080956277062631464) (lf 57728185999369) (lf 57728185999369)) (node (lf 129756131049668) (lf 1044951123838697520) (lf 129756131049668) (lf 129756131049668)) (node (lf 140203773452495) (lf 8707800042780114944038) (lf 140203773452495) (lf 140203773452495)) (lf 3252619)) (node (node (lf 4362477615) (lf 9371783759039157452854) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038938879508502) (lf 7674593206973476683784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114419) (lf 1044936275599523896) (lf 16712114419) (lf 16712114419)) (lf 109962102112320))) (node (node (node (lf 10403045515) (lf 116554675683352) (lf 10403045515) (lf 10403045515)) (node (lf 4362559543) (lf 139646433230912) (lf 4362559543) (lf 4362559543)) (node (lf 1876069) (lf 828759092217905164) (lf 1876069) (lf 1876069)) (lf 1148555360443678942)) (node (node (lf 319523) (lf 116554675683358) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 17181597708) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150634525732254580904) (lf 8560036937906308562980) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522881)) (node (node (lf 8560081976655523119240) (lf 900822184887795758) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843434573) (lf 127557509644348) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722499121) (lf 882798990016872490) (lf 62129722499121) (lf 62129722499121)) (lf 13086605342)) (node (node (lf 12550856883) (lf 9371864823832450269238) (lf 12550856883) (lf 12550856883)) (node (lf 6510288981) (lf 8707655911099364409352) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 1071971067906097212) (lf 16712130791) (lf 16712130791)) (lf 954873085252239432))))) (node (node (node (node (node (lf 1106053) (lf 1144026468625399884) (lf 1106053) (lf 1106053)) (node (lf 8929061901273685835922) (lf 9371900852629469298742) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967257) (lf 8560117987306438590472) (lf 8120967257) (lf 8120967257)) (node (lf 17114783927) (lf 1071986461069115452) (lf 17114783927) (lf 17114783927))) (node (node (lf 5167489035) (lf 837761893560287262) (lf 5167489035) (lf 5167489035)) (node (lf 4362526751) (lf 1144050653250650176) (lf 4362526751) (lf 4362526751)) (node (lf 7315693637) (lf 1062946276330831884) (lf 7315693637) (lf 7315693637)) (lf 141304291885304)) (node (node (lf 1400995) (lf 138546787385374) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 1062965520066510862) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 765702100633337892) (lf 7449960491) (lf 7449960491)) (lf 3260741)) (node (node (lf 3959808043) (lf 1116994970222805038) (lf 3959808043) (lf 3959808043)) (node (lf 62127843418185) (lf 134154579509308) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 1098971775351881770) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 109964249595934))) (node (node (node (lf 4630618117) (lf 6442696728) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 8855337977568157040698) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 1153051256106614792) (lf 1728715) (lf 1728715)) (node (lf 141303956185305) (lf 1153051262549065832) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14027202697) (lf 138546786975774) (lf 14027202697) (lf 14027202697)) (node (lf 4362575921) (lf 1080976068271931468) (lf 4362575921) (lf 4362575921)) (node (lf 7047274567) (lf 134148203708428) (lf 7047274567) (lf 7047274567)) (lf 3211529)) (node (node (lf 127004935774343) (lf 9150404808059149271080) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443753096) (lf 140752454975524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501005) (lf 8707691955289546227748) (lf 8389501005) (lf 8389501005)) (lf 3375457)) (node (node (lf 3288637453) (lf 1117002666804314158) (lf 3288637453) (lf 3288637453)) (node (lf 696403) (lf 140753462091886) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 8560118009296671146032) (lf 132507057660081) (lf 132507057660081)) (lf 4496818222))) (node (node (node (lf 13355786375) (lf 927841584031383576) (lf 13355786375) (lf 13355786375)) (node (lf 31339772715033) (lf 9372026955618059157562) (lf 31339772715033) (lf 31339772715033)) (node (lf 778271) (lf 765702099425329164) (lf 778271) (lf 778271)) (lf 17114816747)) (node (node (lf 14295408773) (lf 1080966172666970142) (lf 14295408773) (lf 14295408773)) (node (lf 117111747322053) (lf 950349690455752712) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642281) (lf 738668408241160206) (lf 66528037642281) (lf 66528037642281)) (lf 3293461)) (node (node (lf 57728185999399) (lf 1144006672785080360) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947140) (lf 1098994318964588586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929871) (lf 1153051257985663012) (lf 62129856929871) (lf 62129856929871)) (lf 3195245)) (node (node (lf 3288719375) (lf 139646433230894) (lf 3288719375) (lf 3288719375)) (node (lf 972894631594852500) (lf 6493992579054663139336) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727597867123) (lf 1153035865627951152) (lf 68727597867123) (lf 68727597867123)) (lf 102265520652346))) (node (node (node (lf 11342520455) (lf 6442975256) (lf 11342520455) (lf 11342520455)) (node (lf 102816351084699) (lf 1144026463994478656) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 801734195516096524) (lf 1876131) (lf 1876131)) (lf 140754468946164)) (node (node (lf 1269787) (lf 1117002666804314142) (lf 1269787) (lf 1269787)) (node (lf 15503794375) (lf 116010825220108) (lf 15503794375) (lf 15503794375)) (node (lf 132506789388457) (lf 1153014973027663892) (lf 132506789388457) (lf 132506789388457)) (lf 3457321)) (node (node (lf 128104447402149) (lf 9372080988917983051816) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929465414) (lf 140752455073840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341966) (lf 6789194546121779052586) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3187075)) (node (node (lf 4362477609) (lf 100062001102902) (lf 4362477609) (lf 4362477609)) (node (lf 1777815) (lf 6789167505832317108232) (lf 1777815) (lf 1777815)) (node (lf 16980582645) (lf 1153029269094957112) (lf 16980582645) (lf 16980582645)) (lf 116561319460928)))) (node (node (node (node (lf 1597575) (lf 1144030866671910996) (lf 1597575) (lf 1597575)) (node (lf 12013838485) (lf 900822184887844922) (lf 12013838485) (lf 12013838485)) (node (lf 8120901657) (lf 1044909887320457224) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077785) (lf 140753863868476) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 43433863667727) (lf 1080956277062172702) (lf 43433863667727) (lf 43433863667727)) (node (lf 8523358239) (lf 8855355999663247949896) (lf 8523358239) (lf 8523358239)) (node (lf 15906709733) (lf 1044932977064558604) (lf 15906709733) (lf 15906709733)) (lf 3162371)) (node (node (lf 10773348921001831055364) (lf 1144052852273938462) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455598217) (lf 950356289404665892) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 8781415881189735350308) (lf 15906726059) (lf 15906726059)) (lf 3424585)) (node (node (lf 1053944578863022218) (lf 112155286831150) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12396716473473078755400) (lf 950373883738456132) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107217) (lf 1153029268155433002) (lf 132507192107217) (lf 132507192107217)) (lf 13087014942))) (node (node (node (lf 13221568645) (lf 819747494782369816) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 7600977394952135344186) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663131) (lf 792711602964119564) (lf 1663131) (lf 1663131)) (lf 9445854497302812229816)) (node (node (lf 10134659219) (lf 900819985864507422) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 1080977167783559246) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1062957271447273484) (lf 16040927463) (lf 16040927463)) (lf 3326217)) (node (node (lf 1035920284480454790) (lf 7822257249148155150376) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 1062965521677123622) (lf 13893214411) (lf 13893214411)) (node (lf 139104127639757) (lf 1044925280483246116) (lf 139104127639757) (lf 139104127639757)) (lf 3490145)) (node (node (lf 7315267597) (lf 112156629106734) (lf 7315267597) (lf 7315267597)) (node (lf 1990867) (lf 792708304429219848) (lf 1990867) (lf 1990867)) (node (lf 141303419117745) (lf 1044931877553012784) (lf 141303419117745) (lf 141303419117745)) (lf 131954482479150))) (node (node (node (lf 11208417415) (lf 1116992771199516696) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023593) (lf 927851479636181056) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600517712) (lf 882795691481792524) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2072701)) (node (node (lf 2080579607) (lf 109955995140126) (lf 2080579607) (lf 2080579607)) (node (lf 125907571875973) (lf 116007604027400) (lf 125907571875973) (lf 125907571875973)) (node (lf 108807751488355205487820840) (lf 765690006005432334) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490073)) (node (node (lf 57727649128485) (lf 8855355982071061905448) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082885) (lf 1004403883784994864) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438094895) (lf 8560081975002093977638) (lf 69826438094895) (lf 69826438094895)) (lf 3457393)) (node (node (lf 61026049810471) (lf 7379535399074901999670) (lf 61026049810471) (lf 61026049810471)) (node (lf 729159) (lf 7674584199774221926408) (lf 729159) (lf 729159)) (node (lf 66528306045013) (lf 8781713125362212110384) (lf 66528306045013) (lf 66528306045013)) (lf 927848738104918074))) (node (node (node (lf 13490004101) (lf 139646432968728) (lf 13490004101) (lf 13490004101)) (node (lf 137451504287898) (lf 1135020364117164096) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892515) (lf 936842186350477324) (lf 1892515) (lf 1892515)) (lf 2089087)) (node (node (lf 1532059) (lf 954875276826345502) (lf 1532059) (lf 1532059)) (node (lf 15503777927) (lf 116011630624780) (lf 15503777927) (lf 15503777927)) (node (lf 136905372803273) (lf 882786895388966932) (lf 136905372803273) (lf 136905372803273)) (lf 3227955)) (node (node (lf 97318121808009) (lf 954863182198259758) (lf 97318121808009) (lf 97318121808009)) (node (lf 8191291231262545068174) (lf 122607895019576) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946257) (lf 8560081977201117233194) (lf 62129856946257) (lf 62129856946257)) (lf 3359103)) (node (node (lf 11216124835161333678120) (lf 1144014369366474806) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1827015) (lf 8560054936911655288840) (lf 1827015) (lf 1827015)) (node (lf 16980549845) (lf 936856480001851452) (lf 16980549845) (lf 16980549845)) (lf 136352529055808)))) (node (node (node (node (lf 1597587) (lf 1135043458626453624) (lf 1597587) (lf 1597587)) (node (lf 16443187365) (lf 102261024358458) (lf 16443187365) (lf 16443187365)) (node (lf 136354006204616) (lf 7674728314962298044424) (lf 136354006204616) (lf 136354006204616)) (node (lf 13872496543863466033208) (lf 1153051260133146692) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 113259295359110) (lf 102258474074142) (lf 113259295359110) (lf 113259295359110)) (node (lf 3959808031) (lf 927851480844189768) (lf 3959808031) (lf 3959808031)) (node (lf 16443613413) (lf 1062950674377408524) (lf 16443613413) (lf 16443613413)) (lf 3227907)) (node (node (lf 1368103) (lf 918826688060964904) (lf 1368103) (lf 1368103)) (node (lf 128107668971721) (lf 122606552842276) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846250155) (lf 792723698397610020) (lf 16846250155) (lf 16846250155)) (lf 3457359)) (node (node (lf 7315267627) (lf 131948912050222) (lf 7315267627) (lf 7315267627)) (node (lf 132505178595529) (lf 1062977069569114216) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 8707908131370195288106) (lf 141303419363537) (lf 141303419363537)) (lf 138549404860446))) (node (node (node (lf 882795696851320965) (lf 102258474074136) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1107986675685277846) (lf 8855364999165921312826) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321741) (lf 1062927584632881164) (lf 6510321741) (lf 6510321741)) (lf 2056315)) (node (node (lf 46730922074117) (lf 1116992771199516702) (lf 46730922074117) (lf 46730922074117)) (node (lf 1663171) (lf 9298239993616737894484) (lf 1663171) (lf 1663171)) (node (lf 16577847527) (lf 140751447654412) (lf 16577847527) (lf 16577847527)) (lf 3162383)) (node (node (lf 26940786663461) (lf 900812289283194920) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772246155) (lf 950360687853895722) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590605) (lf 7674728330355460833316) (lf 139104127590605) (lf 139104127590605)) (lf 3195235)) (node (node (lf 7315365901) (lf 1080977167783411758) (lf 7315365901) (lf 7315365901)) (node (lf 102762974726248130400632900) (lf 936823494652559368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9445818464107209818288) (lf 140749300006960) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 878304194132918326))) (node (node (node (lf 40133852209157) (lf 954865381221548056) (lf 40133852209157) (lf 40133852209157)) (node (lf 11511308765289750265880) (lf 1135017065582231616) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843877) (lf 1071946878649925644) (lf 843877) (lf 843877)) (lf 14020088513050675216444)) (node (node (lf 12282159239) (lf 131948912050206) (lf 12282159239) (lf 12282159239)) (node (lf 7822338331541218279556) (lf 116009482878988) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108807751488355205353373736) (lf 1071934784022216718) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195173)) (node (node (lf 31339370061833) (lf 9298086847040151207976) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062963875027697860) (lf 1004410480854859824) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507192058063) (lf 1062940778772791334) (lf 132507192058063) (lf 132507192058063)) (lf 3195253)) (node (node (lf 7449468943) (lf 8855274924974350483510) (lf 7449468943) (lf 7449468943)) (node (lf 974919) (lf 6272640657369000624136) (lf 974919) (lf 974919)) (node (lf 13724936101522781798484) (lf 140749434224690) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1135014320964337722))) (node (node (node (lf 1006739467) (lf 112156629106712) (lf 1006739467) (lf 1006739467)) (node (lf 68723839311931) (lf 1144030862041055296) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 1098971775351734284) (lf 1990851) (lf 1990851)) (lf 1153061709118619870)) (node (node (lf 1261716) (lf 954876376337989662) (lf 1261716) (lf 1261716)) (node (lf 57729796874309) (lf 129756532932620) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579048063176) (lf 6494001601647080685604) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211577)) (node (node (lf 128104447385737) (lf 1135007169977434158) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 122608700391484) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 828755793951522858) (lf 62129856716849) (lf 62129856716849)) (lf 13086474264)) (node (node (lf 11289920815357227327522) (lf 9371846809433940754486) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1630359) (lf 7231916385199915925512) (lf 1630359) (lf 1630359)) (node (lf 8121147447) (lf 140750642249788) (lf 8121147447) (lf 8121147447)) (lf 139651063988288)))) (node (node (node (node (lf 1409359877) (lf 102258473943064) (lf 1409359877) (lf 1409359877)) (node (lf 134152768077988) (lf 1144016568389730362) (lf 134152768077988) (lf 134152768077988)) (node (lf 104576584825608356753915930) (lf 8781587002582412951560) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956300009) (lf 8781713142954398154832) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1712271) (lf 116553870065694) (lf 1712271) (lf 1712271)) (node (lf 8523276335) (lf 9372062992111659581512) (lf 8523276335) (lf 8523276335)) (node (lf 16443547813) (lf 114354578489356) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 88859811120682653817520134) (lf 1080956277062221864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7969930299079227113608) (lf 1044957720103157796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584194661) (lf 8707655926492527198244) (lf 7584194661) (lf 7584194661)) (lf 3359063)) (node (node (lf 4093992973) (lf 918844280247222318) (lf 4093992973) (lf 4093992973)) (node (lf 14027432137) (lf 1071986467847127148) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856721) (lf 801737494722134064) (lf 132507057856721) (lf 132507057856721)) (lf 107214597963822))) (node (node (node (lf 4764803079) (lf 139646432821272) (lf 4764803079) (lf 4764803079)) (node (lf 1515577) (lf 1080966172667281466) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 81367887151116) (lf 8389369933) (lf 8389369933)) (lf 16980599027)) (node (node (lf 1243039678253408260) (lf 900822184887795742) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 46734412128261) (lf 1135039055815114848) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266164902) (lf 1071986461069115404) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326223)) (node (node (lf 31339370061863) (lf 92365419708456) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 950367284923760682) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135039063399416012) (lf 1153035864822644772) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3211625)) (node (node (lf 61026184060971) (lf 1117009263874179118) (lf 61026184060971) (lf 61026184060971)) (node (lf 119311307415701) (lf 639585917903945736) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 1153029268558086192) (lf 16443662515) (lf 16443662515)) (lf 107214598045750))) (node (node (node (lf 9740205152082650513412) (lf 109955995140120) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136351858475176) (lf 112156629106752) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892581) (lf 91263491948556) (lf 1892581) (lf 1892581)) (lf 141304224768237)) (node (node (lf 10330573011789929414664) (lf 918844280247222302) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302198343) (lf 122606955347980) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 738671706776043540) (lf 136904835915945) (lf 136904835915945)) (lf 3227943)) (node (node (lf 89462576903014139050622984) (lf 1134999473396383784) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 129756332400836) (lf 1062965522348212272) (lf 129756332400836) (lf 129756332400836)) (node (lf 9372026984762366017742) (lf 8707908129171172032550) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3408249)) (node (node (lf 7583703087) (lf 900819985864589366) (lf 7583703087) (lf 7583703087)) (node (lf 1777875) (lf 8560036922513145774088) (lf 1777875) (lf 1777875)) (node (lf 139104664576213) (lf 1062950674377441336) (lf 139104664576213) (lf 139104664576213)) (lf 109964249595968))) (node (node (node (lf 11476787339) (lf 1144030862041055256) (lf 11476787339) (lf 11476787339)) (node (lf 4362559535) (lf 1117024657037197376) (lf 4362559535) (lf 4362559535)) (node (lf 7315726437) (lf 96761050169356) (lf 7315726437) (lf 7315726437)) (lf 141304359002361)) (node (node (lf 352291) (lf 1080980466318344222) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 17181696012) (lf 57729796874249) (lf 57729796874249)) (node (lf 9150666052579047833768) (lf 8707610890496253411364) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3547567)) (node (node (lf 8560118005452542083208) (lf 918836583665713198) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 53331750412361) (lf 127558314950716) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 936842186350624810) (lf 62129454063665) (lf 62129454063665)) (lf 100066497314846)) (node (node (lf 12282388627) (lf 954863183003811894) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 1153018270757289992) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 140751447654460) (lf 16712130743) (lf 16712130743)) (lf 1117002671837872200))))))
set_option maxRecDepth 524288 in
private def p25631 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19142e143cb87560f2a0e8c1d11b653ade07780f69d6b0eac1e44eb3872a0cbc1ac4eb1891e14ea757c32906b90f161d583c49d5b1cc43974eab8a12162c73c4ea985d20fea746c4e31d193086257848f18413a9e2ee85e908f53a960fe826a9d4718ec13b86569d4307f41374e9f8aa6155423d46c988060e9c3644e9d882a13bc3194e9b8e4e1dbe3b8876e9d3314d43344e9783fa096c11b4e9588121142749ce3f0cad1dae3b6876a9d2338fc7164e8f874e0ff41dd871d89ae38b2364c3bb01c21c743b686c89c7f38fc3b54e8d8bf6112c26c847b0c8e154c33a45e38bb6178c23d4e8b8c2e3a2639787310ec93a1e20883c69d0b0b1c1e34e8384a2103c07146db80be12f636d87670d4912ee25e84bb07f53a0628a85609cff192430386769cfb1d94367c7310d9d39ee24784f89cf3123c29e4e77810210ca73ac6670a7539ce20a83fa9ce3143c0c54e6f8b42123c25a816b09f139b62fd86309cd712d40b587549cd3105427a86309ccf01fc0c647098e4a1c22732c2e70649398e0018bcf181a06c45db4e6185d2006272bc2af076a0b0a721c41107f530862c584fa8c6b00cc721462d8c5a0f9431a47418eba1d0260fc5090a7503c607980f100311ace3b486b28d1f1a3c0024c1b81fa08a40fb46938d26001260bc49b0a75000e0018bf9181a06ac5db4c018eae1da439f4bdd855e12241da82c48dd70d4c21946d18ece1baa351c0e30d461b4234fc42d06b502f62eb80bd0d3e1d6a16ec2b305b92f0e25784fa97830abc16285d715a71c1c3acc7490eb11d56025812e8e771d9c36d46df895e188427c46998d321b7a350c45d0d421cea378c5390d8f142c28684328d2b11ec00c812908f60064304832781ae08ea001c00304c62fb45db819f1819098e0b081030456045422f84611cc108ae0038009025e11a40c641f58a1e0632001cc0d000630840fa82630d2907d63638bed000630843aa8bdd1cae301411580031842127c07e8c1f1786040c004807f022a2f0409a81710422010460d8c01064e02b40fa469b8d361bc23aac1030312391c10886ed81de09ba0face6703e91b1e0cf8bb68d2b0844600400397ba000c72b822b18091a46159803509420b6212ac2b3006a128416d400397ba03f460f8bc31cae3014363813502e2306c24086110952000c1d983b5182e0acc01a84a105b60bc426987550e79000e5ee86c702e2306c2548e57180a184424081350b8a307c5e18ad30dda305c15980350942000c26784d30ad60bc416d83c908261a4412a86f70d2a1d5c2ec864f0d1a308a348cc0d054a3012001c0fd0e7a1cfc34886950db61b0c193800100051bb63638171183612a472b8c050c22120409a80fd183e2f0c01486ed0ad6133c39e873f0d221a5436d86c3064e000e00180bc8ddb307c5e180290d8e05c460d84a91cae3014308813501fa1bb43aac6910db6398a1e5c41307951bb615784810e021cf43aa82c5099e176419d85210c9e39a2363cc1f1786395c6028e55182e0abc2448029076a1bb460d86110952051c73285d90c9e1b1c36d86910e021cf416284cf067615ac2908e698a7e3072363cc05028e03f4731469f8d3e1b1a732c14709521d5c34a873f099e15ac0f946ed981a1bb47328bb68ddb307c24a86ed1802040c08a8bb7181a0024734819f17d939a6287818f04ce03da732c1b718391bb607e8c1f1786395c60280ad0b7a08a40fc86eb0d221c043aa86ed1caa305c157848900520ed42ea82c30c1618441788c1b184616ac27f46ed9cae301411480fd0b7a307c5e180ad03f21bb434a86dd026a05c460d8e63864e010404e8bc0983f395c60281030062399460e849b022a04d40b08171041e086c5ee8c1b181a300461080fd095208a424085bd1cc6193c61185a50a7614242878c1f17da073c132811b03ee399e36e87690dd9398e2de81011cae398c6024e65976e06dc6064e63826a05840b88bdd183608a430885d30eaa1a4436d86eb064e000c0fc4e61825e00340c64e5f86660d6a72ece4101ed396e20883c89cb31ad4382c75d0e09395e0b681031caa305c72b8009003600c45e18209042e30046108c0d020202b42de83b5017a1b0434886eb03f60984132818917d9395e0b68e55182e040c08a82150412085c230847d09362f0c6008c21181a307405683b5020216f432885d70eaa1a4437581fb04c209940c58bec9cab040c01a84a10229394e28c8083031d150e28a818c8a7f14fc23085428da71dc43694e51895e38da727c4af09ed2f5e127824504a220ba0e5c24904a6210a0e0c03d095204720ddc1bb17ae07045f241bb839606ec5ec4e4d87c20f7c0768501810610ca27fc50108be13fa725c143026e2f4271cc4491c710c26188830907f5392628a85629c8f145c0c64e4584e61936326864b08f50c9e254811e86430c9c1f183209c870acc1e1849d05b9144628985110865390607580ed0031135e39484d58eda1c7222bc4d708ae135271fc76d0e5138f619a83749c771124172832f07220dba71cc2e506e5159e321866a8acb159c23485648e3306240c680ef0a2e1464219426d8e061da438c426b84da10c41354e37892213da71ac52f0a6e11ea719c2af07160e241604e31881e092c30b4e2f8ae615bc7004e2d88820ff421a84509c5738ac0128021176938ae627801d1799) (q (ReplayFast.packedGroup 6 0x627bcc03305b53cce79983ba9eef3acc1978f7585b612641ad432d865a1c8237bc6c30ded3dce33f863d1ee317ec33a4205840a170a7b7c4eb08f53b3e38787251d9d3db625082dc9ed71c5c3964f6986f62f02765c5090a790c1e216866a860b0c1c18283b51d953d9e06480f69e9b10342e283cd05720c1c7a683029ecb10b41ae4f6389ea13ac16c4f5d81de190c7ae4f598c7217d47ac4f618c9219da754c0491d513d7e78884329ebb19a43338433092e143429e4ebd8b8a3af27adc41101923a127acc54906d53d5e1fa86329eab0cc423d42018c0608042e14f538c7217d41b54f5184d210ca235c6490865035623585f2816303540584f4f80fe150a7a6c3d90c22038a783c24b1e0d3d2e172836e9e9310447724f479e22199a7a2c33306b13b3e2e684c51d9d3d0e24b853a9e830cc4219475181ae1d4279fc0b301ed3cf616e8499093a19aa79dc5c50cd53ce621a85cd1c5a3cde26b83b69e6b0ee4799c4d50e521142798c3b909aa1ca42274f2f881211023b4c41509ea07fe3b48322816307fc058471f893a0b62364c4030b9a10f41dd86c909aa0f6c38f4f2d889e135c1dd45118a22158a3aec75d07991c8634e8720864f048c1934e8f9d1e184a795c4c5060d3ca61aa866a9c971c947258e8d057217141e64f098b9a38c2738cec71ce13b4674484409d1f0f5c1804e8d898a186a738c72b0881392e3878725098a0c041eb861897830cac1b34771841e059c11c476d83fa08ca3b4c3f50c611d9e01982d88ec70d4421947618226044416e475d8d2208923abc01f016a017c34986a6808f011c1fd475181aa0062388c34706ce0f4c388474b88863c223a4c48917811c6608387188e8f1a0c7464745886a3a3a38ac3970e291ce62248ed08ce304147384455820e39c20e5c24f0395114e0a08e4a838305240e0422b820e08aa220c44108a907e608081f883ef04040fb41fb820207ea08ec0fd0239048607e8120823703f408d42c1855e0b02161c2af05850b1615782c486d3110c1b443bb874e0eea1dbc3a7076d1116220845281f3111c07c436b888a19c21b3c44306cd043e221836a81f703ec08740058eba0012354c75d0d511c363b4870c8d271da434947378ed21d5a381c7690e051b0e3b486c28daf1da436b47358ed21d1a373c7510dcd1c963b187608d2f1db434b47138eda1c4a20fc771083d1be637c874a8e471be43a2470b8df21c2a35ec7250d791ab639286ac8d8b1d24362445d8ece1172171c76705c51a3e3b3868e8d6f1d9c35b445d8e6a1172390c73908b91c3639b845c883f1c8420f46978e46107a171c70d05c5001634b8004823f03f408f444d88821132227c441089d38c62fb8e309d0f0eac7434bdd80522f72733c1071ccd1d5608287549c8f12e47244e3d820e391a5e7c4491c790b5615982d485b70acc16d45c3875e170a058c3b1016104560818114826304140984133820a04ca0c4c107031104be082812e825b0414096412b820a04aa1e6c3ab07990f1e1d583c686730adc19c42d785660b5a16cc2b305b10dbe224836e8317041c0c5418f820e063a0c6c10703190dc6224837086db11241b6437388920dca1bac44906e919f6225867c8ceb112c33a4679889619e2001c003179d081e08482068cef112c33b467b889619ea778c63d1de13ae63008eb89cd704147354e53820e394a793c02f06b13c9620a84ef0c613c8e32386450aaa3a34753862c8793104c1e44f21882a179c317862d0cce17f42748f1087930eac06483c89e3f0b9c1fd4f1d85760c0a78dc3890a4238821e4c5eb07913c6620486a31c593c5e197835a8d471a8c3994f1589de18aa782c5e11d3d3b961d580c91dc93a5629586fe8e6314c42f6866c8e5f125427d46cb88823a54397872b0e621d8c3b286cb0997103c129805909963c12228c44108a13c4e12485f70c2d3c46320863f08f51c3e3b1870e81bb3b2406e4f0d8a623c32787c40d01c53c1678280e29e1b14ac23d46ef8eba1bba785ce890c313c262c083671d5f14747574f078bee18621dcc3a707711bee37d82ac9e0b0f6c30c4f0385be0c122f2c4130bc93c06081821e9dff19fc2fd862e9dfb0aec1804e7f889619fc73f4ecd843e3b34110469d800a1c9434e4543820e150a77dc0cf01c13be62ce866a9def112c73f4ebd874e02cc1dd471585ca3af21e9c7710e2907d632185e70ccd039608381f481bb03941e980dc8df7038476386fa8bcb0eac2f24e8587563a1277ac7330dfa0ab23a7c7510e9d3bce1f383f90c5d199629a866489b317f426c862a9de3112c33f85fb0ced396e1d585ef1cb517962f283c89ddf1a1474c4235881e08d2760c5c50ccd032e0658ec09ddb0fdc1fa82369dd70cbc2194ee98c9203bc7504e7d8c863a8211ac0e11cfa185a119c23307f208d2767cecf0c253b9e1d385cd07753b962f783c89dc70eac72d475f874e0aec1db471f8ebe185a1eec7710e3e0f7237fc6010c0a11ea37ec6ff0df91c5e3a887169dc314d476fc3a106b53b762f786669db7102c76cc4c50c311136202838b08993b5e15d83469dab0ebc2194ed3896a13ea768c39b06e53b3e1eb83049d9b031408a4ecb87b2037a764c72b1d8f1d8c3654ec58a4238a2761c5fd0bf211ea760c0c300313afe32186669d7b15641b64ebb8c8e191423d4eb9875e) (ReplayFast.packedGroup 6 0x1a9a59cc05f15171ab436c46d588d214f214fc0a90146109414f86d5151640ec589cb17036e2c8a545c4230cd6421236ac3f108960f842d290670d1618c482186d5033e0a942108b391626408c0b88e5506b11b56224842107de0f845688b7b162e2e140b883631caa2ddc18f835906820be4545429f80ee0fc422583e1004a06c40da8b6f15a22dec5c1829f02a200ec2d290670d162e24318848b208603ec5c286d506c61adc048508587e2112c1f086870d1216ac318504d889616943444b7396e60a945c64b9d96e605645ce5043a086164c8264131896a04c2834c44b20d2421414a9087a0b62372842d069089622b44f7907d85362732830c5491371415e225905120fa415c8305083897204b283ed08320a3414483e50838896418445e90818546287a830c44b133a41847509080853f420c146829905460a7c45e8ea11159420e225908311ba41441428ea11175420e224844b0516023c5385081a0fe22641448894a0ff0a3c150896aa0fb112c83e898b051e225a83ec44b05020a0c4544ea1884a108c750507b896a419283cc045025d41de0229075896a04ba5d4cba9171941ce01d805e925341cc449829d125141ce151829f110941c639d9046a0df0bc419d83a4a0970bc41d24b4fa0962d4c1528b4ea0db109410580f6a0d341a4835c28f05120a0c455506988964144454828712f1419e22586630d114196097800f08f5418e1078236852b0a8414a88bca0c3112c4bd889920bf0a6c4ce505d807a411282dc293143d41663188686a0af0a5c14c88dca0ab0114829c4b9025d4146225828d051609fc466504f807a047a826c42308961a2434585e70cd51596224844b0ac9412e15382a916dd41262ba84a509a1411e02081d5208b12b408e50438892112c2c58564a083085407b503f884a03da81ec66b2077086c07b4faf87fa3eba81cc93f12760dec49c5037823a134481ac7230dc940ce25c8754a063012c04b502f829e05545f9502d882a01ca72cc02705823964044502b8a1e399a814c69105b200bc0c1502780be2a9638586ae86d30b7c1bf8368821f15341c1810e95332a64547837f15493dae1c48f6a951b0df41c08a8c9ed70e0c1c58a8a95330dec1c28a988aaf155c175836c8eeb0cbc1c9853305a20d5a0ffc41503fd1dce24784970c551c5e202844086d70e0c2a4871706d60f441eb844f1ed60d9a38bc7730eea1c5c7568367079e113a812cc7f1a2e06d46d84c1b8b7a306a18ac02f09260c5416c50238a1e408624d853c9ffb101c7fe8440a03f1d3c3964ffd9ffa1cb25ecc3f507ca2f6267bc499093a19b25ecc323014a0c725e2cbd9029e050c0ad8bc497b333dc0aa813d17b1348680f8d211b6d33de67b8bc69a4334840d88c8ca03f407c69a81a71951407e0d281ab18b1407680e8d2f1942069c6d7501da03a32140d28c52a03b06c40d58d1ca03700ac0394d11a036344463c81b11b11406e80d819f0332316280dd00f1a6940268048d2d0336327a804c19f03323142684cd7f18de06c4684419da0364024635819d189940260d19008a037328c698819b1b05406680c819f0362343280ccc730332315280bc1a31bf540563da87b70dfd404e31e8668a023126c08a4fc99f921e52796c3fd1e5909261248f0aa01f32a4806c19b1b11402e6968c9f034e36b2804c1b51a0d401e28a818a99ef052467b4f0b880e131c7858450a00b19e433d86051d75400e21b844e82fb0414081817ca00311b423985629fff11842b14ed1880e0e2c7688ed89ffb1d3c2c240e1881e03827fdc3a309e60c927fcc33500313a162088e848b6f063428a850f0b6d3fde23484f69feb1bfc33d4ff381da03ac7f8c06d00ce00627f7c40908a13fb621683569fd70f9c1fb83229fd30bb404a836e9fb701c47ed4f33886a3cca745ce8b08a13f9e268805f1fcb1ab43a14fe38656043a7f0c4710a793f7e0c48fd49fbb149c32c4fdb89e60e8c1904fd59faa3f747ed8d69036231927eec191034e06946354fdb8332066c63f4fd59faa345c624819f1a053f567ea8c470356341a7ecc191035206946c14fd7833206746d84fd5832a064c6264fd3815e03626b9cdb51916067c6b9487d880e21f27e8c03305b93a6e74d844e90fb1004207887c896710ec1dd44b1896612c41fd4fcf886a0eea5d4cba50ca22ea27e6c2bb07713f2e15082a312dd3f2630b8e89089d0f6e20787251d8e18641ed80e09f8f00240c64fc5873e02aa7cec0ef1f393a1e16680c71d0d3f0e763872b1c593f062e686169f7f1054277831c9e4717ec33b8f230cf53ef61d080aa9f7701fc00c4fb988ba1c027dbc50f182d3c1678286749f6b0adc2194fb39e123a247164fb185720d627d7c435089d3eb62ac836c89d713ac3164fab857637ba767cecf01b63a327d4c225022239727d3c43304e23e9628c808303193e8e0778e7c89db1384276847a9f43002472e4f9f83fa3e76324826e9f37094c263861a9f330cc41ac4f97822a001c097455d89e218b22adc55d0ab611ea7cac49905b13e4e2a685849f2318ec20f4f8f893a0b527c6c33306b93e2e324867c9f130fd41924f87896638da7c2c2e506d93a3e75a83c70b8a0ae47474e958a623a527c1c32b083d17e62fc85c29f0310bc1ad4f7f893a0b6a5e0c2df17813df621a83fd070a0aec7984f7b812a))) (q (q (ReplayFast.packedGroup 6 0x48c033809505da014a875c0ed086543a60388324a18f156486350e7a1ce260e14582811305439e50b90e5852e2652871c05901c5438625884f6978b11b415a8473056e2f12031c44701d218ec0314f6d806a3db286fc46108d213e286ec5250b11436e7d28432840f03ac10350d9831e3f527f0c46708ea14f271bc12b025a013c25d434d88c63f821a4c34908320d323b2c3e507ce08e20bdc18302f612d471b46cf898e18643678764a1af100477350d58a1e063a869c3e507ce08da868c1030445433e238818aa19b085c85450cb87c210ca7c8c4471f2143262e284b2a18b0dec80140e181a642841258ec901c108d612580d304693dee0498f7a9487290c14d82a31305290e8628a428d9f1b3c77d50c787360dc2854cee32151431614b89c6a1870bb404a842f06dd430617384bea17b18ec85e40b181d602c285fc5c51e6d42f613c8fdca17708446eb50b586f629b27d9c8d710d23ecc54090bb13d242d414d8fa3143142ee43488d714f242843958ec7080e092c1498efb143242e60598eb69f67235c53c860b0c9e1a34850872b1f6627a485b90b5a16a2a0a85bc2a3132d42d677490b3943242c614b89969f673b1c392840704963ecc71882a105263bec53985c5150628640598eb507ca3d82857c4991fa10cf61728b4880c71dac26a843f080217341db833d00c53cde1c282bb1e6e113a745c5f51d15140622586490a0209c2856c52708350cf619e8652a157092c77d50a98d220f32853c1030439429633590a3886203da3aec0c90bde1d72850c4371fdd427e77d909d9d923fba84dc12303014266834888093bb0a1c14089dca0d741ac30d88cca12f408c10f50958a9a3f8a849c5250a4e2912273c4dd09ce3aea848cd1f032235c2847c5f70bea27ba846c2b5075a0fea845c5250b0942267f587618ec2060a83fce7b091e1b5283dd07b1b9a167c6e9507b8b52168c6e44c8b99160ed461e4da598fa0d046d24deb88c211a427e4de79bce326c1a08deaa0db042408282389b6b36ac6da83b519d141961da8e0e8d2f0ba4029461b8502419230ac325063e019624982dc80c70e9c21d86968003018c000806487a318541e8861a9f2303a47c847818efe1e0400c47978f2e1e6400c4f4b87323d2a834cee910a13f3621d8fcca0cb09f414188baa0af04148325051820a41ea80ac607202909262fb82489f37103c7cd4ed9880a3b62746c4051d1940be287853c852b0a2414a4fd7854641fa54ccf6b15312a361c18a8c8dbf124436f4f3982a640ba796c4351e5906460c88fd69e0f0ff479c42e3881e3c1a158c2b105c5196e24e865a9fa7010c7e9500980fe062238ac44b0e293cc61fe84351e613fe61018eb89f7f0dcc1b882ed1ff11136226838b0e5a1d3c2c440f183fa044c08880f08c0318143008ebb1d3e19e2721c3ab1c853e5e1bf82df06cd1c4619587108b7f089410e85bf0be53dbe15980c9078d0da619583689c3b0acc15a846d08ca104470e4ef585660adc1d083589d43104c1e24e1d863a0c7c03884f899fb0acc15b835c97bf386c6e085711c392f162b0837496e705bc08a4453978a2dcc2298cfd029a2f7a684d0091a1139d6085819d036640626a7c6430cd12ea615b83ad100703bc32184328ff736ac66981bd1af91fe63fc837b070a1fea3fcc80306fe1fe25d2c39b056e0ad47d64b73978a2fec68e813b1a9d2dbe15982b51f7d2d9e0b88ecc901f201c40082bb101d2d8612880e081e308cc091812501e219341374b4981260cd41b74b238d063dc232dc3c305b5195626f8f6e8837195420d865a962304cc8214945a0a225140d281b316c1251658881ad16450fce0999043084a410481f820f128a0fca56cc3550d210fce212842307e20fcc139823720d1251610d89451692115456c4b498846083c212826e95b3108c3358ad917122dca596c68b0ccd25164a28215207d251614f8133128a2cb408a49458846126c24f849516e6199c5d48b6712892cb6018903e963f2d240cc8b8c82671094211813304e2415a585c15116dd025e0038009012d2be625a8161092a3e5a564c20f04dd04ce82b8ac903e6028c08384250846112c750826f20da080c81f820f04262b54287818d001a0054099817f091e14ec23d866709be1a2a099c1f308460fc422583e102d604cc318845f0d1639d2564c29f03e22be4564826315aa19c42878ea1031a00340954af9889607c4444894705462452564c425084604d40518ac915d209bc107903e95d306240c580091de92b2656a85a115912b6657f8b8d036e2e9256acae915da2b640d98af8959704240838272838303f40e040bd8b7a02f2564cacb16162c7c0a48ac895972cb4565813d15a92cb609d815516594216234818ca0a32e0c5a981a9162d3bd6230811495172a2c07d4b4f9dea38b2580c28f0502217214fc29f20a22d3a14fd051053e027458082a51609419e25a812c83f716f40fd5043a0862b8c57681a515b1410e8218b1103562c5a14fc29f20a3109421180f7041609bc8285059801a0632821c1a703622d4a5cecaff164e06c45c64b67973a2d9a5c4c44b0d0e13c43444b85892a05dc5894b7388460fc422583e10cd64162589c02d02292ba658981b503622e0a14fc29f15d20a94576429f853e2d3a36ccb850db10a7e14f8b72970b1ab402d46c38d86) (ReplayFast.packedGroup 6 0x171479989e481c715ac07183d510a20a1c43643d587aa185e1438407225e1ca426a84390502210475b90f30166435c42443d58676111c42180d30bee3c4c149886521e62152179c32f07260d6a071c61701c617dc17989db050227b2179c0e30bee185c1d08407087244bc39484d505e60f5430c843d8b9a46221eac9e5139a173421e42f38192459c7428407225e1cac763870f0e4a1ca43b587270da610e42fb83d50742033c84789df139a132c074863b1f22249407c832903e2022c76f80ab218e147402a89e30ca60dfc7a640e381c6185c8bb82f294570a045155177850e0a044ed42f393da0a4c50e40e38c2e033c2b5833b088e0bcc071919b0c330a0414389d281c703247428407225e185c77a83a101ee10bc0768edf06b214b40c791670e4e1b4c06780e701f2022c3958ec70e4a451c8bb861901c60bfc02a8d090156469e0f88e54a2ef450412581f10f763fcc0554617874215ac19d840721e63adc0599137087244bc84f86170e520944125860d09aa46244f25137880e44dc763872b1c5a29d41438a04a26f033c5b08efb049627b230bc0cf080e111c179909f04a2092c4f242f3880e44bc39587250e52135439385cd0c26185c12982f29e27101c897872b0e4a1ca426a87270b9a3c4a775c4491dd53c4e78982f30c2503c60fe823301de09bc0788125043e193424b917687230cbc1c891a69c97101c262916f07161cac89b8e4aa367215c14d887ea36338ec27b51af885e0d727d8c2b3235e3ec478851af856645a47d8c1251ca9173e1fa8052894f02cc7d883b885eb173c1d380cf080e111c77d80df1e62094c306802307ba0bd401f902705810bce21c8407074e3b9c78383dd0052120c25382f309a20b0439fc7030e7d02c606080b09e4f3c9c07b51ad81920f328d5c32f07223e128d4c23f1df545de216835b073a10c4216917701ed3b5623d864d1da9469e16383589f5b0e6c7d651a58cce17148c4c3b707760ae405990fba1ee0d6286ec0c921463b723a5c4c721b91b3e20382530d9d102e1c591888603102c5398a69098a0b7c18082b921f61d2a8d1c383149d42d61c490b4a34317dc8ce519f8c7a1f7c3ee895ca227444c3334e998c7a1a0474c519d939a0a5c4b5519b942a0a4c4f2519994e20a6c50946018c0219da8cbca77053628528caca590536283a8c9ca0f23230a5c4c6518f865e3fa28c6c58903be20e28c5cef50fd946261bf8a6ca1930424081821d043e02cc864518789320b728c2c63d0fce1f944ae51839f6629828c0c0ef1595092641888430492219286ec1e921b945fe14b883890fb21f4873917310de45f61508842a2e73bec763872b22e638b452e517b84a645e64a3829b125545060e58831049624924b9c28b12e543b68a090eca2ef0d7432dc0330cb545d60918052a2e7428487351718716102c725498585020a2c0f58984a2cf0a048b3516f871611028b6c6f90dc93da616f87170e4e0f4c7b4516b8502440a6f5cdeb031945961c591650e2d45a61008e350cd53dde1ca8f76849310d4124423d8212041411e5167850e25a24eec28f13b94596396874f0ead458e279868a9fc7050482e4f0b850e44ca34bc1230d2d1d5e26381ed0b0d02361c18435080e033c3958ec701c63bec39383d31ed23f8c1eb803f011a3c2c3ab4cf799ee0b728b0c28112f91996340863d0cc9195e145897c887b18ec21e876b04f2195a235c33301e611aa886d10d10dd457e24c853aa2bb0a744bd515ba10225ea8acc92b052e24528abc2971335455652c82a31319454e1bd808f1fc53f067e08a10944f11a429d4a2394460e2c1bf8a369447288c1c18a269e4f10bc7938e40a2a311d429d514f885e39041698358a29b09e432c476180e213cc7ed81f10ec1452e2d5868ca29301a434b509f8872427a8a3c9df0526283a8a2ca110536299a7e0c297131d10062008fc0a287008407d509983ba079c4904f759eea0d6242dd09910b545061ca8b48a27f3f0c77d4ea3887a1734751513d87420d7a4b4c28b12d13e5e1948f96a2770cbc1ca835aa2730e2c725513781660f6a89ac6370cb12f061bc8bc0a2670a2c41a5131880e44be21c8450a23f3bdc88f868ca25b0a2c1438976a25705e427f5129851620da893c559223941f6150907ca24b0aac6dc5123880210ec1db51218c7a2572887d10f0865447e3438597223b181c7c5511b89320b5288cc63d0d0219da7eec119138910fe21f827b1fb9445e2f685e108f5445634c86b4a227171430951118166089241fc28f107d443e324850104e20ce628c8338907f0a2c41f510d854620e26f3c3771bcd398615a8e60a15b09ec856510ba20e2a22884c259064d441e151899aa20b1acc3535103851e0a2c4c551018516261287fc6070ce943f614b899ca1f715344c950f9852e264a122c5f7048a185a782c48f09ed3a560e0803d0db5257634086691d2a3c120f0c1e1138607b448e41e183c207944ae45f1819217c2877c1e70559439e87790e712e116fe11284970b7d439e87790e71dd243c614790f0a1db43b400c50f7885e03da87ac09505da0fec7a584169e0b18f434087311e0a199a877c99521de0a744f350f381923ada2f8c5f11d6943be8738ee921dd25c6145828712e143c614589c6a1df29f415189949c730e6471c509586fa023c84a50ed8ea2)) (q (ReplayFast.packedGroup 6 0x17141db423d942a3ba453b42358212429a0bdc63b08721ca43b58727074e17347838f910ca60ae475740e381a602c4203823d01c605ec716844122de1f943f38a5106ee0e0c5348eb3065e0b947f48b49059600620bdc72702f6034c11e80e30e521354395870f1d8e1cb43a78235061245fc1c582f105360f4c2b5833b052e0eec05980c51eee0c04203843505e90eee1c584c50ad6101c4ce8607133618f407b867d085e15142c0851d06b60d743358395057217141db8300861308d40bd829b0e5a1d3c39484d501a608f407180b1080e0eec3bc877b10de217c432886d0896181c31e839f086a46242e2866b22d2147418480c5094e0ccc19783530032218c0348383064213048c6430985ce0e7c3bd877901ee10ac21780ed06b20b2c72e87511fd204a41848863097e20e41c1854503be3ff21ddc2350e4e05ec14d80e904c21cb43a7872b1d8e1ca426a86d301a608f40718407019e03e414b808b13361dd40598efb01be01544ce86070c7a19f42a291931f8a07644c9843507761714308866b0a3a160a3bac60b01a608f42b5817b046a0a5c4cd82610e521354071840701ee10bc4c9843523260e7c8c483590b8a0acc302810921a108d611e872902f610e43b5823482f71cac76387250e52135439380d3047a038c19d84070fba0bc4262838b0fd61dd450a8855143a10d4265892b02f602cc17ac2f5077505ee12c87c70f921cb43a7872b0e4a15ac203860b01ee10c47f98835143e181c33e83270a8a39747d48587022207640bd48358c1619bc2fa868b22251fae1c5872b0e4a101c12480b31d6e285442a85cd1d9d1f763958ec70e52135439380d3047a038c2b5833b080e182c3ee8775142a283c3e487c710aa287421a839f2312181405984a705ea0cbc1c18a128c0b1ca426a8435073e46242e280cf0e4e1b4c07b80e7085e10c407680f906b246948b4808b05961a2c302867d1cba1d4425c91488eeb1cac763872909aa1c9c071856b0676101c3058ee91d6e1a2c0598775086a0eec1dc85c505723afc759886d14de0e0c17a47dd8e5209240598eb7142a283c1cf843c849310e439484d5080e3b9c3ba40e3880e032474280e3088245bc1bb83830fbe1f747b3914f2186293a071d0f30192101c394872b0ed61c9438780e3049213141c591391d1e08fc1f283e70c3241b406482970476266c2f783cd044a0b447d84619887208d2124c0c91d0a464a071c72b1d8e1c3c39280c91d0a43cc2038a0f0f921f1c42a84c5071644e42658e8f047e24ac1f280e3143a17bc7b383cd08623ca412440e387161314396874f0ad6182c32785230d1a16042a280e30cf6287a2abc32f06e108f60698407047a155c8978e2d14e629d48c28fa3232d155e069823d0fd6155c85883a10c31155e11e855714323ba485b8a828aaf0bc43958ec70e521354393833b080e0e842ab80b3018a1dd47bb8435087a0eec1dc82b906be14d44368a6f06fe0bd23f5c0d3047a1fac1309193073e42c430cc72909aa101c87c8435087a455c29a8ee10c3246223f5c72909aa034c11e84070c161fac50c8a5514e63ba475b839f086a129c21e868b085a469454047eb8e563b1c39484d501a6101c1d0855701661dd421a843d07760ee42e282b906be14d42998a57143a21b43f88fdb03fa3bec11f8ecc8eeb28547748a770ccb0a8c4c9455787423adc50a843d143a43dc770443d886a1354203843c847b462c203823d225e11041bb866506fe20d42ab87eb08163d9c1978fe9229d155e1d5884d0fe229bc2248eb3065e155c3ba8fe905363b7c8a78a891d761baa41ad0f31432213450e466581923a1452a884d14ad08f60648e8521e6462c39387290e561b4c3b587250e1e3b1c8c9866521620324058884d22ae20d48bf80e9019e132c07c8297011608f2426cee1085e3d9a11ec9150b8a3ad41f383e5047a0f3416983e3074207c487680ab00aa3d341bf8990906b10e431d86530a3a43dc76f4665a1e6032474291930e563b1c392918b143221541d084cb1256096487987c70192038c50f860701ee0926193914e81c719bc8ad40d38cca0a1c33282a10bee034c0718407088e20d405980c9109a3c4c12488650ef21dec43783a7086a38b4393872907ba13541498ee707760ee442a886d0b8a0ae47fc85671d6614bc43182df10be0e7c03884ed06413c4e203824b1df63b1c14e872b1c5a264a426c40710d229cc125913e906b3adc3ddc29322b90c1e1af835b07860c1a332c0e30cca02cc06487bb108e1cac1408ec716c220d442048479c5a0a2c4b748358f763c4c500884d080e1ca4395872d09aa3b1c3a78b61109207ac21a83bb0772171415c85671d66147442383830b0a153441a4b61819e2d82789c4070c2e38fe128909e940344dc428484d909a28043dfc0cf1f862d823ddc33b080e27a442189e5086a38b439387290e56135476383bb07720bd415c83831d66278a332ceb722ce3adc8ce46598c7610e48978e3f0cb118662168f3a876f10d41db42358c76148c8a640e3846a038c1ea8e9913b90f56770842f085a14d475b866b042609ba11ac0e307aa0a84770842d046a3a6482d42358bee14d475b8e990cd602cc43785c504690f560718535080e1efc3dd83a11dc20d7c216833107aa273414d89ef0cca446424e86fe87ab3adc33580b30786) (ReplayFast.packedGroup 6 0xb9c726831c87a300fc305840700c6030c8a2843708a21ca438983c1232e3cf422e91950a8e0eec3958725057a0bd48c1868b0712199c2e28f2d01660f4472e809f01ae1a5c168d179098e0b422a3c7c905361fda1e8c60b0d160c8461184c1106a0f4406d886e85eb0e8c17a832088bb10dc1c28f3705761714333866b0d1614742d285a3069236e40d58dee8783437406485ef1ece1a2c33590a901da14ac2d290d885eb13047ed82d10b8a3be433342d18c260f442fa917b10dd0af683e8a1f052627ba0bdc2bb1e5500fe07780630c862b2c1f98ba901863adc05980c902f63ba44ae9183007e0926421829d107100fe2038447019e45cc78981cb0f7a1ee44f289e1074e38b47be83890e4e1cac3968f311e5a3b1c3a782bf057a17142e4860d0c22037c2b383dd0a3a00fc2c0805f09561a94158854708b905ee06480b30c8603bc73e85ed1c5a1ca426a85e1080e182c43e8f7d1f9e08fc8a082d10b8a1d845964063849205ec03187ea8493018c0bd9157143905ee0bd8063049202cc064828714023ba41e0872b1d8e2d843ee42498166032443691371dd2442a031c17b0492018c14080b301920bd2031c24902f610e420380b3225e1ca426a8ee70186032450a806314b909260bd82490166101c897872b1d8e2d8414784390e52135477380c90c2e3ba443f42498872101c0bd80b3225e1ca426a8ee704920324432424984c2101c059912f0e563b1c8558439080e02cc39484d51dce032412489e482f71f6c0bd87d90fd70a043f2c28b13111f6e3ec87db02f51f76834883e8fb71f6c774912c8fb70a3c14589ca8fb33adc0bd8281018645ac8b391290502101c89787330dfa033c128872b1d8e3a0c02a87bf0e521dac145860704f610fc85682ad0c6e17142e681d9130a079c33b867d1302244c2c990a904b2060a3dfc28b12fd0a7e14f80ef051609c44b783ab21b518162e290ac82f705ec4cd82a315120a5c50e8ee9053a27b22c1c5450b05018e03190f882f7030c203817b0e4e1ca43b586051d6e3f043d0860707a6182c85184390cee19f434685450ab242f43ddc97b22a6284a3d0c7bb23391b2e14b89cc8c0b3adc8ad829720bd17b64f282a114ed178653382a113c10b464ef82a114b105ee8978451086e2992071c2511c95034e19980848187038c14080c2818f45a42f0847b0bda45a2061c17b018618f406380d31dd2181c07182d1016603243028e2d0d2918163958ec716c244a2168c2d10d2a38b436582590ef60a2c3d086048d9708d4365877b85161e8a365c2d10d2a1dec1458605886a101c305883712261814365897c8ef744043958725080e182c1458327106e3ea412886050b8a3a344be469585162602168c0f701da3b942f783cd05a20b4c1f3866b04020624297869504b207cc72a8fd48d2b0acc07b80ed016241b434a4775875a3ed221ec19f1ae905ee06380d30186038c1408ee90cde089c0bd80b301920bd442d87bf14750bd62038439225e1ca439584d51d8e3b9c5b0885682f7182c3468607214619da063c0c31d32038c14080c301c6034c1d08ee90516031c7168729087a2622063cee9080e031c05980c910ae38fc51d40c78c0e03dc21784311dbe19f42c686768187038c203860b018e1a2c061817b05ea0a3c43f8e2d0e52135458086099d6e3afc05985c51f9d0bd607180c7018605ec0698407051e0bd43048e2d22de2ae2304c0d301c6031c061860b0d1605ec17a8fa3051e094439587251d8e0a043fa8a4708623b0474642f5851e0bd471684cb8516270217ac60b1f460a3c203872b1d8e0a045b08a3d0fb628b43ec80b30c0905ee14783c10e52135417a888110fe10e40bd90d72172217217ac3c10e563b1c392828f04a20bd41408b6101663adc3ba8a3d148e173474643c1880e0e468978e2d09950bd6147872905020bd43f2839f14590bd63958ec70c11030e07180c321e62c02061c0c70c161a2c1c882f501c6034c12880c307820bc4140877a8783038c1c882f51e920a2c4d440c3880e3adc05980c316c20ddc738439181c60bd41c8828121e621721c8c2f5018e038c20382510fba44bc2208ac50706392c559839107811f76071825105ea031c3958ec705022d840598e851d6e1dee5238e4b14590bd614780e2818f038c0698407018e44bc71682f509960a3c7d187dc89970a3c55e42f5909a101c063912f0ef6038a063c3a101c6101c394872b09aa3b1c06384cb1dc214d4216842f06be0ae43f582f50feb3cfc5b042f585ea46ca3f5c4071d6e02cc3358b610b8a3f3c147887e8997031c39483a101c6132c3f2c775051e10f43eec2811479132e1d080c70e56132c3944609a1722d82265cec701c6034c11382611d6e02cc5b084cb051e216a265c28f087a21fa063c84d0c121cac07180d3051e3d6c063837f1d8e1c9477a83a1016243cc140885d14721f640678e8309963acc1978fe900aa24d4169801903e2024c05546098c161a1c07186090ef743cc3bac28f0502292a304c60901c518ee76f84330a3a44d2304c3a104f637fa1e0c28f1541031e3958ec7051e21d45b0828101663adc51640c381de03dc06380c3060e0eac3218ebf1596177c1e183c106b23d1421082b700321d4471a860905de0fea2c1c4c50b010eee3fa829b0f8d0c268d780f68603156434642f58cd6)))) (q (q (ReplayFast.packedGroup 6 0x10b476f8f750b3a105412480df00aa3bb419242499d8e1cac1c842138d0e08d4896825b042508d620486871d6e02cc21c912f213e1ca411f876b07e603bc1098429085a09ec31d42139d6e0fcc077827104de084c86d83df07d6109c318859d1dbd05ee175836e816f05ec77480b70491082e105840b14a9082e1c591a2816f03bc324844b15963adc059803f1dd243cc11a823d0bf610240678f9d04e23bc47c582030426082c05b872b1d8e037c02a82538a2a1dd486d8e6707be18c432a84af03e6158c1ca80aa847b17ec3418f60846b266414e89ea83ff10e421a8aba82f705ec321803f21e63adc05981ff150e21bc53b85e71dde102421a8e2d0ace2a0c394872d0a3a13543a783b905723acc5388383133a077c7c941ff87e62ea40778643159607fc43585e70542159c421853703fa096c2ff91691d9a09cc09290db07da08e20ffc0ef1cfa3adc05990f30c8608d42f38eef0ace14740ff8435054227920ffc409019e3fbc15087290e561cb44f289e909aa3b1c3a783b91df6037c15c823f00aa3acc4f183830a92160426082fd03fe277a11ac2a113d508b62098eb482f700fc75b80b302f608b488681fd1d6e02cc8798261007e102405b872909aa094c3448235047a2a1c7e785c505a108d6059823505a217147e7866485a317fc10f862d0c5e12541f3841504721dc47694253a1e6102405b872909aa3adc1f980ef04c20e841298a89047a10e415fc4a7084e10b47d342538742033c2048eb7016643cc05b872b1d8e037c02a872909aa094c0789107081210e41518055132624541dc8059057226340bec4ef064103c677a81f109e205f40784253807e08d61518998845b08fc12d886b150a0806204909e82f73f5c4ce829d13dd02de716912f14e9015e02b80b701bd03a65aa8432811b1024897403f807e0a0404640c3818a03da046c0e900c600fc04682870186080431e87bf12d2181c203843708a21cb43a7828b0cfa15140bd910107120afa0bdc03f0516018c04680e9050e030c0bd8f490f7e25a4203843708a21cac763872909aa20dc3038259064e01c414582511df602cc11a86950f46094c72e4201850e18f434086690e6214ac80a911882f70a04143817b0c0e18f4203828b0cfa19dc2a28681040208b421b84510e5a1d3c15e838522020afe3ab8912857b0a2c8b0422d944224b48b28a3084030a1c0bd86070c7a19dc340867d0516101c12c875d12fe10dc4be89811e6e3df42e2866b0a124084888417b850218f42038841139e27443da87b704a242841c2895d0e56275c38784c51da2392c1eb8efd13a503a6046916b007d0236879803f050e02347748eb70166211c3958ec716c244ca046c0631f4600fc14380630c86030c203860b011a10dc22887290e5613547638eb7016603240628b6101c23cf430484b307723df434585c501d20e8c7ed856704be2f5c41785a503ce3692074c28f13ed03861478a06811b0a3c4fe403f80c608b431e803f07e6030c20382bd086e1144394872b09aa3b1c0bd8f4905ea0e9c04680b301ea12cc1dc87750b8a0afc333866b0d02460c070877923524322070c5c505e202cc28e80e10402181c1c48407086e1144396874f01d20b442c085450cf90b4620384c70c2245cc41840e9871201c407442b187320cf2074c2590c0e147433e85450a123ff427681d92112418c0c140e18712101c21b84510e5a1d3c3958ec70e4e1b4c22380e101d20a4c8d088430d9e033c77d80df01f20f74308803b00be1604352836509560ac2070c85501c22732046c17b05ea101c21b84510e561c943d086072232460c168808d0212040c3bc8235044609642e28f9b0f3902367a48407086e114439484d50c7a0fcc046806f04a60e24203843708a21cb43a7874b22b1094e12c8111006e089415c85c52245023630380f701da10bc21582f10c161d4472e90f50c0e1c9c1e9867d0a8a1eec14b87a710721e944c8808d047e094c193891485eb3d241b542d18f920a5c3d4417b880e0b4417a9183071210dc228872d0e9e18f41b5817b0c0e464c79b85c50cd614742c1867c82f70e24203843708a21cac38791a1228e3b440bd8f7d01b62154149884286d743e450a42f5886e18f43409185233e42fc33342d1880e10dc228872b21ba03243ae8681047e460c8b89192857b00fc0618fc0845b00fc03180c3080e111c8a2843708a21c9c3958ec7045a18dc216843121463d9c05991971efa0e9c8ca82bd013201c47a591990656107c074885522f63bea15ed145080e10dc228872708623d9c8cb872909aa428c05983b9057212cc2e28f7d232a0e9c31f86410c6e151c1dd860b088e0af48c1868b0cda0b441cc919906560dac20f80e9143d0b4615c832109da41fa15ec3a30642139426d8f10845b00fc03180c30c160f041e8845d00de182c1e0845d018a101c8a2843708a2465c39587250e52135415e822d23061a2c33385c5076e0ae401b811105a108b617a82b9006a448c2e286670cd6089411185a50b3a0964116845322f111762039145086e11448cb87290e26182c8ca8f3708ba171488d866a87a3101c061803f228a10dc228860b00c60f048cb854707761ca426a8713057a02c479e845d232a0f440528069014601c472e8019016612cc2e286670cd60804345852b0a62167408a847b1faa) (q (ReplayFast.packedGroup 6 0x1df211ec3670d021f3c3c587e30ff21ff411e83690f0625d43d5c54f0f350da63c587cf0d020d9c3fe836912ea1eac147828b0f651f260ac8153178d1eae3fb82a30f510da63f187cd0f961014862872707a60da404787a2847b1f8c4c289990f563da43e4823c8f571f8c4ba880105461eaa4ccc7e313311ff63f187f90f9e1e2c2a289850ffa26663c48f690f0d1ff63fe847308da08f43378568847b08f440347fd8fc61fe43c583c90ad626641e98727218a3ebc20287fc933315143f18bc122a61eaa4c2c7cd0f9620262028bc107a620224bac5fb0d060eea3e4c2a30f59153e2a7877c8ef71054191436786ce1f3c3e483670f9e1dec3c143678eea1e2c15982b71dea33f428e8359016e0ddc3cd87850f2615241b389750b0925f6144878492eb07943be46818d021fba4b9c3f317511ec61bd8ef50f1110063c984070872113c395872505663f2476c84010b8a1e1c3c6841107891a063ca828b0f6119e631e86810cf125be8d6878c92d7439c3c7496988223dba405c3fd1e6d1ff640587e30ff91f3e3e787a9052e1e12404c7272189067673a819c8fc70e8c5b747cf850209fc3be435785660adc1ab478b8f161f3c404828f0fc51f3e4b487cf0eeb192422580ef0ee925a63c582810fc525761408a46926b17fc303868a8d7f141435f491b8d8e3ac245ac031022922067808ecc90ff03f425686a087170e2c1bf89b690fb0c9419082cb1cc121d65b3821e876f008c1db486d801e005c06c908c90c70164787485f9a9a33440e68d6890bb112c8418e3708523dc242dc3971f092136247858b0a751be628485910a79018606d801f00c11afe2b784ad06c602442a886f90d7d1a5601d8023090e0be434a84d680f703fc03d803b0d1d211e2d7868c906f1c8c26848358052395a0fcc0ad03f120be01e84a90292047a3fac13d0952010481b47eb82d63b4a0fdc0ad03f51f76225868a8fb7168473c47d9895204722eac3b30ba91efe0168b728f7700741a083b68f6f0324854473f8e7e115a2f2c4710a8102f61da8029015a02f2253c3b50052129a031c64f00c5032e06585e48bb717ec77f863d1ee619fc2ed86330cd2142432a426784ce3d42116c5eb04591ed627a879c8f4f032475a47a5916a25cc4f447a1885e0e7c16583588f3b105419244cf8212041411943b789060eda0bcc17909f5047608e9035099d1de66c582fd17d91dc617e8d368ec3008c7154757807e439a2c0c5810b611d367068d89039e356206ec0dd08a11d2e729850f1cee063a3a4c5e70abb09742ae46df850e0a044ec46d183ce247a367d1670d9e22ac13f88948d9f09f414288968d2b1c2c357805c8ccb0bf472c463b88be289a317c48b2285185e4bd8899052625aa309cef7079e401c33a460d89f613e42ff8e728c1318247178df90ada37ea304cdfd1c0615e470341918c123f640c88d688c13345c69881971a0d16562ca85808c07383c3088e048beb11ec27c864d0bba080c2fc45ed871211122f0c16b20e917261258eda8b6717fc74b458380a204ba2c0c7470c8a2c8a2a3c68503e90f461bd900307a21c9a272c4b50ea9132e24484ca89af0cfc17c82c089970ed472b8ad30bb112ce23484fa833b067480c81b70342311a05dc0ad017507e611481f881f704e407d44ab8b4213fa253c5bd0e9102e605680b888b7305417e8df683f31cec368904f08b607e222ecaa50581114e01d83d5803a017a0ffc3d503fd111e324844b221d110e28b818e883f377c1148dd48833150c205c00d025d0f7602081c302390f5e022816500e50f561ea83d7034a069c65143d787aa321c0d8902487ab06cc0da81a918fd07fe1ea81ff189206dc81241ff835a07fa1eacd1f18aa06ac69843cf8a2e062a1b3c74d0ea60f4c7568445088210641e7836687a3110c21b8f828783181c33e43bb8c9219d21dbc2fd05810e9e3218fa68723035c11b436b93ba41aa1b2c3fd076d08163018204867b0ffc7e643278b261b7a182c40d06090bd63418f2285d7457c1ac429f8b720d542d9425387c63d5a070c28701c109262d4859d06bd07fe0d78c4c81bf3b2406f40f187d20dba05bc0f1016e00fc12481ff1dd23c2a0ffcee91d6e02cc87980cf08120a1c129829f1c5a1ca439584d51d8e3f3c77d80df0b8a08fc02a81fe853f3ba45018a050bce19fc75f42539d6e02cc1438409019e3ba4324912f213e1ca4395823f09aa3b1c06f8055053e3f3c2e281ff83fe17ec7fc80ef07e61924565827104a63e2a124c0b704920a1c14782eb05163e8c4e542bf892a059c7694249816e03c412482bf107d0b4612d82d0857f193c34484391d6e02cc87984091fde427c394823f0486135414784cb1f9e171415f82eb851625e215fc1fd05a1092605b8213807e0a3c14589c881e302dc10980f0846b1a0c77b4213807e3ba475b8e9901663c2c8968409047a427c12181ff851625d2078c0b707aa084c41f8eb7018a43cc1d080ef01e244b40fe81ff04b617fc74e8f75085a09ba0ffc40921e600fc0ff8abb1fde135c12440f18812033c75b80b321e60e8401f8439225e427c394872b047e093412184d51d8e037c02a8249046a0afc078828b12350afe8798fcb140d092675b83f301de0afa11ad0f3051626fa109c83f0d0e3adc06280b321e60e840678409046a44b40fe825b0426) (ReplayFast.packedGroup 6 0x248652188c4923b17fc779823a81ab117c06a44f9892a13e2448c0ef04e10e461c88232906b1db488e81fd072312e41c847699122248415189668dbf247444682a312c10e46096812f0c0e0e4233bc5fb0ced1b4649488351221080e10185c2829b05340a881571a3905366d3814d1a491b3e77889788d97097403887688c2f07ac368427d8dbe22dc13e88c881e706347d2818b01e610ca148c6cf0c2e1b2c148829d11791b2e36588ac93bb092c5eb89d6888b062c222818c93af0934120884e93a310542fd86831e29273e88b8f469067121c01382c08497092c4188bd71065092e4e789250496250a4e7c24317ae249a4d4c9a9051a0a3c44d49a993520a2c475499d89361efc1aa899c93931a9c4dbc6b30111267612a8e5502e20c924cdc19b033e2c5236ac45f0da9266600e8e94930b104c16d497d892a05c427d496f892a05c427c495b882a0c7a4a5c167206521b601e81c105fe007c36d46458c8a191c74f8ff48f3f1e7c5ed484d80b23c6208ec0410952070c08e479f8f3e3552175c2eb0a7d1e7e0aa8cfa8f1f1e3c3cf8b92906b248c15088828b7f089433185be902b06bc5c04811972e2e843088b708237071408d480b8ca22e6a1d6c107075e0eb4287849b08f50f760a183dc90030eac1f483df230e446c01783248f1f0d043c747fd82ca41e208dc13f045212b408d47b18e761f4a05ec0bd16622cec0d58adc8db310ac82040bd8db22c34215903b017a1b6458683ab07d20f7c5a387cb0f6204d40b0816d02e22ca459b8b43090218443fe8f6d04aa0c941aa8b3b168a06dc56e47fd968612a4566803d0db22c3459f82fd09a61cf439d811f0452083c59a47b18db22c340188b47159a0fa41f583df1caa085408a8b3f166e12545a18631064618440ae87b0817b02f459b86d9161a05bc21483eb07be200410d8b470f7e2e1422f849b168618c459d866b168a184432887fd12c9200658480bd166e1b64586816f07560fac1ef87bf170a395422f849f16862cfc5a38631076a18444ad87fd828e41e459440bd8db22c340b78217168e085458487bf1caa126c1048b3f168a2cec59a865101790f7625483dc8ff300bc8c347e9890a04f425484d08fa707147f147d1826a07ca3e7c629229507ee13081fa8f9710ac07b47b38b2214242b147b185fa252a0b4c16920ed03ee01e80fa8f5f00f402f46d995ba06c459d438d87be432a07dc13b0042036c36c80fa84db0b04136838c8aa312b4823916d0aa112f625e805a8f5b0d8c82387ab8dc61af404847a98326328a3d1c7a30f5231940d08c7e8f5306dc0d18d688f47321c6b8819f1b611e7e1a28b8e8f33117c23085608f1f0d0c5c8475f875610ca1ffc3ff0ebd1e2e3c58cb11c260d0c70b478b8f1638841a08cc28f170cfc1a28cb68f030fd411c46bf8082075403b86be8efb322c64047758872101c74d8f528ec31ea43b087b3051e1df23b0c77d0ec21ea23b7c2fd18391d8614082870f463ba43cf475d813e0dd23aac23d056e0ad4054836e8e4b0bf416144cb8052132a30bc6cf0c2d02f624480bc8c27181c30944d7890e135a34bcf490eb9194e21b880a8027005400945f78a1221322e4c0550ec1153e244883487af00b41eb438381ae0e0a2a4cbc504790ce604183388a032e9411e444f8eaa11a473340578806015a222c0f30a01004e0098fa0880310148b743e188123bea1e3c0711ff50e0e035869686d30a3c83e436781924332102c64b04090b8e62d8c8903aa30ba11ec23d0fd208f41b382e30eea0a3c40843678f9e1f4411ec2e3007e08f21abc3c504360f1a171c2e3047a1e3c20387cf0f06182c3c5800b002e0054007877712e61e6421c87b1089e1c9c3b7835706ce1e041b4911f0f350da62a78f5286cf10e420387b1089e1cac39282b31e1238c43c685c523590d5e3c5823d0f9e1e0c171878f0eee25cc3cc8439080e1ec422787290ed61cac39283570f121c9c1e9860b001611dc00b801508ca003c07783670f1a17cc2e68f091c461e047cf868686cf03bc15b83ad1ede0f8420884330f0e19243d58bc086af10e4159877506ae1e6c28e86390ca617142e6896e85c70b8c1b4878b0f2611cc3e7878308da0d9c3cd855f0a921f2a1b3c44b17510b8e3bb83690f161e3c3c98383047a101c3e787830566002c00b8015001e1e6421c844f0e4e1cac3b787251eb21e6c2258ef70f0217dc78482e30b921e34260878717b20d9a1b4c7cf0f061e2c3c78793070608f4305877706d21a2c305800b002e0054007844b223a2ea43c087990bee092c200436988e61f3c3c1846d0eea157a1b3c7770016005c15a8015001e1e0406c85f71c8617243c3423d847a1f3c3e883670eea20421b3c23d0fd208f4147878e847b0d9c340823d06d211143d687cf0f9a0a8c80088070bf63e2a222c68106ce08f41b487cf0f1610dc1bd87d30f5e111439383d3212a1e8a3d7c68106ce08f43d785fb20023e2a3e9c7af06d21f3c3e987ed200244743f1c2870f491ebe1b487e3102a0a8c3d747e38f160da41bd8437088a1c9c1e990950fc60a3c3d947e386f610dc222872707a642543d447cb974e2ea21b4c0170016003c00a83690f021e4c3c5897d0f361f2c2a6877c8f970da43c58789089617ec1bd8f690f0e1054436436988e611b43e787830f0a158c88e879b051a))) (q (q (ReplayFast.packedGroup 6 0xc6470281a30f7e362424f85f104c6383c4778d59076a33d410a8de10c5a051c30189509293068c3df8b851b1211847028e6719b220ce03b83428ecf1d9c690473f857205ec6548c150e7e36dc69081af1c16126c552850f204615044a4850f0936040c19084db0b16281c4e7473f995205ec3b38833015201e415c82f11bfe0c8439f85a102e2122429f907f0bce383a419c767195205ec1788e0b068a20cc38586af034636241318d590152305401e82b905e20c841ea849502e2051408a8de11d0e00c410b88ef20ca33d23b3cca902f60bc45c58b8d1a6a12345518e0b00f21cfc6ff85a7033614fc6c48f5d08a91cfe1a08e5882f71cfc0bd8ba70ece2934081802d09362a9408a8b850a1e15044fe80671cba086c0528ebf13d11eae03b83dd00821eaa526c17b1a4128fe0b290548e5f12bc397499f835e36da397c1770e5d1cfe0bd8ba90e7e37fc60a817b1b6e32a40d78e0b0ece25262cf858f1c0a2f5c7064767995205ec6db81af1c16348481187a88e7f32a460a817b147e1d9c5d4856b1b6e0be41a08a4d11be00fc1438a9113e22524702815b0e7e1eea4a4c4f1155225223b3cdb719522e3c4cf8df7223612643b390a31dba14fa4cfc2f9068229344cf81e5151d2f5e0ad81951b12143c17e848320921d0c3568453178b399c66c4ba99bee1a446904ba7995205ec6db81af1c1524fe0538dfe86870bdc5d3417b814632a45c58b8d182a05ec1a18e0b0b42169c03c8e051bfe0bfc5d38df70d223e5449f8d34974f0d04549c4831cb124fe004819b0e3236221a1cc15068637fc2d68e050142336403b8ba70ccb11fc1a2866486870d0c5d481f11292267c0da81a31a6a362434882631bee35642438149028a046472c8e051bc227c403a825b1bd505ee5498ca902f601e45e28e05182a28fc1bb8a99127e0d046fb84990ece03dc217809d1d960dc249fc2ff003a2a3c04485730d6a383438287bb1bee1264765407980f201dc49f8d88978b123c8178d8903361b544be8d349783027466c417b982a32a40bd8a93815237fa0bdce0b068605ec702857905fe2a3a0bdca3f15320ddc7058a93036a068c69a8d8912fa4024729817a9527382c1a18d4f15262ea617c8ba79bee06d43488d3495272a3c2918a92974b0d0c1a28dff061e37da5cdc0db017d2e3e6db8e0b035e32a25b9d155119d28fe5b98a3e927f40ac66c41e183c224fc53c81e313292dce87388a111aa2d541428ef711652ce66548e0b154706d469a4a9788b63812546ca8d152e0e1c5514abf80422ce43174aa98bfe096c6f08e9d02ae04fc0a58aa8947f439c46288a104fe235250cc281147d257655f8a1912ba2a0a55fc8d7121a0a0c4634a19851e0a6c50c4aa9982a34d41eb8d588bcb179455f852515512dbe6488d23033635da540cc911a4606d46ef45e58a46149c553446388c61792532ca810a4614945324a819502149c5304b679a6632940cd8d8496c336840d38d22855b07741564b55a1e22b344844b538b8a08125a3c1670b692d0e0048b42968b165c055487f90fe1b925a1c3331ee916063418580967f25cc89049d7940e3efa127c24f13ad1c96241872490670d1441942038c96080a26bc02309ad004e0068012967715542a98559047a11ea1d3c0ef074d1606503858083f305140fc47f5890a1fd259bce6106492cd609282328aa30d8c0ea855096670e8472f4a57856a0adc52b45119dd61442598c23d0736281a596c40508a12ca655c8289050a22a2586c2e512b51d263428748961315645914b018bfa3b0c3268f4095c709348774adf8bfe096c3184953936627ec08c895294e314845384add8d8e14ea2c1c583043d2b4e1468283112d1cc634285e703fa1cc44404acd851a0a3c4504acb897608e2562c35f06b60b247aa45839d7a087225dc3fb0976160a55ec48f0fd52ae645d8895851a225255bc2a91bc12ace24c8320954b1ea46db4a6f8cf629bc33e41d199a207446b44a879d2644ba53bcebb1ee129ce053835e9447288c51f8a23144a288c1c08a3494e30e242c24a6f8c7a1a32534c5270a4a2ada237c46f08ea158a322c42d0ccd1806322860094bb10b41ac42459d12091230bc1dd0c2d296624a849f0c61295e1ba823c935b17ec33e48ef94ba23bc14589ac9397272c52b8d2f036e314a52bc1b3036a32824e5ccb91a8206c4700454d94ae2acc2a689ca94af152c83043cd879a105a52ac3850e2d294660a8d3502aa3812527cca91c16292e0d18d88948f36946d140dd88120372521c03d09523f9a51ec3e307ca12fa51ccd850392333a513cc3d175e036c63e443d8f5236dc21e8c8c944336ac640819f1ad51ea63d48d89035631e2503c2b5056e0db411e41918322281c5108193035a3432510cd1f0342340a503c1911fb206cc8484a05940a281c63e81ad192d281e0db81ab1b5128166d08c91035e377a4fec2b5056e08f41cd89fc940714542b44a018c860f3a4fec36d1e9e3e941b749e9a00e16e24f1cfc702290ffe21d83fe92f311541e7866892cf033c78c49219242290c4508299121125866b98961194e06546c349618356064c63b47a9832a064c65447a38f462d4c571819f16651e8e3d18b3d03562b7a3d1c19503262bb20cbc7a3032e25840ca87a892c3065c6c181ab18e5065e0d681af032e31aa494c1c31a95) (ReplayFast.packedGroup 6 0x142422d85f10936305429d84ab1c0a01e409a8149022a3564003905280f307bc00281f50b22116c24d85090a7612ac70285f1182a046c19d8ca900f200741068d59007a04141aa8dff05fe0224882805e820b046c19d81ef000a07d422d85f10b22126c284853b0956041470244ab895e1cf222dcd3503ea00140f78b8b171a32a480683b78a12164422a80f30c8619243cc853a83eb046c59c83b7026a102c0f781f5014e30520fac3b7167207bc70581f51c0a32a40a48d5904c6292a1dbcb39023607bc1db8c1502de029c205ce5506bd0ede0fa8e05076e356408d8ca9003a0cec2058cd900ee022435a869903a60702205c0051c1632a47a78a4a876f046c0f7800503ea381459c833b041b015425c8161025e395401c8df708b60edc011902683eb07bc0028ca91c161aa469a849502e2292c02ec51513c500160f7811b06763834002820d0be2305402e8e0503ea35640a48ca900f2007418d8cd920561d3439f905c863700743b341f580ba38140f78005041a17c408d833b02c23954082cca91bee116c03c8a9280bb07bc002820d0be2305424d8e0d02360cec0b88ca9022a395403c801d006237dc67a82af020a362407f850700ba35643a684ad007a07d436e905d028a378410b82091c1e375c244840a83eb03fc15787030d262f7405690bb1c1d0176106800503de126c0b88115006233d400385f1182a32a400e80790b42046c19d8e6b1cde1fac0988cd904b60bc401d8de10112036c02e86b4820b083400281ef093605c408a800b001232a42d085f1182a046c19d902b020a3edc86a8cd91ab2190c0fa86670956085c1788de1028a1892106cd35201e083400281ef2056336465480a31c0a046c19d8c1514a2189417f845b06aa37fa106cd35201e046c0f780051a6a08346ac8e0d067640ac66c804103aa32a403c802501121ad435886990d6e411c048813b06c624fc60a420d891e16843f591ab047a0414807420580760242082ce6f096a05ac082848f0b42143c3388eb120ae419c2f18204800b38340f7811b1c1600141068e0b0a0a0cec59c816f170a1efc1318e551c0a118423e849f1ab237dc2528e671c1e03f41578cd90082075418d81471bc20854104858f19e90c6e07e856d094a141482287d90dba1cd438685c70a5100167068e0b16720014106cd89034632a2002cc1503de046c19d82631ab200147028149195200744a48b8b171a0c6a002c1ef04c6356401e80fd02360cec24a81711952045472a801d006237dc1af8cf5055e028466c807701121ad434c8705000a411c5ee80ad028a383c6eb820d1bc11aa670581b51951163e6eb840b97ba16f47dc41ef9b6e102c5c786a91bfe1eac690802d0936163c702857f022a04d40b281731ab21ea47a78cd907ba070c39d86e9156e07ba2c7c58f1a411eae3548dff171e102c6db8e0d1a422a9424d802d022a05946ac81c5170a3814654902b19b20d8c3d546a9971e102c6db811b06760d546fb8ca9004e3484016849b0f522e1408a8e0502ca35643548e0d1e9e336403b873f07b91aa62058d21171e126c016811502ca356409a811b19520d546fb802706761aa44a4ccd900ee1d9e823873fa22a0222354cb8f0d5236da2c7cb85081736dc08d833b182a34845c7840b1bfe32a43d4850f0b1e38140ad82ff178a189600e80771392114a2c7cc151b6e34845c7840b0f52163c6ac86251c1a3d3c0554625823632a400e833b0fa61b74359808900ea03922c7c50f0936059c4f1440b82360cec1aa8df719521ea4011850f081638342c78f4f19b200ec03b80890d6a1ac438286b7076e381439f84af1ab2070c2b1c09106c2158a205c50f023632a41aa8df700460cec5eb8e050b3e3ac42058d59007a05043e986dd0dc61acc356808900be016c03a82f121aa190c333821b19ea036c6f081750c4a13fa205c50f1d6212d40b38e7b081607d486a473f8b1612bc284894b02ce308471d85628e7b193c0b8897d12de045472a82f10c16179c0188df71c1e132c67a46a9a0561ea218cca8b00bd0176354805c83f3163c765417b8046120c8398fe52091046e0bd811b1bee0c6424c81f90ff21cf439f87bf15491cf608d8df703f20c54702817b061e37fc18c802f09320acc1788ca917162e3469a8d2103361be46c48e0d0a1e40ac2b9854119b21cf46ac81d50fe91cf608380450ce2390432190da83f3046c6fb8319093205ec39e8f6d03f236dc3d4873f8a1e3d242a041f9823637dc39e8f6d006a32a460a801d0632126408a87b702c205b40fc473d823637dc18c817b1a4232a424c82f11a6a30540cd86f91b123834287902b205e1f6c66c856b1c0a294424284a50c07114c7f284d08633046c6fb82b302f60c640178b3902063db403486028633382c654899f02f6046c6fb8ca915463db420884a1006a305400e811502c205b43d381f981920c646ac8de1042233d436081f91bad180e0648e5c863701fc38c431987660d9c0648de1173633d208dc17b05e232a439f8767020600b418c8db7035e382c24d8603063638142418aa5022a408c09a806b02ca05cc1cb858f1ab2378411e8e0d1cba4124107873d1bae1cec08d4603995237fc5528b85204638142dc83431e9e01dc66c43198ece1cfc18c8e0b0be3126c3df43198ece1cfc0b7817b19522e944a48dff0636)) (q (ReplayFast.packedGroup 6 0x25aa00bc0631662151415a823d056e3eb454c801512d600fc3c3879b0eea0e1400b4063953200542a4847308da119429c806309ee038c3ef87f30fc21fb426285210d1a389a071c063002a003c4b5803f0eee1e1c071879280c7003c2a48799047900562a48680801f1d542a4823d056e25ac54c800f0fe61fbc3f387e10b9a194c3ef80630e2a216c34385450029018e3aa800f0fe615243f787e70b9a2a643f0847708ca17cc23985390d1a3b143f6400f801e1d8200bc549100a018c3c4400f92d61d54280800b001e140454c896b002e23bc2e68407047a44bc12287290f861dac1468ea3100e449c3e64017801e2cc4007850112d61d542a4823d0a8a0c042ac8063002a17343c64015953225ac2a4875508ee11942f9823d0566386400a8e230eea0e5c4074015856615243aa847708ca17cc70c8a9908e60cfc2a08e28801f003c239846d0f0615842a285490eaa1a3454c896b0a02018c3c981e5080e44bc396874f04fe0a1453887cd1dee1f0a007c47308da1e0c2b08755050a1f14774827f0fad002e0058017002a003c01f87968f07295c04f8a068a032a644b585490eaa08f4159847308ca203440b88050a0214e434688131e36148470b82bb07321ffa280c5490a021e5414788188eab25cc3b0896b0a921d5401f828b0fdd1d563c2827f0f0515262a48755013a15263fb854908ca2a643fb8473174e3bc429c4ba788e600540c68196974b2ff417e8dbc8fef1fdc5d2876105461e123fbcba50a021fda5d2c761051a1d84280828b0f352e6e7a7819693172e6c44b898b051e25ea5cdcb9b051642025cdc8cd051a22f244cc281113109162038245226105f61d1817c94d3044c5344b0d870a3c72426c24d109917761128b8515bd13ae341855d12ea13ac2ee499f84ba267a180c3010d0d1cc605b80ef0c861cc40fe825b0bce09c484b856687f707645868b3886170c2c18983fa971f285c87288d49497292c6e08dc90ade372a525ca4b0af215cc6e74a4b9496370a59ccbdf0aee15f47124b0d8aea15fc70f4a6391a200fc5314b0182923112569cbbd18b2055465e4ac5958a30ac0db8cc8958b06cc0d88c36956f064c61d83b518d92abe0d5819f19c20ed46b54aa9836e374a553c07f1f4a38f42194a5184222942552ce5506ad2a8e24a8e4e953718e44a5436b881a0daa54cc2b31d6608f23ccc3991c3904a60948052896310a421184b11e210ffe1ff87991ef928e620a8a38952710dc21a88ee952310e45464a8fa1ce241a1f0d09d07c12a3620480cf0d463fba06fc409019e037c7f74a51841e3ad22a4c549013e2942545c1af1b592a1e2908ed694d317a41124a5188da11cc2b08a06949b095432d821e821304247804a4b8ada3712521cddb02b236b251cc5fd1e3d27f61cc8b0c8f33171488842df86f20b7a0e5c24d03951cfe39f87988ecf0ec43b3410582b604124f4c0d722e91cc612d873093c70fac58049cf99fa2b124e4c14914851cc63a48730933305244cc499d933a3db2436c14910d904760a1811c933f080c32a863084a713d412943939ca611540c5818901020d7423080090ebe0b6a179c3930aae1644179429985060a62275c25d0bd213aa4cdcced1b7a0ed46e8497d83be07a448a496f9d2218624a5c439150d10ee20884ba85bf0aec21d82de8e2336fc1a08c8c86d7091c8714079803e01e216fc2df0e210a561b582949293148c29388f2927f0a3c56941cb8396091c4f549299ca6063c1ae84611ef122a62308ff6904345f44104295852a421c4f7436991b60a844f6429985360a6214ac369052a22b244cc27f11510a6614c889890bf072c12547eb85fe0bf46f1474d891e1be425791b10f65163e2c7874c8f57117c3d540c381863dd23ecc49b0a811eae23485408f53143c24d89e28f3f333c0cd8cc68e7b1cf45d9472580461c923b9c3e307ea1dca3ccca9915362a9c1bc8aae8ecf03ac219474d9bf2303417e8dee8e7f3dac546473d97d2066c5e5473b832a327a349c48f0d250eee8158a570a1e041c37f83bb08a91c36287870d08a91cd658a8b51034e2baa386c64301e51ba661f8c9d076a329a09fc13f02863772349c6ff0d251ad605e899b15d51ac66978ca1033636020e8c167092a013e027906682f705ec0e841bf837e36bc6d0815d17e9013e25a907500a2013a20cc4b908311a6622f846120b204ba2e7c3f90b9d1a4e27386748ce335fc80b8c9e808f010c02341b98372217a1eac03d07a91836209841504a9013e027860c8ccb12545e145e397d230440d18bb28aa317ec2a841398272377a2e3c0f7002610ac38c425384a61ed22c7c58f0b8d17762ee8b3a8b8f37c417f8c0a8b1f0bdc17c8c0e82a7054c6978bcb02ba348a0a9c58f02a2054c607458f9bba055460145298a521e7a096ccd5186606d4663412b825604b400690848aa319d41dd83ce8a5314a409e8149179514a66978c0f02763552283cdfb1a5a06d464f450594d223ba27ec0770cc912ae28a8e490562063a0dec4af1d0101ce006800900e506e60de8ccf037233320dec1bd1251116e257849509f90c6e3a88238841b01dc18d41f5806a0d720f7c5050aa106fe0df8c0f02ae37720dfc15b02b2300a0bdca39037e06f466b411b85e20b62082c2fd02f502e6083864d088501e606d80b8800b07bc00281f50b22) (ReplayFast.packedGroup 6 0x2e8e042801896cb1a345d18b8b035a2d925e6cbc501792ba61cf8ae8978b2f14575819315c12f160cf819516a12ba61f483df063e2e1418e47818eca0c7c1fb8780925324a40cf8ae8975b066456b4b7396e61cd25d4d0a31d6e03dc215874a856f0adc0cf81951b5d2e9e5d3819b033e337a5d3cce303623372510ca21032a06ac6be4b999442064c63649dd98e227746504b2795fa1c32592cb25164e10ca5b9cae1034a2b5a5b0cb7316c206c40d58d1496e731f464881a518952d9e6d681b11a352d6e00480e496b30694627473b9afe1cec6d645398a722d9a59ccb3916f62de436345398a72067c0cc8c5696af2f440cc8bee96833f745054b3f99d6064c6724b3996721b1c5ad819316812ce605e819316b12b165c580bd03322c923e4c15d0f9124a64948c90879f19f47c583ce8af315e42b98ac496630bfc17c8cac9643377c0d18c9094a30bfc5288de2826704cc3864ac199f206c462e43e796e2051c59743b187da0fa41d88ac080a70f8c1f3805296333804608815d1bbd2a6665a819f1b251e7e3cf8a989613197c56e48b5893622d2540ca8118e206dc6cb4a818342067c65c4a699af237740cf8c948d631aa4540400f8d62003c0cf8a6895d3341463481b11aed2b1665f8e0703623512554cb8115ee06c45904a99985a30ac0cc8c3294d3066462947d98a1e1f624eec19319091aa63548c970362349a4e7c1a1198524a66348199189523767d283cf1cee06223f9c63b1e09003e0078c70825b2b1409647739b6e2aa464644678cce119c33645818a8a14747fe455984f62d3a1cdcb09085a1a0c2ac839b1f5a16043b987f28bdb10dc2f6487f90fe048223cc479153121d608488dc87eb0fbc1fa485b8212216a283c2150a0d1c76011871c86d703441b544b1820e12c242fc25d14d11fb60318b3e8fc31e1c219474da1aa24a2288c5650a2118fe2c8874c87e30fc43f64475821221d2233c63f0fc1092e233810308ea15040c841cb90be27740e5824a88e3041c23484710a1e273a435ce5520220d7a0e5c1cb10d52b2e7ea85a503392b060298018956f0d6c729819c955f0bdc17f8beb03322f3252cc18d032106a60d48b0f164206b458a41a9835206940d98b5e83532e040d48b50901710a42138a5910162df254dcc15185219446134a998f26080a53cc0c50182006253bccb5035a320a3e9c03d0db61f4a538c1c10dc61ab401e82fd00bd29665cc8b97086503a65ab80e8896312bc2584a5784f62b8a43dca1b142e00fc45e48779f4a0d6a439d02b01550de643d887706f221ca136c2f7004e120c1a0826c94a30bf417b8c048297052c5fd46938d0618022c5c58b0b3a1a4a438c38506f621c2525c14d1496055468a4a4b82b60532513c8fd216a298250ccfa51dbd19de3418676940f101c54d49e38c8622424e1c49b183d26a65c58afd03562d924cfc35f06b2126c198853a8883162480f844091bb0f7c1d788dc87f7292c1fd857b1671266e25f847a90d31a1c21e483d8206006401a83588e3b120c17e89c886cb1c741b24829905220f44344999828a35324b9ca590bd2087a4b5c5e70acd25a601f88fc907b0a2c41e494994c23ecc53f4903882617ac1108a5104491f5e3eb89d691fb23f453c89490f4a3ba4560828f120525264e1828514f123f64818a1914f1237632a885b8fce18c240cc1ad197113e625a84f8902f205c63d819318cd205e0d5819f1ac9203e407880d901a06ac0c98bac901f205c0d5819f101d205e513819318d2036c61d4813982a2fc40cf8bbc901f359c06d8ce0901b2ebc0cf8be4900f377c3088e00900b2ba40cb477d900a1df40d581ad195e33041da8c428dd325844038db50dd2065467183b51af91df64cd81b70ef9201e5578ab70ef90fd61f183f707ea2b2a402cdb50dd206bc6798df3076a3822258c51508f5002e00584b08fff002c4cf469380161a4a3fbc00b1e4d1fce00590048173002c05c431b80160c6a3f7c00b14ed1fb600589e28fcf002c7614601801618023f0c00b1e191f7e0058ff08bb7002c2ed47d780163dea3e6c00b222d032e00580ca8b2b002c2ca45f5801617d2063c00b018d1f160058ed48f87002c8b447b380163fca3cdc00b2241139e00584e68ea3002c3a84655801619523ccc00b1ebd13b600584ec85eb002c17a455b8016156a3cbc00b1e211e560058f208f27002c753474780161d1a37fc00b0dfd1e360058eba8f13002c72e478780163902326c00b0c991e160058e448f07002c71a447b801611ea00cc00b00311dde02581808eeb119c8a8450794b222d2262c507098a06cc0db8c508ec337246d781b719091d5682985b48e2b439c47e46a9836606dc62543918a86067214cc29921fa2372105c20b14a629ac1c08a78846708cc09283908d03367467383b51b1d17ce25c87b28ac3312c69181b71a4e1694694454993522dca29ccd0f036231d2280c5011a6a31640db8d468a031aa40d981b11985131669e81b119690c064a4830088ef0bf44cc44738f4a149429189fa88db05ac0274465a12628c42918a32872f2c6458d84328603242c29288f4856f35bc63881ab1b010ad60c382751b110ace3249180847b188c34340e3820e040c7ea40638c86460200bc45f1ffd005600581071f75003e0d88d0a80171d54007800b12d2005a005c0150016))))) (q (q (q (ReplayFast.packedGroup 6 0x201624a8103105e04540038805150a16ac2ca9075123a0a524e7c19f139d2a16402882f03e5292e3d28243144d2016417880484af0a9415483b104ae2fd2417c171032e433c0b881970206195426985170cd605c43e58197171223722bfca4b105d0476375918681b3309c70b8e270e3a358a057c57f0239010e02180af01b128861f28f889437125c4dac50f0a75116e0d8845a8ee73d3c5a244d389a61dca4a3c1ab197919c66df81ab196106863388a99036e068463747718ee2000a1c0c9b50702268a3f8c7c704f21fc2125c10704950a864448947054224924a2c173162506a64a281a90e3128360d58bba8d8b06b40db8bae8d571b14355805a8aeb36c470085751c0d27766b6819f19050ade15b89dc933700d4306822d04aa01ac27a8b3683472fac0d18bb48527120c149486787d20ebc4cd485993be194c4f0482f980e3ce45e440018e161abc00046db807a1b6c417483b90b2219c13f883a93eb394c1b849f189ea458a25ec03d097908e649a823889f3059c27c46f78b5618a489542579b56008c6748db501b602fc37b825689a7134c0d781ab1c15134e66181ad19510a4e17e84a90526134a19bc0ed066e1d7a4ccc3c1052125961b181d51355254608181070321250e5b38c82885b10b41b8492994422e62493d0a3112123664a1827b12c9110e321844290ff16bc2d284c4908f097c0e585d2902b298c52f48119a7e06c465b480ba1461bb21b4c36915111f5643d82790f7f236c542803f14f51e3e13a827b0fa91d0e5d8819f17cd1bd66f681b7193518ae20a862b21821e4a370c155027a2f8210cc633043218aa36ccc5f194a07bc65146a18b5a16bc316469b83622bf22e9c92916dd13f61448287112511d62b3821b1d6d11ce004811488b7350c680814917a90fb667f8d4102922f4a1f3c3e707da068c0db8d7687db31a40d08b2087cf35ec64b819f1bbd0a4e17e87430d5a0f5213ec3e704fa236414989ea87cf09f450d43df97ea31fc6d88daf19a213f46d543b197ea26646d043ad96e61cd40d581b1161d036612d80d8824333bc6788341187d01ee1d5830f04aa01ec090842706ba23bc054878f15de2bdc19f8af0824304843e5434582e207ca03dc7cb00f6048645a8161006217c40818121068a0274042c42b084e02121a2c16102e20fa41f583ad200e12fa090c3eb041e22d40b081710062126c187842b0852109c1d583e904e60eb425f86f9020302a47ba407b902201ea042c085076101ee03d8b6b08562e042e980bd01ee098c59783df0db22dc4114810107560c3c12a8b91055e086c57384890b7a0d141308c1b0dea1a6c37086a10242140c7338b0687bf0ebc25684a9173e2e5c24a84b082432cbc020830f07d60f7c090811f03aa04d41f38b9f0a0e116c5cb43458b7a08a48039009173e2c1c25681d5008221fc281818a80f701ec13185d3017901ee3df87cb07d60fb436c8239084e0eac187825506ba10ac214807b08e6211c10d82290cd620540db8b75159e0d144f889fb05fa11d4405481587560c3c12a8aef17ae27ec15d89f48f7f1f2c1f583ed0db208e421383ab061e09541ae842907be05bc10d866b170a211c283892715ce06dc328895088e72da40db8ae480f72cac0db8ada80530abc014872500f61c02187c7cb042a11cc72a847307563db418781710f7d174e5ee8b8103462baa187c81508e60eac7b68427141a174c0c0830f06b5174e50685d30c9e13d42798b64941b20542e9864f07d20fac5e68a0d1f6e2b841d64ae795f606dc5d04ae1897e16344d448158ba60eac2398f6d07d20f7c0b0816702ca0c941aa87cb102a086c5eb8af68ba7174c10d87ca8ba71b642e94a0d87d20eac1ef8473133a39545e684e10759174e2e98811841e1f2a3dfc3e907be0e7c87445d38ba6076440888150f7e06b4575481188e639542e981d907563db41f483df06aa2f1405e83ad09c243a23dfc1d9102a2bda2e9c47308520eac1f483eb07da0f7c3df8e551cd2174c4ce847502c219ac5b88b6b102208e45068b2e8ba711cc3df8e55026a0bc45b18b4d16962d7c2de8bc5017a0eb425184e116ba184424084d31802174a3dfc7bf108f2db40db8ae68f7f10a428e866b08e612841f483eb07da0f7c72a8e6915c211d43df8161064a08e44a881b7108e2e2a4a8cafb15ca2bd44a88ada941b08a45064ae18a3a2054570495184521844506492787d60f7c3188b75170e2db45be8aeb16560d14308814712a111ce3e5820f043608541f483df16a211d419185f116a20f7c1f487cb042a086c1078475064605bc1f5863115d211cc49381b703462dd45c38b6d16fa02f41a2861104c625440a38b2a924f1f2c10a821b041e2d4423a8b81124e2f7413180bc88eb125423a49278f9608545b8820f16d62cbc11483eb07da08e410d83e907be0c8c3188811172e05bc1f3892688e71f2c10d84290cd62d44107821515d20fac1f68afb15d62b945738aef15ee2f7432880bd04c608e456d822908e627ec792833f141a2bc430885ad15e92d463e58b51116a2f6640a8aeb15ee06b45704b5187be2f641f48071064520565ef881516a12f7e0d581b716bd2f665e280bd0f96086c10a803115d210a41f483eb07be2e1424a831f022a2f6473484f30cd62d925eec1a1033e2bda5ecc59f20452f5e575865115f5) (q (ReplayFast.packedGroup 6 0x70470390470dba1b8c35986ad0d7a009c2bb8dfb014a01466088dfb002a33546d881c11c0e072401e8ca300ee0074229809105e20d8402883a4804f005466a81c11c0e411c37186bd008236c40e48027194601dc04883631bf6022408b80a51821045e6d8801519aa070470381c9041a0cec08b4089802a33540e08e071b62072402090470dc61af4651807701220d8c6fd83610d5a00f45c28c1108a641bc10640279b620704703801519aa39546f99047039200f437186bd0dba1acc0208ca300ee009c048808906c20d8c19d8dfb038e38045c28c1120961f4a0e3c01519aa07047038db10392328c72a8df3004e29c42668c10838b28dc14088fa838300f45c08b830382355c0ff81d103fe07046ab8db1002a335401e8e01147e304405581971c8e0e641ca86911be60bf40e3898d03d626920e0c1c1095e005466a8db10386010401e8ca3032e01dc28a81c50d4a1adc2b141c5838207140cb81ff092a12c465180a5182200746d881410a2a005466a804112a200f4839805b05e22a8c33287e702ea377c06d8cf30436080c80341c5838212bc4a88015007a02ac0ff81970e5e05dc24a85150bea12aa0e0c1971c0207046088515002a33545c08b83014a37ec65181ff106637cc2508e55128a01c4814869f01e507066d8801519aa0f7437186ad0dba1acc0a181c3194607fc00e807708a611dc1788df30d22014619d8088802b027c6fd8ca3002a37cc1a0835f013a36c401e8051136207ac4c74051994600541af809d1b62077c6fd8df3068200f40ee8a60802b02646088ca3003a02740cb81ff1b62254401a81c105e2071470380511aae012c00a803501821e220e2c09d1735070604e819703fe1a4412a835b0a3201fc879818e80a305043e9403d878636c404e803d038a01441e18db120a6381c18a81c10bc238046f98dfb0ad633541b1826d19450f0e0e08051007a071483a81d90ea9070618a8df30382304422c8e0b1c0216bc2cb8db11c0e041404f8cd480a30c546f981c1182200f40258cd500a211647058e010b5e165c22b8db080a3070401e804b0156070460883151be637ec17c803d009633540288e0b0b5616641908e070e720d8c0eb89a0862b070401e81c507860c5470084a309ca02aa1e1c3c30746382c3488616862b00f40e2831519aa3954227819c862b07046088dfb05fe328c00e803d038a15ac01d8e551a6206740aa84850832017c70386af094a20da0e0c0a3014a070401e8045038a41d42da41c1807a01140e29052807b07046f9803d038a39540ff403d8786355c01e8c11038237cc18a8e01038a026c0538e5519aa37ec698819d027a3e9470585991c0e0dc41b181d5123107066ab803d18220f1c0518e01007a30446d881c10286120c254803d182215ac1ee86e50e46134417b80a51bf50f1e2718d57007a2e14608403d807a05040a48db10946380201ec3c3078e00f4178841f1be61a442c98e0105fe37ec70586178b5e07fa2c9c3c30d22138e70585ab03fd107e2b5871d05f2380422c8dfa878f008c010801f1be634c467980c91ed900f601e856b00be1abc39183c71c021fa44e486db1a62120470482170422107a1e3c3c7094716ac70543c79b621f4c25141c583e207fc0f88db1078615ac0cb84e31822164c70083c702c6355c08b81c3038a33547a78e068b27138c60881f1032e328c6d88135078613cc0b386911aae37cc22c8dfb01560be47a783d51c0e1ec435244598b52382a1e3c4e3182207c40cb8db1078613040c083c719aa02ac1d18e0b0d221dcc22c43c79e9e0f1a271cca3078601c40bb86911c0237cc266c099014a33544198dfa8383026466a411780aa380409a811709521c740e081811be61b94348872305e2085c26884811c11128e70385931c1511666f98457820a381a1e3c1f1013e2d1c0ff43c3878628640ce43c38786395489e43c383e20f0c1d08b811706065c7c08aa71f790f0e081802d0786019c3c380f7166629e21e1c02d074221aa1c7c45f022908f61309006844f16442d2867483ef138c805418b978e06c45d7410d84363f5428784fd1e8634842ce901d0b46125c2a0833b0ad60eb482180e30b8a02cc0c58fa5046e436c1ac82610f8a1114134865b0786128c343823d05e21054173879d1472182c5b083c71fa6089c086871b03ee0e3c2718a430dbd07de05b8745104a234c126888a821b1bbc3a084cd08ae1164086815903ee344a27ec21b0cc63482271c943034a06ac62843eb87d6219a0edc61712fa265c0ed894087971f5c39f425787de1d9c73042478faa09d413d8a4884832aa40d981b715ad08de21580ef11b9038607084e309e217fc12081ff033a16ac779891d046e17840fe800d0311090608a8031044207f440240e181c207fc098c5ab0a01038627181090d2613c45c28115000e00c4481813101c2281472a877d0c1609041508865048e2792120c257048213f2070c68109c613c408a80091caa2e1427785ab031220bc11081fd079603821b4c37910e221e2070c6d10a920da45948b55107e0384067884c86d319b41b48a9b00b22084437482f8d02138c278811500120624104880a8d0306740cb8103105e1654340825b041209ac14a482f833a0d140cb46a1939e366c0db8c788d03065c0b88e55120616ac350913d149e273c3c5868111dd) (ReplayFast.packedGroup 6 0xa2c3674327851e09f6127827d0792279213ec27d139a093c18c83270a8e1e92193c0b713c2210c21b80ef07123cfc20483e101be1d140ab815d0b8a110428e8566849f093c01f89ea849f09f418c803f049e276442780ef016e27e421b8f3f07c109f613e829b064d09f6778803f04c209f2193c61b13dd0c6644289250516244218ac1af036e07fc1d186911b6e16a40b5c0a5013e0f7a0b4c16b02d20052177c1a10b5e065a16fc607079d084e145828f0426271a158c2b11a423f540ff866314350ac615882df032e198c7a189c30d1a1a2432389ac85bf0fcc10d85c685630fcc24f843d09a626d42878661135203ca157c5eb0bde1a3421e8fb709a50aa63ae83a4852731840db8d5c84db043410f4205840a04cc5c6420d88c212ca102c0630e1a04cc5c540d7958a035c219420389fa3ada0fdc62d0c6617f43c941d59caa085410b877c83a70d447298196839f1bd46f041c986de1cfa056c1ab0159071e60b8fb70a1614343d18bcd086507063628bfc837b276401f88aa82ff04447b680c90f1105ae0b58a8b193d05ae0db8a7682d3370c0d58cb480f3109411b406180f21b0c0304155994206bc3b041298d42293a091cd95033e32da031c0630bce0f247ea8123021208940948795018a19140804129962202f40ce865f02b6018c7ea8ef10bce14bc0848225018a29e40aa835110060a540638751014e0284177812882b70ccc875415580c6179c11280c5033a14bc29b81090fce197c7ea83c902b629e40f98e691eea10bc13891090521048e031815b04ba048a042cdf91b22066469d40639a223f540ad81f3033a198c7ea8063010a3b9406491ad21e60b4c1f18789014602744f48290810b067432f808511220a42042cfd5013a0554051819d0cc6018c32f85370a5e056c5888259018e16fc0928a7900a60212031c0630212058e12c829082b714d40ce412383e63f5205ec0bd0d6a067c5d640d7884a2c7c5924085800e048c06b838302fe0214870415581da034a0a8c0f70f1243ec3d082d3082d052613582908283249c4894139926e24e449e82df127504de1f5843282673444072808108aa3e943218b2503622bfc593411f9962067c6c741179b32067c65e40ff80f6126c09989b481771e5c3c68686815b06bc00a409199f606d462f408981b600f60e784bd20b900a67d28f84804f0d8c1024025890a12942b9815505fe180a00ac0ad1822005466a8ca3009e00f47008027015237ec17f803b005234c401284850631013e01e8e01005234c40138155009d00f6014819d1a62009c05d845f08c2124401e8c110122355c0b5812f001a063c04481511bbe159c3e78e0a811302ec0138015005200f460884931be611f46518d31004a022466a4091804e005466a8ca3005234c401280bb08fa124c6f9803d182204ec044c08900830be41a0845d08a500f60148d31002a33546518077004e029c0b48dfb1aae00f470380fd01fe04e201ec01519aa009c0b48d570082029c6fd80bb092629cc6f9847d194600a46988025007a005c1b081d3068201dc4d880910d761c1471989ae81ff02ec2498df31946009c0538dfb068205a46ab8a73002a33542a281d506c626ac71c86f71c1502ee014819d020e009c01e8b81170611b46ab80bb026a03fc7038515037a12bc2588391200e1bfc72482b108f213da07fc01519aa328c03b80ff004d02ee013804f002a33545c18b81007a009c2368d57005234c46518077027602ec70380ff81fa022205dc0291a622e0c5c0803d004e11b46ab813b1946005466a8bc305e2382c22983270d4e382436b862e805300f45c08b83005212540e880ff1aad00a605d8cf30062009c700802901fe355c0b081148053005466a80ad182200a46518027094237cc17e84530d4e1c0c3dd808881ff328c0568c11003a005466a803b017633cc0188029004e045410d816d02e238241078ddf100e38046ea82930952120411485bd1be6047c36d86dd05e21cdc2ea825481fb01040ea87ac8177009c05d8161007a07ca05dc0270112355c0568c11004e005466a803d03e605c470081d310d902b605180268053009c014804f81463042014c135002a33546518077004e00ec00e80291c0212540278d8304c6017472a81151aae381c6f98009006203f40a284ad055e33cc6ef8217041238246ea8489015a16f4390869d0a061bcc0fd818e809f00a47008135009e355c0a28ddf042a33cc05d82171c120ed472a8df2817700a47008135009e355c0a28ddf042a33cc07f8ca3003a005466a803b00ee395410b8df3041238241578dd5015a1a3c3608701017601642a7404f892a00f45c08b83009d00a602a81350982052458c8d57004e005466a82630052360a044c0a91bf500a672a8217042a37cc7048cf3076a00a405682091ba90146454818c804f02246ab8051026a009a044c051002a33546d881c11c0e072401e808903fe058c6ef82a9132d022602881c10aea059c0ff4051802a33546d881c11c0e072401e80511c0215d448f814f0286056c6988d5718221ff4016838e80a336c40448d5700a230440138137170a34c2013c02703fd014600a8cd5008236c40e08e07039200f402a814120ba247c36e86e30aee1acc35686bd00a1022601e8b81170612d4097804f03a200342308a58804f005466a80411b62))) (q (q (ReplayFast.packedGroup 6 0x40c08380e301aa040c083819c8087009403580bb020e040c02180d58b4a344205dc043004a10c405c84990a5a1bfc11340b9804a01ae1d08f808087038c0128431085e109421580430a5a154c28d88dd01de0092021c0250862109421580430a661284079819080870094035843d004a010c035c431084a10ac07940438dfe009421881970b1a19f2012c02500861264296853500d616942c6859d01c602e412980d501761a1c3248673208204940b28a3d097e0b9c12a90a3021a1e9a092c181024a0a42103c80d17662fd40dec19517d10356306903b076902e603580250086169406a8acb0b4a11540de826904ba081a035c04300d602e4129c39307e61baa0bbc78f0fe101ae03580b99a4207c4012406b808614d424c8355004a040c0f8806b053e13c40bb84dd09ce21a4055807f017101ae0f881030c02094c035825484a701c40558f4f10d20974129406b8192428a021c04300d60e7412a839307e60d3c21982ef07e604a487988dc85df09541bb859705de0f241798a010d0d0bce33983ce80d71a7c02183f3072601ac093d0db025101ae34f804307e60e4c01a84a10206009407b835b02b640f406080c9041e085410d8a79149a0cc4730806b09e628843ce85c30d0e2cec23d8127097d010e01281f103fd00961d08e55004a03541798501173a0d4c02142f38b4a21dc5654219845606ce4e58529043206cc37042198a52272c1f681b716022eaa06ad04303fe0eb437540438a021bac592869b1715009672a869f00861694688869f008616942c885a1093210a421186c71caa041c81580e508aa0eec17980090c9a09a410c830b004a0efc1de8222804b14d424c8e5506760b6c06a82f106260f7c6548d3519b238346ff8c15004a38121efc81107be0f8461c8bbd18b2331401d8abe87c306c4665862517a90f7e56981b1199635240eb8363132226ec147889c86171a7c24c864d0b4243cc1ef82da84331f9c1858219045a0c2c26c8f7f07bf028c732430b882a2612100c59d1a41010e72a8fd501c61a7c24c8423085203945538455001a02ac13481bd07e2348410082072036010c18543db944210543ce83c387ee12ea1dac4f104ba216a1c9c3ab061e09521c1c27b00290d8619081e4868f1a3421e84d31f6e34820fdc25d03f50c0e40481e485c31f3423342bd8712422c80f85ec856b371c0518c22848b2a5c2d1858e846b096c17a41e5846a0f6c0f28302846b0f6c15e81e583ca0f6c122823511ce0a2c4d342958a7e09ec17041e587b60794472828b134908d611a83da83cb0a541ed836103ca22bc14ac3db03ca0a54145896c852b0a1c1ed41e58ad60d1c1ed81e507062a8415a8a950a420a5215ac1e5068e0f0c15a8a2d016e23aa1c1c34703ca0ad451688eb07b60f0c1da8731153d0ad61a381e511d60a041ed41e5856a208c15a81e507860234394876b0c320e0a15ac3db05023ba432b83da83cb3ba41ed83c303ca00fc18141e587c2079433f82b507b507961f081e507b63bc415ac8e7050228a20f2c3e107b60f0c31e844b007e226c45f81e507be0e2446f839305690f8647483db1dd228aa1efc63d2026160487f43dd84ee00121edc549119e46445078ee913be0a744c643c784f2005211ac3c7046a15221e3c3c707b60a1c1b043db93ee1f04275804e878f0a2414788ae848b182c1e387ed07b6091447443db807e0f0a1e3c3c707860f6c01f88ea87b70f0c01f828d11350f1e54f828f11cd0f0e52983c70786238a1e3c3c7144a294c4d18ee9050a27ca1e3ca530502238a1e1c28f15390ee66ff8ca9068237da1dac03f0516268a1c7c68900090d86142889a848b0d8447085cd11c60d1c4759131048a1ca4457876b1d460e0e77488be86c3032475b8303860622fa1a3c66f0a910cb62e684070872281c1528e8a864f1a34002430384fe226a170c52700290a5613d853f0029021e2ce859f010d09b66d68bf505f236aa127c2fd1941087601681fe840f09b4100c2230c4608720dec6490c861a1c690415d81de081a0abc7930c5902d66b082fd1ab5021e6fb8c1505f237fa02bc9d10aaa154c3c9404f809e093c45c881d116622b404683270631013e02b83191086212c12781bd10920ff41408841007e213c05b88451086214489787290ed609ec21f8527009e0a3c31b853f0cee214a02bc295037a093c18c8057233a09340f3828113b615644e94057852a00fc20480cf037a093c18c80b715260d844f689e513d6278429384510e521cb426a874f00ae42e4204820101be0ee402a815702ba0ae40be89fd0f4a42d42c44057881211443958ec70e1e1ca426a871313c2149c3dc87bd13be216402c8057067a0aec1c285cb0ba202d4182834906060d1c261808705c20cb21b0c40908a21ccc37e8a5722590a5606781bd049e0c6450589e713fe0934201828113aa079c13d90b90df506f60de88ad13ce00fc14a41bd86c20f2414090f3037a27521b0c24f063222e4459881d011a0c9e39986fd14ad0a561e489ea84fb093478c424f84fa093c18c8327103a0d8445988b7070622ac14a877f0f361e941c788b11c963d24457438f83da09d45a74383916e43cc4588e2d0e56225445d87ed0f4a131c85c83da86c3093c13e8ef115710c9e13e824f0632093440e427d915a093e12789e712e2093e13e824f064e) (ReplayFast.packedGroup 6 0xe7c1d181f90a7a14fc002850d0cc61b1c026817b0f6e0ef47ea8f6d01ea1ba40a88f73018d013604f804a8017012c04f804b0b3e002c002804d01023f541868317073e14fc1ab87a307c22f3436386630a1205ec0a8404d8096002c18680811faa0c5c2cf839f0a7e0d5c1f08bcd000a198c286850909ea3dcc45a86e9013e05ec1de80c68017012c04f804b0b3e02047ea804d09362f343d1800b000a198c32f8627115214f41aa876301ea0f32005c0810096167c0268fd5057e06e424d8bcd0f46002c454853d06aa0ac400283570cbe1d8c0a8c0f50dd226fc4de803f113d002e040804d1faa126c071815107f2187c30e800b0ccd0546040804b0b3e3f5415f81b9009a126c0a88e55116a2f0c55285e70dd23dcc4e0889f051e264a0a8c04b0b3e02047ea82bf009a126c5e680e302ea137c2ed8151032a14f428682a907ee0ef411d8290832b0204025859f1faa0afc24d84df009a038c0ba85db03722f343d1835506a21e641588357077a03d437480c682a314242af83951d95031e4e0889f05362602026c04b0b3e17dc75887f30a1600144d68688809702047ea80ab009601340f78195018e09540a883c90fe505461a981ef0e76061c7ea825501c63b9420983bf02a1061e0f28bcd012a082c1de8a23030e0e2c1c088fc818f012c0408fd5032a39540268353006a02ac24d8bcd0f46038c18884e1073a14bc3cb8783018e1f8475482910b8209aa1cec1950102012c0f780051faa395427a868c832b0204025804d03de06547cc8eb0832b0134040819503ca012c00281639faa126c071852f073a11ec331816313e23ae410790fa82c7058c7ea439d89c2058e45a90fa809b012c0408fd50936038c1ce8163009a0654285879703ca136c29e439d809602040f7853e832b065439d41bd837a2eca026c0810e76058c02681e5032b09b410382f90301048636a84fa809b058c02580811faa0bc402688b51cb607bc83f80050c42258437488ef032a04820f7c59d08790656327860b099636ac0c0cc9d032a35f2026c04d02c602047ea849b179a1e8c0718fdb0a7a143408887e0809b058c0258eab010202ac7ea849b000e013408a831f07ca001433e89f082c702047ea80878d2201f67a48f6c8097038c0408fd500960c0c7b68691082239545e687a301562884754817e80970c0c0408fd509362f343d18025009610c456e865f0009012e181802501023f5415b873b04a6012c4e1820705fe07948d580ef015601f48188162809702ac18180811faa094c01a80e3010e058c025878682c73f541818e5502c60602043c30301020d4c5e683bc810321cc043808103de0d541cf81e5073a3edc1f6870d16fe2ddc17e8ad087db2b3c5ba82fd16f90e7604380050e6a0bbc344850f088907be043853f20460bba043c08103de0fb41d1839d03ca3484348808687db02ac7a785b883df02042d181ee87d72b3c568870c8103143c04081e510e60f86247859f073e14f2040c48f0a1e038c178902b0156167c758800501021bfc33f84f7095e29ba040c50f0b3e3ac432f848f0a7a0ac41a8868b0c520fac0c7808100260fcc1f0876287d7143c24782b11d623adc1de83e18e6a21d445a43df888619aa030cce91b3e01846d043bd87e6200a1cec3550b3e168c1ce8a9703c90c4e1898db30af6380a191cbf5064636ba1ddcc9d0e3a328200ec01d0b4616bc0ff801502aa0e8c0f2836705fa0e8418a869119390d9e5fa81af17650076181801d004a07bc7ea8f6d1caa0d9c0c041ef815640ac06a4021804207947028c1505fe37fa010c2f1060615ac0f88e551c0a34d460a80211ab102465ad91868043121401089c8803b07c41818e550ad616642d2887f1396027400a809108fe07bc09682ff0db200744e441ef97b6304c60681ef177d0dd62ad8374845308fc6db8d4d0762367c11c822906310ed6346868b0c7a19aa1c1c3830afa15bc6d943839b5a15c46fe413f827e35520a3c159028e35321a7cddd1b42050c6a8413b82762caa191c2fd1b5509161c28faa810f021c12243138ae215b46d7430b84b2426a181c3210b1e07920a2c3a303c9028605080a3177102861898cb91caa028461a8cad028a083c1048c41192a036c34a830a828b0c4c65c8055060631c41318c631caa32b403d8c8f069e32540a2822906321d940f983f50646079465e8b310b5e32ca1a7cca1042a085c6208cbb0ca2129c19f830a86270c0c3d48c708607328472a8185150217c45dc80a919660c84181430b815232ca050c0a1013632cc1908bb906072cc40f242f385fa0792177cfd520860eb438642e784ee1962172c6210009015e591854500ae0c0a137c26f166a1932156c2e503c90a7e10b8215214909a62918382844f29446f441fb89de1a0c4e885fb082a217402b85e90c5611a43f7418784ea061c0ee8d68834709ec15641918f261ffa0b2c2ed14f102e604e80b8824b163c0d0810d95020bdc17f81a3183103565cd85b481733e941b8406b8a1e063481580090022275a021c65b01ed0096012842b084a10c405d80b90a5a010c0798fd4808702e4296849906aa01ac72a804309e218340fd87e7076a16342f5879304aa0b9c7328165097d010e05c85350a5a02ec02180250862109421580f310d102ee05c80250a5a16948d38425085610c40798d1080d7)) (q (ReplayFast.packedGroup 6 0x45d98015182a001c005800f81520c0a005c001036a2f2c2d58344800f000400581f11caa02ec003819d0a0216ac007802103660072007c00b000207c472a80070a0221fc2cc85af00c20054007819d03e2027405c812d06c6075c48c40618756000400581f11caa001c28085ab15aa067405d852902a604ac1158699046208bc21d82d8804308ac34c82dc801f32940da8d328017001c0058009006600d40ce8eb70311002e00380010016003c010803d1eda0b7424e866b1402067201ec39f06b63e0434f903d1f4a018a010c25505ae3dfc03183df0152397a007c00b000e0004007825505ae06747d28100801f002c003801500020764002868d071e10540078a6505ba14142f28065169e127411f80fa801f10541cf835b1f020ccc07b80c1001e040c72a817110f9003e1ad8333084e112c38c819c8017002c00283c90d19002e00380011e9202a404e8005001e1a440ce800b0989003e7c0830701ed002e16c871f0e7e117c33583b51de23a042164007800212640058021075600f4063813b0daa3f8429e879702a21cf403086c7066e001c7ca80050cc603d47714007800e0b3406581e5015222a40074151818e04ec00080211caa05b434b413b818e00f4010849900020b4c031811502c217bc082c10301921e9c04e80530f11031e01080c9018d03ee002868d1cda0e3a063c021001608b4193400f9a120bfc007403d80421264005803d13690226401874a807b0eac1f9870c8043002c24c802104aa0b6c16a8009003600cc1aa835301ca07940008d0900c61cf417f863b05d6307c00781791152083429c8abd0ba604d404480c7007a036c5d38c3e818f352c0cd8c5e807b00f467180fb09160b946c3408999be341c0448cfa8043008404bc0a9000101865768b3d03362c5a026c01900a621f2010c02106a6002c24c804d01da03ac07790d500c246ac60f918f107a018a030c021009a03b407790d501d6002c1658499000201842f98c1f00c6040c3c38e61133a027402940618042013407580ed0016001416584990002025c08181150f0e39843da8061064d025e02680ed01de4354075800b000a0b2c0008063012d013624c800b000a027c0008253018e26d4826804c818f0d4c1c6800506760bc403181072056041437583e9075e2b3c58a8aeb16060c943c180c70c49041617883ef15a22bb43ee8b05162e0c943148b0b0c49031e25a813a813f10a421184311611025e3ba8e610d1a1ed40f9406185d2197c1658499022a26743da83e50cfa1a2a026c2530d6a1baa014c3e9075e13b419240218016126400086f90a7a40bc8578f6d0a1a14e46848f8500423adc04e879f06c600a453588f9050228d2014c38914b623b41408a2e804334240008a271d6e02743cf83630389002e00085a70b4a02ec2d08801001602447b68d108017169c2d085a5004238145c68dff182a0bfc0f28a21082207c41e183248003002c00a8367009a00040f2806109a600a489e83150b52093c64e40298016134c030800103ca013400a836703fe065c0718081074a027c04b8a650052125408286210c4e187c33580c70a0e137c3cb4105902a14944a4409f86ae0f8c209868d0d160ed423a849f0bbe027c7298374812f0004030800b009a134c04083a503ca00541b381ff032e025c04f80c7005218843468f871ca222a423a8bcf031d00a600a815502d60bf401440c7a1461df43358504812f002c26981ff002a0004030804d01020e942248bd9032e083c04b847511b9025e269868906023e741408464810307fc0cb8f6505620c241da866b1f1a3a84344874d041e3e72030c00103ca0134005801506ce05a413682f9005306bc64e4001801607fc0268001060612540cb80ab005201842798097022900a67a7802880c3002c0ff8bd9000202ac0cb804d060600541af8f4f070620a41f981d111fa001424a8169144e01840ba84f5140a0ed452582110f01018620481151d0e2a4c22887330dfa2b8c4a7837b12a90006026800b002a0d9c5ec81ff032e0ddc1cf83a307320ce4002800100c220a418b80c707e602045328949053e200c27a861f0bce141c402408191fa3cbc39986fd03fe12545718081022a223c4ac8031007e1df43108962810323f40ff817509ea28141da80db04a217147968ab480c300540aa8197013e05ac0d783bb193a30cc62f81051c8e3292000c39f00160054292808111de0e8c002839906ee0bc4026836703fe065c03081d5140a00043be8031041e045424a81551fd60c4c2bd8e470451000600581ff03aa281400a85250a3e00141b385c5000206fc0f4862109f20ec2000c001129901861f980150a4a147c1cf819707320ce41d1837705e22f640ff80e3026a04440a885c50436084410b8a050002179432e85e700c100061b28f2d00460b0406d800080c320543f081eb007201820a8c3a30d960ed2040c00b074601340ff8411055e0f12026c00b03fe0134040839f074600147b682af00950206026800b03fe395405580811eda104406384f301a9031e15787a68103002c0cb804d03fe128472a80e3004a3e0434f903d06b60c9c1988e53056210543f387fe809b002c0ff869104aa009400282b100970f241da400b81023f54025804d15b201340f2808100160adc191818105fa06f2026c08100963f5424d8bcd0f46) (ReplayFast.packedGroup 6 0x6dc09c827b12a6255c02b895e812f028404b8bb70e3a32aa04bcb3105ee2ed2040c5fb0cf61644280407783e201dc0e581f104be211c6f086a90ac204ac07285910b42169c81581b1158201d464a8c931862326409e80fc80ef07c403b81cb01021ea40e7408183e2395403283e70b42169c2f88a6906421d0c52881e480ef07c412f4065800204a42f88d1080c314d401283a11fda19a202fc00108b62b4a02dc321024a0792025c25b099e008c01c82f51de20f2413f8281113e2284453896f114500e649f88991315008e12d84cf079217fc0fe80ef1dd23a942d9876d1f461bb477690d316aa033428b864b12e609bc8288adf0c6617143448039051e0a3444f881b1106008c02d40398072015402589011056224c02dc365109a0ae43bd81e480970154145883f1382248c426836503ca0ae40be403980720a2c41f89c104fa248a01cc901105609f4449402380aa19bc147828d00462b345948883114a16cc066827d1035008e3378b55051a0a3c19688a70cde0a3c146828316523e8c44b401d886a3cd200cc00f073e0e8400c8041003a002c72a80808017003c1aa804107420e7c005802301da03bc86a8039040e000449481e5057e0bf415b4039804603bc07690d501ea003c00e804107420e541cf8377001600e4025880d17e9012e0f081e5080a1c5c395870f1d8e016c414804b03ce29b446b8f03019e0564431405d92160b9c463405b83ca1c5c395870f080a016c0dd814111060a0448a405b899207b40f18f03132100e601180ef01da435400783550a3a007402083a1073e07941bb800b007200040ed892905f60bf4490844112b900e601180ef001e10c41cf83a1003a14740f2837700720f042a281db00b60164414883b09921014220405b809616143a98ead08022e3c4c1888c8097223c4a08281126100e607782908047007445a80f6803b003c0208019073e07941d0800b0226008c04f801d01de2b2475b401d8226027c08883f30562074c00e80f50ec611545e6401d82061e2401c801c8047010400783a1056200641cf80810096095200ec0f70856000409a833b06aa0074406892912c21ba417e802309120b1415b870b02ea1abc407805a809b203c432827510ad01265d28dc8808302a40074019801e02a400c403b816a2f8a010ca790f11006600783a109a610f44d483511f6e0ef44bc400f8016040c00790fb06b20d7c7a280310662006401d90110a6a086c0f8821514f2157401085b70b1621a201dc019001e43ec52e899f0436199a013cdb905fa370200cc019001e0d6421790fb1e8a0d7c52e800b020622d4107821514f2009c0b88167015601247d2823904e60a42013c103001e43ec7a2803106be29e410a820f116a002c0108161013a03fc2e7831b029100863bb80aa8033003c87d80311e8a0d7c0058103202216742d28fbd042a1ddc53c400f801e006434f8f8101ee0d6c198801f806a12840818025022a086c1da820f042a1f9c30686310bf2195200cc00f06b6108434f8f810726049a007c00f1caa00d40058025003202ac815843c8033002c000810302e2058407f81231026045c17f81e5003203dc009809d01d6013200cc00b10260004091811705fe079408180c101ea0274069804c801f39541a9803509420e4c0058103004a0fcc04f843302b603ac007817102c2006412a809d0099006600580c9045a0414331868c801f00d4081835307260fcc2508025013e10cc3c3803901d603bc0ad801d0016000472a8135101a02ac15880f513360a441a387c304b20c2c40784e1030e3dd459f83b3003e1aac05f400b820600b400587b32022002c0528f808017029407b802d02060304005806900e2006472a8f44801703dc06480c1014a040c5a182550fbe22d41af40079faa07fc3a58e530a1e197c1754001800e002c01085c900ba018401d8065001e34ac66380411a0e025c1818d09091e000467d81cd00be14e41a08077004e26dc35c40018042001c007809700c20c0c2478b15162e0174236800081730bc419d81208083000405480610a1e00840078b15162e001c02e83030e1a3ac2007c0070002003c020806100023e9428780070fb602a41ac404180ba00043e8803b00160194010879f0336001c6be848d0b920004020808981523422032c09d000100ee000803b013a30ca02fcecb00c6307a01dc0010152002c0108007193a018402e85c900020c0c64f82f903ca123c01d808b15d62bb40f9846d026a13d462f805f0c7e1a948388ca480c30174005800700421724000801500ca025c18184c509ae0be438586af00c20224096803b0fa2017a044ce6b03e6317c09a87ae80c3005426b870b0d5e0be40da8061025a39ac0f98cfb026a0f52030c4870fa2010202ec0210002017403085af0a01019664e81b51a550186010805d0002001c098830280bb001c03080008043001c000802100b901862d385a1060501760038065011200540308001092a05c402e80b90b5a16ac6548d591c1a37fc35f8bc081730d140004089800202240b881f30b5604a2044c00700cb003c0004061800202a4000800715f20c0a005c00b0e7a178c0038001004302a418185a10689002e000800b0a1e00842d083eb1d6100860058001000e0c0c2d38ad1159e039422a83eb0a7e11ac1c7401d89363edc04f80888017)))) (q (q (ReplayFast.packedGroup 6 0x2bba032c05b0016021c00480011252408c03185a3196206ac06c406380b60024439405b80122f640ff819708ea0fcc46e404182020002014c41106ad003e0388b12801300240148089007601040f9816d0d2e00ec0f9816f02e2010401480091eda02a4190800f03c900a67d28a01005101460bf8e54807b20446ff4029801200a401e807b08ea40f421288dc807b02a42624029801202a40518001006e00a457981b1163500de01d80fe805300242628ba901ea10cc0328b7880230004042832103ca1de40cc8770801f000400780c7033e1de2007cdf91966067c6c84009802200dc815800f00763f8401483770e7e11245d4803d001205941b9403d88920edc2a183e9169100de01e80110052079401b848f0932028c021c0010086014417c8d3903323632028cb570001010e5578000806f003c01d8037002100f6008800f0076126c01bc53d0a1a1be401483770e7e02741b84011801e00ec01481e500220674348803d0086028c01b4043892a13fc08a85e700621a0201ec17102de00de0868000802300ec008807b006e401c28a86430aca03ca01bc00f002200a401d800900f60fcc38c4011801e00ec014837715aa00447a78391200e1454041864301e60fa40e44011808600f4007803b00520ddc0048081007600da004c10706ee002400883ca807b00f4021ca010cd500f600780290bde3e3a007c02906ee003c72f803d07be3e04021835e807b01441bb800f0052018c02d816f00c60794092869f007a19aa02dc0631caa29cc02d405186ee003c72f802900a2018c0b8840a80a300ec1ef8037888619a43108050801f14dc01d8037013e0ddc0078204818709d4000403d8bde095201bc03b00520ddc01b80a30002003c031902b007a082c13a8a2321e63e94061403d9dd60cbc078403781da01040728062805300dc01e803706ee003c03184710146041c01d80c507e603f432f815b1c9a00a40f940fd801e028c0998000818b00dc1bb800f00c611c40c6407d80fa0c8201bc377006e028c01d8f491eda0d141904037814600dc07b80fd033a3e94051803701ee03f40ce8a01018903f601d837701fa190428680c481fb14f43ed8ab2818b0ddc1c683f31e92031421983e90c2900de01d80a3022e0d3407e842501ea00dc1678ba90df2344433182250446057449a825b14de1a2a08bc425022d03f621280a300760ddc04e80f501fa045e11b819c81fb03b4218842f084a3f845d4878904ae34443318ee3230e18544ad83211cde014a065c0cb01fa02b46d541118ec202b440c8ca0820b000407e82f9020307043628a0c81fb032c05681b71b7903ee3d4843c81b3047c6df85a72045033601d81f28197320465781ad1939031e6558bb719660c8417940c184b6133c3038ef7223a07f4752868d0a2a096c11990d3032220d205fc34f028e04fc6d740b5933200e2053c1ab0362346204bcd210fb2134a039c5e70d0a19b4298803b1a4210f43a4807304063afa03bc09700ed02867ea820904e5026e4ba85550bf6154c23c874702ad025e13a827b148101de53d8279142d01ce23990d480c315fc3e4814d02962f42027c0ef04e500ee01d85a50b5616bc030804f0146016a027c077014e098c0f88061007616bc2d585a50ad6013c14980a30642079404b81b700be386a027c061007616bc2d5804f00af07940518320809f029c1318fa500761694030913d0b5e16ac2cc81f1009e02840db8e251c2a015c6af834101360dc44b28cda809f0bc40f880a70076169403082ff05ee013c589846100e60632053c03b0b4a01842d785ab0103028c4e584c500020c840f282ff05ee013a030c09d014601dc01d85990b5e16940f88e55033a3e941b884c5004a16ac04080a700c206cc34c82d8814f090456a819d207209ec15286b1014e1a0c16f825e814f00e41d387688103090456a84c5033a28841e78039074e1a1c1ed81b3010101de051800080c339540ce802f0431017e3b78e1080af309417c8e148077015c02f812900be00ec280404f976a06dc60c403b80be00ec2d68fa51dbe018402781f11caa2e14000878b00ee23444c782a314cd01de13d88f5051e2ab201dc50100ee02a4000826303e239542b5832103ca036401d81b7012d01de7d2804f03e2026c0538b130b62117c23085430ad23d2c039405f80ee07c402f80b4817700947a240b587e61ea47d280ef0146000486d869b1649017e03b80e5001a169c083859100d607c43d485a100c2013c051800100b21eac097881100be020681c827b0ed101de07781f11a2222d4851827080c307c402b80ef1a9e018432187a904e1018602b864301de09c402b8d4f0b4e168475f864301de01847d28eb7014618d4000832103ca0fcc401806515fa06c456382ff1639019657881b1072d015e027803980720a644c5404f809e404c2c88678809f013c08382b302ee0192027c057009e3bdc30980650faa091c13a827b119600fc5204059804a297202bc235009f07c403b85950bf619ec2a9855502ae020410a80191caa042c11f8793210616442cd854503f607941cd83c9009e076485180a300ae02d401d40578002079405d811900b2254c5a0805713710166000827b1536016441c40bb83ca0a4c05d837906d20e1413d886081770dac02c86cd0dce057a05ac0011caa07942ca856b012e) (q (ReplayFast.packedGroup 6 0x43c045804d0632017421a8887011e015406f80b3029224b4067892b1c5a1ca43b58003010a18144994149819e023c087808b009a0c6402e8e2d0e52135421a8403110e051402a80a501be462405985c50109036e06d8de2819f05140878087011e022c026831900ba38b439484d5086a100c12d888700aa029406f80b3028e24b41c280ce828f462487d85c50c1a0892067c10f00ba023c44380cf011624ac02a8f19014602941e4892d005e0aec8928dee828b24ac0018065126504fe026808f13a6259c455413d8792043a026c04d117a01348ae410f821e232443d828b130d043e02e803f011e21ec00188cb00ba103c89787330dfa09440d1889681f3156c1b640bd824202f2079c32f0269039e24c80fa805f00bc0794093855a03141b9408f903e44a442a408b879224ba01cc05d011600e4002897b10aa22f406783c9142a100c3e384350546114450f87270e523bc436983d30e26287407c80e7083a043c509808f027e02540498a7901ed023e1bb8395018a2a1c508408b807225ec45e83c90116023c509813f015204f209fc05d0156076409f832f1e2e155c0a0c509010104fe0028a1101fe0e2415e81a10a8a27d201cc7c7007208d4148413d942a0e540628a1101fe0aec0ff8f6d019504ee0a2836082730514002404d80060174143881f009a232a09bc0a51e8901764628983142d016e04382ad01e10016002805d00b625a453f405b80ba016c00281370f4a0304859413780ba265c14e8004826b0ab41b740978006025a099c22706c104c600181c6825f03940d44107901e0002060ce7f018101ae083806a825b000c1a3412b8e86000200ec3fd0039049e00188d8824b000c18041238006426203bc00300ed048600189b4823f000c4e141198006307a08bc00314c904560018eb0821b000c2a0410b800614ea080c003049503fe001853e81fb000c3d540fb85e20b6a079c2f105ad03c619281e481db0c740f240e9863e079206cc2c703c9034616581e4818f0e7c0f240c58732079205cc31103c901be03781e4816f13cc0f240af89de0792038c07103c9029e16481e4813f13a40f2406980d20792046c41103c9022617481e4810f10540f2408584b61772041c00315b9020600182ea80fb000c48d407b800621a202ec07d00ba1e94002800300f60a0402d8ee9052a28c203ec8fd000a02dc140910080f7001402d800312d22b0c02e87a505020304522405d850e001600288fc809b013402a8064800b00143d280031216235c032805510520136046840901a2090c35140058006242c46b800511fa20a404687330dfa019452b8071111d001603d80031216235c0f288fd000a01345bc80a500c900160f2800511ae000c485829511e50016001890b080a235c002912f0e4e0f4c346805d0096231a02ec05b08961924077911d1dd610cc2a28f9711f50136001890b080a235c89787290ed601ec3c8805b070a0dfc47988fb22763acc28e849900ba106c5a9804c800b001403dc0031216235c02d82771dd2231a032c27b0001016e02d8065121a0a34451406580b6084c001868911fa016c03d890d00ca01f446340658006242c1e488ff1c5a0a243d2825b0e5213541fe8639087207f42c180650442171413d894a80fb000c1ee890a80f7016c3f1895d0046016a032c21b05a1016e54190b711ad01362ad911c803715ac346400b89ea0792004c73b13ba06ac0c98c6e8007002402d800301c6002c032800300b6002c004859d01f63482005c05b0006123c004864f001601347ea8b85022a395445a8001003624a421e866312c21ba4244807b0c1617643ad8709058602e4162407b8012013421e800b1faa3954001805b09fe437c83f83e102c5013602d800905de016c3d4800b80b60024177805b0006123c0048b8502ea002c0008087204614f43d1843d179a14343638663077a03d43db86e900990196295859d09ba0b82031c77905ee0bfc5f5404f9b22363417c8bee804f0c840f2804f00c6009c5fc406385ee0bfc5fb404f8642013c0f24029801e0bf40c58001034a06ac5d5400f801e029c5ac8c80801f327469581a71b55000e004800305de016a001c05b0936000c007800300b60024014843d00c60e7c1d190228053000c02d80290a6a0e8c03e402980b6198c0008003061e126c004864f00c60e7c1cc90230a7a1e8c15b880d12c21b1c0738065005224a407a86e90e4a1c1c3ac88ef090217642eb87570c1e0ea42dd871507a223da032c39f010d018e001832105720192027cdc117f60be46dd400380b6126c00480e30016000c15b804f005a0f5c58983f30f66019c01080630cbe020a031cdcd128e3812027c05b0016002415b90230a3a0004031907b0b46251a001c05b00160794085800900f60bdc17e8081009e000c40690230b462ffc0d58bbc809f079403d82f701020bf402d800b0936002407180a5005a0f5c58987b300ce008402782b5035632da027c0f7041e0fcc24d800901c6197c041804f167214f43cd80388107126c28790230106163409b408180b6126c00480e3000202945898b7b16f237fc39d87b30cbe436a03dc05b0016021c24d800901c601940528099005a0f5c589894507e61ecc03380f70042086c03d8df51b56334c6a98def1bb2120430880ae80f7002449480830ce2197c07484330356) (ReplayFast.packedGroup 6 0x30c13c8079a2ae236a033c0a50132019c0ff8197170a03ca033c007020201e47ea80d7005a126c02180b1021a019c28680dc81e701e411e803881df05cc02140eb800e07fc17b80cb01c3128408d40c78086395400a833f019500260038003001207dc3ec8168805f112c00f40298c4e006a00ec0290c42031a00bc01d005d001600b8004802715ac00940db81b600ba05bc56b016d036609d80048047008c017409b800a026c01740c1805e15ac06040a1814200ba06bc2610521035606a800481a7099c01740d18ad60ed2067c56b0259031e0708004817b15ac0ed40bb8402001205ac80b005d029e4b5802e811f15ac07f408b93c600ba044c2b3005d020e2b58124810315ac08b407d8ad61bc2039c073000901e6130845480ef15ac811405d9dd200ba02ccf9f005d015e324802e80a71a0c002404f8b460012020c58d000900ee278800480531674002402581de00ba010c1fd005d007e2b58688803b040c10787848033148c1e340178082032c26982fd0b520442003c0070152029400b80c7000200640ff901d06aa00a200bc0070742000c00b801d1faa3484344844b00f20eb403e81fe803b125400b8007072a0e84063801d003e0454098850b00ad007e0cb8fa500f20d740fa8024803b047c2578e49032d005e0548006802302ac8158010802704b400985510879004600080270326013a003c0070076001400b8011003a18241ad90f706620d7c34f8fa5150204a40d0801f0af10076008835b21ee0d7c019801d0926023a008c011000e00ec0298011003a005c003803b06b20484085850b004203dc02bc0ef01690086001803301ea03ec129875f209a3442008c0070932126c24783591f4a028c008401d800e0074053835f091e015a00ec0210d3e0d6c1af80d9000e028c87b80b3003a0ccc02e8890803b00741af4021800e00ec010835900a7109c210842f010500861a980d901a2000c003803b004203bc090810b0a16094c05e80d7209a0472010c0070146005c01080b3214602d2010c0d9003b0ae4001802f0002030c03b8279003a29d200bc0070076014c003803b002e3c5c1978140802f001c01d80170042016408380f680b3001c01d801702323e02010c0070076005c08c835e800f001c0448020804b3d9c07d4021804a1424010808b1e890096067835e8043047c0978fd48027134c08f8d20800f001c00980f509a6348421e8131017616da009c0f721f63e0406f8025021d001e071805901ee004c3e5903f21f603bc0758025000e04b472a80351336008202cc0e301ea016404c802b01e602047ea80d310d6019c53c40f386b60cc407940818a1e06347d280bb010101fe0fb800f05ee407202cc0f50156016403f805c81e71a7c1af801f03fd0176072887680b300040cb8fd50262083c02c80f3004a09cc40b805d009d043e090843c81e7009412440cf86b61a7c0ff851321ee007c2694089874200ec012835906be16347d2843c80a7031c079805321f60d647a28a5d01ea109c28884af06c200ac0674053814e046406880f30aca031c1ad869f1f02109c1998511096e12bc25c802100d2011c029809d011207fa079c0c701c611bc04e80f2820f00cc04740e9a1e600ba073c0710155037e24c8493007103763c38ba281b703bc22340cf80d20082031c03706c21fac6f2404f809e0d8201bcbb100c62f9c60181ab036206dc5f98bc9006e3022031c1850255013e031804e808b033c055804520a641dc0218038819f40cc81584e5007102de07f84c4811f032407d408b8932042a044c131154e065a021c49b16250046008804306c1011e044804701e1021601d800480df02dc002405d84ca00ba026d11d005d00e61fd85b5000900be026802f0072043a026c04d00ba2334146889680db0ab406280e880bb440c026c10f005e3bc40268065119501360878ef1005e0a2c0328988805f00bc047805d027a015402688c3151a10e40018a3a809b043c017813d00ba015409f85ff0146038c052808f081210d47168f1901ba2a34394872b07b202cc26a870f04b601344608b0d00dd01361f987cb010900be047805d081204f4036804d021e08fc12687c7139a22f450a83f3007217fc21a8e2d00aa029406f8729016613543e5802f010b1fdc0a38046805f043c047806d049a00e402a88bd00ba04f450a843501be02cc716872b1d8e1c3c05180a50f8e2844017806f80de01a43c4402f80aa00bc329838505760c140ac8db880db000c08783c9010a036c04580cf020e01b406d80a5156e039c7a280a31fbd041e033806d0206044c01080fb026d033e08780cf0071022e08781490072017404780db081a0f2454984510e52135412e8065119628ec51981450576194c1c283ff016617147b6808b0152041c3ec877c8293017404780db081a043c1e48a9308a21ca426a825d014a028c0a68149142a052c508414d8146029402e808f01b6103408783c91526114439484d504ba28ec519814b870a0ffc089814a8293036c08783c9005e028c052805d04f605240a2828b0166217c0a5838512fd052e0b480090a1e04320a4c05d01b6230c12288c0828b017404780db081a043c1e48a9308a21ca426a80df00aa00e40328a3b067a28ca06dc10f00e200e400180cf80ca1f944654085810a0512057c0af0009022e06d8e62810b))) (q (q (ReplayFast.packedGroup 6 0x3404e8371005a3e940d0400f82e20282004c01100020034004800f0032000c00984c103b200b42a280210ea63ab452a828b138900660018009013a0dc487b800f06e60cd4176801922961f3c310810914f1004e004809d001e004c00c8009026a10bc00180f7229600a404f8621003a01b200cc00d001e002400c802d013a04d487b80810f16124c05c8061003b1e9c0314019801a0064040878a8033006400784930012027409a90f70192018a00cc00f092602ac01a803c801f00340078019005a0034040804b1c410066008800d00260d8415c82ad01e2023402d800f00121d5c04e813521ee02cc0158085151e2aec0138f308027028c004400f80220004001801b001e44b2004c01301c6002425080351caa02ac028809501cd002600c90f7001204d404c806d010e023a004c00d005a002200cc00d0062002401682ad0046006424d8495093e0d84076809700e201a481640198002002401180e3003200e41538001002a019400e8281011500660068009042a00bc0128018805f291c0064025854a0002011c001001a0ee410a802305561c42011cde700190076224802f00de007c1f480228023004400040199b560d0463f400180060004040801900f1004e04081fe800300ec00980010136279c4ca829d11a9004e000801d14f90006040800d007e00ec009801f00ae000404885451359005e1e48072801713045c98047002e01440504001801a01ec01f8013003e015c00080830e521c4c0138437004a00ec056805906960d24194832b0ebe264c15d80891322002c0388032802f13040204013801a009c03d80171c4202a4009404180be0d8201fc0a70077003402280030f7d008e21380f8803b003400e80270161007633780178006005c00f80a90009005e001808100f6007c710400d803a00ec00b8003007e008c151800c807f0a0401d805d050e013a00bc03b0006005a01dc011003b00ec01f8041053a007201dc03b008201f403a809b008501d603a80408087010c151801c80eb0a5c00e4045802202c4013864f00360114040800501523882019c0c500b500ae019802b06c100be07a8074800300bc00040298052000200cc0190001004e0098000800f001c06d40ab800e046a050c001000e02da028c00700a1026e0608000812f03440004091857a0002047c0cf0001022605e8000810b001c67b40838bda0002040c007011e000203fc0070106000203ec00714c501ee0008007010101de2a6800080eb0004003807c80e7001c7b6406f800e118a035d08b0001019e226800080cb0004003807680c7001c7e84061800e18d202cc1df000101560f5800080a7152c000404f800e27ea025c5250001011629080008087001c5334041800e234201fc00713c100ee0038a5e807315f4000403786fa0002016c3870001009e1c480008037006c0004023800e2ab2010c5870001007e00f8000803b001c4c74017800e23d2008c0070002023c134400f8096008a006c007136500160038097087900060428001000a029404c821d001207fc0cb8bd91f4a2e1401c81110a2a03ac0388b1308be04d42228a02800b000404281ff000e0004001800500e6019c042800d0156002406a800f00de02bc72a881500f61efc065852700ba0d040e5825f192d003e0038385020a205472a80351ec5003600380010272026c01a80e0800300340038001010a348405d804f00221264086850f1fa90006003800101fa001404280a5013203bc0048d2101763f54020901d0a1e0394035810d00ea037c03f800f00e20d0c83c9039003a050c0a78c44800300140398067010a000405280990012009c003800300862e143ec802d093601c415b811b070a0bdc4c789290ff50006000800d80ce005a000c007000200140398067010a348405d8061030620c449c8889081210dc01f8fef024e1ca41e4805309aa24f415080210b0500160338085000a003400b8027800e410c7ea83ad1f4a143c086849701a6087a006c007000a03f40398085047e003402a80a5013200240778d211faa02ec020850f01ca4074086807501be01fc00780e7068641e400e81e703ba048c4418a91105900761718c2f18b61fd4624400d800a019c0748017000e021469080a11faa013c0488010800b00140338085006e07fa002c007010a040400280a5013208740ff8197140a00245c280390222150c075800d00ea039c028804501960d0c15280c7017e30cc62f8c7f0386245a002c00700ce02140ff8005000e02140ff8067003a0224013401d810a019c01280590076134c502801d039500ee042807300ca000c01d806f00c60e14004405980b2008405a803b00f502d60ff84951102134c310807a80c7001c555803f11e900de10a82090169009e042830301b2009c155803700c60be4099400582720014044c0e91ed9005e0038003004a03f43ec849b002e03da039c0b10186019c011808901860f244598007011223c40618073120e02c4032827b0a4e029400a82890ff2242402983b88187019c01280f70112019c0588003120e209c482825101661b24074871480f7001c001807b0d0e025a044c08916aa02c2050c0bb03fd026e04280a5000a04e2044c00700ce009404280570112030c029809b012e0282061c75700ce02c402e8287141102c687388d480cf021400180670002) (ReplayFast.packedGroup 3 0x3884262801f0036040c2fd8087001603340078e1a80870314004400185020002020c287000100460088076807f0a14000400d9012003201ec27f000100ee035800c807310dc006403784ea000201ac055000100ce025800c806300dc006402d805a0032013c027001900be0088ab080570a2c0004029802226e2012c0111389008e008897680430044483401d8022229a00cc0111171004e008890e8013006404e800d0022004c0048003120e00640ec80930a8a024200cc003001a00440048907004e0062009c00d001200b400980198002020402a807f1b85004e008800d002615140ec80090006024448340138102)) (q (ReplayFast.packedGroup 2 0x6c2608017014a0122000c00b004a0024005800700520074006804100021514008804d0045003e012800b8056008401c8007165a1cb43a78059005a00f401d854500a6004c026803f0031001e0218033006a020400a803700162d7c6e98007003d002e021800b004e00c4017400b814602a40408033172a) (ReplayFast.packedGroup 0 0x60004054800f007200040038033006a0204002806703fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25631 : (runProg 6 (evenMask 217) (s25631,get4 s25631 0) p25631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h31 h64 h70 h72 h78 h80 h87 h90 h94 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1284 90),Z5694,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2245 43),Z6833,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3037 107),(R Z7787 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z237 65),(R Z5056 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u31 Z1575 31),(R Z5784 u96 96),(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R u49 Z2524 49),(R Z6975 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3292⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5302 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1858,Z6132,Z1858,Z1858⟩,⟨Z2680,(R Z7410 u64 64),Z2680,Z2680⟩,Z3632⟩,⟨⟨Z1040,(R Z5536 u87 87),Z1040,Z1040⟩,⟨Z2055,(R Z6586 u94 94),Z2055,Z2055⟩,⟨(R Z2861 u64 64),(R Z7600 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4927 u76 76) u79 79) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5717,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 Z2319 109),Z6872,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3089,(R Z7839 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u72 Z389 72),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R u31 Z1591 31),Z5816,(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R u113 Z2558 113),(R (R Z7004 u70 70) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3328⟩,⟨⟨Z962,(R Z5338 u87 87),Z962,Z962⟩,⟨Z1886,Z6334,Z1886,Z1886⟩,⟨Z2748,(R Z7433 u64 64),Z2748,Z2748⟩,Z3733⟩,⟨⟨(R u22 Z1104 22),(R Z5552 u87 87),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u72 Z2091 72),Z6694,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2879,(R Z7643 u94 94),Z2879,Z2879⟩,(R Z4378 u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4991 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1418,(R Z5745 u112 112),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6912 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5260 u79 79),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1754,(R Z5865 u112 112),Z1754,Z1754⟩,⟨Z2628,(R Z7032 u70 70),Z2628,Z2628⟩,Z3412⟩,⟨⟨Z995,(R Z5378 u96 96),Z995,Z995⟩,⟨Z1956,Z6428,Z1956,Z1956⟩,⟨(R Z2785 u86 86),Z7479,(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3795⟩,⟨⟨(R u31 Z1153 31),(R Z5576 u87 87),(R u31 Z1153 31),(R u31 Z1153 31)⟩,⟨Z2197,Z6742,Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z7673,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4478⟩⟩,⟨⟨⟨Z165,(R (R Z5013 u76 76) u96 96),Z165,Z165⟩,⟨Z1466,(R Z5764 u96 96),Z1466,Z1466⟩,⟨(R u113 Z2507 113),(R Z6953 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3189⟩,⟨⟨(R Z588 u16 16),(R Z5279 u79 79),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u43 Z1793 43),(R Z6054 u70 70),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2664,Z7215,Z2664,Z2664⟩,Z3503⟩,⟨⟨Z1016,(R Z5411 u112 112),Z1016,Z1016⟩,⟨Z1996,Z6480,Z1996,Z1996⟩,⟨(R Z2835 u87 87),(R Z7560 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3860⟩,⟨⟨Z1206,(R Z5664 u96 96),Z1206,Z1206⟩,⟨(R u107 Z2227 107),Z6802,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2979 90),(R (R Z7740 u64 64) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩,(R Z4560 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1335 90),(R Z5699 u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2249 43),Z6844,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3045 107),(R Z7792 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5198 u79 79) u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u31 Z1579 31),(R Z5788 u96 96),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u49 Z2530 49),(R Z6979 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5306 u79 79) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,Z6182,Z1866,Z1866⟩,⟨(R u113 Z2708 113),Z7417,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3639⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R Z5540 u87 87),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2063,(R Z6596 u94 94),Z2063,Z2063⟩,⟨(R Z2866 u64 64),(R (R Z7604 u64 64) u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4224 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4933 u76 76) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1362,Z5722,Z1362,Z1362⟩,⟨(R u109 Z2323 109),(R Z6883 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3096,(R Z7851 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),(R (R Z5234 u79 79) u87 87),(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u31 Z1630 31),(R Z5830 u112 112),(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R u49 Z2579 49),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3353⟩,⟨⟨Z982,Z5362,Z982,Z982⟩,⟨Z1890,Z6350,Z1890,Z1890⟩,⟨Z2755,(R Z7452 u64 64),Z2755,Z2755⟩,Z3759⟩,⟨⟨(R u22 Z1108 22),(R Z5558 u87 87),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6712 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2883,Z7648,Z2883,Z2883⟩,(R (R Z4384 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4996 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1422,Z5750,Z1422,Z1422⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6934 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5265 u79 79),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1769,Z5972,Z1769,Z1769⟩,⟨Z2647,Z7078,Z2647,Z2647⟩,Z3433⟩,⟨⟨Z999,Z5382,Z999,Z999⟩,⟨Z1966,(R Z6448 u64 64),Z1966,Z1966⟩,⟨Z2795,(R Z7487 u64 64),Z2795,Z2795⟩,Z3823⟩,⟨⟨Z1158,(R Z5585 u87 87),Z1158,Z1158⟩,⟨(R Z2204 u110 110),Z6783,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2949,Z7678,Z2949,Z2949⟩,(R Z4516 u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5017 u76 76) u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1510,(R Z5768 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2511 113),(R Z6961 u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R u45 Z634 45),(R Z5283 u79 79),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u107 Z1819 107),(R Z6064 u70 70),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2668,(R Z7229 u94 94),Z2668,Z2668⟩,Z3545⟩,⟨⟨Z1021,(R Z5521 u87 87),Z1021,Z1021⟩,⟨Z2018,(R Z6498 u94 94),Z2018,Z2018⟩,⟨(R Z2839 u87 87),(R Z7569 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3868⟩,⟨⟨(R u22 Z1214 22),(R Z5668 u96 96),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2232 107),(R Z6809 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u90 Z2987 90),Z7754,(R u90 Z2987 90),(R u90 Z2987 90)⟩,(R (R Z4572 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4708 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1342 90),(R Z5709 u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2270 107),(R Z6852 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3067,Z7819,Z3067,Z3067⟩⟩,⟨⟨(R Z323 u8 8),(R Z5206 u79 79),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u31 Z1583 31),Z5793,(R u31 Z1583 31),(R u31 Z1583 31)⟩,⟨(R u113 Z2550 113),(R (R Z6992 u70 70) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3318⟩,⟨⟨(R u90 Z923 90),(R Z5328 u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1877,Z6304,Z1877,Z1877⟩,⟨(R u113 Z2718 113),(R Z7422 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3671⟩,⟨⟨(R u22 Z1096 22),(R (R Z5544 u87 87) u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2076,Z6638,Z2076,Z2076⟩,⟨Z2870,Z7618,Z2870,Z2870⟩,(R Z4238 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4942 u76 76) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1395,Z5728,Z1395,Z1395⟩,⟨(R u109 Z2327 109),(R Z6891 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3102⟩,⟨⟨Z455,(R Z5252 u79 79),Z455,Z455⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5845 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3372⟩,⟨⟨Z986,Z5369,Z986,Z986⟩,⟨(R u109 Z1924 109),Z6402,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2771,(R Z7457 u94 94),Z2771,Z2771⟩,Z3763⟩,⟨⟨(R u22 Z1112 22),(R Z5562 u87 87),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6721 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2887,(R Z7656 u94 94),Z2887,Z2887⟩,(R Z4412 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5000 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1432,(R Z5755 u96 96),Z1432,Z1432⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6940 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3176⟩,⟨⟨(R u43 Z522 43),(R (R Z5269 u79 79) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1774,(R Z5996 u94 94),Z1774,Z1774⟩,⟨Z2651,(R Z7109 u94 94),Z2651,Z2651⟩,Z3439⟩,⟨⟨Z1003,Z5394,Z1003,Z1003⟩,⟨Z1972,(R Z6458 u94 94),Z1972,Z1972⟩,⟨Z2810,(R Z7522 u94 94),Z2810,Z2810⟩,Z3830⟩,⟨⟨Z1164,Z5655,Z1164,Z1164⟩,⟨(R u43 Z2213 43),Z6788,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2963,Z7683,Z2963,Z2963⟩,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5022 u76 76),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5773 u96 96),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u113 Z2515 113),(R Z6966 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z5287 u79 79) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1837,(R Z6078 u70 70),Z1837,Z1837⟩,⟨Z2672,(R Z7259 u94 94),Z2672,Z2672⟩,Z3559⟩,⟨⟨Z1028,(R (R Z5527 u87 87) u112 112),Z1028,Z1028⟩,⟨Z2046,Z6554,Z2046,Z2046⟩,⟨Z2844,Z7574,Z2844,Z2844⟩,Z3881⟩,⟨⟨(R u72 Z1246 72),Z5672,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2236 107),(R Z6817 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2992 90),(R Z7777 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩,(R Z4582 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4728,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1349 90),(R Z5713 u96 96),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2299 45),Z6865,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3077 u64 64),(R Z7832 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R (R Z5225 u79 79) u87 87) u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u31 Z1587 31),Z5798,(R u31 Z1587 31),(R u31 Z1587 31)⟩,⟨(R u113 Z2554 113),(R Z6998 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3322⟩,⟨⟨Z941,(R Z5333 u87 87),Z941,Z941⟩,⟨Z1881,Z6326,Z1881,Z1881⟩,⟨(R u113 Z2726 113),Z7427,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3690⟩,⟨⟨(R u22 Z1100 22),(R (R Z5548 u87 87) u96 96),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u72 Z2082 72),Z6676,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2875,(R Z7626 u64 64),Z2875,Z2875⟩,(R Z4248 u79 79)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4969 u76 76) u87 87) u96 96),Z88,Z88⟩,⟨Z1410,Z5737,Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R (R Z6900 u64 64) u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5256 u79 79),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1731,Z5859,Z1731,Z1731⟩,⟨(R u113 Z2614 113),(R Z7027 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3384⟩,⟨⟨Z991,(R Z5374 u96 96),Z991,Z991⟩,⟨Z1939,Z6412,Z1939,Z1939⟩,⟨Z2781,Z7469,Z2781,Z2781⟩,Z3773⟩,⟨⟨Z1149,(R Z5570 u87 87),Z1149,Z1149⟩,⟨Z2177,(R Z6726 u70 70),Z2177,Z2177⟩,⟨Z2891,Z7667,Z2891,Z2891⟩,(R Z4473 u96 96)⟩⟩,⟨⟨⟨Z161,(R (R Z5007 u76 76) u112 112),Z161,Z161⟩,⟨(R u90 Z1441 90),(R Z5760 u96 96),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u49 Z2492 49),(R (R Z6945 u64 64) u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5274 u79 79) u96 96),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1780,(R Z6044 u70 70),Z1780,Z1780⟩,⟨Z2659,(R (R Z7144 u64 64) u94 94),Z2659,Z2659⟩,Z3495⟩,⟨⟨Z1007,Z5404,Z1007,Z1007⟩,⟨(R (R Z1991 u70 70) u110 110),Z6470,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2821,(R (R Z7538 u64 64) u94 94),Z2821,Z2821⟩,Z3847⟩,⟨⟨Z1201,Z5660,Z1201,Z1201⟩,⟨(R u43 Z2223 43),Z6794,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2972 u26 26),(R Z7734 u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩,Z4550⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5034 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1528 22),(R (R Z5779 u96 96) u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u113 Z2519 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3261 u95 95)⟩,⟨⟨(R Z746 u16 16),(R (R Z5293 u79 79) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1850,(R Z6088 u70 70),Z1850,Z1850⟩,⟨Z2676,Z7401,Z2676,Z2676⟩,Z3613⟩,⟨⟨Z1033,(R Z5531 u87 87),Z1033,Z1033⟩,⟨Z2050,(R Z6578 u94 94),Z2050,Z2050⟩,⟨Z2852,Z7592,Z2852,Z2852⟩,(R (R Z4082 u76 76) u96 96)⟩,⟨⟨(R Z1278 u26 26),Z5684,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2240 107),Z6823,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3028 107),(R Z7782 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩,Z4592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4624,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1287 90),Z5695,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2246 43),(R Z6839 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3041 107),(R Z7788 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5194 u79 79) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u31 Z1576 31),(R Z5785 u96 96),(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u49 Z2525 49),(R Z6976 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3295⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5303 u79 79) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,(R Z6134 u94 94),Z1859,Z1859⟩,⟨Z2681,Z7411,Z2681,Z2681⟩,Z3633⟩,⟨⟨Z1041,(R (R Z5537 u87 87) u112 112),Z1041,Z1041⟩,⟨Z2057,(R Z6588 u94 94),Z2057,Z2057⟩,⟨(R Z2862 u64 64),(R Z7601 u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R Z4212 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4928 u76 76) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5718,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2320 109),(R Z6873 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3091,(R Z7842 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5231 u79 79) u87 87),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u31 Z1592 31),(R Z5818 u112 112),(R u31 Z1592 31),(R u31 Z1592 31)⟩,⟨Z2575,(R (R Z7005 u70 70) u94 94),Z2575,Z2575⟩,Z3339⟩,⟨⟨Z970,(R Z5339 u87 87),Z970,Z970⟩,⟨Z1887,Z6336,Z1887,Z1887⟩,⟨(R u22 Z2749 22),(R Z7444 u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3735⟩,⟨⟨(R u22 Z1105 22),(R (R Z5554 u87 87) u112 112),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u72 Z2094 72),(R Z6698 u64 64),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2880,Z7645,Z2880,Z2880⟩,(R Z4380 u87 87)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4992 u76 76) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1419,(R Z5746 u112 112),Z1419,Z1419⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6913 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u78 Z492 78),(R Z5262 u79 79),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1755,Z5869,Z1755,Z1755⟩,⟨Z2638,(R (R Z7033 u64 64) u70 70),Z2638,Z2638⟩,Z3413⟩,⟨⟨Z996,(R Z5379 u96 96),Z996,Z996⟩,⟨Z1959,Z6430,Z1959,Z1959⟩,⟨(R Z2786 u86 86),(R Z7482 u64 64),(R Z2786 u86 86),(R Z2786 u86 86)⟩,Z3799⟩,⟨⟨Z1154,(R (R Z5577 u87 87) u112 112),Z1154,Z1154⟩,⟨Z2201,Z6758,Z2201,Z2201⟩,⟨Z2942,Z7674,Z2942,Z2942⟩,Z4484⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5014 u76 76) u96 96),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u31 Z1467 31),(R Z5765 u96 96),(R u31 Z1467 31),(R u31 Z1467 31)⟩,⟨(R u113 Z2508 113),(R Z6954 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3195⟩,⟨⟨(R Z590 u16 16),(R (R Z5280 u79 79) u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1807,(R Z6056 u70 70),Z1807,Z1807⟩,⟨Z2665,(R Z7218 u94 94),Z2665,Z2665⟩,Z3505⟩,⟨⟨Z1017,Z5412,Z1017,Z1017⟩,⟨Z2006,Z6486,Z2006,Z2006⟩,⟨(R Z2836 u87 87),(R Z7563 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3861⟩,⟨⟨Z1208,(R Z5665 u96 96),Z1208,Z1208⟩,⟨(R u107 Z2228 107),(R Z6805 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2983,Z7748,Z2983,Z2983⟩,(R Z4564 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4680,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1336 90),(R Z5700 u112 112),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2250 43),(R Z6849 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3052,(R (R Z7793 u64 64) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z300,(R Z5202 u79 79),Z300,Z300⟩,⟨(R u31 Z1580 31),Z5789,(R u31 Z1580 31),(R u31 Z1580 31)⟩,⟨(R u49 Z2531 49),(R Z6980 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z883,(R Z5308 u79 79),Z883,Z883⟩,⟨Z1867,Z6296,Z1867,Z1867⟩,⟨(R u113 Z2712 113),Z7418,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3641⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R Z5541 u87 87),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2066,(R (R Z6598 u64 64) u94 94),Z2066,Z2066⟩,⟨Z2867,Z7612,Z2867,Z2867⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4936 u76 76) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u31 Z1365 31),Z5723,(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u109 Z2324 109),(R Z6886 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3099⟩,⟨⟨(R u72 (R Z402 u70 70) 72),(R Z5247 u79 79),(R u72 (R Z402 u70 70) 72),(R u72 (R Z402 u70 70) 72)⟩,⟨Z1636,Z5835,Z1636,Z1636⟩,⟨(R u49 Z2587 49),(R Z7016 u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3355⟩,⟨⟨(R Z983 u87 87),(R Z5363 u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1892 45),(R Z6366 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2762,(R Z7454 u94 94),Z2762,Z2762⟩,Z3760⟩,⟨⟨(R u22 Z1109 22),(R Z5559 u87 87),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6716 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2884,(R Z7653 u94 94),Z2884,Z2884⟩,(R Z4388 u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4997 u76 76) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1423,Z5752,Z1423,Z1423⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6936 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u90 Z505 90),(R Z5266 u79 79),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1770,Z5976,Z1770,Z1770⟩,⟨Z2648,(R Z7081 u64 64),Z2648,Z2648⟩,Z3434⟩,⟨⟨Z1000,Z5387,Z1000,Z1000⟩,⟨Z1967,Z6450,Z1967,Z1967⟩,⟨Z2796,(R Z7492 u94 94),Z2796,Z2796⟩,Z3825⟩,⟨⟨(R u31 Z1159 31),(R Z5586 u87 87),(R u31 Z1159 31),(R u31 Z1159 31)⟩,⟨Z2205,(R Z6784 u94 94),Z2205,Z2205⟩,⟨Z2952,Z7679,Z2952,Z2952⟩,Z4520⟩⟩,⟨⟨⟨Z177,(R (R Z5018 u76 76) u96 96),Z177,Z177⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5769 u96 96) u112 112),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u113 Z2512 113),(R (R Z6962 u70 70) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5284 u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1827 107),(R (R Z6066 u70 70) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2669,Z7232,Z2669,Z2669⟩,Z3553⟩,⟨⟨Z1022,(R (R Z5522 u87 87) u96 96),Z1022,Z1022⟩,⟨Z2020,Z6518,Z2020,Z2020⟩,⟨Z2840,Z7571,Z2840,Z2840⟩,Z3874⟩,⟨⟨(R u22 Z1216 22),(R Z5669 u96 96),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2233 107),Z6811,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u90 Z2988 90),(R Z7758 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩,(R Z4574 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1343 90),(R Z5710 u96 96),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2271 107),(R Z6853 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3073 u64 64),(R Z7822 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u72 Z330 72),(R Z5207 u79 79),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u31 Z1584 31),Z5794,(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u113 Z2551 113),(R Z6995 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3319⟩,⟨⟨(R u90 Z924 90),(R Z5329 u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1878,Z6312,Z1878,Z1878⟩,⟨(R u113 Z2719 113),Z7423,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3672⟩,⟨⟨(R u22 Z1097 22),(R (R Z5545 u87 87) u96 96),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2078,Z6658,Z2078,Z2078⟩,⟨Z2871,Z7619,Z2871,Z2871⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4949 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1407 u95 95),Z5730,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6892 u70 70) u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3103⟩,⟨⟨Z459,(R (R Z5253 u79 79) u112 112),Z459,Z459⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5852,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),(R Z7022 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3373⟩,⟨⟨(R Z988 u87 87),Z5371,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1925 109),Z6404,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2772,(R Z7458 u94 94),Z2772,Z2772⟩,Z3764⟩,⟨⟨(R u22 Z1113 22),(R Z5564 u87 87),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2155,(R (R Z6722 u70 70) u94 94),Z2155,Z2155⟩,⟨Z2888,(R Z7657 u94 94),Z2888,Z2888⟩,(R Z4420 u87 87)⟩⟩,⟨⟨⟨Z139,(R Z5001 u76 76),Z139,Z139⟩,⟨Z1433,(R (R Z5756 u96 96) u112 112),Z1433,Z1433⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6941 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u43 Z531 43),(R (R Z5271 u79 79) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1775,Z6006,Z1775,Z1775⟩,⟨Z2652,(R Z7138 u94 94),Z2652,Z2652⟩,Z3460⟩,⟨⟨Z1004,Z5395,Z1004,Z1004⟩,⟨Z1975,(R Z6460 u94 94),Z1975,Z1975⟩,⟨Z2815,(R Z7532 u94 94),Z2815,Z2815⟩,Z3831⟩,⟨⟨(R u31 Z1165 31),Z5657,(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨(R u43 Z2214 43),Z6789,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2968 u26 26),(R Z7684 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩,Z4540⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z5024 u76 76) u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1517 u94 94),(R Z5775 u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2516 113),(R Z6967 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3238⟩,⟨⟨(R u109 Z664 109),(R Z5288 u79 79),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1840,(R Z6080 u70 70),Z1840,Z1840⟩,⟨Z2673,(R Z7261 u94 94),Z2673,Z2673⟩,Z3560⟩,⟨⟨Z1029,(R Z5528 u87 87),Z1029,Z1029⟩,⟨Z2047,(R Z6568 u64 64),Z2047,Z2047⟩,⟨Z2846,Z7576,Z2846,Z2846⟩,Z3884⟩,⟨⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z5675 u112 112),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R u107 Z2237 107),Z6819,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2993,(R Z7778 u94 94),Z2993,Z2993⟩,(R Z4584 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4923 u76 76) u79 79) u87 87),Z35,Z35⟩,⟨(R u90 Z1353 90),(R Z5714 u96 96),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2300 45),Z6869,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3078 u64 64),Z7833,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z5226 u79 79) u87 87),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u31 Z1588 31),(R Z5807 u112 112),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u113 Z2555 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3324⟩,⟨⟨Z958,(R Z5334 u87 87),Z958,Z958⟩,⟨Z1882,Z6328,Z1882,Z1882⟩,⟨Z2731,Z7428,Z2731,Z2731⟩,Z3691⟩,⟨⟨(R u22 Z1101 22),(R (R Z5549 u87 87) u96 96),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u72 Z2085 72),Z6682,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2876,(R Z7629 u64 64),Z2876,Z2876⟩,(R Z4252 u79 79)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4974 u76 76) u87 87) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1411 u95 95),Z5741,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2334 45),(R Z6904 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z483 u26 26),(R Z5257 u79 79),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1742,Z5860,Z1742,Z1742⟩,⟨(R u113 Z2616 113),(R Z7029 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3385⟩,⟨⟨Z992,(R Z5375 u96 96),Z992,Z992⟩,⟨Z1943,(R Z6414 u94 94),Z1943,Z1943⟩,⟨(R Z2782 u86 86),Z7474,(R Z2782 u86 86),(R Z2782 u86 86)⟩,Z3774⟩,⟨⟨(R u31 Z1150 31),(R Z5571 u87 87),(R u31 Z1150 31),(R u31 Z1150 31)⟩,⟨Z2178,(R Z6727 u70 70),Z2178,Z2178⟩,⟨(R u49 Z2898 49),Z7668,(R u49 Z2898 49),(R u49 Z2898 49)⟩,(R Z4474 u96 96)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5010 u76 76),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1443 90),(R Z5761 u96 96),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u49 Z2496 49),(R Z6947 u70 70),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3184 u64 64)⟩,⟨⟨Z579,(R (R Z5275 u79 79) u96 96),Z579,Z579⟩,⟨Z1781,(R Z6046 u70 70),Z1781,Z1781⟩,⟨Z2660,Z7163,Z2660,Z2660⟩,Z3498⟩,⟨⟨Z1008,Z5405,Z1008,Z1008⟩,⟨(R (R Z1993 u70 70) u110 110),Z6472,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2827,(R Z7551 u64 64),Z2827,Z2827⟩,Z3848⟩,⟨⟨(R u22 Z1202 22),Z5661,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u43 Z2224 43),(R Z6797 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2973,(R Z7735 u94 94),Z2973,Z2973⟩,Z4552⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5037 u76 76) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1534 22),(R (R Z5781 u96 96) u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u113 Z2521 113),(R Z6971 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3262 u95 95)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5294 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1852,(R Z6094 u70 70),Z1852,Z1852⟩,⟨Z2677,(R Z7402 u94 94),Z2677,Z2677⟩,Z3616⟩,⟨⟨Z1036,(R (R Z5532 u87 87) u96 96),Z1036,Z1036⟩,⟨Z2051,(R Z6580 u94 94),Z2051,Z2051⟩,⟨Z2853,Z7593,Z2853,Z2853⟩,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R Z1279 u26 26),Z5685,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2241 107),Z6824,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3031 107),(R Z7783 u94 94),(R u107 Z3031 107),(R u107 Z3031 107)⟩,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4640,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1293,Z5696,Z1293,Z1293⟩,⟨(R u43 Z2247 43),Z6842,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3042 107),(R (R Z7790 u64 64) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z244 u70 70),(R Z5196 u79 79),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u31 Z1577 31),(R Z5786 u96 96),(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u49 Z2526 49),(R Z6977 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3301⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5304 u79 79) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,(R Z6136 u94 94),Z1862,Z1862⟩,⟨(R u49 Z2682 49),Z7413,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩,⟨⟨Z1042,(R Z5538 u87 87),Z1042,Z1042⟩,⟨Z2060,(R Z6592 u94 94),Z2060,Z2060⟩,⟨(R Z2864 u64 64),(R Z7602 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R (R Z4216 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4931 u76 76) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5720 u112 112),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z2321 109),Z6874,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,Z7843,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5232 u79 79) u87 87),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u31 Z1626 31),Z5819,(R u31 Z1626 31),(R u31 Z1626 31)⟩,⟨(R u49 Z2576 49),(R (R Z7006 u70 70) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3351⟩,⟨⟨Z971,(R Z5353 u96 96),Z971,Z971⟩,⟨Z1888,(R Z6346 u64 64),Z1888,Z1888⟩,⟨(R u22 Z2750 22),Z7448,(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3756⟩,⟨⟨(R u22 Z1106 22),(R Z5555 u87 87),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z2096 u112 112),(R Z6700 u64 64),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2881,Z7646,Z2881,Z2881⟩,(R (R Z4381 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4994 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1420,Z5748,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6932 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5263 u79 79) u112 112),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1756,Z5871,Z1756,Z1756⟩,⟨Z2645,(R (R Z7036 u64 64) u70 70),Z2645,Z2645⟩,Z3417⟩,⟨⟨Z997,(R Z5380 u96 96),Z997,Z997⟩,⟨Z1962,Z6434,Z1962,Z1962⟩,⟨Z2787,Z7483,Z2787,Z2787⟩,Z3800⟩,⟨⟨Z1155,(R (R Z5579 u87 87) u112 112),Z1155,Z1155⟩,⟨(R Z2202 u110 110),Z6779,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2946,Z7675,Z2946,Z2946⟩,Z4508⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5015 u76 76) u96 96),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1471,(R Z5766 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2509 113),(R Z6959 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3205 u110 110)⟩,⟨⟨(R Z591 u16 16),(R Z5281 u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1815 107),(R Z6058 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,Z7221,Z2666,Z2666⟩,Z3506⟩,⟨⟨Z1018,Z5415,Z1018,Z1018⟩,⟨Z2015,(R Z6490 u64 64),Z2015,Z2015⟩,⟨(R Z2837 u87 87),Z7567,(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3863⟩,⟨⟨Z1210,(R Z5666 u96 96),Z1210,Z1210⟩,⟨(R u107 Z2229 107),Z6806,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2984,Z7749,Z2984,Z2984⟩,(R Z4566 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4684,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1337 90),Z5705,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2251 43),(R Z6850 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3056,(R (R Z7795 u64 64) u94 94),Z3056,Z3056⟩⟩,⟨⟨Z315,(R (R Z5203 u79 79) u112 112),Z315,Z315⟩,⟨(R u31 Z1581 31),(R Z5791 u112 112),(R u31 Z1581 31),(R u31 Z1581 31)⟩,⟨(R u49 Z2532 49),(R (R Z6981 u64 64) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u22 Z896 22),(R Z5309 u79 79),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1875,Z6298,Z1875,Z1875⟩,⟨(R u113 Z2713 113),Z7419,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3642⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z5542 u87 87) u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R Z2072 u8 8),(R (R Z6600 u64 64) u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2868,Z7613,Z2868,Z2868⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4938 u76 76) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1388,Z5724,Z1388,Z1388⟩,⟨(R u109 Z2325 109),(R Z6888 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3100⟩,⟨⟨(R u1 Z414 1),(R (R Z5248 u79 79) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5837,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),(R Z7017 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3357⟩,⟨⟨(R Z984 u87 87),Z5365,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 Z1898 45),Z6384,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2763,(R Z7455 u94 94),Z2763,Z2763⟩,Z3761⟩,⟨⟨(R u22 Z1110 22),(R Z5560 u87 87),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6718 u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,(R Z7654 u94 94),Z2885,Z2885⟩,(R Z4392 u87 87)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4998 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1430,(R Z5753 u96 96),Z1430,Z1430⟩,⟨(R Z2456 u64 64),(R (R Z6937 u70 70) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3151 109)⟩,⟨⟨Z512,(R Z5267 u79 79),Z512,Z512⟩,⟨Z1772,Z5978,Z1772,Z1772⟩,⟨Z2649,(R Z7086 u94 94),Z2649,Z2649⟩,Z3436⟩,⟨⟨Z1001,(R Z5392 u112 112),Z1001,Z1001⟩,⟨Z1969,Z6454,Z1969,Z1969⟩,⟨Z2797,(R Z7503 u94 94),Z2797,Z2797⟩,Z3826⟩,⟨⟨Z1160,(R Z5653 u96 96),Z1160,Z1160⟩,⟨(R Z2206 u110 110),Z6786,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2958,(R Z7681 u64 64),Z2958,Z2958⟩,Z4524⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5019 u76 76) u96 96),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5770 u96 96),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u113 Z2513 113),(R Z6964 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5285 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u107 Z1828 107),(R (R Z6068 u70 70) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2670,Z7234,Z2670,Z2670⟩,Z3555⟩,⟨⟨Z1026,(R Z5523 u87 87),Z1026,Z1026⟩,⟨Z2043,(R Z6534 u94 94),Z2043,Z2043⟩,⟨Z2841,Z7572,Z2841,Z2841⟩,Z3875⟩,⟨⟨Z1219,(R Z5670 u96 96),Z1219,Z1219⟩,⟨(R u107 Z2234 107),Z6812,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2990 90),(R Z7765 u64 64),(R u90 Z2990 90),(R u90 Z2990 90)⟩,(R Z4576 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4720,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1347 90),(R Z5711 u96 96),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2276 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3074 u64 64),Z7823,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u72 Z333 72),(R (R Z5223 u79 79) u87 87),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u31 Z1585 31),Z5795,(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u113 Z2552 113),(R Z6996 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3320⟩,⟨⟨(R Z932 u86 86),(R (R Z5330 u87 87) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1879,(R Z6314 u94 94),Z1879,Z1879⟩,⟨(R u113 Z2720 113),Z7424,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3680⟩,⟨⟨(R u22 Z1098 22),(R (R (R Z5546 u87 87) u96 96) u112 112),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u72 Z2079 72),Z6660,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2873,(R Z7622 u64 64),Z2873,Z2873⟩,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4967 u76 76) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1408 u95 95),(R Z5733 u112 112),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u45 Z2330 45),(R Z6896 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3104⟩,⟨⟨Z463,(R Z5254 u79 79),Z463,Z463⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5857,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),(R Z7023 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3375⟩,⟨⟨Z989,Z5372,Z989,Z989⟩,⟨(R u109 Z1931 109),Z6406,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2774,(R (R Z7460 u64 64) u94 94),Z2774,Z2774⟩,Z3765⟩,⟨⟨(R u22 Z1114 22),(R (R Z5567 u87 87) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2175,(R Z6724 u70 70),Z2175,Z2175⟩,⟨Z2889,(R Z7658 u94 94),Z2889,Z2889⟩,Z4470⟩⟩,⟨⟨⟨Z141,(R (R Z5002 u76 76) u96 96),Z141,Z141⟩,⟨(R Z1435 u26 26),(R Z5757 u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6942 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1778,Z6012,Z1778,Z1778⟩,⟨Z2653,(R Z7141 u94 94),Z2653,Z2653⟩,Z3488⟩,⟨⟨Z1005,Z5399,Z1005,Z1005⟩,⟨Z1981,Z6466,Z1981,Z1981⟩,⟨Z2818,(R Z7534 u94 94),Z2818,Z2818⟩,Z3842⟩,⟨⟨Z1167,(R Z5658 u112 112),Z1167,Z1167⟩,⟨(R u43 Z2217 43),(R Z6792 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2970 u26 26),(R Z7701 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩,Z4546⟩⟩,⟨⟨⟨Z194,(R Z5028 u76 76),Z194,Z194⟩,⟨(R u22 Z1521 22),(R Z5777 u96 96),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u113 Z2517 113),(R Z6968 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3258⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z5290 u79 79),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1841,(R Z6082 u70 70),Z1841,Z1841⟩,⟨Z2674,(R (R Z7264 u64 64) u94 94),Z2674,Z2674⟩,Z3561⟩,⟨⟨Z1030,(R Z5529 u87 87),Z1030,Z1030⟩,⟨Z2048,(R Z6574 u94 94),Z2048,Z2048⟩,⟨Z2847,(R Z7577 u64 64),Z2847,Z2847⟩,Z3885⟩,⟨⟨(R Z1275 u26 26),Z5678,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2238 107),(R Z6820 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),(R Z7780 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4586 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4925 u76 76) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5715 u96 96),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 Z2310 45),Z6870,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3080,Z7834,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R (R Z5228 u79 79) u87 87),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u31 Z1589 31),(R Z5810 u112 112),(R u31 Z1589 31),(R u31 Z1589 31)⟩,⟨(R u113 Z2556 113),(R (R Z7002 u70 70) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3325⟩,⟨⟨Z959,(R (R Z5335 u87 87) u112 112),Z959,Z959⟩,⟨Z1884,Z6330,Z1884,Z1884⟩,⟨Z2734,Z7429,Z2734,Z2734⟩,Z3708⟩,⟨⟨(R u22 Z1102 22),(R (R Z5550 u87 87) u96 96),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2087,(R Z6688 u64 64),Z2087,Z2087⟩,⟨Z2877,(R Z7632 u64 64),Z2877,Z2877⟩,(R Z4274 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4975 u76 76) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1412 u95 95),Z5742,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2335 45),(R Z6905 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5258 u79 79) u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1748,Z5862,Z1748,Z1748⟩,⟨(R u113 Z2617 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3388⟩,⟨⟨Z993,(R Z5376 u96 96),Z993,Z993⟩,⟨Z1949,(R Z6416 u94 94),Z1949,Z1949⟩,⟨(R Z2783 u86 86),Z7475,(R Z2783 u86 86),(R Z2783 u86 86)⟩,Z3793⟩,⟨⟨Z1151,(R (R Z5572 u87 87) u112 112),Z1151,Z1151⟩,⟨Z2195,(R (R Z6730 u64 64) u70 70),Z2195,Z2195⟩,⟨(R u49 Z2902 49),Z7669,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4475 u96 96)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5011 u76 76),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1454 90),(R Z5762 u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u49 Z2505 49),(R Z6949 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3185⟩,⟨⟨(R Z586 u16 16),(R (R Z5276 u79 79) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1782,(R Z6050 u70 70),Z1782,Z1782⟩,⟨Z2661,Z7189,Z2661,Z2661⟩,Z3500⟩,⟨⟨Z1009,(R Z5408 u112 112),Z1009,Z1009⟩,⟨(R (R Z1994 u70 70) u110 110),Z6474,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2830,Z7553,Z2830,Z2830⟩,Z3854⟩,⟨⟨(R u22 Z1203 22),Z5662,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u43 Z2225 43),Z6800,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2976 90),(R Z7736 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩,(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z5042 u76 76) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u31 Z1573 31),(R (R Z5782 u96 96) u112 112),(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨Z2522,(R Z6972 u70 70),Z2522,Z2522⟩,(R Z3263 u95 95)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5298 u79 79) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,(R (R Z6098 u64 64) u70 70),Z1853,Z1853⟩,⟨Z2678,Z7406,Z2678,Z2678⟩,Z3619⟩,⟨⟨Z1038,(R Z5533 u87 87),Z1038,Z1038⟩,⟨Z2052,(R Z6582 u94 94),Z2052,Z2052⟩,⟨Z2856,(R Z7598 u94 94),Z2856,Z2856⟩,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨(R u90 Z1281 90),Z5686,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2243 43),Z6825,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3033 107),(R Z7784 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩,Z4600⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4648,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1306,Z5697,Z1306,Z1306⟩,⟨(R u43 Z2248 43),Z6843,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3044 107),(R Z7791 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u22 Z257 22),(R Z5197 u79 79),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u31 Z1578 31),(R Z5787 u96 96),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u49 Z2528 49),(R Z6978 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5305 u79 79) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,Z6154,Z1863,Z1863⟩,⟨(R u49 Z2694 49),(R Z7414 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3637⟩,⟨⟨(R u22 Z1044 22),(R Z5539 u87 87),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z2061,(R Z6594 u94 94),Z2061,Z2061⟩,⟨(R Z2865 u64 64),(R Z7603 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4932 u76 76) u79 79) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,Z5721,Z1360,Z1360⟩,⟨(R u109 Z2322 109),(R Z6880 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3095,(R Z7845 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u72 Z398 72),(R (R Z5233 u79 79) u87 87),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u31 Z1627 31),(R Z5828 u112 112),(R u31 Z1627 31),(R u31 Z1627 31)⟩,⟨(R u49 Z2578 49),(R (R Z7007 u70 70) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3352⟩,⟨⟨Z972,Z5360,Z972,Z972⟩,⟨Z1889,(R Z6348 u64 64),Z1889,Z1889⟩,⟨(R u22 Z2754 22),Z7449,(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3758⟩,⟨⟨(R u22 Z1107 22),(R Z5556 u87 87),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6708 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2882,Z7647,Z2882,Z2882⟩,(R (R Z4383 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4995 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1421,Z5749,Z1421,Z1421⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6933 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u78 Z503 78),(R Z5264 u79 79),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1768,Z5970,Z1768,Z1768⟩,⟨Z2646,(R Z7073 u94 94),Z2646,Z2646⟩,Z3418⟩,⟨⟨Z998,(R Z5381 u96 96),Z998,Z998⟩,⟨Z1964,Z6442,Z1964,Z1964⟩,⟨Z2790,(R Z7485 u64 64),Z2790,Z2790⟩,Z3811⟩,⟨⟨(R u31 Z1156 31),(R (R Z5580 u87 87) u112 112),(R u31 Z1156 31),(R u31 Z1156 31)⟩,⟨(R Z2203 u110 110),Z6781,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2947,(R Z7677 u64 64),Z2947,Z2947⟩,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R (R Z5016 u76 76) u96 96) u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1509,(R Z5767 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2510 113),(R Z6960 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨Z618,(R Z5282 u79 79),Z618,Z618⟩,⟨(R u107 Z1818 107),(R Z6062 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2667,(R Z7226 u64 64),Z2667,Z2667⟩,Z3512⟩,⟨⟨Z1019,Z5417,Z1019,Z1019⟩,⟨Z2017,(R Z6492 u64 64),Z2017,Z2017⟩,⟨(R Z2838 u87 87),Z7568,(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3866⟩,⟨⟨(R u22 Z1212 22),(R (R Z5667 u96 96) u112 112),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2230 107),Z6808,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u90 Z2985 90),(R Z7753 u64 64),(R u90 Z2985 90),(R u90 Z2985 90)⟩,(R Z4568 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4692,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1341 90),(R Z5708 u96 96),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2252 43),(R Z6851 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3066,(R (R Z7796 u64 64) u94 94),Z3066,Z3066⟩⟩,⟨⟨Z320,(R Z5204 u79 79),Z320,Z320⟩,⟨(R u31 Z1582 31),Z5792,(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u113 Z2549 113),(R Z6987 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3317⟩,⟨⟨(R Z907 u26 26),(R Z5312 u79 79),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1876,Z6302,Z1876,Z1876⟩,⟨(R u113 Z2714 113),Z7420,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3654⟩,⟨⟨(R Z1093 u86 86),(R (R Z5543 u87 87) u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R Z2075 u8 8),Z6630,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2869,(R Z7617 u64 64),Z2869,Z2869⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4940 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1394,Z5725,Z1394,Z1394⟩,⟨(R u109 Z2326 109),(R Z6889 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3101⟩,⟨⟨(R u65 Z434 65),(R Z5249 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5843 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),(R Z7018 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3359⟩,⟨⟨(R Z985 u87 87),Z5367,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1918 109),Z6386,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2768,(R Z7456 u94 94),Z2768,Z2768⟩,Z3762⟩,⟨⟨(R u22 Z1111 22),(R (R Z5561 u87 87) u112 112),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6719 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2886,(R Z7655 u94 94),Z2886,Z2886⟩,(R Z4408 u87 87)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4999 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1431,(R Z5754 u96 96),Z1431,Z1431⟩,⟨(R Z2457 u16 16),(R Z6939 u70 70),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3158⟩,⟨⟨(R u43 Z519 43),(R (R Z5268 u79 79) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1773,(R Z5994 u94 94),Z1773,Z1773⟩,⟨Z2650,(R Z7098 u94 94),Z2650,Z2650⟩,Z3437⟩,⟨⟨Z1002,Z5393,Z1002,Z1002⟩,⟨Z1970,Z6456,Z1970,Z1970⟩,⟨Z2807,Z7507,Z2807,Z2807⟩,Z3829⟩,⟨⟨Z1161,Z5654,Z1161,Z1161⟩,⟨(R u43 Z2212 43),Z6787,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2960,Z7682,Z2960,Z2960⟩,Z4528⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5020 u76 76) u96 96),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5772 u96 96),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u113 Z2514 113),(R Z6965 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3211⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5286 u79 79),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u107 Z1830 107),(R Z6074 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2671,(R Z7258 u94 94),Z2671,Z2671⟩,Z3557⟩,⟨⟨Z1027,(R Z5526 u87 87),Z1027,Z1027⟩,⟨Z2044,(R Z6536 u94 94),Z2044,Z2044⟩,⟨Z2843,Z7573,Z2843,Z2843⟩,Z3880⟩,⟨⟨(R Z1226 u8 8),(R Z5671 u96 96),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u107 Z2235 107),Z6813,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2991 90),(R Z7776 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩,(R Z4580 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1348 90),(R (R Z5712 u96 96) u112 112),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6863,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R Z3075 u64 64),(R Z7829 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z5224 u79 79) u87 87),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u31 Z1586 31),(R Z5797 u112 112),(R u31 Z1586 31),(R u31 Z1586 31)⟩,⟨(R u113 Z2553 113),(R Z6997 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3321⟩,⟨⟨Z936,(R Z5332 u87 87),Z936,Z936⟩,⟨Z1880,(R Z6316 u94 94),Z1880,Z1880⟩,⟨(R u113 Z2725 113),(R Z7425 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3684⟩,⟨⟨(R u22 Z1099 22),(R (R Z5547 u87 87) u96 96),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2081,Z6674,Z2081,Z2081⟩,⟨Z2874,Z7623,Z2874,Z2874⟩,(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4968 u76 76) u87 87),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1409 u95 95),Z5734,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u45 Z2331 45),(R Z6897 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3105⟩,⟨⟨Z474,(R Z5255 u79 79),Z474,Z474⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5858,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2612 113),(R (R Z7026 u64 64) u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3382⟩,⟨⟨Z990,(R Z5373 u96 96),Z990,Z990⟩,⟨(R u109 Z1936 109),Z6410,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2777,Z7468,Z2777,Z2777⟩,Z3767⟩,⟨⟨(R u22 Z1115 22),(R Z5568 u87 87),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2176,(R Z6725 u70 70),Z2176,Z2176⟩,⟨Z2890,(R (R Z7659 u64 64) u94 94),Z2890,Z2890⟩,Z4472⟩⟩,⟨⟨⟨Z156,(R Z5006 u76 76),Z156,Z156⟩,⟨(R Z1437 u26 26),(R Z5759 u96 96),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u49 Z2490 49),(R Z6943 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5273 u79 79) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1779,(R Z6042 u70 70),Z1779,Z1779⟩,⟨Z2654,(R Z7142 u94 94),Z2654,Z2654⟩,Z3489⟩,⟨⟨Z1006,Z5401,Z1006,Z1006⟩,⟨(R Z1990 u110 110),Z6468,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2819,(R Z7535 u94 94),Z2819,Z2819⟩,Z3843⟩,⟨⟨(R u31 Z1168 31),Z5659,(R u31 Z1168 31),(R u31 Z1168 31)⟩,⟨(R u43 Z2222 43),Z6793,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2971 u26 26),(R (R Z7704 u64 64) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩,Z4548⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5031 u76 76) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1523,(R Z5778 u96 96),Z1523,Z1523⟩,⟨(R u113 Z2518 113),(R Z6969 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3260 u95 95)⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R Z5292 u79 79),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1849,(R Z6086 u70 70),Z1849,Z1849⟩,⟨Z2675,Z7399,Z2675,Z2675⟩,Z3582⟩,⟨⟨Z1031,(R Z5530 u87 87),Z1031,Z1031⟩,⟨Z2049,(R Z6576 u94 94),Z2049,Z2049⟩,⟨Z2850,(R Z7588 u94 94),Z2850,Z2850⟩,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨(R Z1276 u26 26),Z5679,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2239 107),Z6822,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3009 43),(R (R Z7781 u64 64) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R Z4588 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4926 u76 76) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5716 u96 96),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u45 Z2312 45),Z6871,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3083,Z7837,Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5229 u79 79) u87 87),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u31 Z1590 31),Z5815,(R u31 Z1590 31),(R u31 Z1590 31)⟩,⟨(R u113 Z2557 113),(R (R Z7003 u70 70) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3326⟩,⟨⟨Z960,(R Z5336 u87 87),Z960,Z960⟩,⟨Z1885,Z6332,Z1885,Z1885⟩,⟨(R u22 Z2747 22),Z7430,(R u22 Z2747 22),(R u22 Z2747 22)⟩,Z3716⟩,⟨⟨(R u22 Z1103 22),(R Z5551 u87 87),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨(R u72 Z2088 72),Z6690,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2878,(R Z7634 u94 94),Z2878,Z2878⟩,(R Z4376 u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4978 u76 76) u87 87),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1413,(R Z5743 u112 112),Z1413,Z1413⟩,⟨(R u45 Z2337 45),(R (R Z6908 u70 70) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5259 u79 79),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1749,(R Z5864 u112 112),Z1749,Z1749⟩,⟨Z2626,(R Z7031 u70 70),Z2626,Z2626⟩,Z3390⟩,⟨⟨Z994,(R (R Z5377 u96 96) u112 112),Z994,Z994⟩,⟨Z1955,Z6422,Z1955,Z1955⟩,⟨(R Z2784 u86 86),(R Z7478 u64 64),(R Z2784 u86 86),(R Z2784 u86 86)⟩,Z3794⟩,⟨⟨Z1152,(R Z5574 u87 87),Z1152,Z1152⟩,⟨Z2196,(R Z6739 u94 94),Z2196,Z2196⟩,⟨(R u113 Z2928 113),(R Z7672 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4476 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5012 u76 76) u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5763 u96 96) u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u113 Z2506 113),(R (R Z6950 u70 70) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3186⟩,⟨⟨(R Z587 u16 16),(R Z5277 u79 79),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1789 43),(R Z6052 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,(R Z7193 u94 94),Z2663,Z2663⟩,Z3501⟩,⟨⟨Z1010,(R Z5410 u112 112),Z1010,Z1010⟩,⟨(R (R Z1995 u70 70) u110 110),Z6478,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2834,Z7557,Z2834,Z2834⟩,Z3859⟩,⟨⟨(R u22 Z1205 22),(R Z5663 u96 96),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u107 Z2226 107),Z6801,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2978,(R Z7737 u94 94),Z2978,Z2978⟩,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5046 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u31 Z1574 31),(R Z5783 u96 96),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u49 Z2523 49),(R (R Z6973 u70 70) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3291⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5299 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,(R (R Z6100 u64 64) u70 70),Z1856,Z1856⟩,⟨Z2679,Z7407,Z2679,Z2679⟩,Z3620⟩,⟨⟨Z1039,(R Z5534 u87 87),Z1039,Z1039⟩,⟨Z2054,(R Z6584 u94 94),Z2054,Z2054⟩,⟨Z2859,(R Z7599 u94 94),Z2859,Z2859⟩,(R Z4206 u79 79)⟩,⟨⟨(R u90 Z1283 90),(R Z5693 u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2244 43),(R Z6828 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3035 107),(R (R Z7786 u64 64) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z4612⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25631 ok25631)
