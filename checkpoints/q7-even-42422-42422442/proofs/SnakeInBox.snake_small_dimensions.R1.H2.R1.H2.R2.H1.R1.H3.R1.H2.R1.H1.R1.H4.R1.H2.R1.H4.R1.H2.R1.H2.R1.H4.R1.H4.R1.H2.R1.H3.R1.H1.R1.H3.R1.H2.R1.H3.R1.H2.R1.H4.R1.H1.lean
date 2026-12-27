import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s25116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927843783054671900) (lf 57349) (lf 57349)) (node (lf 925741) (lf 7822338327135587500096) (lf 925741) (lf 925741)) (node (lf 102762089264516544363790356) (lf 1062952877561839658) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3490079)) (node (node (lf 11476885643) (lf 7822230222052832739358) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029082) (lf 1062965519932293132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1040479) (lf 3391835)) (node (node (lf 12550660251) (lf 7822257249148155150376) (lf 12550660251) (lf 12550660251)) (node (lf 117111478853765) (lf 14161576004) (lf 117111478853765) (lf 117111478853765)) (lf 15772246187) (lf 927848736225869854)) (node (node (lf 2751766537) (lf 9298167914032467279916) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132676) (lf 10738630676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980287669) (lf 954876383787122766))) (node (node (node (lf 4630585349) (lf 1080973869248479260) (lf 4630585349) (lf 4630585349)) (node (lf 8929061900174174208146) (lf 9371954901322555981888) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 12752224318) (lf 974871) (lf 974871)) (lf 3326251)) (node (node (lf 112161729912964) (lf 7822284265248361283614) (lf 112161729912964) (lf 112161729912964)) (node (lf 1135011022429913260) (lf 1071972719723921428) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 123709957996704) (lf 3342703)) (node (node (lf 88521357615247) (lf 7822338313941447966760) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535120437257) (lf 90169080578056) (lf 44535120437257) (lf 44535120437257)) (lf 139104396091597) (lf 1008913530189774888)) (node (node (lf 129205167038635) (lf 7600923348458071916596) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405666967695) (lf 11007164452) (lf 131405666967695) (lf 131405666967695)) (lf 9372081034555501134010) (lf 774706000279355420))) (node (node (node (lf 7231862348606289805445) (lf 1144030862041055260) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12685058197) (lf 9371873843126332932172) (lf 12685058197) (lf 12685058197)) (lf 2056413) (lf 3350935)) (node (node (lf 106505) (lf 8265069173412979130398) (lf 106505) (lf 106505)) (node (lf 1564859) (lf 950363985986175012) (lf 1564859) (lf 1564859)) (lf 1089999768120737954) (lf 3408255)) (node (node (lf 1351843) (lf 7084360466799689891884) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 103364831576076) (lf 5302231115) (lf 5302231115)) (lf 16175194347) (lf 1144021519816441908)) (node (node (lf 130303739125925) (lf 7379562422871689527354) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965263) (lf 13154648132) (lf 7583965263) (lf 7583965263)) (lf 14093884496544365527102) (lf 900812289282998300))) (node (node (node (lf 11342520455) (lf 9297915704756752678942) (lf 11342520455) (lf 11342520455)) (node (lf 11585104749883086422042) (lf 9298167936022699835476) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 6510321693) (lf 3391821)) (node (node (lf 14295670933) (lf 7527046293573482151976) (lf 14295670933) (lf 14295670933)) (node (lf 106115624304800) (lf 122608297689144) (lf 106115624304800) (lf 106115624304800)) (lf 1974473) (lf 123156241842204)) (node (node (lf 1368103) (lf 9371810775139363586092) (lf 1368103) (lf 1368103)) (node (lf 59928820162629) (lf 12617613324) (lf 59928820162629) (lf 59928820162629)) (lf 1657386792662171728) (lf 954870336271843392)) (node (node (lf 12819193999) (lf 9298113878533520130106) (lf 12819193999) (lf 12819193999)) (node (lf 123709085556937) (lf 1062939679261130788) (lf 123709085556937) (lf 123709085556937)) (lf 3178765) (lf 1080958476085461020)))) (node (node (node (node (lf 1106053) (lf 1135009369000722460) (lf 1106053) (lf 1106053)) (node (lf 925761) (lf 9371864829330008408128) (lf 925761) (lf 925761)) (node (lf 14295802005) (lf 129753781469226) (lf 14295802005) (lf 14295802005)) (lf 3309861)) (node (node (lf 1946263563) (lf 9371756724247253647390) (lf 1946263563) (lf 1946263563)) (node (lf 106115557187757) (lf 122606285078542) (lf 106115557187757) (lf 106115557187757)) (lf 2089183) (lf 3408225)) (node (node (lf 1279038238836817932) (lf 9371783751342576058408) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 918844288368394372) (lf 15839420524) (lf 918844288368394372) (lf 918844288368394372)) (lf 68727060930605) (lf 1008913529518686238)) (node (node (lf 11342766217) (lf 9372080991117006307372) (lf 11342766217) (lf 11342766217)) (node (lf 8707854107422429315212) (lf 90169885884436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389615675) (lf 1008922877850550356))) (node (node (node (lf 2483200005) (lf 1008918473160097820) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 7600977402648716738632) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973385289) (lf 15839232108) (lf 5973385289) (lf 5973385289)) (lf 3162419)) (node (node (lf 10671480971) (lf 9371810767442782191646) (lf 10671480971) (lf 10671480971)) (node (lf 69823350956091) (lf 14966587448) (lf 69823350956091) (lf 69823350956091)) (lf 876647) (lf 3449251)) (node (node (lf 999903581619609754) (lf 7822347321140702724136) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12101460473106039095304) (lf 936852085713534984) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1135039063399416012) (lf 918828892922937388)) (node (node (lf 1417261) (lf 9298023803242437673012) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 936846589766008882) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 208915598884956) (lf 900806791724777500))) (node (node (node (lf 2617368583) (lf 1135039055815114780) (lf 2617368583) (lf 2617368583)) (node (lf 12752142502) (lf 8855446073854818779212) (lf 12752142502) (lf 12752142502)) (lf 1826971) (lf 3547567)) (node (node (lf 3422724115) (lf 9298113863140357341214) (lf 3422724115) (lf 3422724115)) (node (lf 17114325179) (lf 14966620196) (lf 17114325179) (lf 17114325179)) (lf 7449927719) (lf 89620801110044)) (node (node (lf 29140078370853) (lf 9371756731943835041836) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893214411) (lf 6272631652368769122316) (lf 13893214411) (lf 13893214411)) (lf 140203907735759) (lf 918841538850160698)) (node (node (lf 103915460010125) (lf 8265006138411358617658) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 15839002732) (lf 6510223437) (lf 6510223437)) (lf 140204511707358) (lf 1008898681950502940))) (node (node (node (lf 13490004101) (lf 7084324430306089467934) (lf 13490004101) (lf 13490004101)) (node (lf 103916399648939) (lf 9372081013107238862932) (lf 103916399648939) (lf 103916399648939)) (lf 8389369933) (lf 3359055)) (node (node (lf 10805747849) (lf 8855211866882985787432) (lf 10805747849) (lf 10805747849)) (node (lf 1614019) (lf 1728568) (lf 1614019) (lf 1614019)) (lf 1925227) (lf 138551552344092)) (node (node (lf 10847144904496058220550) (lf 9371846803936382615596) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827885064449117683724) (lf 107761535320076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175177937) (lf 1080969474624847936)) (node (node (lf 16040583335) (lf 9371954898024021098554) (lf 16040583335) (lf 16040583335)) (node (lf 1008921229322191048) (lf 1062952877159186468) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3522833) (lf 864790088797028380)))) (node (node (node (node (lf 1138823) (lf 927847081589604380) (lf 1138823) (lf 1138823)) (node (lf 11289920812058490978322) (lf 9298086860234290741312) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 974937) (lf 129754318340146) (lf 974937) (lf 974937)) (lf 3227943)) (node (node (lf 42334217805837) (lf 7822257243650597011486) (lf 42334217805837) (lf 42334217805837)) (node (lf 139100906021037) (lf 122605076414478) (lf 139100906021037) (lf 139100906021037)) (lf 12986944728738600517712) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 7822284270745919422504) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 846753704886501384) (lf 5302198343) (lf 5302198343)) (lf 110016824881924623630630956) (lf 1135014319085289502)) (node (node (lf 10994520700901422022666) (lf 7600896326860307644468) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 61028197556239) (lf 9932570644) (lf 61028197556239) (lf 61028197556239)) (lf 16980599027) (lf 1135030264486920288))) (node (node (node (lf 11074084997) (lf 954876376337989660) (lf 11074084997) (lf 11074084997)) (node (lf 103915996995749) (lf 8855365006862502707272) (lf 103915996995749) (lf 103915996995749)) (node (lf 761883) (lf 114362363281476) (lf 761883) (lf 761883)) (lf 3506485)) (node (node (lf 113810124955783) (lf 8855337962174994251806) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953575611) (lf 122609506451536) (lf 12953575611) (lf 12953575611)) (lf 1925351) (lf 3391869)) (node (node (lf 15100813471) (lf 9371900844932887904296) (lf 15100813471) (lf 15100813471)) (node (lf 14027399367) (lf 720654015100207116) (lf 14027399367) (lf 14027399367)) (lf 1135039063399170220) (lf 1135001675037114412)) (node (node (lf 59926403964965) (lf 9371864822732938641460) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523156041) (lf 114359947362360) (lf 44535523156041) (lf 44535523156041)) (lf 139105067180221) (lf 1008893184392282140))) (node (node (node (lf 13355786375) (lf 6641584558137745408030) (lf 13355786375) (lf 13355786375)) (node (lf 12752142502) (lf 9372026965513663807564) (lf 12752142502) (lf 12752142502)) (lf 2056395) (lf 3293509)) (node (node (lf 945853788618653843) (lf 9371954882630858309662) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 17114325151) (lf 950363986120392742) (lf 17114325151) (lf 17114325151)) (lf 16040911047) (lf 94568939094044)) (node (node (lf 88255274414894044026257412) (lf 9297996777246626889772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893197963) (lf 90169349013516) (lf 13893197963) (lf 13893197963)) (lf 17114718439) (lf 1008913531397734458)) (node (node (lf 846771849111306380) (lf 9371846811632964010042) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7583965257) (lf 765702100364902436) (lf 7583965257) (lf 7583965257)) (lf 1148555359906676926) (lf 810742494416699420))) (node (node (node (lf 2885804043) (lf 8855211861385427648542) (lf 2885804043) (lf 2885804043)) (node (lf 105015911276699) (lf 9372081028500401651824) (lf 105015911276699) (lf 105015911276699)) (lf 15101305037) (lf 3539279)) (node (node (lf 1310856) (lf 7084360464600666636328) (lf 1310856) (lf 1310856)) (node (lf 46734412161093) (lf 130856045215854) (lf 46734412161093) (lf 46734412161093)) (lf 7181262891) (lf 878300893987373086)) (node (node (lf 1368199) (lf 9298077842039919706156) (lf 1368199) (lf 1368199)) (node (lf 130305886871693) (lf 936836692953399310) (lf 130305886871693) (lf 130305886871693)) (lf 2072819) (lf 1144021520621748288)) (node (node (lf 130853293572238) (lf 7527172407557188288576) (lf 130853293572238) (lf 130853293572238)) (node (lf 1080987069898653896) (lf 114360215797796) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3440925) (lf 954862082686615580)))) (node (node (node (node (lf 1597579) (lf 1135012667535654940) (lf 1597579) (lf 1597579)) (node (lf 16308936883) (lf 9298113881832055013440) (lf 16308936883) (lf 16308936883)) (node (lf 679959) (lf 13153894456) (lf 679959) (lf 679959)) (lf 3195179)) (node (node (lf 94567463469188) (lf 9371783745845017919518) (lf 94567463469188) (lf 94567463469188)) (node (lf 139100905971885) (lf 950350790772703252) (lf 139100905971885) (lf 139100905971885)) (lf 123709890896033) (lf 3195245)) (node (node (lf 10551960982613777399830) (lf 9371810772940340330536) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503843527) (lf 78074452492296) (lf 15503843527) (lf 15503843527)) (lf 132507057873101) (lf 878296496611885096)) (node (node (lf 12550774955) (lf 9297996781644673400884) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929432590) (lf 104463537258516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114816747) (lf 1144046257687216240))) (node (node (node (lf 13221601413) (lf 1144027563506122780) (lf 13221601413) (lf 13221601413)) (node (lf 12148170917) (lf 9371954905720602493000) (lf 12148170917) (lf 12148170917)) (lf 104576584825608356753915930) (lf 3359035)) (node (node (lf 122893) (lf 8265060166213724373022) (lf 122893) (lf 122893)) (node (lf 12953575583) (lf 1004393987374891044) (lf 12953575583) (lf 12953575583)) (lf 1925315) (lf 3506557)) (node (node (lf 303139) (lf 9298239969427482083368) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 78074720927756) (lf 13490495625) (lf 13490495625)) (lf 69826438291535) (lf 864790095440904244)) (node (node (lf 7315234829) (lf 9371954894725486215220) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412361) (lf 114361827065936) (lf 53331750412361) (lf 53331750412361)) (lf 1139548160517701820) (lf 774711497837576220))) (node (node (node (lf 891803995215036551) (lf 7527028273677414498334) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1531963) (lf 9371954909019137376334) (lf 1531963) (lf 1531963)) (lf 1810525) (lf 3424585)) (node (node (lf 12147925139) (lf 6641602578033813061672) (lf 12147925139) (lf 12147925139)) (node (lf 175926223028280) (lf 14966669354) (lf 175926223028280) (lf 175926223028280)) (lf 16175128777) (lf 105564055535644)) (node (node (lf 810742502202319010) (lf 7822284272944942678060) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 44535388921869) (lf 93467883945996) (lf 44535388921869) (lf 44535388921869)) (lf 62129856946257) (lf 900825489529700416)) (node (node (lf 1062952877763625100) (lf 8855355991966666555450) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 132505178595533) (lf 93469494558756) (lf 132505178595533) (lf 132505178595533)) (lf 3285391) (lf 918828887084204060))) (node (node (node (lf 11476770955) (lf 7084360459103108497438) (lf 11476770955) (lf 11476770955)) (node (lf 102816351084699) (lf 116011094310920) (lf 102816351084699) (lf 102816351084699)) (lf 16980353229) (lf 3473749)) (node (node (lf 3959660571) (lf 9297969753449839362088) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 1827004) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726059) (lf 878307491057238046)) (node (node (lf 2751782949) (lf 8265096202707324796972) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 12617629710) (lf 130306155323533) (lf 130306155323533)) (lf 16980533429) (lf 927853686511222860)) (node (node (lf 368681) (lf 8855337980866691924032) (lf 368681) (lf 368681)) (node (lf 1990867) (lf 8707664936990316838954) (lf 1990867) (lf 1990867)) (lf 3359007) (lf 1144013269854748700))))) (node (node (node (node (node (lf 90117) (lf 954865381221548060) (lf 90117) (lf 90117)) (node (lf 532521) (lf 8265060184905422045248) (lf 532521) (lf 532521)) (node (lf 12544200349672429731860) (lf 12617859114) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3522847)) (node (node (lf 13624500363) (lf 8264952079822667284510) (lf 13624500363) (lf 13624500363)) (node (lf 9224227824150619963546) (lf 9395920908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 778271) (lf 3490139)) (node (node (lf 12550627475) (lf 8264979106917989695528) (lf 12550627475) (lf 12550627475)) (node (lf 117111747289221) (lf 1071979320820219984) (lf 117111747289221) (lf 117111747289221)) (lf 9224444023324234301610) (lf 954852741804097566)) (node (node (lf 3825541129) (lf 9371954890327439704108) (lf 3825541129) (lf 3825541129)) (node (lf 8117504253868195217548) (lf 6272631656766815633428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 138554707181748) (lf 1008919579315667022))) (node (node (node (lf 1409392645) (lf 1144024264971190300) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 9298239982621621616704) (lf 1482805) (lf 1482805)) (node (lf 1827015) (lf 13154877508) (lf 1827015) (lf 1827015)) (lf 3178801)) (node (node (lf 1171471) (lf 8265006123018195828766) (lf 1171471) (lf 1171471)) (node (lf 1135012671898681516) (lf 14966489108) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 843877) (lf 3457393)) (node (node (lf 105014166282395) (lf 8855355982071061905448) (lf 105014166282395) (lf 105014166282395)) (node (lf 48933166948361) (lf 91268592222216) (lf 48933166948361) (lf 48933166948361)) (lf 139104396091565) (lf 1144021519011135528)) (node (node (lf 12550758539) (lf 7822284277342989189172) (lf 12550758539) (lf 12550758539)) (node (lf 131405532684431) (lf 103365502828586) (lf 131405532684431) (lf 131405532684431)) (lf 2072701) (lf 810734797835190300))) (node (node (node (lf 1105927) (lf 1080987063388209180) (lf 1105927) (lf 1105927)) (node (lf 12148056213) (lf 8265096220299510841420) (lf 12148056213) (lf 12148056213)) (lf 1810587) (lf 3375425)) (node (node (lf 663565) (lf 9298086841542593069086) (lf 663565) (lf 663565)) (node (lf 12819325087) (lf 1004407181514620964) (lf 12819325087) (lf 12819325087)) (lf 7315693637) (lf 3473791)) (node (node (lf 1368227) (lf 7822230229749414133804) (lf 1368227) (lf 1368227)) (node (lf 5167996939) (lf 936836692819181580) (lf 5167996939) (lf 5167996939)) (lf 140203907735783) (lf 864793393975787578)) (node (node (lf 103915460059277) (lf 7527136375461634375738) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 1062963872007028816) (lf 53331750395977) (lf 53331750395977)) (lf 14093884494345342271550) (lf 918826688060915740))) (node (node (node (lf 13490004103) (lf 9371702681051725103134) (lf 13490004103) (lf 13490004103)) (node (lf 105016045559987) (lf 9371954912317672259668) (lf 105016045559987) (lf 105016045559987)) (lf 6241820749) (lf 3440973)) (node (node (lf 954862087049461892) (lf 7600833269868454576168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953567392) (lf 116011630624824) (lf 12953567392) (lf 12953567392)) (lf 1974441) (lf 123158389325852)) (node (node (lf 1324080283297005574) (lf 7527172396562072010796) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 59928820162573) (lf 8707718963693170966540) (lf 59928820162573) (lf 59928820162573)) (lf 16175194349) (lf 1008911880586788928)) (node (node (lf 16040583339) (lf 9371900854828492554298) (lf 16040583339) (lf 16040583339)) (node (lf 132505178579145) (lf 11006312484) (lf 132505178579145) (lf 132505178579145)) (lf 3244301) (lf 1135001672419213340)))) (node (node (node (node (lf 1138821) (lf 1144016568389681180) (lf 1138821) (lf 1138821)) (node (lf 1369155863667114024) (lf 7822347334334842257472) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 990909030104334484) (lf 11945836594) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326245)) (node (node (lf 3020136461) (lf 7084387480700872769566) (lf 3020136461) (lf 3020136461)) (node (lf 139101174472891) (lf 950349690858405902) (lf 139101174472891) (lf 139101174472891)) (lf 1826975) (lf 3440993)) (node (node (lf 10478164980977407000588) (lf 7379562412976084877352) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 954873085387358340) (lf 15973638254) (lf 954873085387358340) (lf 954873085387358340)) (lf 62129722466349) (lf 1080953531370700830)) (node (node (lf 11342749833) (lf 7084387492795500675124) (lf 11342749833) (lf 11342749833)) (node (lf 8707854109071898083468) (lf 8707628896098669903892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523833459) (lf 1080980471888609364))) (node (node (node (lf 4630814725) (lf 1080976068271767580) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 8265060189303468556360) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288969) (lf 15973449838) (lf 6510288969) (lf 6510288969)) (lf 3227955)) (node (node (lf 113810124955787) (lf 7527172388865490616350) (lf 113810124955787) (lf 113810124955787)) (node (lf 69823350956063) (lf 14161510560) (lf 69823350956063) (lf 69823350956063)) (lf 942183) (lf 3187075)) (node (node (lf 999903581619609742) (lf 8265096200508301541416) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12101460473106039078920) (lf 12617580552) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1135039063399415980) (lf 918841537910636588)) (node (node (lf 3020251173) (lf 9371810779537410097204) (lf 3020251173) (lf 3020251173)) (node (lf 8781650092566125265038) (lf 11946688562) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1711436586065690716) (lf 918821190502694940))) (node (node (node (lf 79187223900077411688054791) (lf 1144046255204073500) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1556658) (lf 9298167931624653324364) (lf 1556658) (lf 1556658)) (lf 1728715) (lf 3178821)) (node (node (lf 10403094675) (lf 9371900839435329765406) (lf 10403094675) (lf 10403094675)) (node (lf 140200551866527) (lf 116009617260582) (lf 140200551866527) (lf 140200551866527)) (lf 1958119) (lf 107212987154460)) (node (node (lf 88253503491431971867082756) (lf 7084387488397454164012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15772262603) (lf 846766899294666764) (lf 15772262603) (lf 15772262603)) (lf 17114734831) (lf 927848738104918074)) (node (node (lf 130304812884133) (lf 8855301948771138011194) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965261) (lf 15973220462) (lf 7583965261) (lf 7583965261)) (lf 140204511576254) (lf 1080956277062172700))) (node (node (node (lf 13490266249) (lf 7527046288075924013086) (lf 13490266249) (lf 13490266249)) (node (lf 103916399648923) (lf 9298240000213807661152) (lf 103916399648923) (lf 103916399648923)) (lf 6241755165) (lf 3408207)) (node (node (lf 10738630792) (lf 9297933724652820332584) (lf 10738630792) (lf 10738630792)) (node (lf 1630403) (lf 1826872) (lf 1630403) (lf 1630403)) (lf 7449976939) (lf 878294296917508126)) (node (node (lf 1384615) (lf 7600977387255553949740) (lf 1384615) (lf 1384615)) (node (lf 100344827939109294114947084) (lf 114358605185036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507124990160) (lf 1080969471201927232)) (node (node (lf 16040386703) (lf 9298239979323086733370) (lf 16040386703) (lf 16040386703)) (node (lf 1080978823360118984) (lf 12617809956) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3195157) (lf 900818886352863260)))) (node (node (node (node (lf 1204359) (lf 954868679756480540) (lf 1204359) (lf 1204359)) (node (lf 92487031319405306755432466) (lf 9371873836529263165504) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729111) (lf 104466221613112) (lf 729111) (lf 729111)) (lf 3260711)) (node (node (lf 81000834017453136196747268) (lf 8264979101420431556638) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 106115557138605) (lf 1071972719321268238) (lf 106115557138605) (lf 106115557138605)) (lf 1585320401457348696) (lf 3539297)) (node (node (lf 1279072873654419468) (lf 8265006128515753967656) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13893181639) (lf 76974940848136) (lf 13893181639) (lf 13893181639)) (lf 110016382146554406048989228) (lf 1144003926154002462)) (node (node (lf 10994736881380184383522) (lf 7822257255745224917044) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644900102929465414) (lf 855787293226024980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980599019) (lf 1144037461594194016))) (node (node (node (lf 13221568645) (lf 1008919572671741980) (lf 13221568645) (lf 13221568645)) (node (lf 103915996995733) (lf 9371873840927309676616) (lf 103915996995733) (lf 103915996995733)) (node (lf 1007691) (lf 129756331606096) (lf 1007691) (lf 1007691)) (lf 3522869)) (node (node (lf 13892706439) (lf 9298059819944828796958) (lf 13892706439) (lf 13892706439)) (node (lf 106115691405471) (lf 1728672) (lf 106115691405471) (lf 106115691405471)) (lf 1990887) (lf 3416479)) (node (node (lf 123708011454623) (lf 8855446054063609479208) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455614601) (lf 846754804666581004) (lf 114912455614601) (lf 114912455614601)) (lf 1957999) (lf 1135014320024813612)) (node (node (lf 59926403964941) (lf 8855392017465150701620) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412365) (lf 1310776) (lf 53331750412365) (lf 53331750412365)) (lf 16980484285) (lf 1080950779503951900))) (node (node (node (lf 11208351879) (lf 6862945487022662680606) (lf 11208351879) (lf 11208351879)) (node (lf 35737953542185) (lf 9372081008709192351820) (lf 35737953542185) (lf 35737953542185)) (lf 1663131) (lf 3342661)) (node (node (lf 1220629) (lf 9298239963929923944478) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 1071972720931880998) (lf 17114325151) (lf 17114325151)) (lf 16040911015) (lf 107213926793244)) (node (node (lf 99517413531813) (lf 7379562415175108132908) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772246155) (lf 846770197829599244) (lf 15772246155) (lf 15772246155)) (lf 17114718415) (lf 1080971125435793466)) (node (node (lf 1062952877763674276) (lf 7600977394952135344186) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7584096337) (lf 846770199440212004) (lf 7584096337) (lf 7584096337)) (lf 3187075) (lf 837764092583575580))) (node (node (node (lf 5033517067) (lf 9297933719155262193694) (lf 5033517067) (lf 5033517067)) (node (lf 138001528610995) (lf 1004392885984198664) (lf 138001528610995) (lf 138001528610995)) (lf 16980386013) (lf 3375445)) (node (node (lf 10738630792) (lf 7600869298665473605672) (lf 10738630792) (lf 10738630792)) (node (lf 55531042054213) (lf 1540179) (lf 55531042054213) (lf 55531042054213)) (lf 16040960235) (lf 837759151492251678)) (node (node (lf 1892519) (lf 9371864818334892130348) (lf 1892519) (lf 1892519)) (node (lf 130306155323589) (lf 846770197963816974) (lf 130306155323589) (lf 130306155323589)) (lf 1990869) (lf 918844288233209928)) (node (node (lf 130854635782286) (lf 7600959383852160712768) (lf 130854635782286) (lf 130854635782286)) (node (lf 696403) (lf 129753378816036) (lf 696403) (lf 696403)) (lf 3473693) (lf 1008905279020367900)))) (node (node (node (node (lf 1597587) (lf 1144019866924613660) (lf 1597587) (lf 1597587)) (node (lf 102816485367955) (lf 9371900858127027437632) (lf 102816485367955) (lf 102816485367955)) (node (lf 778263) (lf 13959299128) (lf 778263) (lf 778263)) (lf 3244331)) (node (node (lf 112159649513604) (lf 7379562407478526738462) (lf 112159649513604) (lf 112159649513604)) (node (lf 864795044787683500) (lf 116008409301012) (lf 864795044787683500) (lf 864795044787683500)) (lf 123709958095056) (lf 3244397)) (node (node (lf 10551960982613777399822) (lf 9298059825442386935848) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893165191) (lf 103364831543304) (lf 13893165191) (lf 13893165191)) (lf 132507057873069) (lf 878304193193394216)) (node (node (lf 11611234443) (lf 9371783757939645825076) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644899552838074382) (lf 129752305074196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114816699) (lf 1144046259834699888))) (node (node (node (lf 11074183301) (lf 1008922871206674460) (lf 11074183301) (lf 11074183301)) (node (lf 12148170901) (lf 9372026963314640552008) (lf 12148170901) (lf 12148170901)) (lf 1827037) (lf 3391803)) (node (node (lf 5435940877) (lf 8855355976573503766558) (lf 5435940877) (lf 5435940877)) (node (lf 17114341567) (lf 116009483042852) (lf 17114341567) (lf 17114341567)) (lf 1925283) (lf 3539325)) (node (node (lf 319523) (lf 9372026945722454507560) (lf 319523) (lf 319523)) (node (lf 14027399305) (lf 6051198665889813790732) (lf 14027399305) (lf 14027399305)) (lf 13503584177088541573222) (lf 878307492533633076)) (node (node (lf 59926403915789) (lf 9298239976024551850036) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465225) (lf 129754989854828) (lf 5436465225) (lf 5436465225)) (lf 2089087) (lf 810740295393411100))) (node (node (node (lf 1122313) (lf 7822176178857304195102) (lf 1122313) (lf 1122313)) (node (lf 34638576115755) (lf 9372026966613175435342) (lf 34638576115755) (lf 34638576115755)) (lf 6510321749) (lf 3457353)) (node (node (lf 14295408787) (lf 6862963506918730334248) (lf 14295408787) (lf 14295408787)) (node (lf 106115691421857) (lf 14161428530) (lf 106115691421857) (lf 106115691421857)) (lf 16175128745) (lf 113262784528412)) (node (node (lf 774711505958748292) (lf 8265006130714777223212) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 59928551710789) (lf 9395699724) (lf 59928551710789) (lf 59928551710789)) (lf 7584211053) (lf 927847087293972544)) (node (node (lf 12819194023) (lf 9371864826031473524794) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573321) (lf 7010564478907416199204) (lf 123709085573321) (lf 123709085573321)) (lf 3293443) (lf 927836086473162780))) (node (node (node (lf 13624254603) (lf 7379508364282998194206) (lf 13624254603) (lf 13624254603)) (node (lf 138001260109995) (lf 116011094343692) (lf 138001260109995) (lf 138001260109995)) (lf 1135030266232471756) (lf 3490133)) (node (node (lf 3959676955) (lf 9371756729744811786280) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115943859833552900) (lf 1062972120357503038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16846282987) (lf 900809546275553310)) (node (node (lf 3825541159) (lf 9298113870836938735660) (lf 3825541159) (lf 3825541159)) (node (lf 121509793800333) (lf 7674728318260832927758) (lf 121509793800333) (lf 121509793800333)) (lf 2072789) (lf 954875282128011340)) (node (node (lf 7583670313) (lf 9298059838636526469184) (lf 7583670313) (lf 7583670313)) (node (lf 1728659) (lf 1062942977796014122) (lf 1728659) (lf 1728659)) (lf 3408159) (lf 864793387331960860))))) (node (node (node (node (node (lf 90119) (lf 1008908577555300380) (lf 90119) (lf 90119)) (node (lf 7583834153) (lf 8855355995265201438784) (lf 7583834153) (lf 7583834153)) (node (lf 12544200348022960848916) (lf 8707718980185845383210) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3178789)) (node (node (lf 7453250302387237781643) (lf 8855247890182446678046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9224227823600260169882) (lf 14161117196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1843423) (lf 3318163)) (node (node (lf 12550627467) (lf 8855274917277769089064) (lf 12550627467) (lf 12550627467)) (node (lf 954875284611965122) (lf 13959323728) (lf 954875284611965122) (lf 954875284611965122)) (lf 1941613) (lf 954870333990141982)) (node (node (lf 92919941079177) (lf 9298239971626505338924) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707800064226900869260) (lf 7010501419716539875348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056315) (lf 1135020368882270286))) (node (node (node (lf 2483134469) (lf 927853678659469340) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579237) (lf 9372026958916594040896) (lf 31339638579237) (lf 31339638579237)) (node (lf 14899888326) (lf 1062963873886077008) (lf 14899888326) (lf 14899888326)) (lf 3211569)) (node (node (lf 5301854223) (lf 8855301933377975222302) (lf 5301854223) (lf 5301854223)) (node (lf 1564735) (lf 122606553661476) (lf 1564735) (lf 1564735)) (lf 876645) (lf 3482023)) (node (node (lf 105014166282383) (lf 9298077839840896450600) (lf 105014166282383) (lf 105014166282383)) (node (lf 12101460473106039095364) (lf 846770197561163784) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 132507057627309) (lf 864785697394393132)) (node (node (lf 15772115115) (lf 8265006135112823734324) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 11409817642) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1711436586065690716) (lf 837756396002066460))) (node (node (node (lf 1006706695) (lf 1135030259721961500) (lf 1006706695) (lf 1006706695)) (node (lf 846776247694688404) (lf 8855392030659290234956) (lf 846776247694688404) (lf 846776247694688404)) (lf 1827019) (lf 3408193)) (node (node (lf 663561) (lf 8265096195010743402526) (lf 663561) (lf 663561)) (node (lf 17114325179) (lf 1062965521542905892) (lf 17114325179) (lf 17114325179)) (lf 7315693605) (lf 3506559)) (node (node (lf 1400995) (lf 8264952087519248678956) (lf 1400995) (lf 1400995)) (node (lf 5302214667) (lf 1062937482385784844) (lf 5302214667) (lf 5302214667)) (lf 132507192058063) (lf 878307492936286266)) (node (node (lf 130304812884139) (lf 7600923351756606799930) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436448841) (lf 1071971071261786192) (lf 5436448841) (lf 5436448841)) (lf 115457101795695841518534718) (lf 927833887449874460))) (node (node (node (lf 110512261111943) (lf 6641602572536254922782) (lf 110512261111943) (lf 110512261111943)) (node (lf 105016045559979) (lf 9298239993616737894484) (lf 105016045559979) (lf 105016045559979)) (lf 8389369941) (lf 3457357)) (node (node (lf 2080563219) (lf 7822194198753371848744) (lf 2080563219) (lf 2080563219)) (node (lf 565315) (lf 129756532932664) (lf 565315) (lf 565315)) (lf 1646761) (lf 131952334995484)) (node (node (lf 1324114368224616482) (lf 8855337969871575646252) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928551661581) (lf 104463000387596) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107217) (lf 1008913531800387648)) (node (node (lf 16040419471) (lf 8855446063959214129210) (lf 16040419471) (lf 16040419471)) (node (lf 132506252353741) (lf 855787294299766820) (lf 132506252353741) (lf 132506252353741)) (lf 3293453) (lf 1144008871808172060)))) (node (node (node (node (lf 1204357) (lf 900825483422728220) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 8265069192104676802624) (lf 1466419) (lf 1466419)) (node (lf 729171) (lf 855787295239290930) (lf 729171) (lf 729171)) (lf 3162407)) (node (node (lf 5167620109) (lf 7379535385880762466334) (lf 5167620109) (lf 5167620109)) (node (lf 103916399665325) (lf 950350790370050062) (lf 103916399665325) (lf 103916399665325)) (lf 1843297) (lf 3473761)) (node (node (lf 1279072873654468628) (lf 7527136365566029725736) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 954875284410613892) (lf 5239505895649074839560) (lf 954875284410613892) (lf 954875284410613892)) (lf 68726792233005) (lf 1080971123556745246)) (node (node (lf 92919873962120) (lf 7379535397975390371892) (lf 92919873962120) (lf 92919873962120)) (node (lf 1695823) (lf 7010564470111323176980) (lf 1695823) (lf 1695823)) (lf 8523833403) (lf 1144030866671910996))) (node (node (node (lf 9463472261) (lf 1135019264605519900) (lf 9463472261) (lf 9463472261)) (node (lf 1387139475112869908) (lf 8855355999663247949896) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 761931) (lf 114361960628286) (lf 761931) (lf 761931)) (lf 3277107)) (node (node (lf 13892706443) (lf 7600959365160463040542) (lf 13892706443) (lf 13892706443)) (node (lf 69823216705567) (lf 14966816928) (lf 69823216705567) (lf 69823216705567)) (lf 942187) (lf 3219847)) (node (node (lf 999903581552459918) (lf 8855392010868080934952) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13490512069) (lf 104462731952136) (lf 13490512069) (lf 13490512069)) (lf 1080994218401956012) (lf 927848737165393964)) (node (node (lf 3020251149) (lf 9371846808334429126708) (lf 3020251149) (lf 3020251149)) (node (lf 8781650092016033906830) (lf 12617777208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 208915598770268) (lf 927828389891653660))) (node (node (node (lf 9597689991) (lf 1144052852273938460) (lf 9597689991) (lf 9597689991)) (node (lf 1458342) (lf 9371954907919625748556) (lf 1458342) (lf 1458342)) (lf 2056403) (lf 3195205)) (node (node (lf 12013707411) (lf 8855446048566051340318) (lf 12013707411) (lf 12013707411)) (node (lf 1564831) (lf 122606687027238) (lf 1564831) (lf 1564831)) (lf 1892551) (lf 92369915805724)) (node (node (lf 88255274414894044227608610) (lf 7822257251347178405932) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13758980235) (lf 7010501415318493364236) (lf 13758980235) (lf 13758980235)) (lf 16175194319) (lf 954865386523361338)) (node (node (lf 130303739076749) (lf 9298023806540972556346) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 91270471270436) (lf 62128917192777) (lf 62128917192777)) (lf 1148555359906676926) (lf 1134999473395925020))) (node (node (node (lf 900812293645844612) (lf 7822194193255813709854) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 138001394393267) (lf 9372026976508780085344) (lf 138001394393267) (lf 138001394393267)) (lf 8389369885) (lf 3440975)) (node (node (lf 1310868) (lf 9371720700947792756776) (lf 1310868) (lf 1310868)) (node (lf 1663171) (lf 116011228954686) (lf 1663171) (lf 1663171)) (lf 7315742763) (lf 774708756708950046)) (node (node (lf 11342766215) (lf 8265060173910305767468) (lf 11342766215) (lf 11342766215)) (node (lf 100344827939109294114897932) (lf 129751768203276) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2056435) (lf 1135012670153392192)) (node (node (lf 16040583311) (lf 9372026955618059157562) (lf 16040583311) (lf 16040583311)) (node (lf 1080987069898670284) (lf 8707718976887310499876) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3375389) (lf 918833285130780700)))) (node (node (node (node (lf 1597575) (lf 1008911876090232860) (lf 1597575) (lf 1597575)) (node (lf 12550840499) (lf 8265096213702441074752) (lf 12550840499) (lf 12550840499)) (node (lf 680007) (lf 1540152) (lf 680007) (lf 680007)) (lf 3326247)) (node (node (lf 112711552835723) (lf 8855274911780210950174) (lf 112711552835723) (lf 112711552835723)) (node (lf 139101174472885) (lf 14966439950) (lf 139101174472885) (lf 139101174472885)) (lf 1585320401457348688) (lf 3309923)) (node (node (lf 1302559) (lf 8855301938875533361192) (lf 1302559) (lf 1302559)) (node (lf 15503794375) (lf 720654014831771656) (lf 15503794375) (lf 15503794375)) (lf 110016824868412175078228012) (lf 1144021518340046878)) (node (node (lf 10994736873683535806474) (lf 8264979113515059462196) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100948774286038799349235726) (lf 1062952876085444628) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16980598971) (lf 1144037463741677664))) (node (node (node (lf 10000375941) (lf 1080977167783411740) (lf 10000375941) (lf 10000375941)) (node (lf 12685058227) (lf 8855392028460266979400) (lf 12685058227) (lf 12685058227)) (node (lf 614427) (lf 130855843250256) (lf 614427) (lf 614427)) (lf 3227961)) (node (node (lf 13892837519) (lf 9371846796239801221150) (lf 13892837519) (lf 13892837519)) (node (lf 140200686117051) (lf 1826976) (lf 140200686117051) (lf 140200686117051)) (lf 1892547) (lf 3441021)) (node (node (lf 15101075617) (lf 9298167911833444024360) (lf 15101075617) (lf 15101075617)) (node (lf 13490512009) (lf 7674485122781442850828) (lf 13490512009) (lf 13490512009)) (lf 69826572574799) (lf 837768490630152227)) (node (node (lf 3020201997) (lf 8855446060660679245876) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434573) (lf 104466222415934) (lf 62127843434573) (lf 62127843434573)) (lf 16980353213) (lf 1134993975837704220))) (node (node (node (lf 13355835527) (lf 7084306415907579953182) (lf 13355835527) (lf 13355835527)) (node (lf 171527639564328) (lf 8855392031758801862734) (lf 171527639564328) (lf 171527639564328)) (lf 2056347) (lf 3375433)) (node (node (lf 46732801187861) (lf 9372026940224896368670) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 14161330214) (lf 1581121) (lf 1581121)) (lf 15503777959) (lf 102265520603164)) (node (node (lf 99517413499013) (lf 7527136367765052981292) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 7010528436916257636364) (lf 1679437) (lf 1679437)) (lf 9372026984762366017742) (lf 1135014320964337722)) (node (node (lf 1062944631225090188) (lf 7822338323837052616762) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858317001) (lf 7010528450110397169700) (lf 114912858317001) (lf 114912858317001)) (lf 3227907) (lf 864785690750451740))) (node (node (node (lf 9597722763) (lf 9371720695450234617886) (lf 9597722763) (lf 9597722763)) (node (lf 105015911211163) (lf 116007603994632) (lf 105015911211163) (lf 105015911211163)) (lf 14832804045) (lf 3391829)) (node (node (lf 1269787) (lf 8264952085320225423400) (lf 1269787) (lf 1269787)) (node (lf 46734143692805) (lf 1728700) (lf 46734143692805) (lf 46734143692805)) (lf 16846266603) (lf 878304192522305566)) (node (node (lf 15503515783) (lf 8855364991469339918380) (lf 15503515783) (lf 15503515783)) (node (lf 114912724033677) (lf 936852086116188174) (lf 114912724033677) (lf 114912724033677)) (lf 1990837) (lf 927851487487967304)) (node (node (lf 130854635749518) (lf 7822320312737077985344) (lf 130854635749518) (lf 130854635749518)) (node (lf 1745107) (lf 882808892198256678) (lf 1745107) (lf 1745107)) (lf 3490077) (lf 1080962874132037660)))) (node (node (node (node (lf 7158066364012550996100) (lf 927851479636181020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824083) (lf 8855446067257749012544) (lf 12550824083) (lf 12550824083)) (node (lf 974919) (lf 15838576696) (lf 974919) (lf 974919)) (lf 3260715)) (node (node (lf 112161729912970) (lf 7527136360068471586846) (lf 112161729912970) (lf 112161729912970)) (node (lf 1135012671898730676) (lf 116011094409236) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 1013431976714698912) (lf 3342701)) (node (node (lf 10551960982613777367054) (lf 9371846801737359360040) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8486430125394151096454) (lf 936836692550746120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104127639725) (lf 864783498371137576)) (node (node (lf 15772000427) (lf 7379562419573154644020) (lf 15772000427) (lf 15772000427)) (node (lf 114912858300615) (lf 103365100175396) (lf 114912858300615) (lf 114912858300615)) (lf 16846315707) (lf 1144052856904466556))) (node (node (node (lf 13221666949) (lf 1080980466318344220) (lf 13221666949) (lf 13221666949)) (node (lf 103915996881045) (lf 9372081006510169096264) (lf 103915996881045) (lf 103915996881045)) (lf 1810643) (lf 3506491)) (node (node (lf 122889) (lf 9298077834343338311710) (lf 122889) (lf 122889)) (node (lf 12953575583) (lf 122606552809508) (lf 12953575583) (lf 12953575583)) (lf 1990851) (lf 3359103)) (node (node (lf 352291) (lf 9372080988917983051816) (lf 352291) (lf 352291)) (node (lf 936859236700815496) (lf 8707529812508821061644) (lf 936859236700815496) (lf 936859236700815496)) (lf 13503521126143666995278) (lf 927848737702264884)) (node (node (lf 103915460059301) (lf 9372026952319524274228) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192783) (lf 1540256) (lf 62128917192783) (lf 62128917192783)) (lf 14093884496544902529118) (lf 837761893560287260))) (node (node (node (lf 4899020807) (lf 8264898036627138740254) (lf 4899020807) (lf 4899020807)) (node (lf 11585104751532957909018) (lf 9372081009808703979598) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6510321741) (lf 3293515)) (node (node (lf 12147925125) (lf 7084324435803647606824) (lf 12147925125) (lf 12147925125)) (node (lf 106115624304800) (lf 14161510456) (lf 106115624304800) (lf 106115624304800)) (lf 1892553) (lf 116559171977244)) (node (node (lf 810740302977712260) (lf 8855301941074556616748) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 42336231399437) (lf 936852085981970444) (lf 42336231399437) (lf 42336231399437)) (lf 7584211025) (lf 927848738507571264)) (node (node (lf 11476983951) (lf 8265096210403906191418) (lf 11476983951) (lf 11476983951)) (node (lf 132505178595529) (lf 8707664933691781955620) (lf 132505178595529) (lf 132505178595529)) (lf 3350935) (lf 954857684640038940))) (node (node (node (lf 10403045515) (lf 7527082316872943042590) (lf 10403045515) (lf 10403045515)) (node (lf 7010609527555859234970) (lf 950363984375562252) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 794719) (lf 3539285)) (node (node (lf 10671579283) (lf 7084387486198430908456) (lf 10671579283) (lf 10671579283)) (node (lf 117111747322053) (lf 14161526846) (lf 117111747322053) (lf 117111747322053)) (lf 16040943819) (lf 900827138461597726)) (node (node (lf 2751782921) (lf 9371900847131911159852) (lf 2751782921) (lf 2751782921)) (node (lf 130305886822541) (lf 114358739402766) (lf 130305886822541) (lf 130305886822541)) (lf 2072757) (lf 954875284275494988)) (node (node (lf 532525) (lf 9371846814931498893376) (lf 532525) (lf 532525)) (node (lf 1744981) (lf 11408965674) (lf 1744981) (lf 1744981)) (lf 3440927) (lf 900822184887795740))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080966172666970140) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 925737) (lf 9298077853035035983936) (lf 925737) (lf 925737)) (node (lf 14832803989) (lf 104465013653546) (lf 14832803989) (lf 14832803989)) (lf 3227941)) (node (node (lf 1155085) (lf 9297969747952281223198) (lf 1155085) (lf 1155085)) (node (lf 106115557187765) (lf 950340894765252622) (lf 106115557187765) (lf 106115557187765)) (lf 1827023) (lf 3375457)) (node (node (lf 837756402512576650) (lf 9297996775047603634216) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7822338331541218279556) (lf 14161674320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727060930637) (lf 1008895937332641822)) (node (node (lf 11342766245) (lf 9372026947921477763116) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132620) (lf 8707601874500905631764) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523849851) (lf 1144027568137027662))) (node (node (node (lf 4630618117) (lf 954875276826345500) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579221) (lf 9372081002112122585152) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288981) (lf 13960183888) (lf 6510288981) (lf 6510288981)) (lf 3244337)) (node (node (lf 43432789794827) (lf 9298023791147809767454) (lf 43432789794827) (lf 43432789794827)) (node (lf 35738356244511) (lf 122606956314666) (lf 35738356244511) (lf 35738356244511)) (lf 942181) (lf 3252619)) (node (node (lf 999887088878043278) (lf 9371864816135868874792) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 99135164195684672269221896) (lf 9127264264) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139104127393965) (lf 878307491996762156)) (node (node (lf 8633913990596238000266) (lf 8855301945472603127860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8191291231262545068174) (lf 103366039699506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 208915598884972) (lf 864777994168942620))) (node (node (node (lf 2617319431) (lf 1144037459110920220) (lf 2617319431) (lf 2617319431)) (node (lf 12819259559) (lf 9371900864724097204300) (lf 12819259559) (lf 12819259559)) (lf 2056415) (lf 3506497)) (node (node (lf 1225023080049508360) (lf 8855392005370522796062) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12819325087) (lf 14161313828) (lf 12819325087) (lf 12819325087)) (lf 6778560549) (lf 3539327)) (node (node (lf 1466531) (lf 9297969755648862617644) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 10738565132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194343) (lf 900827140340645946)) (node (node (lf 130303739125901) (lf 7822284280641524072506) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 1071986464424575084) (lf 62128917192781) (lf 62128917192781)) (lf 140204578824383) (lf 954855485616750620))) (node (node (node (lf 11342520453) (lf 6862963501421172195358) (lf 11342520453) (lf 11342520453)) (node (lf 105016045559963) (lf 9372026969911710318676) (lf 105016045559963) (lf 105016045559963)) (lf 6241820701) (lf 3490125)) (node (node (lf 2080563207) (lf 8264916056523206393896) (lf 2080563207) (lf 2080563207)) (node (lf 614467) (lf 130856044576824) (lf 614467) (lf 614467)) (lf 131956832010408) (lf 138549404860444)) (node (node (lf 10847144904496058220550) (lf 9298059827641410191404) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344237589254090412032012) (lf 7674728317161321299980) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16175194321) (lf 1080969471201902627)) (node (node (lf 12819161231) (lf 9298167921729048674362) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353737) (lf 936852087592583204) (lf 132506252353737) (lf 132506252353737)) (lf 3375377) (lf 837768490630152220)))) (node (node (node (node (lf 1597573) (lf 918839882200645660) (lf 1597573) (lf 1597573)) (node (lf 11289668610479358230546) (lf 8855365002464456196160) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 729159) (lf 12617924658) (lf 729159) (lf 729159)) (lf 3211559)) (node (node (lf 5167751181) (lf 7527109338470707314718) (lf 5167751181) (lf 5167751181)) (node (lf 139100906021045) (lf 116008006647822) (lf 139100906021045) (lf 139100906021045)) (lf 12986944728738600517712) (lf 3490145)) (node (node (lf 1279072873654468620) (lf 7600923341861002149928) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 720652915320127496) (lf 1630279) (lf 1630279)) (lf 110016824881924623630630988) (lf 1134996726899245086)) (node (node (lf 1400875) (lf 7527109350565335220276) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 97866467393556) (lf 61028331806735) (lf 61028331806735)) (lf 17114833147) (lf 1135030262339436640))) (node (node (node (lf 10000343173) (lf 1144026463994478620) (lf 10000343173) (lf 10000343173)) (node (lf 1387137825643986964) (lf 9371864833728054919240) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1007709) (lf 129755123646526) (lf 1007709) (lf 1007709)) (lf 3424565)) (node (node (lf 10671480967) (lf 8265042151815214858270) (lf 10671480967) (lf 10671480967)) (node (lf 12953575611) (lf 122608298491966) (lf 12953575611) (lf 12953575611)) (lf 106994141370981130044981282) (lf 3375485)) (node (node (lf 12953329823) (lf 9298113868637915480104) (lf 12953329823) (lf 12953329823)) (node (lf 110514274869385) (lf 114358336749576) (lf 110514274869385) (lf 110514274869385)) (lf 1135037413930401964) (lf 1008913530458210348)) (node (node (lf 7315234859) (lf 8855355988668131672116) (lf 7315234859) (lf 7315234859)) (node (lf 1712209) (lf 104464342564920) (lf 1712209) (lf 1712209)) (lf 16980598973) (lf 954849988058529820))) (node (node (node (lf 11208302727) (lf 6346436652957855711262) (lf 11208302727) (lf 11208302727)) (node (lf 1556646) (lf 9298239989218691383372) (lf 1556646) (lf 1556646)) (lf 1728667) (lf 3227973)) (node (node (lf 12013756563) (lf 9298167906335885885470) (lf 12013756563) (lf 12013756563)) (node (lf 2089151) (lf 116011094556710) (lf 2089151) (lf 2089151)) (lf 1892519) (lf 107213658325020)) (node (node (lf 88255274378863047984037892) (lf 8264979109117012951084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772278987) (lf 8707601870102859120652) (lf 15772278987) (lf 15772278987)) (lf 17114718443) (lf 954870335869190202)) (node (node (lf 130304812884109) (lf 9371810782835944980538) (lf 130304812884109) (lf 130304812884109)) (node (lf 6510223433) (lf 6567806592340562624548) (lf 6510223433) (lf 6510223433)) (lf 140203706269886) (lf 1144006672784883740))) (node (node (node (lf 2885787659) (lf 8264916051025648255006) (lf 2885787659) (lf 2885787659)) (node (lf 105015911276715) (lf 9372081019704308629600) (lf 105015911276715) (lf 105015911276715)) (lf 15101305045) (lf 3457359)) (node (node (lf 1212552) (lf 6862999535715749363752) (lf 1212552) (lf 1212552)) (node (lf 1613893) (lf 116011631607876) (lf 1613893) (lf 1613893)) (lf 7449960491) (lf 878296495940796446)) (node (node (lf 11342766215) (lf 8855355984270085161004) (lf 11342766215) (lf 11342766215)) (node (lf 112713566560397) (lf 103364831592462) (lf 112713566560397) (lf 112713566560397)) (lf 1990835) (lf 1144019869408149568)) (node (node (lf 130854635782310) (lf 9372080998813587701818) (lf 130854635782310) (lf 130854635782310)) (node (lf 1080987069898670280) (lf 104464611000356) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3391773) (lf 927840484519739420)))) (node (node (node (node (lf 1204363) (lf 1080969471201902620) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 8855392024062220468288) (lf 12148170899) (lf 12148170899)) (node (lf 974931) (lf 12751192120) (lf 974931) (lf 974931)) (lf 3162411)) (node (node (lf 112711552835717) (lf 9297996769550045495326) (lf 112711552835717) (lf 112711552835717)) (node (lf 139101174472877) (lf 950349691261059092) (lf 139101174472877) (lf 139101174472877)) (lf 1585320401457315920) (lf 3178861)) (node (node (lf 10551960965571011592206) (lf 9298023796645367906344) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490512007) (lf 846754804398145544) (lf 13490512007) (lf 13490512007)) (lf 139104396091627) (lf 774711505823563816)) (node (node (lf 90068884532266470469812234) (lf 8855274923874838855732) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 12617678868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17114816755) (lf 1135039060579942512))) (node (node (node (lf 11074117765) (lf 1135020364117164060) (lf 11074117765) (lf 11074117765)) (node (lf 99517816152213) (lf 8855446071655795523656) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007643) (lf 130857722298476) (lf 1007643) (lf 1007643)) (lf 3277113)) (node (node (lf 927828394254614662) (lf 7822338308443889827870) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1581247) (lf 950350791846445092) (lf 1581247) (lf 1581247)) (lf 1990891) (lf 3473789)) (node (node (lf 123158188531870) (lf 9371954888128416448552) (lf 123158188531870) (lf 123158188531870)) (node (lf 14027399365) (lf 8707502790911056789516) (lf 14027399365) (lf 14027399365)) (lf 69826438324303) (lf 837768491234181172)) (node (node (lf 7315234853) (lf 9298167918430513791028) (lf 7315234853) (lf 7315234853)) (node (lf 5436465229) (lf 107764757299268) (lf 5436465229) (lf 5436465229)) (lf 139104127525053) (lf 1144001175226662940))) (node (node (node (lf 13356032135) (lf 7379454321087469649950) (lf 13356032135) (lf 13356032135)) (node (lf 171528109367336) (lf 9371900865823608832078) (lf 171528109367336) (lf 171528109367336)) (lf 9224371956932425629850) (lf 3408201)) (node (node (lf 10182836931262867980292) (lf 9372080983420424912926) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362592313) (lf 14161362986) (lf 4362592313) (lf 4362592313)) (lf 1974503) (lf 107214866432028)) (node (node (lf 6641602578041397330052) (lf 7600923344060025405484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928820162635) (lf 8707628891700623392780) (lf 59928820162635) (lf 59928820162635)) (lf 1974385) (lf 1144021520219095098)) (node (node (lf 1062952877763674252) (lf 8265060181606887161914) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085573325) (lf 8707628904894762926116) (lf 123709085573325) (lf 123709085573325)) (lf 3252619) (lf 900814488306286620))) (node (node (node (lf 10403029131) (lf 6862999530218191224862) (lf 10403029131) (lf 10403029131)) (node (lf 138001528610987) (lf 122604673761288) (lf 138001528610987) (lf 138001528610987)) (lf 16980353237) (lf 3424597)) (node (node (lf 2080612379) (lf 8855247895680004816936) (lf 2080612379) (lf 2080612379)) (node (lf 97926681079912863791333380) (lf 1540191) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726091) (lf 864780749256523806)) (node (node (lf 1384489) (lf 9298086849239174463532) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 1062952875682791438) (lf 121510062301325) (lf 121510062301325)) (lf 16980533461) (lf 1135017070347386952)) (node (node (lf 4362444841) (lf 8265042170506912530496) (lf 4362444841) (lf 4362444841)) (node (lf 1728707) (lf 12617826342) (lf 1728707) (lf 1728707)) (lf 3522845) (lf 1135006070465789980)))) (node (node (node (node (lf 2483101701) (lf 1008916274136809500) (lf 2483101701) (lf 2483101701)) (node (lf 16308986035) (lf 9298167925027583557696) (lf 16308986035) (lf 16308986035)) (node (lf 581655) (lf 936853188714823742) (lf 581655) (lf 581655)) (lf 3309867)) (node (node (lf 918828891447050372) (lf 7600923336363444011038) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1135012671898730668) (lf 1062965520469164052) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 123709958095008) (lf 3285391)) (node (node (lf 86441664369572064459407374) (lf 7600977385056530694184) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1646665) (lf 10738532360) (lf 1646665) (lf 1646665)) (lf 130307900154029) (lf 927848736896958504)) (node (node (lf 102815948431499) (lf 7527136372163099492404) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858267791) (lf 936838893184614436) (lf 114912858267791) (lf 114912858267791)) (lf 16846250171) (lf 756691601501437980))) (node (node (node (lf 13221798021) (lf 1135023662652096540) (lf 13221798021) (lf 13221798021)) (node (lf 12685058213) (lf 8855365009061525962828) (lf 12685058213) (lf 12685058213)) (lf 1810635) (lf 3522875)) (node (node (lf 663567) (lf 9371864810638310735902) (lf 663567) (lf 663567)) (node (lf 17114341567) (lf 116011094540324) (lf 17114341567) (lf 17114341567)) (lf 1597603) (lf 3383707)) (node (node (lf 417827) (lf 6862999537914772619308) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 81373255860236) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 1008913530995081268)) (node (node (lf 95119232770189) (lf 9372080995515052818484) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223439) (lf 12751994942) (lf 6510223439) (lf 6510223439)) (lf 14093884496544902398014) (lf 864783491727163420))) (node (node (node (lf 4899282953) (lf 8855193846986918133790) (lf 4899282953) (lf 4899282953)) (node (lf 11585104751532957843482) (lf 8855446078252865290324) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 8389402717) (lf 3375437)) (node (node (lf 14295408773) (lf 7379472340983537303592) (lf 14295408773) (lf 14295408773)) (node (lf 12953567420) (lf 116011227922488) (lf 12953567420) (lf 12953567420)) (lf 1892521) (lf 116561319460892)) (node (node (lf 810742502000967812) (lf 9298023798844391161900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 59928551710733) (lf 1062952875548573708) (lf 59928551710733) (lf 59928551710733)) (lf 7584194641) (lf 954868685058244672)) (node (node (lf 16040419495) (lf 8855392020763685584954) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353743) (lf 97867541135396) (lf 132506252353743) (lf 132506252353743)) (lf 3424519) (lf 1008900880973791260))) (node (node (node (lf 11476787339) (lf 7600869293167915466782) (lf 11476787339) (lf 11476787339)) (node (lf 9224227824150620029098) (lf 1004407179904008204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 778319) (lf 3359067)) (node (node (lf 10671579275) (lf 7527109343968265453608) (lf 10671579275) (lf 10671579275)) (node (lf 112713432342661) (lf 14966833214) (lf 112713432342661) (lf 112713432342661)) (lf 16040943787) (lf 918841536971112478)) (node (node (lf 3825541157) (lf 8855446056262632734764) (lf 3825541157) (lf 3825541157)) (node (lf 130306960629901) (lf 103364831641620) (lf 130306960629901) (lf 130306960629901)) (lf 1745077) (lf 1135019269370642508)) (node (node (lf 7583834157) (lf 7600977398250670227520) (lf 7583834157) (lf 7583834157)) (node (lf 12544200349672429731908) (lf 936852087995236394) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3473695) (lf 918836583665713180))))))
set_option maxRecDepth 524288 in
private def p25116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc2fd86890d822ab44714d019a0215ec4758cdb11ce161c2408d0c9a1f06942604d0d88be0fd42d486b10d721acc34886890bea1254249842b11be04bc3dc884f079203dc470810d01a632aa680c57b11d6336c473845f0ae60fd424081330e2e1c6446e8cb319fe1ac442786b309160b0c3448425092610ac46f831518e6130422b85010505336e2bd88eb090a1ee447488dd19b634044278d0b858630fa66dc46d0262213c07b8c758556336a474c485026a127a099c13311ca15fc2bd8c7511d2239c09a82a29a130434683ccf50be923a609988e50af623ac2bf847d08be0a8c15082b511da161c2d486b10d661a2424a84930856237c1e984e111d131d655a8c749a0b0adc1254c75826623942bd88eb0afe1ee415182a108da0ad44768587093e239c2d486b10d6617ec34486c111c7120424a8493075e104c208842b0b7e16f446f82a50a6630fc42780f7022e028c1c78c7511c5127e237849e9a0716fc35e86bf0c860b62680c8dd19fe31dc4734cff8556120c67ec45f1966337c35884110d661a242494cfb8ae60aec2e585cf099611546604cf9890a32da67bc2cd049533ce35986b099db120c15380fb0231339e35a8677080533463448c3c8267339c6768cd111ce332c4278133196e127c2218cf299eb1a4435c85a899e703b4094824105660a82665c7b919e6119c1f980f71996100c21488df026a313465b84a111c223ac1f3809d11d214c40468507168933ce23383f301a604d424f80f3094211c402d83af11c20cec46f842905e20ffc19586578cea1acc32b4cd199ce1ee423383f3084e334420180d511b215f414388eb11b633c62c485a918c230f2668c42719a223b43dc84670cea1acc3448481092533360698ccc99df19d43598689084e1204233849299db1ee423383f30916121442788e701ee109c6768cce8cef1aa433b4ced8916213c6738cd111da1ee406980d511b20a1c07688db05b60ab457f4ce799a223b43dc88dd19ba213c24587b919a223b446e8cdd109e338c1618c3f19ce0a8c675c2350495339e3dc8cd111da3374427857d19ce236266ec2ab19b933a62338ce099cf03542338ce119cb04c44734ce187e63382671c29f0afa0a6a670c427080631b461e4cdf8902161c65985bf0d621acc3604cdd8902119c1f980f719b623ac2be88d901aa04342f785f10d661aa42fd86770232104c2014cdb8902161c66cccb30d621acc2fd86c119af046421085be99a3334466ac59b19a7122416285ca856b166c24482b50b9533462448cd111d615f42d7829b0576172a668c7b911b6168c2c4829f054209042ba8cc8999f100c665c6770d5217c40864cc98e2e1c646618ccb11ce33244278ccd825e03b2665c489026a128424f80f30676110427384cb0b9133262418467198f109c662c5a90926318663086b09987122426b84c10b3214fc2e44cc187ea13f42604cbf8ae21302300c6910c0132f615281189977318c0864cb98d6617ba65bc473093d0b26164824a996b0b642fc86bf0c8532ce2c385a8996317e4657c6bf0bd931f62428c7c995b03fc094414f8056053a655c47505fa102a26ac4d5084932a625b84bb019e0882653c19d098118a631486048d5713e403c81c7034d02862d9852e8103020422b409d813a002c0504619807a03ba306c147194d059e2778ca4829b012409c860d02ce128c254814d19463292306c1390c1a183c35586ad0c0a18640a684a51949329e066823b19053296038819499470e2c30246518d0a1942650c37106fe115a1bdc37b08ad14562768514993f0c5c00e4c9d807a10240714c9b8ac6139a637c03d18dd326608281030039059609d84c902c9325e03c8098992b050411f815e8c531aac314469d88a20e1a186c2e90619185e26584e68a23144410586170d31174e276813d0ba5185e35686248ba701bc1b285d282b305040ac45d38a261a5c2e98617032917762ee869c99271aac3064611828200fc0ae45d78bae1842648c2eb00aa0e8c268831c991f13b40c94c8d8a5213de27a84f708ad322e1058c898c1a1aac3114175898200740ba824e8c5b183c3568618841f032410745d98bb218b22f0c38b0bc1321e174803f0611321609d816487171aac30b4385871610fc1c245e58d0a1792327c6a70c9d320e2b782208c0f1a9c3034029898a00a40a840838a02020c0d34c81819a15bc134822098ff144c30b86ab0d2d31f6237849c947f04f4024816694631afc2fc4a29947e28a451683b7146128a61e583c1145128fe1e883c5077628fa32dc6a50cb531ee2428c7987ea109263bc485093d31d62438c5094ff0cb42124a7d94fa29fc2124c738b3e16742604c71988604b407f801c98df0ba4204830c89fb13f427d845698db1a24635c6b30ce931a623384010216319e33b86a90be13196230810b0922318e2f78c618d661a2262fc34106cd0d461a883ac98bb12242124c5b826a1e9a62cc0e101dd106e210841b0b7d315e243831306920f541d34c558b2a0664148828298a712141ed8c5186260eaa627c59b0b99313624283e108e2126a625c349070131260f28282988f120c07d858d023631162df86010d221b1213fc0f904b909f613f845504f9310e07e812c988314742604c3f820204a261ec47d084e116c249407b80ee01ec22b4c3b8272053a61cc0350135) (q (ReplayFast.packedGroup 6 0x174267dc58f091233ea69fc48b05a604a2669c6690ca9314624580b518a110061f98400851f35341474979884a133427345ef86220ca2147c5ef051e04cc2428473093635244a1c3af090634b41ef83e512a6255c4aa805f014a0c441a0808d018e0e5433485e691d711ac69f45ef851e356409989430bde15f44a245ef92f2094c07b8cd313060aac6aa88eb0c8a10843598d030bde353a6afc4670e31250e6ac828f026635842138d5f0afa15ec4a14d5f9abe334c6b4c57b12f935861478d590266334c6b081150afa15ec4a18ce999d2359e0698d65826e03b26b1c4cd0849358623080f71abe15ec6ab897c9abf118407b84830556150c6aa4d598afa35626aec0d5021935664a0895b051e03dc6ac8d5b92ba081c0994d5988c213842bd895312b210ac6abc0d50e31176e00386850bb5355612982d8997b120c65e4d5385560b625d7c2c1175d32f62108cbd049535461f980d30805352e3448d478d6617bc087428f82660a3c65b820310d119ee348867a8bd319242f446698d7e19a269ac07b1a1700b404c4cb7890a04c465b46ed890a04c4685428f8b2a351c69a828f10ca04cc43482530dde1bb4160824b049e09ac0b881731a962bac57484250b6a32fc2708457069e0c7269acd351a8d353e21b842f021925e606a857b12f134d669a8d4d840604ca655c3f5195534d64ad82c31a820a3c4a080b512ae0efc69a4d49840e2572351c6a50d4534d6230847d0af625641f984271a6a31b42484d358af634d44ac4cd38b2a334a2e5c4890b95351e6a48d47026615f443282531829352e10288709a9321a46a3c1010b2a0b1c1418d4103ba093a6a2c4790b7123ae24188ea9a870ab4622c4811889340e2408d029a83122c080812c9a7f02340854d3d8692115a69dc453071134e619984249a6f17d434886b8988b311408c4d278912349a69ac0d5080534ce069810c8c771acc31d4d3187e60bc41ff4d2f80ea0072696c48507ce126a695c6c30cdf1a943374d29886a043a693c58f0b95349604e8d23811a2d1a5a2c08d1689332e6398cca891f10ac1e6848e9a1f0fe422b4ccb85820a04141821f1a1d32be23883e5093532b607b8587055a04346578cca8567122c1594c3f89160ae461f804d025530fe24582b919ae32b407e801c8d1f10ac1e7849085670acc61f45f9841a092a2a1c6430c8e1afc34885f90d1e150c08c4d1f9a3a0432301c6490c05336e10a8cd98582092a65ac6bf0c72097464dc20d19ed23b632186470d7e1a442fc868f023210c424948eb996a0462473ccd90bf123962cc859709812386244859b0596174246fc45f08fa1a1c35784950abe16aa46ec087021d236e28385ac909f1a44347471781f2043222cc48905a6152c2e7435d8996326a099c459109e1c5c46e835d11da347c2cd88db054e04cc3dcc2cf1841150e209849288b30d744768d1f0b1e23ac2cd88db089a150c09887b911ce116407c847d11b21ac435c86b30d221a242fa8cdb092a30f408688e1079e23940698cab11bd3486167824a859308541644d1f86ba23b424485cb06ba0b3c4764d098ae633f62a78551098133ee16785ca999f15d42604cc98a96172246cc5850b5114fe24485710b1e14fa38bc5430e2e04bc42747178f722364472857f0af61c5c47548d986ba23b415a88db08b203ec2a1813511ce109c38c80d301aa23642be857511d61624664471987e6333a38bc35d11da168c24487170e320aec2e584410ada33ec2c14cf5842a09f2677c2d7175933962c485a899bb0854140454382662ef229fc5c90a7e150c2604ccd8902333266cc6bf0d0d332e2408cca99af122c15c8128999b124c34386bf199717e435e8cd68ceb120467e445988ce11b4472857b11d50d763dc845911b60d7446c867511ba0aa466588e507e6119c06a8cdd19d2213c473848b026232dc4758cb319be1ae420886910cf6100a665c45911b60aa407c858d0af623ac2368cb30d5e1afc31c827f041a092c63a82cd109d31d62368c748ceb116446d87b901f21634240867511ca15ec475846d1996213c1568cd8893f121424f4ccb88da04bc07680d31a11331e34885f5021919d63dc835d11b204cc06a8675109e0b8609782b905c119d63dc846707e6332c473842719de100a1aec45911b61ee407c858d090215f42bf88eb11ca119433a88dd06ba213c6658cc711cd0d762328481199a33d41f985f50cf61a0c0888403080a10e41ae8427085223844738c4d11bd19d62bf88e507e6116446d857d11d6119407c858d02661c5c1548cb319be1abc35c84110d7e1a4431c867b04ba100c10680d301de0914018815a88b33394427867511ba11644728cdd0f71346661e8d1785b21a3c34886468ceb1ee4672884f08b2239468b86751a32347606980ec9a371afc35e4d1988b233a4472467588b2239409a88e7084e119c1f98c3d0d121acc33a840301aa0abc68988d89a2f239c665c4851995344623c85210b7133966808ce508b2239468888d91a2b0b0c689c215049534463dc8d0d81aa33a2680c2c3091630fa471c68718791166240857b11d6161c471845908ea11bc47088e70b521ac4359868919b70f2424a48e38af623ac2c3848119b603d4080884f0f7211b44718c7511ba23a468688e699b73404471c57b11d6336c473845f0b0e04cc3dc85a90d62) (ReplayFast.packedGroup 6 0x102c2bf830312820a8c0af8b97182a08ac5f54dfb92b625744af845f079a32ac4aa83c711b61ae442784949bf301840774df78682177a6fac039060d37ce052811a9be30c446234def88b6109c1e182f11b3d37b60968deb815202bc00e4de587b20d246d14c4b87b2312a1e6c3cd09c6370202cc16d00b1370624987d48d4314cc29a8c5b12c10f364ad8de512a625741e6895908b6123c3448c6b084e354407643cd92b2256c22d8de512a625741e6842709221a246358d510d412d9e0468b668d431f5432c87250e4e03bc02d806700c204dc3508957016a0b3434846a192b625746f28953079a2564213845b09221a2c6b785ee8ba30c4405286a10ba210846e04de98cde1a326f3c41f072937964ad89590faa1964035845b084e35e43448c6b1aa203ba2e8cde30ba225826f1c5351bc30e641cb841f1bbf10d408b4ddd8aa2153c65f45d18ba20e626edc0390611376611a824c9baf35bc1934dd588a20e226e9c0a3025937461b586610be5373e05286a09b932554298809d0a0e37226e6c2d31b97166c2e54dc9811a2db26e3c66f0bfd37166b884569b8316142c78dc112c1370e2c385bc9b8314d42de4dbf806600b41c24dbd806a02626ddc2cd18d136e621985bc9b6f10dc2df4db583460a0a6d9c32b0caf195c1ff4db1869a0e0a6d7c311072936b601983069b570d2c22b4da980ea027a6d3c4730935369636286010239368e2a683a89b43198433c4d9f880231ac6c8c6890921355e2c385be99c3353c2d44cc185a6349a656c21701a132961a08394991f10d41ca4c6d892231b420144af8bb612ba476c2a5055a23b44a54c8188da3392638c16b03e931a60b5824e82df05bc1274c6580f2027a62dc58f0b91311e1a0839291db05ac124c2150491236e230857b11b6257a35fc5ed02191ace0b582488d5b00bc019840a8d53014421246a788de126a352c57319811a8623f8d908d3f119c6ab469988da32b234ac47d11d9150e23e85428d23122c638468f87e631a2342c47d18c9174e22d8ce0836706cc2e94683855a311a340c47d0d1d053e263814e827704ec652420f8466320209fc13f041d19fe09e8c8e805304e401446498262316a08dc4830235058e09d8162892f11f424b4211827e0842109c13f0425065609e8194832304f40c84197827a065a0c9c13d03250bde17282f685f30b9417c42fb85ca0bea0a8c13902a10e5623f839488070fcc20143ff87e60ffa202c3f30809125623e84948b7f12042df411f8906047a08bc483022d0476241811c8b8312042e045bd890216f22e2c4810b890e6e23f839a873311fc1cc439388fe0e4a1cbc47f072d052e09c814a8c7f192431f46338c9218ca21cc691087117d634885f4800f1a9c00346358d4e18d2326c6ad0c9917ae35685ea8ccb1ab434c46618d4a1992025c6a9009518be354862e8bab1acc2ea465d8d6619822efc6bf0bbd18e635f86388c83190435046538c82194a1a3c685068d18de34f8636895f1a5425744398d0610e22efc67f087117563408438868f19741a3404b8bbe012a003c5d5000d350e2c680fb1a8505a609d8168891f11f4247411989060462248c47d0921170e24085c29ab30f746ac4167827a059a641c1471905313e2448c4e86a3121c1a8415f8282057a0aec14102b90c16174830486170ba418540d187f603420adc14102b5055e0a08156893b121424e449b890a126a205c3f508150c1e174830686130ba418443a7890e0e9a250c48509410c76175831c834f05140d343a9890e0ea21d2c48707490eae24383aa875b121c1d645c9891217222e6c4890b9908860a382208257122c09541278916049a094c48b0251173e24485ce9b3b0b0c6a04d9b8576349a355c1450d55020e0a280829887122c6214d99801602da6cbc59719853656166812d891604b26c9c3150849364608b84350729363e2988bc98a0e2f226c6c349070d1ac624383130849124e32c895b09260a3c1fa8d8f04460a8c57c842509c20cc4189895d184e0ef44ab449392b6254c215847d0cb20a3c4af846d09261a2435986b11b1a363e2bf89409b1b19641fa828f12be11b4392872704460a8c57c8425099a15cc27385a91986161c4b04d8b8c7617ea6c4c3350849361e161824a9aff121423883e10939356e24283e7094119666ad84e10cb1352623687168cb325640998953051e257c6bf86591a91361635c86678d22199a673c3f308da339a331c67b0d711966236805f195e255404e82f1078a023432c86a90cc6317c5b583df12ad19662148659065532be2428cae9b0703dc0864d7f92b611f44a98429051e257c23684930d121acc3588d7f19ca252a6bfcd7f19aa25826c0c58708da16a26bfc953051e257c2c3895b085211b4662c47d1989339e2d480d519cd35f62ba8cc29af711b46ab4d7988fa124a6bbc34908e20f5c1c04d7581c203b26b9c3b90bdd35c62c98591098135be3548658851f04cc101828e9adb1a4c38b85f78c9217da6b5c4731a59358628b84c09ab3153462846bd8d7e120435e85be8c571a9c3154cc989123322147c28f1ab53536230858d199b03e41568943999a1c66209841118890a3e099828f12b61214239849b196e250c434428f851e252c38c84e112a51c6623080f9085615f42bd894112b21c6406a857b12b117462448533059e))) (q (q (ReplayFast.packedGroup 6 0x60453b4edb867601b276cc447088a15042814237846e093276bc04f009a07c2622c19b18893b561528e9b049608cc0764ed3814a2a22566c6070c560544253821095733b4c55c817f15993b4e0bd8179157906ce26181b29da313b40ca4cad81b232b2767c4eb0a253376224844719b93b36017806c9d733ae457c4ecb82e61302764c16b03193b1e21589f49d8b117c4b04ec38b0e250a556c485091604dc5564ec188b6258275fc2ad12313af6152824a999b11b42c48ccc9d77011c7534eb9852612142458137156901c60388194955f12142458137155d3a66243848b00ea3a6275bc4cb0aa93ad62778194809301247534eb3809e0072758c04902c53abe15589089d5b01240b44eab8c0a3aa664981629d4f13240b44ea58a3e1302751c075016d042e07b846102153a8626b8cce9d3f08dc0774d99884e366274ecd4b09293a6e242848b026d3a6602680b69d2f328c0ca4e95803e30ea749c0251875128e25184a90a253a4603781949d1f0c441dc83949d1b02d46ce4e63805a398a745c4f30a512e065c08ba104562eca2a2c54506320e926e2c4791b893a2619c80330615252e1db894a8d4310a43504e8788560ee4248407d819601f400e4e5d88563972742c42b092d3a0e1de85350d8a16f4208841d092237a41c946c58d861b14337884f0726103c2484d1788c2345c6bc4e8180660ce41844e7f97d606d45b04e7d8032003c04f4c6d884e31b273dc25b180539e609781289cef0f5c24d4e75826a33e25f3cbe7036a2d72739c07b1b7939c607c869e9cdf352c2484d9199723642617cb5103722fca603c22517412d9660381ab035e06b45f78c2f1c4e2d92663c06700c200725eecbdf036e3042318c22d198e18c25e7cbcf035e06ac5ee4bf9802e038a5e7cbf9036e2f3a736c07b1caa0262089c03501c504260848431022539ae1cb842d092139a622e83c70921399e04e8b469ccb00e4731c0750135398603c809a9cbf00ec01f840a9cbb117c2484e5b988216e272cc44108860a0a72bc3a908a604b272ac0350072102a713c0371c4d394e0608b6a88a311441c04e5181fa04a2727c65305ed393607e80d09c9711e429385b89c930e841f64e47805a026a722c3b31c870d041cb4e419a520daa71fc5230b7138f60cc827c9c73141c71c4e3b811a11ac0874e398b1216aa71bc2bf0b9d1a8623182f10d4110e621c86b89c6b14342d54bd397a606ac0da8b5297a72f4c0d68b4a9c6700ec0af4e318a46074a717c42f1af138b619884249c57116c2014e29827a06ac0a74e27839a057a200c2f1080138963318cb29c4706641414e2181f211b40874e1f9662030458a4e1d87a612526c1c4611b05386e07c810e9c3314846254e178bea18f2668ccb919a1385623c8521070118ce201867d0c6608b2342c3c9011a1a12709c0b518ad365e6cb85ca9c0b119c7028c3c9c23087c10a85829c1f00dc04c4e0d80fe0072705c0b5075938261d083ee9c0f161c6734e058d1232e46c14e0385763682700c43f0935379e1ec856a9bbf0f241e789629b930bb422b4da18a96173a6ccc45b0921351e1458956997b0abc6894c4582e2007259fc5cb0b9e16642cb84cb0981258607d82ad0b1a250a4afc03702bd257627984c092b30afc2e54957855e0b7a4aac0a51bbe0e5a4a9c1a50505252e05280c69283029408b48ed91ca172a434c5070fb11f5615b82de8ca7194c305472785e2035434740ab81fe02ac093472581ee0462266c31d08490f361e684cd18ee11c44aa8d250fa91afe0528dae8d430ffc6d0836c8cdb118c62f8da107fd196603080f08ba317b451886690a9f379c08b44cd8a9e15ec266454f879a133423987d5026221a44ac854f1ad6254c657849b12aa02741ef808d05e2255c5b480a5060e2ce40048d988a9f153c06987d512b225742e88955011a0274266828f09ca1c922e8c3cd099a11cc24d83af0faa119c098886901ee31341eb895312ae174435f454f92ba25643ea854f12aa02740468b3f0faa13344ac80d50afa25022a7c3cd099a11cc24d813110d231341eb895312ae10a4052854e8ba313341e6813110d228c43348d1b0ba1153e18883cd08e6126c1d786a1073219b46b780ef00b60ca2266c4cd079a153c23787d512be11b4098886901ee1a9c6578d2d075e0f7c4aa895312ae02341a080a506220e546a3866a899b19641e6813110d2153c35383d712ae0294626857f05462de463d84cd00aa0c72392c95512b2254c178830516d119664ae895f1b921f522a7c95f079a1f5432c895908da04c443480f70a9e25842c3872501de034c3938d7b08062504339823b11da28c468d8cbd0b7d1c9e1e687d5026221a407b8413082231141528c688e4b0f3409888690faa03dc4af89590cb2153c4b0806b12a610a46bd894111da1c940c4824c8e4b0f3409888690faa03dc2c3820d042a252c640863f84ba18fc35d454f879a1f54098886901ee1c9439384e509be254c47284290b9235ec4a0854f199d37fe6c18c631af137f603580f09b83213c6bc495b80ea02621e6cdc109c60f32249c31307490f361e6857b0925236e03580ee892725744ad895f08be236c06987d5092613944a9848f0d12338665c8cf319c137ee219836a91b71f544ad895d12be117c1e68dfb12a6123c3448cf31bfa236c4aa4dfd88ea) (ReplayFast.packedGroup 6 0x33627e9c3bf191d3f4608d811d086e106a7e7c3cf1d093f361df8495191e1a1a7e5c0ef1f930b047738f19049d38be1df8a5a8b8728c468d85c10b8610dc77846958556190c32386951a36213c717841a9f8f05740e84b4b83722d2a05dc0bb09293f1634384949f87098c1274175843e05d27e0c5870b552cd60608b349f5316546884c8f8cd228c40528539823a046c20f8c8e895f0b047d48cca814f029c29c84ae9b930fdc6e44fbf9bca29727dec3d3092d27ce1df89f29f770f3c1e989f89f730e241c2834907dd3ede22f8cb281a308740684fb58d5201b278ac1471e293ece1a483a887ff116c1ff4fb18a1216aa7d7c05b01dd15160b981ee88330fd4243834907b2151420c4d3d890e34f2181c3030815312e243834907b2151462585191a1d3eb60528de29f5718346554fa982e607d24aacfa9077e25526f0c0a51bc13ea620f83989f4f0d241ea84929a1f13046398d0e9f4b10c42484fa38682153e052854e9cd717fc518866f0d0e39aa6ebc3b91bae3a1a18cc319084937fe2308dfe9b6b32646da801c9f4314d44084f9f8076038a71ec2911c793b7e01e8ede9f3b08341264c899912058a7cdc6410c293abe1538eae9f333c941474f978a663c961608f249eef0a9c155880a8437036410d4f7381be3dca128c1470286094210ac2151eed3aee0be8eba9f2b28c4676468d828e051413e465b8cb61a327c9c0d31a913e4618883b1064d3e3e0698d829f1b19c430181169f0711b42868f831f1734dc2d54d8b9b16097a7c4c04d00391a3e04682f10d1d086e081821a9f0f0c2c1c14f8580ce03740794f8388d602440874f8181f63bda1c9c33f0725129e23883e50939084e10984a702a11de607d87789eff320404386b90bea38827bec08b021d3dee21985a89eef0b047bb4f798a12169a7bbc28d1c793dd672a809a9ee70c043568e551cbe01026fdc50708da02341e5810f0be717cc2fb86610d7637ea6f8c3b11be13dc667e85c89d9b03c4076824f02e23b326ebcdd70d153dbe26085191edb0d2c0d285029ed7117c6bc4f698aa617227b3c2d5053a2ef27b2cd37021d2c7e58f81811741174605283410ba2043a5dfc2ab05822efa6e8c08d1ba238ea7b1c507108532961d98ca49ec307740ea45a1858a16827a8c3411ea131c61608c709ea702941a08f529ebf0fe42124f5d840624ca632c1bf18c93d6e35680ee9eb30b146274e3588d238d22bcc57909813d5e1ed849a9eab030462f4f53823a371c7a84c5f876e317a20ccc7308ad1056052834108d2120c07d82a70b12046c20a85fb083217527a8c3b707291afe1e283410d7d3d3e18983db0679327e1758c9e9e9b05ac59e4f4b9caa3cda059c3130165105624184149e1f141c2d24415868202941db8f0f022e10542ea85fa9e930b3c2e74f4783562faa7a2c5870b12273a7a1cf4313920aac4f44f43854e0ab45104f41806e057231fc63f19c93cfe22784249e7b00fc1864f3b8076057279cc0cd04413cde1848ee89e6b020c22b4f3389f2069a1b6c141028a07420bac147043a05d21b4c369085a0db2798c18f041a0982797c33706113cb6066824a8b43154c627452989f214a22b6c56d0b413cae0b8824e9e5316242c389ec9e4f12dc2944f25833207ca791c2b718410eae243831318f10d460cc81ee81670d441d580b300393c866308ce49e3f05540ec4f1d8a36130216ec2b705b931160fa8c4503e53c6e286808f06d53c66027806c9e2f14342d34f1582820912789c6ad01d53c4610181fd02653c3e1a080a5022e371c1ca4dfb8b5610bc6fd4f0d863231ea59ec2c104910c5e0a9818c8437086c0684059862e016259dcb3d036e2cea785c14702860932784c3f904420932548c04d005a01b236fca91151e109236ec6dd0dbe007232bc65706493c1e1678c6886a302b41a84f058e1e1c4400e4e9187b61272200c463080138e62348e389cef0adc6344c6d835a3a42149c29305bd0d1e22d8c6c85cf0b9c1a34c7581ee31d20a7c4711ced04e609c814e841f051c1074d9f884e116c6cf4e33848638ca118c20d04c2063c0eb823103a9381606a8e049e07161c15589429def097431e863b0c021b0477b42b3825e0aca1c9c3b906220e4a780cd7b086e339a77fc101024d3bf62c68e829df705246174ef988e231da77bc0fb1deb0ab4779c5bf1de3108408c427584ea115a777c3c50d412fee0d581b717f53856214869e9be712247764779855a37ca3bac3d91c291dce1d784e11c2a1dcc1d983c30ee91dce3bc83b90ee5385617482ed1c29352e22d8d4b1b313bb61fb82eb08493bae745852909ea1722774c46f081521ae045808d10d53b9e0b582c1049d3b7e204830a9acb137c26045ad899613ec26045a78b4e10bc2d648e7892a239c08d4ad98a8e15042604aaf82d60932554c03101dd1116222843b06760ce41c14aa78a061302314c629042508ce16a823315592a9611d80ee8467359455782d515b208f41198a7301d22aa40bf8aa48467122c16a8ad9046609340b581db047a3ae42428133026e2a940d58aa69dab00dc0ad4d6585aa3b5256cc48509163592557c2d5155d29f656481ab15b1108e56184231dbe29f20c9c4ef03253b960778ee383163b86018815a9dbf06ec57d4edd8892111c7114abd8676139a539cabd030605fc5394abd957a)) (q (ReplayFast.packedGroup 6 0x1f8c2f383cd029e25c404e83c5011a2dac1ef90888e57179c1e684e51e21179e09a85e68e5304c463b84711a4a25c2358c2cd1cad179e63b847112e2027469187e2894f129c6bf90871cea356c29885e70fb21f8c5e487e08bcf35fc04e85e710d6348c3958729187d179e6bf8d5b1cea37f4078813300b6179c4b58e91087a1ac22f3c20712de0edc2f3496b8a6225ac6c78974a10f421c253508984122612843c3cd1bfa3c42842c2090fc1363e842897692cb0aac08d4963876a141c2c38fc10a6a1074357411b8a6a34ac052811a894f33e44b38c7708e2258c2538d8f12c9129e25389631a4a1f5a21cc4390b5542162838b4490d702744358b46a10711c46054cb19cbe057a32bc42905e20ec41888656823303dc6c18cb1023142066318e3aa0ff0cec1f84e1985de0b8e23c8e1885630ac4171507d856e0b8a83dc23f02b141e62438424a0ef0f3c1a3507580ea30e2839c1170d0e104c2484307807a0c1a20cc4750831041e00c801b020e3722838c0f71af541be02f902d88c640b2836c46b0ba141ae2b1852a9e5f0dd4797506983523b8a833c26b1951419625b8582a0c706a404e4ff382e23fca830cdeb0d21170e15585c29d3b118407c808b1d3934ae30186c70bfe19bc05285351a55417e1ed8e010925106e36085fb0b1a106c676505d826a0b8a29cc66b0bf614e22fcc0f90bf1345e1548d1685f3131c17c86538ca604e26a0cd41026d416e18883bb07313c6e1a08f1a9b6f36dc6cc505988f2149c80c505788c21c5a6c2cd850b55252e2fb86bb0b4d179e0468b910bce252a82ac3bb1b5d414e23b8456a0a303dc781504f9a6e3602826ca310e49412e08686358bda32e468d86890b7e10446bc4255832a080c30d863504a9237623388dca0933d946594ddd80ce03ba2e8c0f7011a0edc2e84c5b9bba316a7c7c68919723e3a823cce50d5e1ae4518884f19da104c7b550459ff609f472c82390ade410e3088ff4a01b109419a80f0947f1324277900c8277324c1c58a3f095204ea693c2cb1a4d410623a82fd070140fe16980b5201540f606c80ec9d2f2f4c0e883cc8103020c27c8081034d01de03b809a837713b40dd806f1d2d40ee0a38145050940e643d82f1110140de1fc8220a06b3c441e6903383f2080448a40518666014418e5031828605140f8502f81e203b4017848518ee138c6ad843d1f6903fe07f8126a05b0f141788db29f2b104c7ca85ec9abb119c6ae4e9387823782720c131094106ee26281bb1d25311e0988efe8ccf11b40468fc10d7217d43338e40883b19a468d8c47083a16f27d8c46d1f6140ae1e384949977034c65d502981da03c401780e299af0abc708824a80fb0ae403e42318a0a08c203ec12f19ae01f40954ef78b1a03ec1568ef6a04f162413f501f8202407a812c13720473e3c0764dc18822370269fcd3f08aa3322810c54b1e9136ae6d584c0a03f0b1c62a4ff187ae3eca094c13102523fc2661ccc30b2e1722094c07d025140761678b3e8c7f162431f4db79fee1a1a34ac6430d2a150c68d84111b6d406e6148beb0362300a24bc4971dea1a1a80cc595052216e26ebc42b0622375a79bc46f0d5a3cda677ccef176918a610586270bae0122252c2b1034d054625284ad0c520542553c3f707f2112c2268aa680e313b4038501786c20c8417b5015866e0c12315cbb504b62e8a109c61b0c0e18ac10950138022002c036501183823b8a767c55b1d9d15662ac8ecea01f002c0cd815aa01b05a40028194a017173422a812c9caf02d472b4c9f993e0074031833c81fb03f40934fa389660882605c13518ed2e463348a3101ee3e8a28ac1b10a2908a65c8822b0452302a5c8cb91044a2e3a06bc0c901ad40265f58b970452303a803c5351fed4016235846d1495042e230810b19721a2424a48e781ee239a801c6b9109e366203ec0f101da0134017807ca00300c40ae4fff87f60fd40714ffd857a0b8a789c0df1e253646234808d1b2238827fdc2431e753fe61df806497d317dc0844b4b97d22d2a624c1010b3631244704c8582f632122fcc6870c7217e412e4ff78cd2346c6954c618d5e320260dcc6119010aee15d8b3e97e3306c0bf8bf09feb102c2c14be9836e06d45af4b4b96962fa27f9c4d509993f3622e83c9092936e61fa8db89f1b1ac41d58db987f2160a162c2c5167d34ae1cc8397083a36e220fc443024d0e6e1df8de10d0e3f347c6411b823a046c20f8421086a10dc1cd8d2b0b893e961df8fd31cd61a1c7d24ff1826204aa7f7cfbb13ee0f4450e4fed8852339a7f5c41119bd30fe09780f100d230fa7f4c4611af12d1604e8b449fcf03ec153811a9fa30aac7e84fe598ae3e9c0f581ed049d28ce51984e114b53f8e4728f708e331374472449781f6163438c84969fa3346c5188fd09f4b047408d84131f4937863348a311bc13f8611a85829cd717fc735866f081e0e627c6c495092e10b47c6406588be125202cc06500b13f7e1458fa89c57109c71540d1820603421ffc42707fd100621484009cdb0fd47364f0388be3c0a6d9c4291b651c9e21487269fbb10742e24fdb8696140a790c45f1e423daa7ecc2391faf15bc2c14ef581f6346c518858d1de93e362098f8c9f9b10c424a4f8d814a3e341cb4955814a0efc7e68495054a1a1c2e68a310cd214cc4aa4fd59c22) (ReplayFast.packedGroup 6 0x1b1e0528a951dd912d624686d71ab61d4c3788287077e12e425a87150d8e1c342aa85350dd60fbc5818eec8dd7139410386ea8de30ad409b46c789c21bf40078eed1dce0b047e486c70dd6344c37c805f0de2094c53b46c789c21bf4215848d1fbe1c443638f6b0d121d566798cb28ea70a1c1df86d71dda03c477382c11d9a0cec558471b81a63eba36bc28700361b5c3a983bf0e361a1c3348a311be61d5c7d687848e3736643a7857b00ca1d5236bc01b050e13843a3871b0dad1e166ad86f48e371184340868b1ade10ac1df85ef00be138c38d478388ea102a3c0c46101ee0efc0528e6b1bc241ca3bbc0d312d51dce069875d88da35242fb86bb19c91d2e7348de91be11d060528b7c8e7b300c0d78c288e470b4480546dd850e12e425a85570a6a15541f68c34877b02942c683c107790ee65aa8bd5035a2d3200dcc6307720a1c00c801500363bb46ad86f9016e04dc769401b856e31a412c800f097a006c00a86dd056e1384125806d154a0882380c12f1ff91b7612c82b7097212f41fb801b05d6006425a801518ba3bb46ad824b0aaa02dc1108eb90fc51b6e007801b00320054382857b1e091b1e36386e308da119c36e46c788be1b6a24bcf9301d90af615e8e78877b180c36385ff0cde14d41568fdd07310ee66318d5b07720b541438019002a04dc05b80a515123bb21dcc3b918c61c221dcc2871ab61d2c1fb82eb07721c442bd8705187a1a1c68d83bd0e1a125c62e8714892f0aa438f43bd89c63bb42be86eb15d6094c37843b99ab61d2c1dc8df30e010ee615382871ab61d2c24b8961077a0ee422d873c8e030a9c12c84bd00361c04776823304421d04557872304a634623a5c45f208e37cc38a82a90ce91b6e230845b0db50ee614383b90ee613843bb473d8f1615ec3cb471f8b1a14d42e047018f1a15ec3ce46dd8f2215ec3c446db801e006c00c80150dba15ec374443b8b2a10ea143ccd30db60a1c3ae83f705d631747768d5b0f0e08cc380873d20a238143c2857b0f0110ee24581011b910a1e38f82871a8e1d2a143c43b0f02318c3c18427050e1cf473886da8e5b062c800471f88760a1c25e8582850f0a1c3a58d5b0e0215f43c28cd31d8a37cc3c34287850e0abc66e8eec887715fc6ad8701087615ec3c2872d1a4910ee0078d4f09ca1c7c0ae82e91dda10ec53980e90815356e2458eec9a9f2ad47764d25856e12d4676cc6909cd1cb615b800f1c060b7c3c38ced0e9632f4144873d0e5a057c271871f02922b247764d23885235ea676cec519a71e0c631c4851dd9312e2268447084930fe2158d7296ab06d40d58b5494b723540528a5a961f043c06380f51ba5262615389ec930b11c424d423d8c82188201dc03b047a055a4c0c1e105bd25ee2768c6c92ef0dd404d497588be400c67249718bda38ea4b7c0b9161d25a618882f106823e44669839492cf19841b34951909e01924a3c68919723882439cf6b0822355a3f1c1a703e51cce23c8d3c8e6314d420e472b877a14d46db4329820a0ca467d87e50e5639d41e6472b8afa252416a828f09ca36ec4b488750af603dc70a897c86530ca408243d5816a3792194ce7508e61214194828f1e163bb42be8ee7155e0a6c26f8cbf190635c465483fb09ee16e2194c3d51cea0f3419482ab1dce2abc3e9820d0bcf16347c043d59cea3c441e64329865232dc3d043299cea0f341478dbb0412138c438410b885239c2082c10510e6042c1e68dbb1e21042e08288730e661cc403e41058bce2604082845b07fa30f4343810b12ee0e6c7e9853306520f341ea898912c2335c4a845c9843e092a1eac1050bce260461e8687021625dc7e9839b0a660a942e74329854e0aac61f8950821704142f38981187a1f8c22d810b12a225844c48553059e17242c28329079a0a9c2fc43298bce2604082810b12a2116c4b089890e661cc415d410b821604142f389810fc632f47028946821704142f38981187a1a1c1e685a113123f442e180a30a6631c478841058bce260408289711f9a1a2465c810b1c761f8a085c72b10e603dc3f1410592f61f8c082896f12a10416395887312f60ca44b387e30bce26042308cab01b6037c069847505fa1ccc3988105092a042c3438087146219a44ba83e307aa26144bb839b014a378c2998c3f9eb22622082c5e713021ccc39883af07a60efc64f898512ee0414625472b92f60ca44b387330e6230fc3954bc9a1023f324b7c5e71302118419489671956034c6b6896e8e57179c4c0897b0fc61184194896707ea1ccc398872b01a6037c06d896b12e20bf423a896f0d0e1a243348cb9021204346a78087017210d44ba83af07c60f544c289771d060e544c4830f18b925d66d88c9e92df179c4c084610652259c70e84e1130925ae0468fcd18c60422395c97b079a25ac151872a92d70ca44b380e111b63c42395c7e312f60ca44b38cab12e202740468b608653179c4c08fcf065204cc4b5872a8653179c4c0868b1ade0f3c21583f5065125ae2f389810fc611843458d6f079e10ac1fa87330e6204544b58137057626244b089511dce04cc194c05f065217bc187907912ed25ae07685e71f1e26024b2c0d31bfd238e2e188e290d735e42098cec8e5736ec4394729878225922f3c7e30e5221cc2f383cd0e5625dc8368971195e4222395c72b12ce)))) (q (q (ReplayFast.packedGroup 6 0x109c6bd458f8b1e12247eb8599042517662e3824a8b33115422084cb0d49165e1158bda89d3003403644d388c21a02256c13118ed12ae1138b9689531e7c09887c887ef11b42c282e599e616a212dc2031269084e2cb8599089a122438c8cc31aca25e2108c3fb206d05360a68f0b18c640741048f1109c6261a0a6c20302660ca427181bd18ea36ec0a641bd840604cc2719084832f0a8c66d829e82530b3409441519de2355a0a6c20910e1052e70b825c810b163415482d91a063704323404384d2092a014caf500862b5c1098029010a071427c813f8b6614aa042c4db029900a609f82230052065c04281bd0422052c30585dd02a1084e1118029032e02140de82110296182c2ee813f00862b5c09981c502a30fd45858b09098a156c27581510a262c041aa8363202a2c1a108c197158d06f60cb81b5158d065e0218ad715ea06f47724029805205e40bd8abb005205f40bd804315ae29d456e81bd1dc500a60148ad482a3156c27583650a2500a609f804315ae05440cb81dd099e0534544821102fe060453a8ae5005202e4549402987ea3a2411184c50052156c275860b0bba144c1b28ae284230774109419782ee010c56b814501de403c1fb83fb00623aca0a6c14507f20fdc0a6415180862b5c0ee80b9150d053627c84c0827f010c56b81df03c6093a09ec2a5049d010e021823515e902160128023152d010e56d813d008606b4037822315362d543028c9307163ad455080851532050c269895d1da22a7a09ec043004a06b40378223019204f475a8acd0c3504f609e8043027e0544573825b029a2b7c0f68a8e829b05340bc8aca829b06b4111814d159505460a8813d808604fc12d81ad00de088c1fc83f716aa1814649838b027a050c0ca84e91d9504f603781ad1d6a06542548c8515a62b4405c81ed1519010e111819700862a5c06482e5156e04f42ec8211095a12ac636862d19090b96021813f04b62b040f3821381722a2a021c13f04b6010c7ce823f042504f6309861d010b32142548c6c8087065c0d6806f1d6a186c2eb8043159e05ec0b2404380de06b475a861f0a6604fc12d8a7902aa133c0a0806f031e04f4043844f08960fe41fb83f507f61304553851f03960c3454e8aed15de008c06482e50bb6010c042801c94f3061c0d6813303063b8c11f8a7884272bb40f48af082a304fc12d8adf03d22b9a09fc13f02a2065e55d823f15b9054609f81ad00de088c012815101922a6a0a8c1510426065a09fc1ad00de088c5b38b57027d2d9e11181ad00de2d9c3028b55153a08fc54b4b67871606425abc5d90c3a06425aac02502fe052a567cacf047e2ada365c6cb0c3502160f38084969f08fc3964b4987ea0fec7cf4b3f86aa391a59bc5671c912c0e163828495c3011c0b1495d87f20fdc4ae4ac5806a3ffa558c5b31b7108ee1fa83fb005e08ec0714aa5805a0fdc1fd80751f11012626480491f3614f254aca95036a06e40d68bd6952b2a545a781ab16ad2a560d781b716912a260da81b9158928b61e783d3145929de2148d3094e7034c2004a2b87960f4c515496393f60bc450c42779f720fc213ac27704e91a56155869491cf0b2c62447e387923642390c02b0e411e76231865685f300ac17c47978eea14fa3c6c4c3202d145626285148f170fec7844751898e1d42038c1af00e11e26279906a8f0f118480247758eea003a053c537014d12be81884ae8f0b40c4622477f87823eb23abc4731c7d1d4e2378f4a8ea300ac17d42bf857e173e2e78553001e094459f443388d61d4421a84331f1638ea3a8c46b011a0dac6e88661086e1adc2d5474981ee3df23a3cc410e8305cc127473f805a256a397c02d192d1c862638e4f02711bfe2628c3a8de308d413580cf190513f683384fc860711d418146ef87d63be41f740a189f20282374c4c51d291b761df8e9c85ff0e1c1f782ff07111b2e2eb81628ba30c7c18e443b88c2239a1cdc553207d0a1e2138ce6848717b46ae411b88e616541488e3e8037090c205401988ee10ea007cc63001d00561e0811a801f0e6c0078df30f29003e1cd85d10eca1b8c6ad870900361d44143800f003200544ab82890e5e02dc04c80a501162ce2363ccb91ab91b161e08d2a8ba30e6c6ad87090556006c3a882c11dda3b9c1198ae10e42094c39f44b988d2258a25acff71f890e6e25a801b050e006400a8d5b016e1b2c36284b90a6617441cd86f48ba314cc14383bf0ba2372c1528fa50dfe1c447218de91ff117462998287077e0e6c37f87110e2a161c20e44b989721c443bf845d0ba21ba225cc6c50d8e12e437f86f51e4a39f4377852f0a1a023c59b46c5877e029437f86f50e22335422e87150b0e10742998f250dde3c6c33086b71c69107622e83410d8a10742de868708221242365c6dd002a006405b848d00360a1c36584e107d11b6e34985e9018d1b2e174857b077e138436580a516f62dc436d87490e9e0bc43a346db891a351c09b46cb8b460ba400780190dfe1b6c37e82f101362d9c36546dd850e1b743a0848d07da005400c80b70de20a1a3a0c0a50e1a082437c46dd891a0fb400a8019016e0a1c1df801b0dba1d0437a46dd891a0fb400a8019016e0a1c1df82b50de2029438686dd0e291bc61df8b7c8dd7350477f46d785120b7a25acd5b096a005400c80b7050e) (q (ReplayFast.packedGroup 6 0x4092576c9c70412277a480c9df056e093c0b5820712011d3e3448cb9204516168108a0100fa278c574858511221d366dd82031201148637885930a41161657482d50e9e1d3423080f720a20aac4f089430b0a148629086f10afa34441a585410a06067414d4ae9938e2b8e15b907d04960b7c2b780831fc128065008ae315d22bae1608ee71a26361c7eb901f20692ba65718d1500fa2b8c5748e8d001e367408082c100fa3c2c127824b02e607ac0ee821d043e2a5c56a8aeb0546332a575c09703ae09b47b684c095d33a340078d9d02020b042ca903b0a4216541608fa9049e092c13486f103d63f6a571c48d15bf04dc56eccdb058203b4796902895ab14642604ad3812e3c7a567c3bf15930194563c68914ab33cc7db4a47886a3df2522cd130496290e10e8137205128d609b8bbc875b0eb400749d5877e28d47f28a5492a3254435c48b78d123fa2413cf7d086e3ec23bec37503b11dee05a81f28ea3407c4be42bb8116042203ec751057622dc3be877b00f90aee5228a430576291c56389d51a9a209a563c751140323cc66b47518ea2280215dc75114021df43bd82ba948b1d445008921856e41723a8c751041229123a8c4e30406248200dc751190e006a3a8ce5f02b903ae09880ea8ca7194c3a84ac397a6074409945db87863a121dcc3b9179d12ae2558c0e8773176c11383b891df23bc60141ef927e07ba2cbc59717c6060c59045978302165a560cb9d03562e8a4c9cf471805253617582ed074a003a231c46314ed25264c789910f3a263249fc54d001e2b62479d07d01061f52477c1ad16c121de43b88ef035a2d7a477cc0110ef06e40d78b5287732b740d583b890cf0fd482947d18b662a52378c4d7197d1b26041907c852b3ffc212428b802600240714107820e03b2095cdeb0255020e1458297052a056404141b5835606d45ac45db97f62f440d78be087732b740d78b86845308a42ed8b888107020c145c2db18d1020e145829501060ee43de88ef1cea04bc48188530af6381448043b981060a2c14b8295077224fc3f38e75025e265443b846101ee022c0878cb90d1215ec61e8992877304bc73a808305160a5c0fc87d3129e219c702857b1299020e6cd8297052a020c1dc894903f223ea1dcc08315c6366c14b86c9026603e473a893707721184100810f127632e4344868109c22472364c1f9025e39d40418ae31b360a5c4c188751c0a35a22cbc17f164d0ee60458132820f18341254083820e0a542cb86c9052a041c2cb829705b6020c3788ad30f7603e42c682ad077202742908adb17da23cc0d78d8b0ef1165e14a829705b6041c04181f90de10ee616d8ac315820a2c14b8b4d0772165c57846f197de0ab43784083820e0a5c14a85a301060ca43e889451a9a1bc60978864810716cc378808295473bd42f646f1841a2b3a041c295052e0a2c57785af0b6a041c16d8bdd01060ab40bf86c9825e2142041c6c90456020c0db8aec8d9306dc57d41078516041c3068ace8b6f002c5fc45b196a206b45ec45978b6e16c4040442388462f8c0c080e9164d108e0bf818301d22c82083c2db052e041c5518ad5025e15ec4364107958e16cc2d785b505b60a2c14b8295020e108c60b422b84222b7a083c5970b662b1c11582ad0116041a2cbc5b3158e08ac156848b0b2e022c3cf422b967630bc1158aee8b2f16cc77d41078b5e16d4097828b020e0a5456786c904221bc404784571ac61eac1a58cbe8847165c1dc842304222baa563c295052e0a2c2da85af15d22bf4099817f03062b1c5648d3516412bf614a8297051616d42d785b315d22bf4112822b03562b7403c8099001a320c5c74afd852a0a5c14585b50b5e16cc5748ac717122fcc5648227035e2f745ec8aeb8de23cd2574cbe304522ba45758c8300f6003404c4af1836a06e45f64aef983a06dc5f14aed835630122cbcaed0b2e2e32576c225044e2e12573c18702b1055e018815695cb394c5974ae39b360a5c3f282db18d207e43e74adf8de2115a56ecb8b036e2e0a56dc54d1bcd2b3e16d824a9547163424082db07e60a2c14a8acf01aa119c07c87170bda177c19f824b042216d42d7860d0de22a8c22b4acf825e0b6c14b8acf15aa1e8410081f90f66138c3cf4ad58b1a0ab45cc8f81044e305a567c0e901a639d416d82970ba62b543ef82ad15fe2bf459685b50b5e16cc71980c11ce62b3a56ace75025e1ec2569c1f9040223da568c0c5017a2cd2567cb63036e2d32566cc2f036e06d45b644cd802613322a8c5511eb108e656782390c1a2b3211cc239159f2eb45d38225044e2e747fd8b7e959b2eb45ce822b16fd248e1e983c912452b2e5cf8bb1044a2ea211ccc83001a08e255dcc1317ca2aec115860d17252aee6098be5044a303255bc0f90c7d2a8610985ca953f149c23c8fb892b3084c4ac4a9d8796141c53a40f3998e03ca36dc6db1b312a6e68d884f10e52a667f9824c952f0b346f64a9388da3382547c13101d92a3606a8d5d1517319c200423984720572544c0bf018a2c52543c3a107d529e623a8d3c91db003c476855494eb10d421b8d8506d525767318b2a8e3303e46fd464781f211b47b28c808c5718ac5d3462d984239ec607461d8bda104c82645db97c6089c5ef45d988563c822c7cffb2085084e2448f0b1dda163c2ec82128b33) (ReplayFast.packedGroup 6 0x2f445ec80f90b1a0aa468b8e1b15e2175412f808909e209525eccdbb0406241a5e8c14b187a2e9e3448cf31b01052e1fe8bd113ce03e42c682a9059a2e9c1258a4b041a052c71d4bd188ce0b346dd824b041a2df407c82a90c7d2df6101890284632bac21d85cf07fa08c453789ef01f22df45298ba789163bb47858bd1059a0374125824f01de08640b980691d1200b45d342318876173c2458eed1e16119c5e882cd1b760374125824f01de08640b9802d00d200cc5d38bcf084e3dac34386890c7232e46798bd901f216243f18af10b5608c44b94bd9840624225e7c203126d2e9e24583d51fe62b5421e844b07112bae1fe8a8b9a2a0b0c5c248f9840623e2116c46701aa3c042148d810d721ad42fa867b0c5e0424202822d045e022c04682530e41296e2c38fec932f035447bca8b02111b1e33e808717d11af61548b888bf315c42428eed1e16369c2d182c11dce093c1258173043a139c2608e2d0676069422780ef18aa332c71981130fa20ca221dc43b0bf2369c23984850412173c16a8cb70afa1b1c47b8bd5054a265c30e8895179e163435e8e70932f22144cb858d1f0208345578ba691ef15c47768f0b05823b9c81a874720311b1e46a89bd01ee35742f68a310d3e104c214811714760f6c52d45f9841210ec2e7857d0bf22bac47b8aeb05aa1b1c61e868919722bbc5e74aeb94da235470289bc8bf315f45ec8aeb17ba30f41668dbb0bf2080c4824bdd93ca26d45edc0f90b1a0aa46ae8cb50bd92bae1fe82d515d52f662338a6d137a30f406a868919721c5c08489ed0116407c4c34bd7987a1a2465c8aee979f119c44a8bcf11091b1e16a88cd13ca3d0c4da80f70d8e106a47bc2d517ae30f4343868919720b047738bd911c638147e8853311ee028c0fb8f9897b3221442f8d5d01ea31540fb887097af23344da80f70556357465c8ee70c8a35544994b2d859a36ec1258b2d126d2f56125824f042205ac0b98e2d09cd2f467858eed173d1af620886bd0bd92f3e06a8716973f0b34125824f042e2c560b890608f37081442e4799a07221f221dc20908762e7c2e789eb14e20aa45d4860193d629c42c68dbb11a63e041068aae887708242e78b9f08762f3c3008bb10552080c63a80f908ce217c31ecaaf041a18fa300cbcf0f321e6c101893b02522abc46a820d054e409c31e85f50c022c547104bcf93da080c4828dbb18ea2252593cb270d512ec62428f0b1dda04a25cfcb9f04123b9c5d4c20312712e8e6a88244973f10ec2e78209173e1bb47738c7517452e9e10188f69747080c42f4b9f99b626f437688d501ee18746ae82a50be218bc1258ee7041a24ec129822c9733025c6f64b8d816a3eca391c0d5152510ee2e783fd1faa2e3410489eb14d610ec39188d2971b0ff47ea846704123ca42d486b9109e30f423383fd1faa082479485a90d5e279453682a91dea1c8c5c64b9382020b1c7114b8f9bd636725c6c67511992e2e16685f89713119c7f58e06970f38942014b859fae092a5c1c21319912dfe0518a311fcd1a3e214868e96fb0f240468d4a85af308416b8c1496f703746ee4b6787ae3632168c2d1049d2d8e165810105092d66016901301352d5e0e98f4103ad2d562448f0b1dda35f25a9ce2d1fe5187607b8d5d0c3a1a7a5a6c553001e33f259dd029019a348259ac0d50eb908b606a822c965b0834129822c964f113c0934aff9106265457ec0f708ce04347ca8d5e8b9f0b3c2e740b1815602c400e4afb8b46046c1944aa385961baa54cc1990799295e1a785029403142c08245f38d7e371c3bc41118be604424d9caa31c4125c677a897092fb03dc07c88908867141c1e584328f2f0ef43bc47758b0e1d862368fb11a6e3df2341c4210d051b761568f228957305464184aa8b0b3bd43438fbd082610446a1454985a2365a290c58515c6152429086dd04b21c8e166848b1b76093c125860d099e3f5c07784e7046a0cd457a84248dbb330436e84611b7615f4391820914cd1c8e042820913651b7650b8dbb040e2442290c54915c6161403e85210f2e1b747838f108dbb1c8c3cb8a0107aa0b3431a86dc8e4709643ba46dd92fa1b7452b45218a9201f4292852105a2094466483d50a961154109800f0e4632b454b824f012e05547b045218b0a14842a48761059a280431a8dbb1263080c498463581f2118415486350bf2043c06184948ec3161403e825915c61dd2290c07d0b0a152457184610a4228645768689092a0efc1ea8a0a8a431d843af82590a4104ae728812a90d7118470e4797879a0f5436e8a0a8a9301f42c28ae30f2e152457e807d0b0a2b8c3cb8a9908c221ac57749b39366094c4964a998a92285c50c89d588c22bea3cbc07d0b0a2b8c67d89d48a9327542448f0b1dda1e5c66184e11afa15246dc8fd7153110ee07c8461054e21ac08780c3017210ea435c5ed197228c4344886a93ab123457f813701f2118407680d3021a32e434484951c3a134c4ea4b1581723f9a57fc48d026e03e4230825901da034c3ba8aff021a2c2e2fb86bb19011dd678587750a412bfe5348d4d11912bf623088c9118e2bee1e98c1b0929041e15b81068bf3163415485f895e303e47be4aed99e63202500c58d0b1229a2480c3bf092116162c2880315c63b9c3e3820310251616500858512022bb2577c48d022a))) (q (q (ReplayFast.packedGroup 6 0x320a31fcb7d01f20aa4101893508da18fa3a6c25318251cde3ae82270c7d116622c8521179203e43a64735974e3f322c5c0890b161c9678586bd9d1a003c35e471584123d7235ec2c30496087412783f5091636740808e8d152e1a947f985c580d203ba1fbc101058e0fda2c5c45908c2162c29044599b760b46101892a851f022416884590af633041478a6313c6146e07c8bc888b3116428d85c50d7a03e45e482030e2a36ec49347159b7624f43ae8f2101a610ac655891c8d7b0b4422c851b040636ec484461d9f9a2f243448437886e0b922e2c4590a3636ec5e7451b8afe084c6f982d30b9a0944684445985a2022422c828f14c629a44f1808d0792251c03244598112146c22c8521011a11847e686891972386c08789e1153a277a28dc08908b2082452f42d1811218742bd82d087ef40ec6f642d18112187435e85c505a2367438a83f50202122c1618eed04a2361c127821f09aa1b1c5298e8d07ea13543638425061e028c52083bf03fa0fdc4b9843f0882130428d81a103d6140a38dc4d50d8d1c5616883f50202122c1618eed04a2358c2b986c70412294235ec61d05a20fd4080848b0f2a1e4c1618d9d1b0e093c10f84d50d8e1af452646c787ea11d46398daa85a3238416a8aa303d60b4235ec0a30f261e5430e8e8d0d4a296435e8a3911b62f3a35ec341076e02346d7866b0ce232e42f481090e36031a352c0db01be37aa1fbc461092a1a1c344866907ee0e52192c3b3064a39121fbc3f5067e0fdc22b463388ea1a9230eca8b1a4e07f43a845c588d6162e04683c912d63f3416180d30d121a4c65c85e909ef3ebc587447f811a2a746fd443b8552318431c8f9d204d0e461548387983621cc57686c0868f0fd464643259bd2125217ac77319550bce27b852a851f1484531423388520ec44b440e588fe37da053c2f10649022621d808904660d1c05380e5055618740728caf090a0a3c6b58da707be3c2c08d84d70ace15a44a48afd01a603bc028842504221e2c55381db04950a3e07284e318ea23e2072ccaf0902119c1f980e501aa0e1c6b58da707be046c14780f90b1a0aa438b8e710bda103c20884290cd2346c2ef88ab115a3d441c885c48237369c2b484731e160f7c00786f10b2616e427185a3195e046c66c8269065202740ac8a94851f223c12a888c81cb32bc1fe887d011a0e1c6b58da710f61e641d783df085219b443f40a7868e08cc044843b08ce0a3c07b82ab0d7a18cc363896111c630f44a186870d12162c5188fd118d61c9407380e51c0a1cdc39a84e1131a0ffc53b82f505de0bcc4c780a705c62642363c28f0556187416a8d6715fd18ce233863320a2258470289988d7b02241a383fd05aa1b1a319c2ab0c3a31d44db428f85aa33a414786bd0ae2135c27084e30e2a3c2c240846707e6220c4498709115e18cc06a80f90b1a1bc46b08d7108520834201824b049a19cc0f481db0bbe0cfc28146bd8d7a343461e868914aa221a35ec88311261af4467471588ce2174429885101f2163415480d520951b1e5218cd88c67119c44188af01aa094c2148632868f08cc044843b19b60d1c65784e10afa0e1c2718c750406119c48389251236023453b8c671c350e1e65784e109c60e1c43088bd20de22ca1c3c4671b021ae433d820310b229dc42b434799b610ec271857d068e080c1198467070e241c4b08934870f31d41194347840610ec044823309c60d1c430867510b90d1e16a82a509c204dc7664233811210ec2e7834704660e1c65784e109c6218c07c86c7054e18744d688fb20de26c2363c889117e2a3445a438785aa1b1c07b84e1070d1b1e1a388991112234433ec0f901aa109c6af42338afa173c21d8089068e1b1c65784e10e2a138c4318afd01a603bc02d8233147a40b45294233995e13841a3871509c6218c57e80d301de016c1198eed1e163a8407b84830aae162446b867d082a38ec51985ed07be0d3c5bf8da28cfb119c1f982f114ee36cc339867d0bbe17dc1ac810e91af080c49348639212274483789da8e2b138c389c20310c51b1e2e7843b0d8e1c4c16a8bd68e27138c5e746c78b9e10ec044834708ce226446b8cf111a10d1e47a857d0b2a168c1a38caf1b4e11cc08d809d0652138c2b481590b722a54021c26500850d1e47a857d05aa13841a380f7070f0e1c2138d671abd0e1e4dc8e1514710d1e46888f50afa1c4c38a88890de2035428b88f708f20d1c1a583af070e1b1c71548f781aa22fc6f784e1116923d61fe8fd48d0b0b045c2428f87fa0b5456f40b181460ea2044c43b0162022212ac08d11ed02c6058857d0463122c16684e10496093c6418211045b3fcc05a8c42829724fc1768e0b001d02c62be81010b2a0b54163901f1d1a40ec00786f109c6145c2a081a5051e05647ed809d152902260448131016234047b340b182622a3c1208bbc811310ec2e78aeb011202c40a5822d187a2e2c6868998845b109c23389bf13de035407c86850e2e294c65c83d50d12240452e414b884e3dac3448a55084e3dac3448cf31a1a119c672899a816302c453789e717b626da058c0b102960aa45c482031b7623d20a5c0b1132a326c11640b188ce26e44f480d50e2e17c43178b2c8157122c05580b1164e0072044c2310902088c575843b08ce0fcc0a58427187a1a1c34486391972) (ReplayFast.packedGroup 6 0x9fe6308d1b0c72006c240846d0b1203e413f85bf0b82097c106841709de09342ef817100e60a3c0ca88a50c3e1c6438f82e682230b0436b82c100361bb44538ee7049e05c4342846d00361bdc37c839118f622741ce808d01a60a3c452850707962a7408842c58e6e092c10682c48e6f03e423682db0e6e30521c8cc7b07ea1214125824f043e135402b83908ea30234486474d85820a440cc8e3d043e31045ab474b81b2085c72647498e7e01d4707818c8e6b027423a8e6c8e270f7c6d343e587ca369a183cc311bea2daa075cdad060e03aa20fcad5070102c619f80b0883b107c256405980b241821d9c3b308391c3601c89768a7b132429e40ab8dda02aa0ddc1b103751c2e1db8b90810b0bac04247058b362d8a050c1c501411c0e010878c8ccf2b8c409465380723cba31fc355168918f63468db481672534059463188561d2a20dc2ad0835180623687488b1f387c05e896e8a2f11bc0ec81d3097b01e47ba440998e62b647b743b1871e01221d6c0b916310d3606d80d0863300cc077423187c6052c8204205890e0c620a5c34d19560bf41f180db193d02261a083b0810b12f40a5404185d60bb41d6401b811208c40428485008232bc10283f508de1a9c2bf8d2d07be138c5a9824d003631ec26b828f049e014426680090022320c04d826f04c6165c561420589c610241028c750a2d14fe6b887568a2f32bc03e906d0a2e369c1ef82031251145e101892e887715f408d440989c64084498420589c6080c42d4041810a08142b9857b0462010407b820908120aac63a843b17523c2c2428eed203a15ec300443b8afe26ec63d84851dda3c2c1608ee7049e092c49c817302e208341298391073a293c069846b0c61102678584851dda40742bd857f008203dc53889bd08da10244f682a70c7a080c49d440998f60b04773824f049624ec0b8820d04a60e740698630873b11bc77480ef0d5a0cbc0364391890a0c02020c209008215ec4694041841215fc386870b0ae6407446a8d810d7217d463d846f07ea121402080d31dd203bc35686a9065e3f24036889502d610ea020c46d0b461c34385875d0212043444a808701ea3b9c2c7804086031b1c1818c98858b11b455b404187ea0b04125824f043a05cc0b884c118e6115c1a9834f003a3fcc06f86ad06020102102c085090a02241028da708e615f410482c50ae23bb47858203125a2abc2728d6509be08446418ca9084a164c266839d08ad0b4630680ee858b15f42fc4205811208141048a64840b02240428231040a0b1410489df0b9e1c5453342c5890a3bb478582c5041231d453342058412231a08cc1e71fe1021608c857b02320814118808905a20e44168852106aa11842be88810e0a1c0c20488cb09c61bc4270885b0a2e0c141298c1d1832021460a836511220a4404e8b5a85a3138c16844098e061c1429f4205823208c4044820484b729fc4bc42058af6096c102839181ee21ea164c0a31f2d081612d88c7040a216c773897d10f5096e52f88c519f6298c155863f13ba16347c0820d040a2abc49541198462022416a81370592102412d86530722199c07680d301ee118416a8bc915de17b465c8a310d1212546bc83bf0826046408b82ab01463efc529466781ee0b5457785ed197228c43448f6b00ca104c05f8116872308c4164839109c6080c430439184620224164840904b6199c32982d5026e03b407880df09c61c4c1c8820310a613847e4465385aa04dc329466784b60b5409b85211a3a25aa329ccd51ecd096e32990210cce138c12d466789c631d45e7465389c6080c42e440985aa04dc204888908120b5409b8b551aea148446488cb0792199c286887b10da08544be440985aa04dc20486531aea2982329d0211aea1cd2204cd7511890b26118808905921d3416a8137081203dc43d8f6715662ad407680f1201a037c7e4440985aa04dc5de82a3035221fc5598ab501da03c480680d301be1024354872d00da25ac5e08ba102ee194a3a6c2c904620b5409b874d1ece1d443cd8bbf14dd1e6e63a820914d91d4610488cc8e9b022411882c90f361d4416a8851053a08244f2874d13691d4616a8137118a03b459d8750859308c404482c905aa04dc443888981ee35d443d48878afe21fe46484610a4211fc46342c9811208c4164857f0ea22312164c23105aa04dc044857f01da0b2453080d30eba277243dcbc90a41218e00784871dd90ec61d88dae90b33ce4557430381be0c0a42bc4751fb63a94658474d854e3c1c167874d126521466f98f0b10a11e6e4668f070f3521466848f588f33360c08c8cb9082622da3a8ca610e6b31d4531463f9dce18fa38acef518c118fe102892a84632ec411840ab826211bc7898c7d09ee0fd42458c631e1603b40788c7b01b602ac1998ff300a23e8c126458b87be02d47008da289ef0384547428f88de126c1ef8d2d09ae0c7463d42318112162c147857b046111667858458846308c42308521011a0f247e686890d2632e42f4896b01a60b3427b463581b6037c22cc2cd162a093a118c57d1b7608c438a428f8b160a3c044863f08b22f642c682cd0c69116622c87510e6a0e441668dbb049e092c0b88c830c1a36040068c4301de1ae405a806d109e32ac7fc89d28ea315fc22c463f8b160a3c1668dbb0496083431f422d845a)) (q (ReplayFast.packedGroup 6 0x22c085809d16c1042e00d88a708de0fd424281a9195e2294284876101ea0bcc6144099933e0bc44ce4073807601cc1218099003623cc510409994de006c510803b0216293404c8ae28217042c300409994de00ec30085f70d76022c23687950f260c0c04c820114d902660d484d701322be45b088d90e6902660d4815f054231cc147809900f229f439a428f96a206dc2d34231860608c2121c243026a3be40d4808b1ccd090e00d824309c607e448c424384022892085c50d1295041e0458b6080e7006c03988d10e022882039c92100362ec4454403b80e6042c121828f1306251401d894f020e0ab416282b191e6041201dc8f3020a0ac407b8ae30076255a173c487060100ee773813320f600ec2cb8d810d7217d471d896d052f0c0c6558fc8851f090c085807305ce0a5c15b824b041a3bdc15b824f02e205ac47980f713ce092c5c2860d19063604077800d0d7201b42fa8cab051d0a5e3ea8297056e093c0b58171049629bc4f4875d170a034c64180ef0c8e0034046806d05ea2932173c2e704850a3e71d89d68487042c039801b079a269451083f3142a0a3c4e480f704850a3e147801b0eca1d8c160824f02e63b9c3a643f38af60a3a1f2c3f314290c6638a89c8851f006c50f8a2108da360435c85f501ee347c08a8136821701cc14788f30b460ca4239848501ee006c18c8da71e163bb42bd85710a3a042c4c582ad1dea179c2f6820d1c762abc126899f099e0f941f084e6821711cc00d85030216129c21185ed0be228c43348ef50cee1dfc4e389c308c6103c7ab84fc821703dc00d83e107ae042c30f8d5d1c2a17b477a89c08c3f271c3cb8a0a8217006c4e58a17021627e228ec29120322bd46b18c408a07006c65787130846103c2f6906d1dea270a27ec0f7003627c44b889c0894f03dc00d89cb12e22812207c0f7003627144b889fe872341b448742439dea090a18cc0f7003626ac6d3857b075e286c6ae869f0bda104c2078429146219a46e789fd07b6284a147c073051e0af647482b717090a3e00d83cd057a26ac00d89a9051e11b407b8391134e0e7423f89a1133e0f5c1a48fe508e226741e884a7131626cc34c808701a63e1c18c8382894f267439c873b05823b9c125824f0a3a23c21c8c01b135232bc342899f131602344d9428f803631ec38a898b0722267c281906d051e0c6c4d0439180361ce439d8390857b006c1e682bd09fa006c08c8a1901aa129c51180f70c3e3572253c01b195e1384503825513f5046607b801b08de129c5118119140e38ec30fc5ed1dea27347738207122d046627889cd055a179c00a820d1422092c12681e90231129e253849a89fb03dc00d846d09fa32bc27083f31b021abc35c8ef50bea043406980ef1e6e1a144e344fd89fa187c23680f70a2a0fcc23f807c8c3f121477680f7003614541ce83f314160f5c7f289f507a2187c14e89c7182a0ab434c82270bcd187e4fa8f0b05823b9c125824f1222147610f817300be3a945978dbf1f91145600d83f3142d13f627e850308da006c38a89cb08fe270a281cc7b08de0fd42368f0b090a3bb407b85030a2a3c3418d85731b0231cc26086b9069e17d422b810d1932034c7ad451588da006c507847f13fd140e07b801b20da0e7450244fd89e2161c2368f0b090a3bb407b801b0e2a272c1ce89c51e1a341c237810f010e2d9c2b98ea489e312147768f0b0721129e00d8caf07be281c8368a10884703dc71d8d5d00f9099e133826b04950af6242801b144e11b42118db9144a358c23f82bd14120a744e7814f189a1d7426680d309550af6236801b0ee21dbc23f8a09057a286c1c8c2c107210af607b801b20e21c8c69184130579108e07b801b195e138450489fd20da284c69183df0d4e286a1f9d04f1ab90e76362853512821dfc210866f0d86370a15ec5fb13fa045c4a080a318ae284a159c53306a109fe6dd8912807704cc01d842284c30fd438d418f96c2044605c8b7880e7044413f8073031e1c04437418f852e2bd457c87010e0e220c384857b084a358c46285711ae203546208e4b172e30a445c8c6f18460bc41b088af0662309a039c11104fe006c1e689a50ec6228c3b28a21090215ec50a83f308ce035480f89c901f21634166824b049e08340b987170bda17c431c85df031e18bc33b826100e613c40ca86210bba092c10685a30ae21834202822f0e8e2e541ad8514831f122c108820d13921d943b186390bbe098419f818f197e16cc2d785b509fa140a13fc5a30036121419484731b4e39d465b88790df222a437b857b1142119c06a827f1116163438b85ed1a3639c420884290b7e226c1528d6b17a909fe148901915ea14746b18cbe8223006c08883cd04fe21bc15982a105c109fe088810500360f344748c0b026a110c25382bd10ca21d452d886c8223044413f839d0e02220c4678893056e093c0b581710c3e2cd4462461f9126187c23a88b9011a191a30fc8930eba191c069808d01de22e43568cab00d90e7600d8a1f134a1d8c451876513920a741ce8b3514290e76166824f02e6092c6dd85731906191c260800d010e06747e3427f822209fc173c28912ad09fe160801b0ec6228c35e8b8482230444490801b1762222c43c88a704fe2cd4450427f803622a463d801b111609fc152824f049605ac0b8860d0739) (ReplayFast.packedGroup 6 0xe340d18b790aae062c2788567009e0122278c02d1db5129e1b0872089330f24516448383ba2fda0b2cebb17ee02f40b2447f81860cec61344239856101460144038aca3922170c1e518550a9e5f58139054705fc60a429b8222068e018804d0845064e265818b09cd05960ee8b78823314b427c8992816f046405b82a3184e05940c98b610346398c5bc8bbd05360f7441980a50f620b1c17086ea85370fa47468957026d068e0c98b61165602f45bc8075013600d407741938546309c0608b2b067602dc41481650546309c15385690805059605b884304121f5440a40b782ca02745b0819300b6046415180b9184e2ef45bc8499009a0a6c1f383df095a03a405b8f37034623bc3ed87d90fae08cc3ee429b8536168c1948201069b023c4154165832604641518c27069a0f9c1ef816516c2398c0168b79188e2ef418480e918461d4c1f280a5104a20c4178881c82cb0a8c613834d07ce06a40c98119010e02e45bc804d0332300c0eb81d100de15940188c2b00da3ad40bb81850c362fdc2eb8164869b0a8c61381930676064c23f8b61005a2ef418480e9026a308c3a9834d041220ac41082f1107911fe0c98119010e02e45bc804d033207440188423831601b20c9cb2b0326027420dc0c116c1064e595840f16c2064c20d83e707d5106e595840f16c2064c08c8af515f20a8c05e8c27177a2de41ed849900ea026c0cc8009006e02dc0e98101203e32320c9c193082302f45bc419383260fac1ef811900ea026c00486ed016d064e1f581a90232096405e8b7900ea3994543809b184630ac01b8beb030204e4302838b0332064c601440f81822caa201c087185207641b28402880b07945bc4403990e308a024cc2b17ee13ac02443f3863e0fa218cc0bf017a309c595806b07e1046608c831902622ef218cc11906322ef409282df05ae205218cc6e10dc604645bc80bd01722cac5b0802d013601dc00b8a9685a33e8440d411982320c6457a8af91ac6109427083f3063a3fcc35482d104990fce1ef83eb8546309a18cc1190faa205441484e309c230543e4881f04a61fcc2bf831910750a8e06180bf018a0a8a1f2c7ab0f520bc43d7435f82722faa147c82f05e2208a08cc11915ea2be414784731b4e3c2c776857d0ae2358c71684e71aca35c41f28aaf069e0d6e6548456855b3ddc3fd82ad10350a3e1478119105220542be87f30af63054129883b0f92139418c881e86af029440842a78fbe20a404e808f16c10a3e153828f023239d440286dd108d0a9e08c8e750f610a3e6cd81198faa046413fc7a704121eca08cc119051e09fc1f5428f823221144148805051e210a08cc11906ae205c153880686af04641ab880910320a9e15387b886af04641f98209101d04665798af702320824403882b1092212c07d8ef50b1a106c20a84690d5e175441a8fc106ae0d6c1af8c2718462d841ed8dda853714c414d8c2887e7141c1f5ceeb18510f9651483eb184d0d364078667101a0c661788305184504663d3880f1032205c3fd811910350bce2348fc0858b0bcc162898914490bce45288d505522252162c2ab055a272a15ec2ad05562732151cb7912ba2d8214dc29b0fc220ac286884885370a6c194850b10590a6e2848868851f04644234107820e29ac5008a4a84ff21147b188288487178475a4107820e25fc283896c82a312dc295411b803611ac2368a06823338e477a86ae8217120c2ea85fb0cd6153a084c46d2091041e284850d149102ae0be8bcc812306a447982a080e7133c273403b807623cc048403b807641f4048403b812202ac039803b020e0424045878701ee043c2f68ef502ae279c77381f9126904260488ae30076024403980ab020e06a423a8cb1021226dc08589e705420ab415b8aba8217042c1008a6a82170abc125821f0f1e1e4426b8408821300ec04880730156055c083c12f119e022c236858715c6041c45c850d1f0611fc53a88cd078a13844574107825e022c46781070c8e224a083c12f119e022c1818d810d7217d408480d319563f2a048c03b0156006c0858a03012206a404e8107026e2d1a085c0ab0076042c00d89a5142a035404581090be219dc00d84670232100c21484e113ed04661008a1c821715ec055801b134a01cc50f8107114603dc1f280ab00361d8c1818107114603dc50f846d007606a4151876500e61d542fd86c102160d340a882a5049e05cc0b88c730c79042e00d8318820f02ac01d801b03f209fa055c0ab1cea0af2055c073007606a40558107021602742bd808b16c20a6c08d85f88217369c00d8caf07c215ec0858201134d042e10080f7003627e470a8a16820f06a415181190352006c083810a823332bc08c80f70036090c4d387751351090e07b801b048608045114255819a044a121c5870ec2145208cc119195e03dc00d85870ec21c5427889ca82af413c30040ab80e600ec00d80ab02ae33e409888791142035412182011149090e00d8d6b195e226c12a889c82af02ac0d4801b05462ec443c88a7114211b42c38e071b02035420884290d5e1ae444d8d1b0cf616f4202853305de041c4528535113e3d3c2728c531f4e01a40ab8da90a622d2a085c09d011614c45af810b0a12142c503410b944614345024107835232bc04e8106815715ec0d4801b054602ac45385870352))))) (q (q (q (ReplayFast.packedGroup 6 0x5f601b803f07110466098841c8223203c10187c2805300a453d40b7817a0304599404999163aea000c0490d2e1a6c649860702721bfc5fa80011d4d01262628ece804b0c7c184401f818a02f45ba4003847a2fac001802509e602dc0248af515f2132c2b1801f035239fc4c9878903ca0dc41bf86ab028a09d447683a705d632fa00fc049003e000c01280b7184e044460181a702322fdc0bc8563184e0d541be8c2302721c84302831f02762de44c281ed05be0b5c7f741198ac6132c279814303120d740f58118822302dc61380030092069c57a8af906e20dfc35581c704ea05f2012c0b7184e000c00f8049185625342ae802503520444018815b02ee06145fb81f5180623bc27781a283eb00c40ad818502be069c59e86aa822306a457a8af91cfe264c1bf83710d5609d4088873f03e904460a2804f03ba0442012c025047b02dc6138003003e3b8c0e681a781862d82012cbeb016e309c0128167817e2de2088c02d0d5632642574025816e309c6158003003e01241aa802517ee05e40618b6106fa04446118c030e420c7c0b34111838e07840be40259856007c024835515ea2be40ee8c0302222d840128092822306246c48a90816f000c024837916c2044400f80b7000600c40d381a902b6057c024837911de01fc7a68f32834f02dc00f81a703c7059461541a7800602dc024837916c20dcc611802706aa024c60181c102fa0784088409380de090c04940b7800601241bc8373184639fc05b81e31856000c02483791cfe2d841b98c23004e0d5405c809316f201bc0d341e3800601241bc8e7f17d62d841b98c23004e0d5415386050c12324c2f280b901262de4002806f180607745fb81791d4d069e0f28c0283470ec439f8b78832706fc0f1817c80e334e403640038006050400f80491dc601c40eb81930996059427f838505d23a242b984c0832701c4001801f0316012457a8af9032615ac1c2833912f1064e0388b61003e000c0c58031067604440b1c04d00d901c600f8003031600c457a8af900e22fdc0bd8c29003e000c0b18165184e157c77181410062062c02480950e5a1b3c3e580bf0a9a152c5bc8bbd0f8a013454881ed077e0074626821b18420a4c7a184a882cb0cec0b241638006007c77181bf15f22bd4018818b00e22fdc6148c2b0ab6058c2b587cb02f705ec60a4163803e3b5c2784071809e362403640039852058c613855f00922fac0db84c506aa01c45fb8179030e30ac05f8b7903ca300c27685130d2e1a6c1c586071da2000c37f418782f206dc26285590d2e1a6c64986071d4e000437f40719852058c613855f17d606dc262804906aa061c0f581df16f2300c2768c7f00e1061e6148163184e157c5f581b70ad6061c0ee81d30fc1061e6158c2700922de47d9838f1069058e6148beb02c62d840ec818703262fda0c3c025036e1314024835502f21bfc302860b071617744bd81868327007c5f581b703120a8c099418781723b3c2114163803e01241aa8375184600ae5f5802b185206dc26280d717ee05e437f86050c16324c1c585dd1d9e30ac0b18c031da20014755416383ca3ac45bc40d7809e0624278401f803e2cac06b80448233315c0f488ec81af01241bc841a803f2cac20d8c29003e04640d4873d1656011403c804906ea035c61584ff03be069c0f1824912bd035e6118b2b09d6156c01084c300920d5476a895f030e088c5fb8ebb0992183c30a86650bd61934320850f05ee0bec29d85a306460ff42328b871fb2035c607411996560114614801f1656012408c8c2900a630ac76a895f02ee061c5fb804702c6300c0be81ed16f21b2c038417d85ae0b7c1e6416380f213fc0d381e3197a0b5c1e64119803e06fc60180491656014c615837518462cac05e8b7903d62fdc2768c1502fa011c261804906aa058c30786130cca18dc289820904ad014e1ba8c230042130c01b814106aa3b3c34b869b19260e2c3278ebb05ee2fdc18f84cf030e3d0476a84e7012a06fc1ec8c03001e01c45bc867f00a6079c00e82170c59007e5958049003e106c1bc8045818a309a00fc04906aa30a45f584c5036e2cac00f81810dfe182c2ee8ecf185618141c58c9303262de402280710232300a0c9cbeb036e2cac0c0801f0dfe181464981eb15c22fda08cc1df02c62fda05bc5e30c0e0a9a024c3eb016e046411e804882332cac20d81190092073404e41199656106c02480b707d6046459541658ace064a024c165165601245b081a303b211fc14d41a382ca2cac0248b61185206e43ec83651d02308a0b2c41b009305940168c29016e123404e809b00f2074c02481a307d505965958165006e0be604d8075082105965958c2917d606dc0c086e90c12194405b848d013a074c03c809b0072308c3818c2702ca30ac59b841082cb2cac0db81810dd21814649816482cf38a43028c93071628fc0b38bf716f20624548423d891a15a483f411997d615a411e81a9023108f63298c23098e12342b483f1063e0ebc0c08505010e3a5417c87210c0a116c6cc8c9307161a2405e865d16f20dac201834318563ad475d84831805068e0bb802d18ca300c276833b09e20fc41f48a91009e155c2b3838d16f22fdc6158071047a14f2024c48d0092309c6148e810316308c49183610ad60efc2a6891e80930cec61483f107d2) (q (ReplayFast.packedGroup 6 0x3762119c20309c61f02105c6a7000e0a6a053c0a7023b080c27187ce814f0444105846900421384053829904660a7417982ab1966337c35784211462170c164811c85e712143d480530f5e0fd41608b53049d014e234805284670bcc2bf828d05f20aac17d82330613080c27187c4846711a40528415191e200c32f82f11eaa08ca17dc81d082a1ff217cc7a9205e06c424684e3205a017c25440a78222082c01084e105e6001c35380a7053a0a6c15582c118590bce1e283b71039029e08882990d4e1384003828d05360aac0538831103a0b16178827e814f0edc20a8c8f0ffa200c32a83110852029a14dc7a907ca09fa14cc1fd029909fe1e283051861082e10184e30f990086105802084bf0eb458940e58b0e11a404e83cd011e14345418a7516d63f041ef86af01ca204212ec68505390446003825d000e138c088425d901e0824415420b84822a3a0cac3110d7e3d4c33784210d86355a0b0c4631019039e00d820b0f650326100881680bb2d4c12640078b9e31348418471095a32bc0a7849b075e09fc17980070036123410083cd00960a6401d404b853a008e11a824d155e01ca003c01b144a22943b3876b13f2283c4e582c501ee0c44052858d0ef2323c29c85fd0bfe17b431d866f04be097482d8daf041a14dc216834515e2043408781950046032430d800700ba039c0258161049909fe2e7827f08e2126c1d7814f195e420c626829b101a20441ab881b054e0c441cc86710c061de417587fa8537420c2388caf029e126c1d7827f05e60824156884b106a201c05280fb0b1a14e431d82030536097217bc20905450bce6578c4d05d509fe23884ad210632bc13f42eb9dce0b04174c073049d0b8607d87fa85bf20dc00d8a1085af288c00d884885a3229c00d87b4857b123401d42a785a2205a12fc58d04bd014e0298cb28547006c40387b310963bdc101829b841a2abc3e5420b8036082c37687b684171bb400d87ab09721eb20f1c20d1ded06ee1c081cf070506c6450801b0f5d064e00d87a4830f226c00d87a882d308d467b416781ee222a09dc8551d7e23f209cca27057a229a099c50705e502de1048848813f04c407840538cc6118a024c465170d011e05f80c316190086376829c80031f545958001018202f40628b6116f2309c5de8379026e02d41f640059e2a333a001c1ad16b90006000816b000a00040ed8001000a008416f8c290006006c0ee829b16f20f340df80b916c10086010816b000100865f58c29036e00140008047026607640438021000606dc09984c503be30ac275855b003614440cc8647120900860ef8020808f0a8c5f540218ad6077406b8046800b30a400080050042157c2ad8c27185605940f5804788222caa010c0051806000c00d8c2900022fac0d881d30ab60f3461581e905bd00163ea800102d60004002802103d62de405e80bf165605946134021800a000c00d873d079a075c60a800300362be457a8001004224540c18b2b099e00ae6c484e6804330ac01b8c29000215ac06b8b2b00a60be2002c0030036300c6148beb0362074c1e6400180420004002802b16c202e4023402b97ee01e461480490ab6157c6158c2709fe07945bc809f0326194c61180bd16562cfc015409f8352129416f40498272011e4c08b78800b30a40108177180600145b081bb008e2faa002c00503a62fdc39e80010006006c614802102ee062c59582df017a01245bc81ed1855001639e8c0317ee30a401080050abe309c3298c23013e1d245bc409f8e7a300c0bb80bd02762cac302818b06bd00162768003003605dc10581390c4e188c3128b790c0e175c1c586650e7e01d40ca8b2b000a1ba40b48beb094600dc1aa809e8003000c00d8c29004200042ad8c2b02ce2d840dc83cd03b2075c0c581e5016e2caa0b3cc290002157c613855b1856008427284e302ce062c59580bd1c122de2000c0210006006c614800116c206e41e681d9008f062c207400197ee05dc000818b1656058c02380030036061a0b3c6531846000c00d8c2900422fac0db83cd03a607945bc80bd1656059c18c41878e7a3224105400198522fdc09c8b790006006c0bb8beb036e0f340e981e31656398c1aa81e5185600040c38653184d078e0db800300360124170413982ee04e45f5818b017a2caa09cc003003606dc262820b0c4e189430385d70cca3a5409c8ead1656308c25183551d0105ee5bb81af16e5058e03c81bf1c1d011618f83f080432fdc0228c29000605ec0108b2b02c60a9c2af855b03c6309a153c01b0faa24520b1c021165630a414d817b02662fac0ec8163184e0cec3298b591846059e1aa802a82c70a6c0b3831f0672129c6114021808a000c61480c5184e006c14d817b009230ac30b833718460084261831f008e02f45bc83a107da0d5417b8ea90c9501262ad8048808b30a4001801b09c20a6c0bd8133008a2cac0b18567184e0a9c0eb80bf08090a9e61381679522059a022c17b0536155c0248c2b0ace01120b1cc29053604cc2ab8003003615ac615833b0c522de40b18a910062076214dc1a9037206dc5b08ed517d50a4e6c48fb484af095c2dc427588821a7212bc4411ba9092648a801b0f95090e50e801b108508f61b7837a83eb0f4451541a78b2216b20d1c203103106162458424803f007c59480bf162d) (ReplayFast.packedGroup 6 0x21407087010916006c4e6898b1a1a271c1fa8ac71f9a134c4e180c71381052e68689a0818f364c086400f800a15fc0b0870108c2006c007821b1b3a02147468b8f01460374077805b00d200c401680e706be35e434985e9018e022c54c8e96801f0384380801b0e8a05843a58dbb059a1d0422c88fd05da03740fc80ef079a00c40168f1d03b100163808461003600140a58d9d1d1a028c0078233144a289c4d58a1310d6343434386890866286c3348cf314121a9465589fd1ef64152119ce8d1b3a028c38087250036082c00d886b07a608cc34390070b0e26841438a0a8417285c68689a682971c0400d80e108c2273c4e689cb0b0e043e43582e50d110016380848d0036122c0b0810f043604046ce82c71d1a0a8c14f800f01ba03bc0348fef07de2c1c6b18004821f006c38080e10e8a0d14174410d87c611d417e814b0ae6107a070c0e109c2043a070cf0b0416122c776810f01f215ec5e480e10a920bea070c0f901c22f2423083cf09a632ec08642fb87ea043c380848b003627f44fd89f1070e0a9412783d51fe5082e07c887b00361c0407080f90cfa082c5e4899e84171c04070801b0cfa26741e780e708c235e43458d6f021e0d5410584e311e2017c61f8db31c322682105c0e101f20d7408640e18e02118400d820b028e05043ac842b09a61a2463582fb052a03843af420b8afe03e443d801b0e02039c2308d790d1231ac1a187010036039c2be820b0fc6258c1ff420b8afa1c0400d820b140d0d0e1a1801b09161c04776874b021e0d7c166874105da2b5474e83cd08b20584569435f879e27ca1abcdf31af90d0e1ea810e864f0efc507410d8e02118424a868b1ade1a24679848b003603bc02d810d18f20c3c64089fb140e10ac19382ef0f05043623084950d1232e407c8701021a006c073887b01aa3c844d4410f86ae0d7c07c810f01a615ec1a1410f821e236c1af857b01f21c0400d834310f603544d3820711e1043e07c870108c2006c7dd84950d1232e4699870106be15ec0778e8908c2006c7dd84950d1232e407c848d0686043c43d808701aa2bc45e483cd153e267a1afc2590e02123414e800115ea122c6c482e886bb034c1a1435785d2122c7768f0b068b008c5cf434388c20434668887a85d30b346dd82e88673122c77684588663301c5d543299b7623f2192c3f514f10c8e4a88132845b0ae41fa848b04961384116824e85db086412541ad876a1cc2049c1ad0125052e176814a81230584048431982c200ea0d8cae303610c460b08cf4848b058412242a182c20a8214ec1610539021625f80848613058455842ff82c22b1217dc1611e290be60b08aac85ef12c442b42f3844612aa020c0410f09052e181814a8593001c29f429582c22e8a11ac02f052908ae11a822a858b0fec26642a788ba0c9211cc22304710a8e05a800f1bd50a7e2cf895285372a5c5cc82fe80b3236c06c80dd1bd60162120c2ab04810a663db801b11510a4e2bf8ae2851f006c405428d84061f3a105c0f90afe21ec2138f20836b06d42d841698d5e2a6c35c416182d2082c003813702c109fe451801b0f6109762218d3a8483190c34a8a311a3610c42178ef2847f289c00d884c846728643958a108417058416d8cea82c30904076411d96f60fda088c5751c6e3c2c5a640e7884e3b1a064c147028a1c143a140b788be3312053c3cf079227c2025c46d009502960d68c08809721ac3448cb919e6209a003c5cf000d008e06e85c4800f001c83e8135000d008633c843512cd001e01080070afa0af2003c021091a00ec00384850aea08d411f82411e163bb4077824b049a06242678cdb03b60a7c0258023067601a424d843d0525012e2708f1d16b20752010c04b004215ec4208cb70f6e029c425881b1b4e168c08880070afa15c42d980b705220294411902d00b6017c07788590f9d02963fc848507b613941988e2d10721f3c108878b014a094c12581e70dbd02de1d78485013a0ca4047850b15021a8471688228097012c053802119f2168c088857b0c92199c2be80b705221fec77a80e70ce6058205bc0c90651012e0538021022202dc0258cb701ce15ec08582090f66208441e8ef50ce6118a085c209100d039e6d38485066e0cec71685b301de2b145808b0906ca2a12072cdbb0f7502de2be8020814f029c08e881a814f00846d383df1ad60444053880d102215ec3ce8666814f0084088857b196e029c6d383df00960c24188879d0f5e200c15580a50d063d4a053cd6b0465012e2d1829103fa0ca2010c0a701ca00840538111016e039c0858817079604cc28386b70d46158410385330f7e417c773804a82170824085829d1f1a0baa085ccdb0545039e05a81188043029c01080e5903608244254021814e044405b802101ca205c15388110f4e04cc74986ae81cb044405380b70042001c14c80e5053a039c08582091069042e1558469076e323c3578cb281cb0a3417b40b7816e2062053c111000e029c40d80e507be1384353880d058a199a072c81908d2001c40883b70682039408583e7101a00843d386bf0eaa19aa085c8111032161c35384a1160a192408580fb0ff60a3434240a78222001c05383df0d4e082c42084e110460a3c13f420b814e0f7c35381110b1609741ef849b087e138410582ab04660f146168da303ce))) (q (q (ReplayFast.packedGroup 6 0xafc682820d00ee0214481885d1dee24da08bc11d025e038415f807702f1038608e87d5000e0a2416d81611542045c07081818496138402040e18302092c5c2856f04423ce4020800d01de32ac0ae833b01c22fc20c0c207108501de15b8d05042a01dc70841798f921f343de87cf1d8a1e7a08ec0ed05ba0a243068d0480330f2400c4117810a00ea070c3c907a620aa055c0e1030202aa070cb2102f22c8a064c3730ef901de144868d1dba06643a08e5904fa087c8228b5703a239547768ea500ee332a05dc36306b210e2042cae301920a4c07080bb010a27ac15b824f02d6081c483408585260214070c4e109c63414020c60d190601040774085810a02ec0708117018e276a08bc085018e11842c380f712860a9412789d902d6081c47f4109878e0c8a070c005018e223a05dc085017603846a6851b14a5038605d80f9010a00145e488bc8177021405d80f91792353407084e10bb228ba070c0f9179235344ea8a50817703e40428005179202ec27085d9115502ee07c8bc9000a275445d4085810a2b8c270830301c21f5205bc0f708c2161c7db8109016e1abc35c84131462213c05d8116810b0214571811d1956034c3068ebd0f31047615b874119d902165718005023a225c37a86f30366380c44c858709ae0434042888c8367001408e8897052622540a589591131052e563886a823b2b8c149811d06060014388870f08c2052c46984d7021a138c459815d10c21a041e7842b00be1a2c6b785ef17e20f64461414b800a0474571846107a621ac344868b197235bc38b80d30f0632ac17788b3085608cc73b8860823b2b8c23a800508c20bd4790842b0dfa1bec576868910d6125445883af077e135c456857315aa3dfc6c640e189c641f416d824b049e183478c80ee819315fc4ac4085885602da02ccca703ad010600984e880330f4c45d400f9e3a05840aa893f098201040ce81ef03ae05c4697400580321c0400d81f9000a37343b7800f0afa15ec4d58a1b01aa138483b89fc800b07e408080e10e02122c246801b00b200146f98d27154603244708c79014614cc18783a309a218cc0428a23018e2812042c01b07a621ac34386690732284421989fe800b016400c870100361dbc2bd800480b307e4380848d003601645518085041601641cd801b0e0207e402c8d27023a14842198a18823b07e4165810100361c042468aa301460f4c4358201079a15443448cb90d0e19a407080c9010a23842998df3091604741538397073210d419f830f1aba10944cf843d07f60fe4752829a823b006c0a5405983f20064380846100361dbc50d8a25000a109c1e984910d1232e402c89ab052a407c1e640598e02006400d876f000a1dc408e81f90e02407c16380592069047600c870100361dbc00281f9144a0f4c230842709221a2c6b7859513fa04747468a12823b086c3b881b3023a24620fcc0e10e02006c00c89cf03f2271c2bf82130e8a1d0c1698d090b9907e607087010032006c4e787450e8607e46be8d0d131507e60708701003600644e789cb1a1a262c0fc87450e860b4c02c820711f907e600d870101c2272c435868b1ade0f4c2138019139e0e6c4e089c5065206ce02f85ee810b05844734019803213840fc4019850e0214080848b03661654433833f003211dc2308fcd07920234344865d06ce0bbc3bb840a803307e414381b308ee3dcc04280190b2a1c0400d8e8d07ee036c6558a0507a60aca0d9c0850b761c0400d800f0ed20f4c74681b2850f07e4270828703f20214380801b203e0aec1e642878b761c0400d800f0ebe30f43448c6b050d0aee2729032852b035415d4287884e16ec38084610036003c3b681470282161c67382950e7107e60428e8d00361c04042835f0366407c1e68461092a022c6ce80a303f21a1c33482870d1232e417182e51a523a3a172c01b09c6242a171c01b0e0202141af81b3203e0f340fc828709c6243a159c57b03650a1e380801b06be06cc23084950d1232e43438669010a407c6ce83cd0146080450789f9148e3a3a0d9c461092a1a1c04285bb0e02006c00781430eb6367416380a30d1a3fdc1598196810b0384380801b0e8616ec0078085036508ce02f832a810b02140708701003630f43448cb904660a1c4c580d5016a384c4e188eb01ea3652143c23301c21c0400d87430e8a0d12119c08501c21c0400d87430b76003c4e083cf0afa262c06a8d9f1bde0bbc4e182e31396081c19441b38af6271a042c0e10e02006c04281b31b76138447e8207139506ce24582cd0496093c1088ff2810b0384380801b0e8616ec2be800f801e001407087010916118400d8085139e1dc451389ab0202343450d80c71412106450983bf18f2125418786870d1236743348cf301463dec1ca40c788c21872042c00f000a1c04230801b010a367474680a3018e08cc50883bf096a125429986870d1219a465c84e10e023a3400d8a1107ea367405182c7091611844fd8e8f086a3df40d94233810a3a3438084e108c2006c1af8ac7092906ce1e68ff306a1031e380801b018e26a46868a18818f36740518e8d0e02006c0638a0b0a423f343438669011213844fa40c79a1a36740518e8d058e155c380848b08c2006c773824f11e2077427089a1077e30f43448cf31fe6267456b805f1bae1b6c0d98fc0810b) (ReplayFast.packedGroup 6 0x78e0f1884a8623212c10187cb03c73b9c55781e3100d0c260c8884286032aa40af42fb96f603b432c80d9054603fe07f801c85ef006c3d982d51b760bd6101824883572b5c0d58abe85df2eec0db8b9c82f3218c0bc406590c6019208ec86302390166431805885d3218c7f142e790c618ca086c8630219003e431800e8257218c09541a790c6069a172c8631d410b8e431874c8463218c11842c990c60b2216ec8630c690b6e431906085a7218c5cf412990c604a215dc8630d8d0ae64318ad4856f218c37842b390c63c72158c8631ac10abe43185788543218c31e429b90c63dc214cc8631a1d0a5e431841882eb218c0ba429590c63592149c8631b890a264318c98850b218c62d426b90c635c2132c863199d089e4318cbe844b218c472422390c631ca0ecc8630d21075e43184c0803b218c00e41cf8fda001443e41bd84ca098c1dc41bb81ee39ba0d8c1d9037906660cc81108323088c01d413f913a006c3d540c7863e139a024c007027e031c024819703960a7439281371701031e024813f032e072c0b08fd7045101be09b822517650126431806f099613cc063855502c23c2c260813f053a3a34745835501a6065c0e581cf0a0a01240c881ba818f04fc66a829c80df04fc14e8f59018e15bc793813f053a16742598197039607140e7806f058e058409f8197039e072c0638f2703220d540698505037601260b080070ae613940d8803b108a211c41d881f085201220d8c1d7044e06c42e9883e8363169c35c867b1c56210467f81b0844f199c073881b009220620ebc01b0a42381407388a71c0e0a620ddc13f1e4e0d540a8857303ae0c620c8c4b302ee165c2738445066a08d2037c007053a09640cb81a902c20a1422184530206040464e81bb00de05dc55e859680df08945f18bfd16b630640378191194638a2112c1370661075e00d85211c0a21520a8c0070f3e1efc3e787cd19fe1f22063c0c702c2160c09f8007026e0a746ce88631e161a92063c13f032e05840638583000e0a4c09f819703960a7455a8bb317420d1c112826b1755031e43181611e163a9426780c6827f218c03b8151014a04440b08f0b061204fc2c184f309ea13e423a82f7036a0df47fa8a7d09ea01dc739410784220d6a079c86309ae3c72052c863014a075c03b8e33192a002c83d8f0b001a03ca052c29503ae0a2403b8083020e307415080a51c662e6a052c16100ee04441138c1112be09a40528b6c820f020c03b8007020d0a560b0822f00ee080408841078096041a0ebc077013a075a149c40708f5075e0eb828980ee1b24298428781160d32130c5230221097e00d86d484a338c408842418916115a119c14502820db45e9811083a7074c80d8110845f08cc3fa8077022208bc4da8e75026a420c4dd8531135e143431f422f845e012c4d34233934e08be00d87f4845b1104228420d90c60514706420b934a006c3f941f980ee23bc08841f586aa023c2868531013a2d7a0ebc077159a04420decb4b022106ce43b81d7022106961608310829b09046a94111834a053400d83cd0222053400d8959079906960a6801b079a2b8c2bf814d034a00ec0a641a5803606920a6c14d0fbe06f40d2414d829a24841e641a580960f32092cb79024a30820c0ca03003620a20b8c01b104905263b4801b0dc9041638e801b0d99031e259824f049a098c79c408590aa006c3cf404b91e6031c042804b1012041402582bf0e02138c42687b50b0a2122082cae3018e0214025857f00ee04143fb87cd02920a840ac8bea818f32f402580770562255c57182af049e01dc0218ae714fa031a0abcac71879012e0258ae28297033435940c78496010c13687350369012e1fa804b0afe138426b80c709160ae41168425049e015c746831c818f01dc063804b0afe25640a587e50f421b4c368857309ae138422f896102e21f4a0a5c04b0afe135c271857300ee05644318f0b056e052c0c040c7809615fc4ac81570b460214157825100ee15cc26b84e110c610240b880c712e505c603b84091bbe2b220abc5a3010a012c15782510afe01dc27181590ae6135c431814b898201dc20481a5013a06d2025c70100950196245810104c1012e2d1857f12b205c404280771a0a3b9c106815700962354442887110be052422f8d810d721ad4427862f045e034c6bc80650856006465588b0809715fc4ac817102ae01dc025814b10e9012e2bf8959009605c20abc57f12b201dc0d98157016e261a0abc1b302ae07d43448cb90c0107d67f48065085628ec1d58e2e8367012c0d941ef9b0632e4344886a8367168c0428077016e21ac3448cf31526169c069850701de0a5c4b9417180ee0adc127816b03de15fc2b982b7049e05c40b5874110c634141288077036607d40fc8301090e082c41a8acf1095082e7bc86b9109e0f4c03241f99f5601020fac0770afe0adc12888630e82093c0b88573036613040b5815900ee02742d1853103ea069454a41f580ee14c41508b4a83671f843f283d30b0a01943e986870d1228c43348cf30efe06cc17387da83df1e843d981fb0f3d06ce22f81b31e2e3edc41741b38fc21f943ec85871e1d01de479807682f311342238d631ae104be3fc8005137104766b88e5a822f12640fa8a37078a2922070c25f017a030459c40779cee2484380811701c2)) (q (ReplayFast.packedGroup 6 0x7de1e983cf116105a60b480770b9e05440b081f70076001c14e881500863a3413f41f7800e01dc0a4818082d305442a6800702d2073e1e5824282d305442a685cf078e023a0a8c5cf02a20584003807702d2060401d83b7106505a61df8077079205c44ff415f84c2023a0a8c5cf09e6085475b411587a60f0450640e587820392085c0490095039600388c1141a010e021825905aa0a740728f0b050a082404740e5808609640b080e500bb098478584e1056e135c2c9819d0a82295c76c8aa70ad60b14641805c81cb010c12c80e48087042c66a804b0036010c00381510f92094c085811505aa211c1558137175d05367e1824c825f00c40af4043821633540858ee7029a042c021812f003605843e687cf050e0aac1608b64829b042c097801b0096094c0a6884d03ee0a1a0a8cee7021504be0858ee7021604bc155801b19aa0a32097c2d50b46042c08a801b009604bc1298cd502a104be22f82d90c8a10dc2a1410b82160b5478582850539042e097801b0096202c0a682530f7a138c085412f8036001c40240e585aa067a05bcf0b038a1514159404b8096001c0b0820b0096058400387f301220ad401d404b809604bc0b081cf0096058409787e90096058409781691352039405b89aa82d30584097804b000e0d1c0028137046215ec4d140e582c204bc02581cf01ca0584097804b1eb2168429989a10f0205a2118c00506021d3c61e416982c204bc1af40e5825e02440b080e502d208c44d58d4d0fd108c667d822f81220a72072c0e50601073e18080050fd105a60b0812f0122262a097c01b05aa05840038169022a0d9c14e87f706c208c411782970fd6073c09782a702121fb2153c3f50202122c78585731b260aea0e7c01b02c20a5c3f58169022a0d9c1b083f505aa0a74080848b1e160b2c62782a7039e364c17342a782c2006c0b482d506ce0a741cd87ef0596313c2998d9d01460a9a14bc161046208bc00d8169022a0d9c3fb836108be0b5414e81010916123c3438669052e1fe410982cb189e14cc18787ed0c620e6c3f7430f87ea11d4192845707261fba14bc161046208bc00d83670fee117c563848e8463058400d816906ce1fdc16a829d000e373409782310fda0a5c3f58ac70bb50a5e0b0801b04621fb41b387f7000e05a416a829d1b9a04bc2c3811506c2117c24585a90d5e19a46ce8f8d18f2028c3f7830f194908c60b08367000e05a416a829d1b9a04bc08a83610202065c7858215052e08c40b0801b0fde0d9c3fb845f0fd62b1c743436782d204542bd836082d3058400d82d5060205a43f3829d06ce33ec3fc43678036258422d81ff8af61fc20b4c16102d208bc00d81ff0fee0a1c271836583ee1eea0ffc01b02c233543fc8cff060105a60b0801b19aa1fe418082ab03fe0a1c3fb845f0b0e05a42d588df0ab6170a1b0c30106c203960488161000a1fa410180e48123024403b4361860200140b087f1060200140b0800708b630f43448cf306c20a1c3fb8cd5196604ba1b1c209045d0d86180800502c207f41afc04b0fd10d1e0b086c90fd10c060b0830102c2001c0258882860321e400d87a285871f9c00d898a8527272400d880485070b0c141415b89620d2c14941358036001450f411d82b6085204ec571049a05cc0eb408f811e012c04e408f823a0c0440b803b023a205c0478a23026a001405b88a4811f047418089a7102e15ec50b80d5023a285c2e9808e86030c040b08a35023a12342bf808e8603047440b8005048613dc04741a983fa0d1a088c1a9060103ce079811081930324088400f801e044203bc07702210d760d48d0a86b706a47704359835236f21a8c1a90e690b8e171811085930b24088434d8a2e04421a3cb9302210d165ab8110868706a4707433f83521cfa040c1a901010cae0d49034865306a43974317862e0442159c2b302210c4682c811085ef3c9408842f583523b5215fc1a912b50a8e0d48e328523147c08841cb839604420e6c1cd022105560aa811082bf06a40af41c983920442143c291022106fe0df81108387070c08841c7838e044204bc097022107160e2811083830704088419d833a04420d0c1a10221066e0cd8110812b0254088415382a604420acc1a902b1056e0d4815a842b149408841f5835214ba0eac1d5022107460e8811083c706a429541978352065a0cfc1a919c505e60cf8110823b0bdc00d8310811f090c047809d102e047401d813505ae205c23884ad114a1c5466d89ca8293149c088411d8afa0274143408f813a047416b857d013a090c08e82d7050e0afc0a4801b011e20aa08ec243023a05e400d8bb10f6505e6121809d102e00ec452814902622a3c81e811901ba0a8a08ec5a3013a090c09a8007023a0bd400d81e2823b205c502803b011a07d44d98214811f369c1d784730036001c194882105e215c4816817908c6017c2dc86790f96141433084df06d204740478110865311cc00381fd022213742b8811c83eb07d40884309823a044215fc83d0036285a10ac2151395016602c8110850f00ec40b4135944a006c425409d80ee044412181351df20a1c03b800716c2420c04e424384860afc536832914d6090c03b8111061227944218701011626cc4664309848632f4121822f056a0c22194c8f304850c8e10a811085430b0415082c11e55) (ReplayFast.packedGroup 6 0x16bc2da857b02c201548008f0b01d200bc7ff80e31ac6032c07e822708ae056c280907503a9019e032807702c20154800804b000e08bc03e80e91a0201ba032c05505020caa02ac0551bf23c2c271806500f6019c041801902a202941178b4f1b3a01fc068801c814b0154271806500f6020c0a8848b00d6137c0b08f0b0b6a089c2d78571050e0294396807c814b0584110822b069e0b12041c04b032e067c83485b30b5e06f42e5827e80f70154077406589c60154032808301d90196141807680ab137c0b084e309ca02946dc822f0216019403d828302a2122c6e68425011e0384648805501c90196032807b814a057c1174065806a058478584df014a08bc11184e300ca075c0a3857305160a24141815103862c0a032c1611e16137c052822f044636e427184b720ca101c14181c902a20634245806500f630e2052c4e51dbe138c26f81611e1615ec2da82270b6616bc2db80a502260bfc06580cd01e2020c74d815b1871033672380e91a7a0d2c3778380814b16bc2d984df02c23c2c11385b509ca3b7c2bd84e3000e0aec033872d04ee3ee47ff80e303aa029408b80cb019a1404120829c8577139476f85b30b6a138c00382771f72045c572427b8d5609ec650408188aa1124227844304f2020215bcf450b1a273215ac725045d0ac63e687c702ae1f3a153c3571705059e15380f902cd0a9e17087a680ab0154716839f06390a7e07780ed066a3a6c212429d8096001c09b8aca81e72b3414e80f316c10a760dc80f318510a5e1098f68851b01e41ac4283832e0a060b0895904ff0804047407f80fe01d40ea426b9226006c3e44231811a08c2010c08d08d61a3c20082f10041099e239800709be15c41844261828205140e9413b82763abc0424243a012091404c420d841a084211dccaf20c508d609b81118222244a118c5071ddd089627f84f303a5087e373801b0ed90876026801c83d315a40f441f983f2058457a402982c200a20fcc72d03f10836227844d050507e65a480ee836b00bc00e40a1836a01dc079820d014207e20dac0a1041a06d403b40a181421f52001c00317fd0836831807683ff03ec3f441a986f2418a04cc09900961f52086c5690361026607d87e901322694002813700962ef204cc0fb0fd232bc4cf808d021a0f7c2a686a720be268c4ce8099078a0c1a086c0fb1342043407d8caf133e1fa41f3906d1c8221e2086c0fb134232bc4cf87e9009641b443c84ad026211bc4d1830501322eda07dc36317060d8c00d87f903521e8c16a810d058603ec10687f312c23c0c22d81ff0fed083600d81a90f4632bc270820d0fda1fac38985f30fdd043600d87f9021a1fcc10681fd15f5083600d84e10fd632bc3f683c503521e8c155804b0fee06543f783df184d043600d87f90352006c3d182ab043a1a1c61e87f1021a0834051821f0af61fda10fcf6b10e6104c6d2410d987a1fc4299854d0a8e1fbc10f87f708be161c74383b30fd604343f6421f9e1615dc49f420d8036083210ec01b03521e8c7e885c3014614cc106cc7106ca0bda0d4c363003606a45c187f883530834025801b043e0aa40d487e6841b006c166820d043e0aa410e87e6843f0b340258c20843b1c945c2420d8b2a07f402e420b88ba40aa086cf0b0219075654a81d483a32f4c0e841f785821a341118281053e087c0eb4147828e15bc0eb41f59e160b8a0f4c0070699073e158826b0b71072e026820c8087010c05f80c3166107165448b71017a2c720c2c3df0a9a05a40c283df0a9a369c657856b031313e40fa418583c20f7c0a2819d1b4e1a9c1728b8482d338041d44111800a1efa023c04715a22cba079c16105460442023cad1008d027603b800702a205840b880f3053a15c42bd85af026e01dc14e801902c23c2c0768f390b6e093412581db013a07a47ed8c3903a903ce079816919b105c67fd900101dd05a6136821d0ade099c0a681611e1603c40769029009e00bc203823b003a2ad422b84d506a6075a0a8c0f302a203b430680f102bf06240a6415182c203cc025815106622eca0a8c72d01e10456076823501e103ce0038077026d0396072855d0abe30da072cc330ab630d2053c2250b99015e02b81848093006c2908a14803300640248f0b0ade03ca03ec229009500660248569014e001c03b813703960064565804a809301f40258287009102de2a6877a814f16cc785804b059a1d0403e85c90566012203ec5b300ee0a72021cb4301722dc200cc00700ee02dc00c81810032029c0218151075e001c03b821504860f441e0807d01ca3e9c457407d8036001c5c68832803302dc053801900360f4c1df807d042a20d203ec3bf02e100660a883af038a001c03b801918a202d40f98fb3058e045c130829c8033029c021815100fa07dc7d3801880fb02dc0a8826100f902de1e480b7014e010c00d800707960edc12188331ab21ec205bc0a70036001c1e483c5103d029e0538077000e054405b82610792001c40a829d1eb20c62053c077000e054405b821504c2280c05383bf13fe356403e40b7822a02dc7f741158792073a05bc0b7022a3e9c1e98a04822b045419340b78486280c7d3811480fb085403b829d1eb2012c09f8043101e281c08d80f70b3201f45048ec3054a15cc05b41518b9e05a40a883d302bd05460a8854d0215)))) (q (q (ReplayFast.packedGroup 6 0x57a059c17b1972359c6a4407382f60084088885504d61efc230891912c223f40828235004703b41608add0e82036c06f822304f900860bd81510036008448a8caf121a008c48b8473093612b41ef839110a9008e0bd81510036008448a8caf0ea224340ad85bb091a161c011885501ee06444d98170804705ec0a8801b0262008c4858021122a32bc3a8890d093e244407582f1151e046483a8b68804705ec0a8801b0042138448a402182f6054400d802101a6008c6bf80b300e6245a059c13d1b4d008e0bd81510036243409e802302be1c646d38916804705ec0a8801b01a6243409d890f027a041410d8023034a2cf40ef80b2827705ec0a8815b0b76006c09d413d82f6034c0ad85bb02a2006c1ed83e1121e243409dc201027a215400a8323027504f60bd81510036056c25c8cb7122d034e0ad85bb057a0542010c02102f6054400d890b07a2056c2dd848d1b4e245c0c888f100e612742388751027901ce0bd815b0b0e054400d813110aa03dc38a8761064623f2010c17b02a2006c48583d100e601940bd815100361d44486890b0afe244418282f100422da40698b5901dd04f60bd801b121a242c2dd848d19f2245c283819111e215fc350891080e705ec0ad815100360f5c48784710aae12b442a801500e604f20cac1a50a12010407141719f0623f419188f082b705ec0a8801b0b9e24620acc209049105460bd815102b235ac2bd8caf0f820c143e387c305e208ea0acc5cf02f605c40af87cd0f7e1f3c15481950f8a056465787c302b61054166879e832b056465784e107be1f0c04e83c50f8105c60ac817b0f7e173c3e7817105561f3465784e10f861f040ca83c50f8a0f7c04e41718f3e3454003815982f6054612482090f7d04d6016803100ed032e0bd8135103102660bd8170810b05ec40883c1102d0156065815080a705ec09b403582f60ce409b400780aa138426b8007195e014c01a8adb045e025c0ac848b058a0ce2029c077019a0852003c055000e04340db80c30139001e271805500a6001c115817f032d001e0bd801b09c2021c04c890b121a021400381bb132e24420ddc6a708de15a425e8276810b05ec235801b04d604441e1842b03760212029c17b09ae1384271805517063c2c12887c10f861f3c029826b08ba176c1178689039a33cc65987cc80a72e0c3e787c309c21f0426b8f0b000e0b243e683c500a602740f487c684a3094404c8253032d09460bd84e30f7e0154128805b0b2d094627184e116b206c20e6c251033a089a02ac1cd00aa026427182771e7605740cc800d04d90a1e02f81b0839b0154271815d0062073412b415982f60562141c0c1036d0a0611d81b10642027212bc1b7018206c20c0c17b101e00140c040d981b203ba117c079035706ac115419f833e08ba00cc01904ad083600c820c84c3006413042438032090a001c0190005089600c8224821b006408641f7803207da00fc019003d09fe00c8d4484fb0064150425180320942119c0190465049600c812480b3006402c40c98032032213dc01911dd09de00c834484db00641794239803208e2134c0190c5906ce00c81b284c70064315425580321a320e8c01903a1090600c8d1084770064611422f80323092115c01917d5088600c8b9c843b006460f420f80322ed20eac0191621074e00c8b40839f006458d41c9803209f20e1c019164906f600c8b6e836f00645b041b180322caa0d5c1b701c5067e00c81b916b9065e00c8c14831f00640c7417b80321f520b8c9f7000a20320b6c01b000a28320b0c0191771020604080191325057e47e801b0f79056e00c8c2082b3006451a41518032091c121414d80322eb2081c019155503ee0ff80fb000a2692040c0190292074a03cc0191cfe418c01ac019042a146473f899315f202841b8837f028a1aac040814d09b60a6408181510032051403c816d003a00d41214151829a05640c6414d8032085473f899315f2028404081510299056600c82151cfe0ca44c94081810209ea0a8c019042a39fc4c98cdb0d55053600c809902b2032c80441178032074a089c31f1dbd042e17a81be81c7006461440e1803233ba068c01917cd033600c8e7e819700641518e7f051a00641518992814b00641fc81ab028a13e40eb40a180322bd204ec019184d024600c817a81070064560407f80321cf203ec019177901ee00c82ee80ef00640d8400180320002037cde90bb5019e01680750439019624685cf0075001e785800700ca11cc2b884d7039d01966578055000e019483181d080cb32bc0c48055000e08ec0d8405589c60562025c4df044d010627c81e2803300640b080651fae01540b880410ade3c2c117809d029a09b41348197099e075c141804b03aa3b641a8406580820064003857b0d9201941318a448083010400c8161056a3f5a020c16100aa00640b8857b0b661b240378041050e019c04180ee808315bc79c8211053e0102037c0550b6615ec0b0801902e2138402082871b3a019c134807f01de0d743e8406782c2083c12a81d480970ae4050401999b200640b0822f0122067c02e401980320a0403b401980ce08bc02a8007003203bc7fd804b1b0e01ba033c055003203bc7fd80f11e160a14003808f0b2e082411a4065833e027200cc0550096058480080650032019c04e82290916) (q (ReplayFast.packedGroup 6 0x2aba13fc07304df08240a8415982b2006c785820902a20a9c150819284cf200c00d8ae884bf173c0ad42558a9a0542121c5d1084908fe05a8d94838305ec1d3417584de05d2073c46b01cd006623c80188047001401141898312070211dc5bb056904e608f81388083047c02041e3823e078a11ac11f0621089613f8149823e0522036c31f00d9088e18f83ee843f0c7c182421b863e0c2a02ec33d00b9083e1ee805c84030cdc02e41fd85fa01720fac33300b907ce197805c83c30cb402e41d589c201720e6c4d900b9072e26e805c83870cec02e406380c60172034c06900b906be18a805c8353088c00d87fe8327064c0b841a38516006c417415b851e056a0c0c25f0435058e0038bd480b3098402c4145823e07d2011c48d05820954011413f89ca017209ec01b030204fa09ccf0b04cd04be1f3805c825312342e7814a82430f8402e411f823e00dc83480cc823f00dc194803720c602042be812e8237048409181d8822305040a2808081ef07a41e481fa81a741a401b40b19462346c2e085bf0a66108420b811f0162177a065c0d3003603dc2e7823f0486032c151846112c204f410f802380a6008a07bc0f702360ab427280a481ef0444155848d0b9e08fc0698129054603dc0b18ef50bda04e4238834907ae068c0a580d3003608ec46e8f868347006c181823b08ce2bc404b83831d1218620b1c0d3003604f424685cf19b600ea0a5c57f007504e606980f9003638ec11a411182360ab42e781108237034c00d8031195e0aac08d823509c20174003857f0cae08ea088c111025208fc069801b054604e400a4129843e04a2088c111057a034e0b181cd0296034a0b1c1a30546058c0a58809204208fc81788451d8220fc6ba81ff09c608e20d1c14b1a0220240b181cd1a7e08fc15482cd041d0676010819b82a6023c26f826482d70f6c02e414b839a052c02981599b76037a0a5c1590556052c11f81cd02620a8c39480b3109105660ac803102c70ab410481cc82b305646dd805282b3068c010414b839a038e78380de811f067402a406784c2062c03b811700ce0784047814b01d9023e0c580771d3204d40e5833b07f6066c0ce80e91ac60564386804d1c8e023c6bb81311d45023e1f780b500a5015625b84b109760ba40718225022e07440b181f102d607cc02a82b3011e0296103802080ab045c25880a514fa015401541639cc60cfc14840e39d92165c01040c5822e06ac0ce40919786156c5e2407584da006c4194037806e0314048801f00ea0d0c03c80bd84020542048c0370352031201bc0c5035600dc0b182bf01c606bc05e8090835f06bc0e141a582d60082062c2830189030606081d2818b030c0ea80c503fa080404580e30ad206920dcc3e300b903160dc81d48187030c0628e5281872cbc06181d4844307840e8417f844205fc0a640ff8306053207ec0fd01fd061603b852903a105ee189805c82f30ff456e4175834205e40ba41518b9e023a04dc839003609f2018c185013600c408b409b813600c40c281b2813732bc1ef8151087e00dc6d180ad013505b60bd816c81f705ec07d42b582f60ada0b3c17b02cd01260bd8048843f05ec10f41ff82f607fa11fc17b047d0a4e0bd8292827f05ec09f42b182f60b0a156c17b05ad0aae0bd82de854705ec168413982f604e208dc17b0235068e0bd81a2854305ec156429f82f60be214ec17b0eb50a660bd86d8852f05ec37b428d82f61d8a145c17b14110a160bd889c850305ec408427d82f6284a13bc17b113d09b60bd8a0c84d705ec50d425382f62852128c17b0ebd09260bd8a10848705ec50f423b82f6286211ac17b140d08be0bd88fc845705ec3fd422382f6270a10dc17b0e8507ee0bd881483d305ec40741cd82f620620ddc17b103506960bd8816832f05ec4d2419582f61e9a0c3c17b114105c60bd888a82d305ec43c415f82f626aa0adc17b139d04f60bd89cc80630544018856307be417c02e8caf0d4e0c14140403189c60f7c2b18169195e398c21f83a50636417c0368031027905660a3824282a30f7c24d413d830a074209dc26106fa08ca09bc5c71b4104660bd880100362712035c06b00b904467a6832303f60082082c34909260172073c08d0e160bc432f8c5e81c3196c61f40df8406008202ec05d0036082441080b384060266271802080bb05ec02e85cf091a203401d857d02f6026444d8bb100b902660bd89fb00ba123440680f70b9e27f42c38191133a02647c189f1195e1c544fc8195138102660bd85cf13fa20340bd83230e2a270202ec17b0132061c02e880d016627f406f800719b615f44e08ccd13f5037e0bd805d016627f404c8187101a353417589c0816705ec3ac880d0132017414282cf13f6037c4fa80e7187a3c04344899d1a2602cc4e040df859e093c24483f50afe0a5c7f940d385820382039c57d000d01760bd89f70036207a010c17b00e6006c06987cf004209ac06f815f0552017433a87cc80bb05ec03980df03fa15f402e815881d7037407640df81be07f403940df82f601cc00d80d3004209ac08280df05621c9409b802281bf0b04191874103e9034e0bd902104920824039c07319f605ec039802104d61efc230811110aa034c2cd85a112aa243a069c17b004208d448b810504d61efc03982a7049221ac3448cb9092e) (ReplayFast.packedGroup 6 0x6c657829f03f2096a00dc02b02a6006a015c153007e04740a0802b0102069c03a4081807e15ac0dc80798afe086a03ac32309f604dc2b6402b82a600fc08e832301620a7c0fc80750ad600ac0d9823d01e2014c0918e9f04d100ae0df802a80eb00fc0dc8c59043501ce0978150800b001407b4069800a0212032c00503fd018e00282a080ab0014049404b800a1922024c0050531010e0028280807700140fd4035800a07a2018c0050ccd00be00281ba805b00140ca402b83ca011a014c05302c100661dd8074801300240a4811f1e1615ec112859304ea08b4113809704360062004c0730012006a011c1b90121006e052815080132abc112859300123c2c1138019835e312a009c1991905002623c81491e16002422980cf190609e4138808102fa05740b78288801300247858013089a164c0398223040a089a009c0190af6004a00cc00908f2052408f8019089608441c4809702ea083402981028033090400487330445005e0398150801315ec09080090027086c0068235190500260a48009003204e47a04009890a11e408f808100120d2c2c981a1020d0026090811f02923c2c11382350032012c64180970042004c0b9806d015500160048065000900260028009002e0024831808b036d005e65780bc8013005c00481d4802f0544052800902a601ac76440098afe0024002801b002e061c2148023006232bc13b828507760234178866c8047002400d8017052e02440ce4017802e3c2c0cd8021004600142e78029034632bc0484029800a173c00d826b01ce15f401780cb006208c40a840238646018a00bc57d0195004601881508017066405840099762001600d80091e1600440028017032e002c16940178022001401d80cb004603540c8875d1b9a02c2008c00900a603c4035802a80170374077874b059a01a4071400980120014029800f0042138c005803b019600240028053004630f43448cb90022005c05880b91c41005e0bc80228023001402981bc801700240028053079e05841118487001e00847858659015a0e7c08a903d0021002600d8023085200ec0658f01032e0a3402180170012002c258835b00f206aa005d0690356099427c80548013002c00b80090086006c01184290076032c780819700520554036402981d20a7c122808f028e358c03680e9005a00a200bc0430042006c01184290076032c7808197006e005c0aa8596802f006c01184290076032c780819701b20024005828d002e0072004c00b0026002401a40438036008c214803b01963c040cb8b7b0085005e00b80348087002c00d8023085200ec0658f01032e0a3416980528017006c01184290076032c7808197051a40f4005800f00423e1432c801c802303ac00e400b8022002c021802100da017c0e740438036008c214803b01963c040cb804300360a340cd403b99f615f40118467003600ec06a80fb032e05a40af8961009100ee01d8023187a1a2465c90570093012405840238036008c129814b0afe084c00d828d0ae60a6a011c0230151012677382c10e820512011c0050036008c024818704a2353413582a702a2082c3448cf31c7233ec065402381f21184785809b054e01cc06585890046030471080d3183611f47b58495081a02ea069c13d1a9a068a060c0731616032a04dc09b0af6032a04dc58902a211840874023804602c4790842b03fa1dcc3c140638e2a02c2017c02f00ca05b40298d1d0182018c04d40c182da09dc136846112c202a601180b080c705b413b826d053a0a9c0f78150805f030414e816d0262027c0548a8f005e03f4031829f053a0374060816d0262027c054812705f601b422786a8818309dc2e7827d018215f412440c18e2a336c05840a9826202bc054809f151e40f40da4075879e01d205fc3d10139020e1b9802480f703040e74059822e0df40e8404381a601ec041402b8042003e07f817f0e5a003c11b80ec801f010c07f8177001e1cb483484cf021640440ed82ed00b1003e0bb804301fe040c05f872d053e41a426781430432085c123800f0055035e19180b08087133c0218055028e02fa048c20702a1010e267817703ba02442c7804302ae070a048c091163e01ec0ef81c701ae15aa048c07b03be071c0a8859701ae02442af855d178d01ee03d84f900f301e40f140ff81fe073a05fc15b03ce05340de8183039e02fc0b1c0b903a502fe06b80bf02c1056e13181c90161055e08680c6829f07540a841298692070208cc1f50849013e027806c816302c412f40db995e0542058c0b1016702cc13740b181b60a4c242822b1762064c0b38157023204a4133814f0352056c0b5817b01621094152844b049e0e940f583a682b7036c149822b029e06a40468157023200c40a8812904ce2ec40b38181040e1c9c01082b10272066c065823b0ec102c6018815108ce12046d380cb0476141c05881598d5e16920a7c0db0526055c0a7811882af036c149822b1762059c0c9848520da06a46578151073a005406582a51b4e15f40b140e380c60b6a06dc48d02ae099c2bf82b101c6014c076823901b6320c55740e382ae099c002822b0af6032c07180050456056c0ac867482af05c4137822f019640840ab815a82e3109c246822b000a05c4029896501d908be246807302a209fc115800500a6081c076822f0c1a))) (q (q (ReplayFast.packedGroup 5 0x25400683af00fa014c2058f0b01de37e402d806b003a046c03b83fb1c9a34f4104803b00621b6c05181d912ea0102004c00b06f200cc0048153018a044401384b305290036019800c8027096400940778aae088a000c557000101a62ab8068800f001c0a8407584b2059a038c1f7016101b605b815080cf02c421d815080c7096403140579d1a02c202acee70161013e1ea8150809b152c0a8404789c60542022c1010161010613980b0802b002c02083d7004602640a8802106ee173c63b809f0412010c017804b002a3b9c0094041804602640004027855e0022011c02301220a1c0dc40238066008c047800b06f2098404882e5000d008e0bb80270066002c04b81bf0046013c0b281f0804f002c1bc82610066025c74c8aa5009a01c2005c045008e01140208033001a0d5402b806707b202d41d0815117822d1c5e58209004e015401d802f005a2e942c2800a80af015c033c045008200cc03d800f03860084111821500cd015e11980450aa601ec00780210316088426f80a6808f058c0de404580da01040198053001a085412e81b900ae04b4057828303620114023405780a60a9402b406d8082014c245806d0446028408c800080db014c05a818e80a315f40044047826a01b2020c257195e0544052804700660a441eb8485046601040284057836e02e40924051884a137c0284047995e01140908471006600341c4844b090a01e2022c18b00ed01061fc8294806700dc0228041008e0d6c2718032808f0104066404581e601060208329006d01061bc807e807b010c01d80e11cb900e626f8243027d00ce020827a804b00e400d80450066009401e80ab008a00e40198025007a006c047813b1d120fd42b981d71572358a01ec01b011e04ec02c800d099e076c0ee81d707f200f42b98e88807b00f40958057023604b2012c0330036023c1868025039601d40a1804680eb3a04022801b015500ce022800d003600ca01cc045001a006c03a8033806600e40554075808a05dc2428075004a086c65783f500f3358c06340758036023c785848503c2072c7af81d680cb07340a840478ae6075a022c1a50042006c047824d09be051a01ec053038900e601c803303a20774023400d8402006c01e8039021a003400d80c9008900f6041801b019201e2009c0630059003603a801b0192009410f800d007200f40e8858100ca004c1144075803601d40a88caf0ad201e603b81170072398203ac5570036032401280390309006e00d861100ea044c0c580ee80eb006c09f8610807f083c0a8401b803615fc79e402b806a0edc021401b807e01e400d829f03f207cc212401b82a6) (ReplayFast.packedGroup 4 0xbc01a800f002200b402980730be6019c00580d7000d004600080050012004400183f3029d0046098800e801300040028003007e006401a80110076176c3438639001a00bc00b80cb0b0e005402b82cd047e092c03680f51e6100160008019000a00440154003829e000c00c801b0052007402180250011007612a86b08013000400c8035003600ec014804900121e74051803105ba3654221840a8037000400c8011008600d4353879d0061000e00090630005006602380de801b01347a4400b8002418c06680f3031209ea004c06f0111000e000811f000603440c4819e80030034011800100760f4c00540018046007401b800d000200241e88069020a04a40bd81e500ba006c02c40098046002400e800d003211c4000849d009600dc061801f004e08747838062804f079c0f68317031a389c07240238412003200ec019001a01ac00080be80330294006c00d008e053c010805f00a2032c06d8203009e006401e400d81b60052004c00901b6003400ac053001f003c0238020801b0024027800d0012036c00c800a801b0024032804500e1002e000809c8013081c02a8020800300040118020800300041eb8485001600cc04b80951e160054030801d07f600e2000c009008e0004074807c8013011c00580330012032c1bb8087012e)) (q (ReplayFast.packedGroup 3 0x1401d80090086000c0bd84871e7e08fa001c001000a00ec22e86810d1231ac001857b002200c2002c0010006001c002804b0016010c09c857b1b4e0084018906f02d5002e0058778800b33e4001c001019611a400280070b1a000c006804b1dea0562006c0010006001c2c684a1093e00c400686af0d72003c33d804302d629cc076400d801a0002001c03b0002000c065401188c60002004c00108ba0d04004400780aa001c010400d801a032a000c0b30001000e0848002801f06b4001400d8266000a005c3bd0005002677e8002800f081c00140058a0e000a000c0010069000e00080190012010c0028003001a) (ReplayFast.packedGroup 1 0x5980010b9e00ba000c0010b76001c2c6800500761174001802d002601d44a14003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25116 : (runProg 6 (evenMask 217) (s25116,get4 s25116 0) p25116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h30 h64 h76 h78 h87 h88 h91 h92 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u122 := (R (R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124) u128 128)
  have u116 := (R (R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124) u128 128)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have u114 := (R u122 (R u116 (R u113 Z2550 113) 116) 122)
  have u52 := (R u116 Z2628 116)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s25116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5141 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5762,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2177,(R Z7601 u30 30),Z2177,Z2177⟩,Z3465⟩,⟨⟨(R u65 Z237 65),Z5241,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1515,Z6086,Z1515,Z1515⟩,(R u45 (R u43 Z2394 43) 45),Z3735⟩,⟨⟨(R u109 Z660 109),Z5367,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1772,(R (R Z6650 u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2726 113),Z4228⟩,⟨⟨(R u24 Z1001 24),Z5501,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1990,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1990,Z1990⟩,(R u122 Z2991 122),Z4652⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5161 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1305,Z5782,Z1305,Z1305⟩,⟨(R u43 Z2224 43),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3525⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5271,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1570 u78 78),Z6222,(R Z1570 u78 78),(R Z1570 u78 78)⟩,(R (R Z2486 u108 108) u128 128),Z3825⟩,⟨⟨Z752,Z5391,Z752,Z752⟩,⟨Z1850,(R (R Z6792 u64 64) u128 128),Z1850,Z1850⟩,Z2774,Z4296⟩,⟨⟨Z1077,Z5610,Z1077,Z1077⟩,⟨Z2032,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2032,Z2032⟩,Z3153,(R Z5058 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5182 u78 78),Z87,Z87⟩,⟨(R u122 Z1352 122),Z5822,(R u122 Z1352 122),(R u122 Z1352 122)⟩,(R u109 Z2316 109),Z3613⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5293,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6318,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,(R (R u113 Z2521 113) u114 114),Z3882⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5433,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),(R (R Z6923 u16 16) u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2817 87),Z4468⟩,⟨⟨Z1128,Z5708,Z1128,Z1128⟩,⟨(R u8 Z2059 8),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R Z3235 u64 64),(R Z5079 u78 78)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5206,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1491 u30 30),Z5855,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 Z2333 45),Z3672⟩,⟨⟨(R u76 Z501 76),Z5319,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6540 u92 92),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u124 (R u116 Z2671 116) 124),(R Z4170 u78 78)⟩,⟨⟨Z936,Z5472,Z936,Z936⟩,⟨Z1955,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1955,Z1955⟩,(R (R Z2861 u52 52) u64 64),Z4568⟩,⟨⟨(R u87 Z1188 87),Z5741,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2086,(R Z7449 u92 92),Z2086,Z2086⟩,Z3372,(R Z5098 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5146 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z5767,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u122 Z2201 122),(R (R Z7629 u64 64) u128 128),(R u122 Z2201 122),(R u122 Z2201 122)⟩,Z3495⟩,⟨⟨(R u8 Z249 8),Z5246,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1547,(R Z6108 u16 16),Z1547,Z1547⟩,(R u109 (R u107 Z2420 107) 109),Z3759⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5372,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1780 u114 114),(R (R Z6698 u64 64) u128 128),(R Z1780 u114 114),(R Z1780 u114 114)⟩,Z2749,Z4236⟩,⟨⟨(R u116 Z1025 116),Z5508,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1994,(R (R Z7201 u64 64) u128 128),Z1994,Z1994⟩,(R u45 Z3115 45),Z4676⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5167 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1315,Z5789,Z1315,Z1315⟩,⟨(R u43 Z2244 43),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3553⟩,⟨⟨(R u87 Z340 87),Z5276,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1576,(R (R Z6256 u16 16) u92 92),Z1576,Z1576⟩,(R u49 Z2495 49),Z3861⟩,⟨⟨(R Z773 u75 75),Z5397,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R Z1862 u52 52),(R Z6850 u30 30),(R Z1862 u52 52),(R Z1862 u52 52)⟩,(R Z2781 u114 114),Z4338⟩,⟨⟨Z1095,Z5615,Z1095,Z1095⟩,⟨Z2046,(R Z7347 u16 16),Z2046,Z2046⟩,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5188 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5828,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,(R u109 Z2321 109),Z3620⟩,⟨⟨(R u1 Z414 1),Z5301,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1613 87),(R (R Z6348 u64 64) u128 128),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2588 49),(R Z4122 u78 78)⟩,⟨⟨Z894,Z5442,Z894,Z894⟩,⟨(R u109 Z1918 109),Z6933,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2821,Z4524⟩,⟨⟨Z1138,Z5712,Z1138,Z1138⟩,⟨(R u8 Z2064 8),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R (R Z3258 u123 123) u128 128),(R Z5083 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5212,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1497,Z5862,Z1497,Z1497⟩,(R u45 Z2337 45),Z3680⟩,⟨⟨(R u76 Z602 76),Z5323,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2681,(R Z4184 u78 78)⟩,⟨⟨(R Z960 u27 27),Z5480,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1966,(R (R Z7021 u64 64) u128 128),Z1966,Z1966⟩,(R u116 Z2878 116),Z4574⟩,⟨⟨(R u87 Z1192 87),Z5746,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2097 u72 72),(R Z7457 u30 30),(R Z2097 u72 72),(R Z2097 u72 72)⟩,Z3399,(R Z5117 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5150 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1278 u27 27),Z5772,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2213 43),(R (R Z7729 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3501⟩,⟨⟨Z267,Z5262,Z267,Z267⟩,⟨Z1554,(R Z6132 u92 92),Z1554,Z1554⟩,(R Z2457 u16 16),Z3763⟩,⟨⟨(R Z696 u30 30),Z5376,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1789 43),(R Z6722 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2756,Z4248⟩,⟨⟨(R Z1063 u23 23),Z5601,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2012,(R (R (R Z7256 u64 64) u92 92) u128 128),Z2012,Z2012⟩,(R u109 Z3137 109),Z4704⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5172 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1338,Z5798,Z1338,Z1338⟩,⟨(R u45 Z2301 45),(R (R Z7822 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3569⟩,⟨⟨Z344,Z5281,Z344,Z344⟩,⟨(R u87 Z1600 87),(R Z6272 u16 16),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u113 Z2511 113),Z3874⟩,⟨⟨(R u76 Z810 76),Z5407,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u116 Z1869 116),(R Z6885 u16 16),(R u116 Z1869 116),(R u116 Z1869 116)⟩,(R Z2786 u114 114),Z4362⟩,⟨⟨Z1102,Z5631,Z1102,Z1102⟩,⟨Z2050,(R (R Z7356 u16 16) u92 92),Z2050,Z2050⟩,Z3193,(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5195,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),Z5834,(R (R u91 (R Z1412 u75 75) 91) u123 123),(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,(R u109 Z2325 109),Z3639⟩,⟨⟨(R Z455 u75 75),Z5306,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨(R u91 Z1617 91),Z6370,(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u113 Z2613 113),(R Z4130 u78 78)⟩,⟨⟨Z908,Z5462,Z908,Z908⟩,⟨(R u109 Z1931 109),(R (R Z6945 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u87 Z2831 87),Z4536⟩,⟨⟨(R Z1142 u88 88),Z5724,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u8 Z2068 8),(R Z7413 u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z3263 u123 123),(R Z5089 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5218,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1504,Z5871,Z1504,Z1504⟩,(R u109 Z2357 109),Z3688⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z5342,(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨Z1742,(R Z6590 u30 30),Z1742,Z1742⟩,(R u49 Z2700 49),Z4204⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z5486,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1979,(R Z7062 u16 16),Z1979,Z1979⟩,(R u124 (R u122 Z2973 122) 124),Z4588⟩,⟨⟨(R (R u87 Z1197 87) u88 88),Z5753,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2101 u72 72),(R (R Z7478 u64 64) u128 128),(R Z2101 u72 72),(R Z2101 u72 72)⟩,Z3454,(R Z5121 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5155 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1284 91),Z5777,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2218 43),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3519⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5267,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1563,Z6178,Z1563,Z1563⟩,Z2476,Z3811⟩,⟨⟨(R Z747 u16 16),Z5381,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z6747 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2763,Z4256⟩,⟨⟨(R u87 Z1070 87),Z5606,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2021,(R (R Z7271 u64 64) u128 128),Z2021,Z2021⟩,(R u109 Z3145 109),Z4718⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5177 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u122 Z1342 122),Z5810,(R u122 Z1342 122),(R u122 Z1342 122)⟩,(R u45 Z2312 45),Z3589⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z5287,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u91 Z1604 91),Z6296,(R u91 Z1604 91),(R u91 Z1604 91)⟩,(R u113 Z2516 113),Z3878⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5413,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u116 Z1879 116),(R (R Z6900 u64 64) u128 128),(R u116 Z1879 116),(R u116 Z1879 116)⟩,Z2804,Z4430⟩,⟨⟨(R u24 Z1111 24),Z5646,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2054,(R (R Z7364 u16 16) u30 30),Z2054,Z2054⟩,(R Z3208 u128 128),(R Z5073 u78 78)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5200,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1466,Z5846,Z1466,Z1466⟩,Z2329,Z3654⟩,⟨⟨(R u76 Z488 76),Z5314,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z6448 u64 64) u128 128),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u116 Z2660 116),(R Z4150 u78 78)⟩,⟨⟨(R Z931 u114 114),Z5467,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1947,(R (R Z6970 u64 64) u128 128),Z1947,Z1947⟩,Z2843,Z4554⟩,⟨⟨(R Z1147 u88 88),Z5728,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2078,(R (R Z7422 u64 64) u128 128),Z2078,Z2078⟩,Z3324,(R Z5094 u78 78)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5237,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1509,(R Z5994 u30 30),Z1509,Z1509⟩,(R u109 Z2363 109),Z3712⟩,⟨⟨(R u45 Z628 45),Z5350,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1755,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1755,Z1755⟩,(R u113 Z2714 113),Z4216⟩,⟨⟨(R u24 Z990 24),Z5494,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1985,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1985,Z1985⟩,(R u122 Z2979 122),Z4624⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),Z5757,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7584,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3460,(R Z5126 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5142 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5763,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2178 u58 58),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3467⟩,⟨⟨(R u65 Z239 65),Z5242,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1516,(R (R Z6097 u64 64) u128 128),Z1516,Z1516⟩,(R u45 (R u43 Z2395 43) 45),Z3739⟩,⟨⟨(R u109 Z663 109),Z5368,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1775,Z6664,Z1775,Z1775⟩,Z2731,Z4230⟩,⟨⟨(R u24 Z1006 24),Z5502,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1991,Z7189,Z1991,Z1991⟩,(R u122 (R Z2997 u114 114) 122),Z4656⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5164 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,Z5784,Z1307,Z1307⟩,⟨(R u107 Z2235 107),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3545⟩,⟨⟨Z300,Z5272,Z300,Z300⟩,⟨(R Z1571 u78 78),(R (R Z6232 u64 64) u128 128),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u49 Z2490 49),Z3829⟩,⟨⟨Z753,Z5393,Z753,Z753⟩,⟨Z1852,(R (R Z6805 u64 64) u128 128),Z1852,Z1852⟩,Z2775,Z4312⟩,⟨⟨(R u87 Z1082 87),Z5611,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2041,(R (R Z7323 u16 16) u30 30),Z2041,Z2041⟩,Z3158,(R Z5060 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5183 u78 78),Z88,Z88⟩,⟨(R u122 Z1353 122),Z5823,(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u109 Z2317 109),Z3614⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5296,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u91 Z1610 91),Z6320,(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u49 Z2528 49),Z3884⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5437,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1899 45),(R Z6926 u16 16),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2818,Z4514⟩,⟨⟨Z1129,Z5709,Z1129,Z1129⟩,⟨Z2060,(R Z7384 u16 16),Z2060,Z2060⟩,(R Z3236 u64 64),(R Z5080 u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5207,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1493,Z5856,Z1493,Z1493⟩,(R u45 Z2334 45),Z3674⟩,⟨⟨(R Z510 u78 78),Z5320,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z6542 u92 92),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,(R u124 (R u116 Z2672 116) 124),(R Z4172 u78 78)⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5473,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1959,Z7012,Z1959,Z1959⟩,(R u116 Z2867 116),Z4570⟩,⟨⟨(R u87 Z1189 87),Z5742,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2087,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2087,Z2087⟩,Z3375,(R Z5100 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5147 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z5768,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨(R Z2203 u108 108),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3496⟩,⟨⟨(R u8 Z261 8),Z5258,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1549,Z6110,Z1549,Z1549⟩,(R u109 (R u107 Z2421 107) 109),Z3760⟩,⟨⟨(R Z693 u16 16),Z5373,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1781 u114 114),(R (R Z6706 u64 64) u128 128),(R Z1781 u114 114),(R Z1781 u114 114)⟩,Z2750,Z4238⟩,⟨⟨(R u116 Z1031 116),Z5598,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1995,Z7223,Z1995,Z1995⟩,(R u45 Z3117 45),Z4680⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5168 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1321,Z5791,Z1321,Z1321⟩,⟨(R u43 Z2247 43),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3557⟩,⟨⟨Z341,Z5277,Z341,Z341⟩,⟨Z1582,(R (R Z6258 u16 16) u30 30),Z1582,Z1582⟩,(R u49 Z2496 49),Z3866⟩,⟨⟨(R Z775 u75 75),Z5403,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1863 u52 52),(R (R (R Z6855 u30 30) u64 64) u128 128),(R Z1863 u52 52),(R Z1863 u52 52)⟩,(R Z2782 u114 114),Z4340⟩,⟨⟨(R u24 Z1096 24),Z5616,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2047,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2047,Z2047⟩,(R (R Z3182 u30 30) u64 64),(R Z5065 u78 78)⟩⟩,⟨⟨⟨Z113,(R Z5189 u78 78),Z113,Z113⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),Z5830,(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,(R u109 Z2322 109),Z3632⟩,⟨⟨(R u65 Z437 65),Z5302,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1614,(R Z6362 u92 92),Z1614,Z1614⟩,(R u116 (R u113 Z2602 113) 116),(R Z4124 u78 78)⟩,⟨⟨Z904,Z5454,Z904,Z904⟩,⟨(R u109 Z1924 109),(R Z6937 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u87 Z2822 87),Z4528⟩,⟨⟨Z1139,Z5713,Z1139,Z1139⟩,⟨(R u8 Z2065 8),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R (R Z3260 u123 123) u128 128),(R Z5084 u78 78)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5214,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1498,Z5864,Z1498,Z1498⟩,(R u45 Z2338 45),Z3682⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z5325,(R (R u76 (R Z613 u75 75) 76) u108 108),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2682 49),Z4192⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z5481,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1967,(R (R Z7026 u64 64) u128 128),Z1967,Z1967⟩,(R (R Z2890 u88 88) u128 128),Z4575⟩,⟨⟨(R u87 Z1193 87),Z5748,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2098 u72 72),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z3413,(R Z5118 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5151 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1279,Z5773,Z1279,Z1279⟩,⟨(R u43 Z2214 43),(R (R Z7733 u30 30) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3503⟩,⟨⟨Z272,Z5263,Z272,Z272⟩,⟨Z1556,Z6158,Z1556,Z1556⟩,(R (R Z2458 u16 16) u64 64),Z3764⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5377,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),(R (R Z6730 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2757,Z4250⟩,⟨⟨(R Z1064 u23 23),Z5602,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2017,(R Z7257 u30 30),Z2017,Z2017⟩,(R u109 Z3139 109),Z4706⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5173 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1339,Z5801,Z1339,Z1339⟩,⟨(R u45 Z2309 45),(R (R Z7839 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3570⟩,⟨⟨(R u87 Z345 87),Z5283,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1601,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1601,Z1601⟩,(R u113 Z2512 113),Z3875⟩,⟨⟨Z813,Z5408,Z813,Z813⟩,⟨Z1870,(R Z6892 u30 30),Z1870,Z1870⟩,Z2787,Z4364⟩,⟨⟨Z1105,Z5639,Z1105,Z1105⟩,⟨Z2051,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2051,Z2051⟩,(R u122 Z3202 122),(R Z5069 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5197,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1424,Z5837,Z1424,Z1424⟩,(R u109 Z2326 109),Z3641⟩,⟨⟨Z459,Z5308,Z459,Z459⟩,⟨(R u87 Z1618 87),Z6390,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2614 113),(R Z4132 u78 78)⟩,⟨⟨Z920,Z5464,Z920,Z920⟩,⟨(R u109 Z1936 109),(R Z6962 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u87 Z2833 87),Z4540⟩,⟨⟨(R Z1143 u88 88),Z5725,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u8 Z2069 8),(R Z7414 u30 30),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z3318,(R Z5091 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5220,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1505,Z5972,Z1505,Z1505⟩,(R u109 Z2358 109),Z3707⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z5345,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1745,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1745,Z1745⟩,(R u113 Z2708 113),Z4210⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z5487,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1981,(R Z7098 u30 30),Z1981,Z1981⟩,(R u124 (R u122 Z2975 122) 124),Z4592⟩,⟨⟨(R (R u87 Z1198 87) u88 88),Z5754,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7485 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3455,(R Z5122 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5156 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1286,Z5778,Z1286,Z1286⟩,⟨(R u43 Z2221 43),(R (R (R Z7758 u64 64) u92 92) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3521⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5268,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1566 u78 78),(R Z6194 u92 92),(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R (R Z2482 u108 108) u128 128),Z3813⟩,⟨⟨(R Z748 u16 16),Z5388,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1828 107),(R (R Z6770 u16 16) u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2764,Z4272⟩,⟨⟨(R u87 Z1071 87),Z5607,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2022,(R (R Z7289 u64 64) u128 128),Z2022,Z2022⟩,(R u109 Z3147 109),Z4720⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5178 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u122 Z1343 122),Z5813,(R u122 Z1343 122),(R u122 Z1343 122)⟩,(R u109 Z2313 109),Z3591⟩,⟨⟨(R u8 Z357 8),Z5288,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 Z1605 91),(R Z6310 u92 92),(R u91 Z1605 91),(R u91 Z1605 91)⟩,(R u113 Z2517 113),Z3879⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5414,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u116 Z1882 116),Z6902,(R u116 Z1882 116),(R u116 Z1882 116)⟩,(R Z2809 u23 23),Z4432⟩,⟨⟨Z1114,Z5648,Z1114,Z1114⟩,⟨(R u8 Z2056 8),(R (R Z7366 u16 16) u30 30),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z3211,(R Z5075 u78 78)⟩⟩,⟨⟨⟨Z141,Z5202,Z141,Z141⟩,⟨Z1477,Z5849,Z1477,Z1477⟩,(R u45 Z2330 45),Z3656⟩,⟨⟨(R u76 Z489 76),Z5316,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1654,(R (R Z6530 u64 64) u128 128),Z1654,Z1654⟩,(R u116 Z2661 116),(R Z4164 u78 78)⟩,⟨⟨(R Z932 u114 114),Z5468,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1949,(R (R (R Z7000 u64 64) u92 92) u128 128),Z1949,Z1949⟩,(R u24 Z2844 24),Z4562⟩,⟨⟨(R u87 Z1185 87),Z5731,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2080,Z7436,Z2080,Z2080⟩,Z3325,(R Z5095 u78 78)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5238,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1510,(R Z6066 u30 30),Z1510,Z1510⟩,(R Z2381 u78 78),Z3713⟩,⟨⟨(R u45 Z634 45),Z5351,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1756,Z6616,Z1756,Z1756⟩,(R u113 Z2718 113),Z4218⟩,⟨⟨(R u24 Z994 24),Z5497,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1987,Z7152,Z1987,Z1987⟩,(R u124 (R u122 Z2984 122) 124),Z4626⟩,⟨⟨(R u24 Z1214 24),Z5759,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7593 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3462,(R Z5138 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5143 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1219 24),Z5764,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2180 u58 58),Z7608,(R Z2180 u58 58),(R Z2180 u58 58)⟩,Z3488⟩,⟨⟨Z244,Z5243,Z244,Z244⟩,⟨Z1518,(R (R Z6098 u64 64) u128 128),Z1518,Z1518⟩,(R u109 (R u107 Z2409 107) 109),Z3756⟩,⟨⟨(R u109 Z664 109),Z5369,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1778 u114 114),(R (R Z6669 u64 64) u128 128),(R Z1778 u114 114),(R Z1778 u114 114)⟩,Z2734,Z4232⟩,⟨⟨Z1018,Z5504,Z1018,Z1018⟩,⟨Z1992,Z7194,Z1992,Z1992⟩,Z3105,Z4668⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5165 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1309,Z5785,Z1309,Z1309⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R Z7783 u30 30),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,Z3546⟩,⟨⟨(R u8 Z309 8),Z5273,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1572,(R Z6236 u16 16),Z1572,Z1572⟩,(R u49 Z2491 49),Z3830⟩,⟨⟨Z758,Z5395,Z758,Z758⟩,⟨(R Z1858 u52 52),(R Z6809 u30 30),(R Z1858 u52 52),(R Z1858 u52 52)⟩,Z2776,Z4330⟩,⟨⟨(R u87 Z1083 87),Z5612,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2043,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2043,Z2043⟩,(R (R Z3179 u58 58) u64 64),(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5185 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1354 u92 92),Z5824,(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2319 109),Z3615⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5298,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u91 Z1611 91),Z6334,(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R u49 Z2529 49),Z3885⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5438,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1905 45),(R Z6928 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2819,Z4516⟩,⟨⟨Z1130,Z5710,Z1130,Z1130⟩,⟨(R u8 Z2062 8),(R Z7385 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z3237,(R Z5081 u78 78)⟩⟩,⟨⟨⟨Z177,Z5209,Z177,Z177⟩,⟨Z1494,Z5858,Z1494,Z1494⟩,(R u45 Z2335 45),Z3675⟩,⟨⟨(R u43 Z525 43),Z5321,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6554 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u124 (R u116 Z2674 116) 124),(R Z4174 u78 78)⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z5477,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1962,(R (R Z7015 u64 64) u128 128),Z1962,Z1962⟩,Z2869,Z4572⟩,⟨⟨(R u87 Z1190 87),Z5743,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2089,(R Z7453 u30 30),Z2089,Z2089⟩,Z3378,(R Z5101 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5148 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1254,Z5769,Z1254,Z1254⟩,⟨(R u43 Z2210 43),(R Z7697 u30 30),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3498⟩,⟨⟨(R u8 Z262 8),Z5259,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1550,Z6114,Z1550,Z1550⟩,Z2435,Z3761⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5374,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1782 u114 114),Z6713,(R Z1782 u114 114),(R Z1782 u114 114)⟩,Z2754,Z4240⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5599,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1996,Z7240,Z1996,Z1996⟩,(R u45 Z3121 45),Z4692⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5170 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1330 u30 30) u58 58),Z5792,(R (R Z1330 u30 30) u58 58),(R (R Z1330 u30 30) u58 58)⟩,⟨(R u45 Z2299 45),(R (R Z7807 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3559⟩,⟨⟨(R u87 Z342 87),Z5278,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1588,(R (R Z6260 u16 16) u30 30),Z1588,Z1588⟩,(R u49 Z2499 49),Z3868⟩,⟨⟨(R Z776 u75 75),Z5404,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u116 Z1866 116),(R (R Z6862 u64 64) u128 128),(R u116 Z1866 116),(R u116 Z1866 116)⟩,(R Z2783 u114 114),Z4344⟩,⟨⟨(R u24 Z1098 24),Z5624,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2048,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2048,Z2048⟩,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5192 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),Z5831,(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,(R u109 Z2323 109),Z3633⟩,⟨⟨(R u65 Z440 65),Z5303,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6364 u92 92),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,(R u116 (R u113 Z2604 113) 116),(R Z4126 u78 78)⟩,⟨⟨Z905,Z5458,Z905,Z905⟩,⟨(R u109 Z1925 109),Z6938,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u87 Z2823 87),Z4530⟩,⟨⟨Z1140,Z5715,Z1140,Z1140⟩,⟨Z2066,(R (R Z7410 u64 64) u128 128),Z2066,Z2066⟩,(R Z3261 u128 128),(R Z5086 u78 78)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5216,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1499,Z5865,Z1499,Z1499⟩,(R u45 Z2339 45),Z3683⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z5326,(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6570 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2688 49),Z4194⟩,⟨⟨(R u87 Z968 87),Z5483,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1969,(R (R Z7033 u64 64) u128 128),Z1969,Z1969⟩,(R u122 (R u113 Z2924 113) 122),Z4582⟩,⟨⟨(R u87 Z1194 87),Z5749,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2099 u72 72),Z7464,(R Z2099 u72 72),(R Z2099 u72 72)⟩,Z3451,(R Z5119 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5152 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1281 91),Z5774,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u43 Z2216 43),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3506⟩,⟨⟨Z283,Z5264,Z283,Z283⟩,⟨Z1558,(R (R Z6168 u64 64) u128 128),Z1558,Z1558⟩,(R (R Z2459 u16 16) u64 64),Z3773⟩,⟨⟨Z724,Z5378,Z724,Z724⟩,⟨(R u107 Z1818 107),(R Z6732 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2759,Z4252⟩,⟨⟨(R Z1065 u23 23),Z5603,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2018,(R Z7261 u30 30),Z2018,Z2018⟩,(R u109 Z3141 109),Z4708⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5174 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u122 Z1340 122),Z5803,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u45 Z2310 45),(R (R Z7841 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3583⟩,⟨⟨(R u87 Z346 87),Z5284,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1602,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1602,Z1602⟩,(R u113 Z2513 113),Z3876⟩,⟨⟨(R u76 Z822 76),Z5410,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u116 Z1873 116),Z6895,(R u116 Z1873 116),(R u116 Z1873 116)⟩,Z2795,Z4425⟩,⟨⟨(R u24 Z1107 24),Z5643,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2052,(R (R Z7362 u16 16) u30 30),Z2052,Z2052⟩,(R u122 Z3203 122),(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5198,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),Z5839,(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,(R u109 Z2327 109),Z3652⟩,⟨⟨Z478,Z5309,Z478,Z478⟩,⟨Z1625,(R (R Z6398 u64 64) u128 128),Z1625,Z1625⟩,(R u113 Z2617 113),(R Z4146 u78 78)⟩,⟨⟨Z926,Z5465,Z926,Z926⟩,⟨Z1943,Z6963,Z1943,Z1943⟩,Z2834,Z4548⟩,⟨⟨(R Z1144 u88 88),Z5726,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2076,Z7415,Z2076,Z2076⟩,Z3321,(R Z5092 u78 78)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5221,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1506,(R Z5990 u92 92),Z1506,Z1506⟩,(R u109 Z2360 109),Z3708⟩,⟨⟨Z618,Z5347,Z618,Z618⟩,⟨Z1746,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1746,Z1746⟩,(R u113 Z2712 113),Z4212⟩,⟨⟨(R u91 Z982 91),Z5490,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1982,(R Z7139 u30 30),Z1982,Z1982⟩,(R u124 (R u122 Z2976 122) 124),Z4596⟩,⟨⟨(R (R u87 Z1199 87) u88 88),Z5755,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7532 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3456,(R Z5123 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5158 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1292 91),Z5779,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2222 43),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3522⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5269,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1568 u78 78),(R Z6198 u30 30),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R Z2483 u108 108),Z3817⟩,⟨⟨(R Z749 u16 16),Z5389,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1833,(R Z6773 u16 16),Z1833,Z1833⟩,Z2769,Z4274⟩,⟨⟨(R u87 Z1072 87),Z5608,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2023,(R (R Z7298 u16 16) u30 30),Z2023,Z2023⟩,(R u109 Z3150 109),Z4732⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5179 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1350,Z5816,Z1350,Z1350⟩,(R u109 Z2314 109),Z3595⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5290,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u87 Z1606 87),(R Z6312 u92 92),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u113 Z2518 113),Z3880⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5417,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1885 u108 108),Z6913,(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R Z2810 u23 23),Z4444⟩,⟨⟨Z1126,Z5649,Z1126,Z1126⟩,⟨Z2057,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2057,Z2057⟩,(R Z3232 u64 64),(R Z5077 u78 78)⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5203,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1489 u30 30),Z5852,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 Z2331 45),Z3668⟩,⟨⟨(R u76 Z499 76),Z5317,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z6534 u30 30) u92 92),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R u124 (R u116 Z2662 116) 124),(R Z4166 u78 78)⟩,⟨⟨(R Z933 u114 114),Z5469,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1950,(R Z7003 u30 30),Z1950,Z1950⟩,(R u24 Z2850 24),Z4564⟩,⟨⟨(R u87 Z1186 87),Z5738,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2081,Z7440,Z2081,Z2081⟩,Z3328,(R Z5096 u78 78)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5239,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1513,Z6070,Z1513,Z1513⟩,(R u45 (R u43 Z2383 43) 45),Z3715⟩,⟨⟨(R u109 Z657 109),Z5363,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1768,(R (R Z6626 u64 64) u128 128),Z1768,Z1768⟩,(R u113 Z2719 113),Z4220⟩,⟨⟨(R u24 Z995 24),Z5498,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1988,(R (R Z7162 u64 64) u128 128),Z1988,Z1988⟩,(R u124 (R u122 Z2985 122) 124),Z4628⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),Z5760,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2155,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2155,Z2155⟩,Z3463,(R Z5139 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5144 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5766,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u122 Z2200 122),(R (R Z7611 u64 64) u128 128),(R u122 Z2200 122),(R u122 Z2200 122)⟩,Z3491⟩,⟨⟨Z247,Z5245,Z247,Z247⟩,⟨Z1546,Z6102,Z1546,Z1546⟩,(R u109 (R u107 Z2419 107) 109),Z3758⟩,⟨⟨(R Z665 u78 78),Z5371,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1779,(R (R Z6670 u64 64) u128 128),Z1779,Z1779⟩,Z2748,Z4234⟩,⟨⟨(R u116 Z1019 116),Z5505,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1993,Z7198,Z1993,Z1993⟩,(R u45 Z3108 45),Z4672⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5166 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1310,Z5788,Z1310,Z1310⟩,⟨(R u43 Z2243 43),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3547⟩,⟨⟨Z315,Z5275,Z315,Z315⟩,⟨Z1575,(R Z6244 u16 16),Z1575,Z1575⟩,(R u49 Z2492 49),Z3854⟩,⟨⟨(R Z772 u75 75),Z5396,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1859,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1859,Z1859⟩,Z2780,Z4332⟩,⟨⟨Z1093,Z5613,Z1093,Z1093⟩,⟨Z2044,(R (R Z7344 u16 16) u30 30),Z2044,Z2044⟩,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z5063 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5186 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1397 91),Z5827,(R u91 Z1397 91),(R u91 Z1397 91)⟩,(R u109 Z2320 109),Z3618⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5299,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u87 Z1612 87),(R (R Z6346 u64 64) u128 128),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2532 49),Z3886⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5441,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1913,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1913,Z1913⟩,(R u87 Z2820 87),Z4520⟩,⟨⟨Z1131,Z5711,Z1131,Z1131⟩,⟨Z2063,(R Z7392 u16 16),Z2063,Z2063⟩,Z3252,(R Z5082 u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5211,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1495,Z5859,Z1495,Z1495⟩,(R u45 Z2336 45),Z3677⟩,⟨⟨(R u43 Z530 43),Z5322,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6558 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u116 (R Z2677 u114 114) 116),(R Z4182 u78 78)⟩,⟨⟨(R Z959 u23 23),Z5479,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1965,Z7016,Z1965,Z1965⟩,(R u116 Z2872 116),Z4573⟩,⟨⟨(R u87 Z1191 87),Z5745,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2092,(R Z7455 u30 30),Z2092,Z2092⟩,Z3392,(R Z5116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5149 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1275 u27 27),Z5770,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u43 Z2212 43),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3500⟩,⟨⟨(R u8 Z263 8),Z5260,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1552,(R Z6130 u92 92),Z1552,Z1552⟩,(R Z2456 u64 64),Z3762⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5375,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1784,(R Z6715 u16 16),Z1784,Z1784⟩,Z2755,Z4246⟩,⟨⟨Z1042,Z5600,Z1042,Z1042⟩,⟨Z2006,(R (R Z7247 u64 64) u128 128),Z2006,Z2006⟩,(R u109 Z3134 109),Z4702⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5171 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1332 u30 30) u58 58),Z5795,(R (R Z1332 u30 30) u58 58),(R (R Z1332 u30 30) u58 58)⟩,⟨(R u45 Z2300 45),(R (R Z7814 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3566⟩,⟨⟨(R u87 Z343 87),Z5280,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1599 91),(R Z6264 u16 16),(R u91 Z1599 91),(R u91 Z1599 91)⟩,(R u49 Z2505 49),Z3873⟩,⟨⟨(R u76 Z809 76),Z5406,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1867,(R (R Z6873 u64 64) u128 128),Z1867,Z1867⟩,(R Z2785 u114 114),Z4352⟩,⟨⟨(R u24 Z1099 24),Z5628,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2049,(R (R Z7354 u16 16) u92 92),Z2049,Z2049⟩,(R u122 Z3191 122),(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5193,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),Z5833,(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,(R u109 Z2324 109),Z3635⟩,⟨⟨(R u65 Z449 65),Z5305,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6366 u30 30),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,(R u116 (R u113 Z2605 113) 116),(R Z4128 u78 78)⟩,⟨⟨Z906,Z5459,Z906,Z906⟩,⟨(R u109 Z1930 109),Z6942,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u87 Z2828 87),Z4532⟩,⟨⟨Z1141,Z5716,Z1141,Z1141⟩,⟨(R u8 Z2067 8),Z7412,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R (R Z3262 u123 123) u128 128),(R Z5087 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5217,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1503,Z5868,Z1503,Z1503⟩,(R u109 Z2356 109),Z3684⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z5341,(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨Z1731,(R Z6574 u30 30),Z1731,Z1731⟩,(R u49 Z2694 49),Z4196⟩,⟨⟨(R u91 Z970 91),Z5484,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1976,(R (R Z7059 u16 16) u30 30),Z1976,Z1976⟩,(R u122 (R u113 Z2928 113) 122),Z4586⟩,⟨⟨(R (R u87 Z1196 87) u88 88),Z5752,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2100 u72 72),(R (R Z7467 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z3452,(R Z5120 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5153 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1283 91),Z5775,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2217 43),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3517⟩,⟨⟨Z292,Z5266,Z292,Z292⟩,⟨Z1560,Z6174,Z1560,Z1560⟩,(R (R Z2460 u16 16) u64 64),Z3810⟩,⟨⟨(R Z746 u16 16),Z5380,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1819 107),(R Z6739 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2762,Z4254⟩,⟨⟨Z1067,Z5604,Z1067,Z1067⟩,⟨Z2020,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2020,Z2020⟩,(R u109 Z3143 109),Z4716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5176 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z5807,Z1341,Z1341⟩,⟨(R u45 Z2311 45),(R (R Z7850 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3585⟩,⟨⟨(R Z348 u72 72),Z5286,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z6294,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,(R u113 Z2515 113),Z3877⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5411,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u116 Z1875 116),Z6897,(R u116 Z1875 116),(R u116 Z1875 116)⟩,Z2801,Z4427⟩,⟨⟨(R u24 Z1108 24),Z5645,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u8 Z2053 8),(R (R Z7363 u16 16) u30 30),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z3204,(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5199,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1438 u12 12) u27 27) u60 60),Z5842,(R (R (R Z1438 u12 12) u27 27) u60 60),(R (R (R Z1438 u12 12) u27 27) u60 60)⟩,(R u109 Z2328 109),Z3653⟩,⟨⟨(R Z480 u12 12),Z5312,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u24 Z1630 24),(R (R Z6446 u64 64) u128 128),(R u24 Z1630 24),(R u24 Z1630 24)⟩,(R u124 (R u116 Z2659 116) 124),(R Z4148 u78 78)⟩,⟨⟨Z930,Z5466,Z930,Z930⟩,⟨Z1946,Z6967,Z1946,Z1946⟩,Z2840,Z4552⟩,⟨⟨(R Z1145 u88 88),Z5727,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2077,Z7419,Z2077,Z2077⟩,Z3322,(R Z5093 u78 78)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5236,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1507,(R Z5992 u92 92),Z1507,Z1507⟩,(R u109 Z2361 109),Z3710⟩,⟨⟨(R u45 Z622 45),Z5348,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1754,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1754,Z1754⟩,(R u113 Z2713 113),Z4214⟩,⟨⟨Z989,Z5492,Z989,Z989⟩,⟨Z1984,(R Z7141 u30 30),Z1984,Z1984⟩,(R u122 Z2978 122),Z4616⟩,⟨⟨(R u24 Z1212 24),Z5756,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3458,(R Z5125 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5160 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1293 91),Z5781,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2223 43),(R Z7770 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3524⟩,⟨⟨(R Z298 u78 78),Z5270,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1569 u78 78),Z6218,(R Z1569 u78 78),(R Z1569 u78 78)⟩,(R (R Z2484 u108 108) u128 128),Z3823⟩,⟨⟨Z750,Z5390,Z750,Z750⟩,⟨Z1837,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1837,Z1837⟩,Z2770,Z4288⟩,⟨⟨Z1076,Z5609,Z1076,Z1076⟩,⟨Z2029,(R Z7301 u16 16),Z2029,Z2029⟩,(R u109 Z3151 109),(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5181 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u122 Z1351 122),Z5819,(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u109 Z2315 109),Z3596⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5291,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R u87 Z1607 87),(R Z6314 u30 30),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2520 113),Z3881⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5432,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,(R (R Z6916 u64 64) u128 128),Z1890,Z1890⟩,Z2815,Z4452⟩,⟨⟨Z1127,Z5652,Z1127,Z1127⟩,⟨(R u8 Z2058 8),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R Z3234 u64 64),(R Z5078 u78 78)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5204,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z1490 u30 30),Z5853,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 Z2332 45),Z3671⟩,⟨⟨(R u76 Z500 76),Z5318,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z6538 u92 92),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(R u124 (R u116 Z2663 116) 124),(R Z4168 u78 78)⟩,⟨⟨(R Z934 u114 114),Z5471,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1953,(R Z7005 u30 30),Z1953,Z1953⟩,(R u24 Z2856 24),Z4566⟩,⟨⟨(R u87 Z1187 87),Z5739,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2083,(R (R Z7443 u64 64) u128 128),Z2083,Z2083⟩,Z3343,(R Z5097 u78 78)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5240,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1514,Z6072,Z1514,Z1514⟩,(R u45 (R u43 Z2393 43) 45),Z3733⟩,⟨⟨(R u109 Z659 109),Z5365,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1770,(R (R Z6628 u64 64) u128 128),Z1770,Z1770⟩,(R u113 Z2720 113),Z4224⟩,⟨⟨(R u24 Z1000 24),Z5499,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1989,(R (R Z7179 u16 16) u30 30),Z1989,Z1989⟩,(R u124 (R u122 Z2988 122) 124),Z4644⟩,⟨⟨(R u24 Z1216 24),Z5761,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2176 u58 58),(R Z7599 u30 30),(R Z2176 u58 58),(R Z2176 u58 58)⟩,Z3464,(R Z5140 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25116 ok25116)
