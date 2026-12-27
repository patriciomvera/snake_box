import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s39446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307490117713936) (lf 8560081975002093977638) (lf 57349)) (node (lf 33538124898341) (lf 9371954890327439704108) (lf 33538124898341) (lf 33538124898341)) (node (lf 3246987285079943315464) (lf 14966636582) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 108807751488355205353373736) (lf 936853185493598220) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 2885787659) (lf 1008911876090232867) (lf 8560118009296671146032) (lf 2885787659)) (node (lf 7583703057) (lf 9298276011418640646208) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192783) (lf 1062965523690389572) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 801728704534691860) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559503) (lf 9371720687753653223440) (lf 9003074060844199149628) (lf 114910844559503)) (node (lf 134702859460773) (lf 950367282642059272) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826967) (lf 8781397851398063046664) (lf 1826967) (lf 1826967)) (node (lf 9150688575524852891828) (lf 1098968479770247204) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12953329809) (lf 1080969471201902632) (lf 12953329809) (lf 12953329809)) (node (lf 16980091053) (lf 950360686377500692) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 1044923083876270092) (lf 876647) (lf 876647)) (node (lf 2089087) (lf 6494001601647080685604) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 105564055535656) (lf 8560226090190170095654) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 9150485879449511854132) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906121) (lf 950367285326413872) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 720657313769357326) (lf 7315742763) (lf 7315742763))) (node (node (lf 95117487743115) (lf 1117002671837872200) (lf 114361021104176) (lf 95117487743115)) (node (lf 105564995944592) (lf 9298276015816687157320) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573265) (lf 1071986467847127148) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192107185) (lf 6789149498030877360148) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7674638256168252833928) (lf 9298023783451228373008) (lf 129756331606096) (lf 7674638256168252833928)) (node (lf 3825639465) (lf 950356287794053132) (lf 3825639465) (lf 3825639465)) (node (lf 15101272265) (lf 7231970428395444469768) (lf 15101272265) (lf 15101272265)) (node (lf 545000433883349048) (lf 936842191719497770) (lf 545000433883349048) (lf 545000433883349048))) (node (node (lf 88255274378863047984037892) (lf 1144027563506122792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421873) (lf 122607493185586) (lf 106115691421873) (lf 106115691421873)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 9002776810074652622884) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 810742501865848876) (lf 96768432144426) (lf 13221601413)) (node (lf 103915460010125) (lf 9371954894725486215220) (lf 103915460010125) (lf 103915460010125)) (node (lf 7315529741) (lf 14161428530) (lf 7315529741) (lf 7315529741)) (node (lf 110016824881924623630630956) (lf 10738581518) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 113809185431687) (lf 1144030866671910996) (lf 107764085456946) (lf 113809185431687)) (node (lf 64325255864371) (lf 9298167936022699835476) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 8559919828922833928200) (lf 1728659) (lf 1728659)) (node (lf 16846332147) (lf 96766955749396) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295670933) (lf 9150593946049359642640) (lf 14295670933) (lf 14295670933)) (node (lf 12819341467) (lf 1098994316951322636) (lf 12819341467) (lf 12819341467)) (node (lf 2056415) (lf 720654015100207116) (lf 2056415) (lf 2056415)) (node (lf 1121530463204868280) (lf 846774597218435122) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 126455045701766) (lf 7084360466799689891884) (lf 126455045701766) (lf 126455045701766)) (node (lf 581699) (lf 950356289404665892) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 9002776796880513089548) (lf 16443580645) (lf 16443580645)) (node (lf 3260721) (lf 6936804524210208047140) (lf 3260721) (lf 3260721)))) (node (node (node (lf 7305658333200028598407) (lf 954870335466537012) (lf 107763548586026) (lf 7305658333200028598407)) (node (lf 2886000655) (lf 8855365002464456196160) (lf 2886000655) (lf 2886000655)) (node (lf 131405666967695) (lf 1044951124644003900) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523751535) (lf 101164599672846) (lf 8523751535) (lf 8523751535))) (node (node (lf 44533509398541) (lf 927820693310341136) (lf 9003074058645175894072) (lf 44533509398541)) (node (lf 64324987297813) (lf 9372081028500401651824) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 846764700003172360) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 114359142055956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416458889) (lf 1116987273641295912) (lf 12416458889) (lf 12416458889)) (node (lf 1126004372394033306) (lf 122608298344462) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843297) (lf 6789068428839538032652) (lf 1843297) (lf 1843297)) (node (lf 68727664967740) (lf 130854635700334) (lf 68727664967740) (lf 68727664967740))) (node (node (lf 57727112224777) (lf 9371810775139363586092) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 14161313828) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 97865930522636) (lf 16577847527) (lf 16577847527)) (node (lf 3162467) (lf 8707800041680603316260) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204357) (lf 1008913528579162128) (lf 8560090982201348735014) (lf 1204357)) (node (lf 59927477723179) (lf 9372062976718496792620) (lf 59927477723179) (lf 59927477723179)) (node (lf 128106595147973) (lf 122608298573866) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 8707745985290935238668) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 1080969474624847936) (lf 7231970450385677025328) (lf 13624254603)) (node (lf 35737416605713) (lf 8265069196502723313736) (lf 35737416605713) (lf 35737416605713)) (node (lf 7583965257) (lf 14161576004) (lf 7583965257) (lf 7583965257)) (node (lf 62129856913489) (lf 1062937482922655764) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97317584773261) (lf 7822230214356251344912) (lf 15570813032) (lf 97317584773261)) (node (lf 9002857885867424759972) (lf 1062972116733624328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002143725928598) (lf 7674611221371986198536) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523817079) (lf 828753601639153702) (lf 8523817079) (lf 8523817079))) (node (node (lf 123158188531856) (lf 927851479636181032) (lf 123158188531856) (lf 123158188531856)) (node (lf 139100905971885) (lf 1044951121959649300) (lf 139100905971885) (lf 139100905971885)) (node (lf 942147) (lf 10738565132) (lf 942147) (lf 942147)) (node (lf 8523792494) (lf 7674593222366639472676) (lf 8523792494) (lf 8523792494)))) (node (node (node (lf 4630585349) (lf 116561319460904) (lf 127554489745446) (lf 4630585349)) (node (lf 103915460059301) (lf 8265069185507607035956) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262138234951729288) (lf 1071979318672736304) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 81373390077966) (lf 15906726059) (lf 15906726059))) (node (node (lf 774698310208405636) (lf 954876383787122766) (lf 9003074054247129382960) (lf 774698310208405636)) (node (lf 131954281685136) (lf 8855392031758801862734) (lf 131954281685136) (lf 131954281685136)) (node (lf 132505178546321) (lf 15839420524) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057856721) (lf 91269397528596) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 7822347307946563190800) (lf 130857453863016) (lf 12013707411)) (node (lf 8120639529) (lf 1004403881369075724) (lf 8120639529) (lf 8120639529)) (node (lf 1777865) (lf 103363220307976) (lf 1777865) (lf 1777865)) (node (lf 544999333566283832) (lf 1098971778305130538) (lf 544999333566283832) (lf 544999333566283832))) (node (node (lf 810742502000967812) (lf 1135023662652096552) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115691323553) (lf 116011631378500) (lf 106115691323553) (lf 106115691323553)) (node (lf 8929278100447367282850) (lf 855775198061051916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 6936768495413189017636) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 954857689941966892) (lf 8707691958588081111082) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 9298276004821570879540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59378997215244) (lf 116011228921912) (lf 59378997215244) (lf 59378997215244)) (node (lf 139104396091621) (lf 6272640660667535507470) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 113259362508938) (lf 1135030264486920288) (lf 134152364916786) (lf 113259362508938)) (node (lf 29140480991253) (lf 9372026969911710318676) (lf 29140480991253) (lf 29140480991253)) (node (lf 522465940991524932) (lf 720654014831771656) (lf 522465940991524932) (lf 522465940991524932)) (node (lf 9224480056519836713138) (lf 9002812830075578630164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237127) (lf 9298239956233342550032) (lf 1237127) (lf 1237127)) (node (lf 12684976283) (lf 122606285078542) (lf 12684976283) (lf 12684976283)) (node (lf 1728667) (lf 6493893502061884063756) (lf 1728667) (lf 1728667)) (node (lf 17114833147) (lf 11946688562) (lf 17114833147) (lf 17114833147))) (node (node (lf 57727112241189) (lf 8264952087519248678956) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 950362886474530852) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 6936768482219049484300) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 9002839860469435924516) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605864921497911300) (lf 1116991674574110772) (lf 8707908131370195288106) (lf 79791760605864921497911300)) (node (lf 60476361097230) (lf 8265096213702441074752) (lf 60476361097230) (lf 60476361097230)) (node (lf 8191291231262545068174) (lf 1071972722408276028) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192090831) (lf 1071961174449176590) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 360314359609671692) (lf 1116971880478474256) (lf 1098982775300456508) (lf 360314359609671692)) (node (lf 134702591025331) (lf 1004379691844468744) (lf 134702591025331) (lf 134702591025331)) (node (lf 974919) (lf 10738532360) (lf 974919) (lf 974919)) (node (lf 139104933028053) (lf 134150351650836) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 828750302433935496) (lf 900818886352863272) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362575917) (lf 1044957718626762766) (lf 4362575917) (lf 4362575917)) (node (lf 794704) (lf 9002677717688710758412) (lf 794704) (lf 794704)) (node (lf 139105067245757) (lf 1062957274937262148) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57728185999369) (lf 9150485875051465343020) (lf 57728185999369) (lf 57728185999369)) (node (lf 15503794375) (lf 950357389050527782) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 8560117989505461846028) (lf 15503777959) (lf 15503777959)) (node (lf 3342697) (lf 127554355527716) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 1116999919636250640) (lf 8560118003799113007142) (lf 1204359)) (node (lf 59926672416805) (lf 8265006135112823734324) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 1071979318270083114) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 8707800028486463782924) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476885643) (lf 1135012670153392192) (lf 103365904662576) (lf 11476885643)) (node (lf 62126769446953) (lf 9150539933640156676168) (lf 62126769446953) (lf 62126769446953)) (node (lf 7583965201) (lf 1071979320820219984) (lf 7583965201) (lf 7583965201)) (node (lf 62129722695729) (lf 6493992585651732906004) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114909770817673) (lf 9297969740255699828752) (lf 8560226106682844512324) (lf 114909770817673)) (node (lf 9002857885867424645268) (lf 1004380791624548364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120901717) (lf 7231916385199915925512) (lf 8120901717) (lf 8120901717)) (node (lf 17114800375) (lf 1044926383753330726) (lf 17114800375) (lf 17114800375))) (node (node (lf 1351843) (lf 1117002666804314152) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 1098994317488193556) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 6567779557548658819084) (lf 1990885) (lf 1990885)) (node (lf 1148555360443547838) (lf 6494019616045590200356) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630683653) (lf 131954482479144) (lf 6567833617236861780010) (lf 4630683653)) (node (lf 130304812884139) (lf 8265096207105371308084) (lf 130304812884139) (lf 130304812884139)) (node (lf 647243) (lf 14966718512) (lf 647243) (lf 647243)) (node (lf 16846250155) (lf 792721504877281294) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 1135020368882270286) (lf 6936804531906789441586) (lf 1171471)) (node (lf 12148170899) (lf 9150593980134220103758) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360086160) (lf 15973736558) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919587536) (lf 8707628896098669903892) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5704425491) (lf 9298086833846011674640) (lf 134156391448686) (lf 5704425491)) (node (lf 66524816023593) (lf 122608298328076) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007691) (lf 107761266884616) (lf 1007691) (lf 1007691)) (node (lf 136905641238713) (lf 104465417109552) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8412526040113556504708) (lf 1135030259721961512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288670369) (lf 130856850292846) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047258181) (lf 6494019602851450667020) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8707655926492527198244) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 1080971124496269356) (lf 8560136020396645777450) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 7822320312737077985344) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028331806735) (lf 1062965522885083192) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399416036) (lf 6936741461720796839950) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9346855575561) (lf 1144046259834699888) (lf 8707709980683172020280) (lf 9346855575561)) (node (lf 33538930286613) (lf 9150666047623862812768) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771093) (lf 7231763262812585050120) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528305913909) (lf 9002839851673342902292) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10805764233) (lf 9372080975723843518480) (lf 10805764233) (lf 10805764233)) (node (lf 16845889707) (lf 1004396184921784334) (lf 16845889707) (lf 16845889707)) (node (lf 9224371956932425629850) (lf 8781289767206029213708) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816755) (lf 1098979474886524984) (lf 17114816755) (lf 17114816755))) (node (node (lf 31338833174537) (lf 9371756731943835041836) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111478853765) (lf 950367284521107492) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 8560081960708442816524) (lf 15369543845) (lf 15369543845)) (node (lf 3195197) (lf 8560136017098110894116) (lf 3195197) (lf 3195197)))) (node (node (node (lf 9731907719) (lf 1144013272338382900) (lf 134151828045866) (lf 9731907719)) (node (lf 4362477613) (lf 9371900858127027437632) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 14966816828) (lf 1712209) (lf 1712209)) (node (lf 140203773485263) (lf 127552879132686) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520417992845) (lf 7084324422609508073488) (lf 8707746011679214305340) (lf 88520417992845)) (node (lf 134702322573461) (lf 950349690455752712) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777863) (lf 8560027915313891016712) (lf 1777863) (lf 1777863)) (node (lf 136905641074869) (lf 801730904363253796) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972878685320429704) (lf 1080962874132037672) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 8389107765) (lf 14161133582) (lf 8389107765) (lf 8389107765)) (node (lf 1013431976714764496) (lf 765699906978791436) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104664395965) (lf 1062977066146562152) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15772000427) (lf 9298086849239174463532) (lf 15772000427) (lf 15772000427)) (node (lf 8486430125394151096454) (lf 116011228774438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 855787292689137676) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309941) (lf 134151425392676) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1335435) (lf 94560953106467) (lf 1062953976805031974) (lf 1335435)) (node (lf 33538124849165) (lf 9371810779537410097204) (lf 33538124849165) (lf 33538124849165)) (node (lf 119310502109321) (lf 1004400585250062384) (lf 119310502109321) (lf 119310502109321)) (node (lf 1117024664621465800) (lf 9003074034455920082956) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3020038157) (lf 927851487487967304) (lf 8560172052492199690288) (lf 3020038157)) (node (lf 106114751766673) (lf 9150593976835685220424) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 1062977070374420584) (lf 123709085573321) (lf 123709085573321)) (node (lf 508967238012370992) (lf 8707601874500905631764) (lf 508967238012370992) (lf 508967238012370992))) (node (node (lf 7674566190327676371080) (lf 7822284257551779889168) (lf 129755526299716) (lf 7674566190327676371080)) (node (lf 7919304742) (lf 950349690724188172) (lf 7919304742) (lf 7919304742)) (node (lf 15101272277) (lf 96766150443016) (lf 15101272277) (lf 15101272277)) (node (lf 1144050661371822310) (lf 801734202898137130) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1351717) (lf 1008919572671741992) (lf 1351717) (lf 1351717)) (node (lf 4362567728) (lf 122606687879206) (lf 4362567728) (lf 4362567728)) (node (lf 1990887) (lf 7674584201973245181964) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 855777398694952996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 138546787147816) (lf 7231916403891613597738) (lf 11074084997)) (node (lf 130304007577765) (lf 9371900851529957670964) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315529803) (lf 950367285460631602) (lf 7315529803) (lf 7315529803)) (node (lf 8389533805) (lf 882793497424855054) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301739535) (lf 1080980471888609364) (lf 9002857882564526833714) (lf 5301739535)) (node (lf 1482805) (lf 9372062995410194464846) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 720652915320127496) (lf 696403) (lf 696403)) (node (lf 1085498367650955440) (lf 6789194534027151147028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12147925139) (lf 9150539902853831098384) (lf 12147925139) (lf 12147925139)) (node (lf 16711688377) (lf 1044957718492545036) (lf 16711688377) (lf 16711688377)) (node (lf 1810635) (lf 127552476479496) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933496) (lf 1071953479075741744) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 843815) (lf 1144046255204073512) (lf 843815) (lf 843815)) (node (lf 869299194036617376) (lf 950350791846445092) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852564549) (lf 855777397084340236) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 6936777502612443775012) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 864790095440904244) (lf 1062953977073467434) (lf 11208351879)) (node (lf 7449485355) (lf 9298059838636526469184) (lf 7449485355) (lf 7449485355)) (node (lf 495439944778039310) (lf 14966784056) (lf 495439944778039310) (lf 495439944778039310)) (node (lf 1135037413930598572) (lf 6936777490517815869454) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361898505) (lf 774698303698042896) (lf 107764488110136) (lf 44531361898505)) (node (lf 64325255864341) (lf 9372063005305799114848) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 738678308946083848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676557187076642734132) (lf 9002857866071852417044) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12416458901) (lf 927836086473162792) (lf 12416458901) (lf 12416458901)) (node (lf 1126004373065187498) (lf 1004400582968360974) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 138553499295956) (lf 6124985642184786214924) (lf 138553499295956) (lf 138553499295956)) (node (lf 2056427) (lf 1044938478381236284) (lf 2056427) (lf 2056427))) (node (node (lf 26940786647049) (lf 8265006130714777223212) (lf 26940786647049) (lf 26940786647049)) (node (lf 954873085387358340) (lf 1062972118612672548) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040927463) (lf 6789203536828359393292) (lf 16040927463) (lf 16040927463)) (node (lf 3293509) (lf 1062953976670814244) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110510650499205) (lf 927847087293972544) (lf 97868346441776) (lf 110510650499205)) (node (lf 3288670225) (lf 9371954901322555981888) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1728702) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317913796814) (lf 738678309751390228) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97316511015049) (lf 8264916043329066860560) (lf 114361826410556) (lf 97316511015049)) (node (lf 101716973625493) (lf 1004399483054063624) (lf 101716973625493) (lf 101716973625493)) (node (lf 2023635) (lf 6494001586253917896712) (lf 2023635) (lf 2023635)) (node (lf 134705544077493) (lf 882795697656070180) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 4093812749) (lf 900825483422728232) (lf 4093812749) (lf 4093812749)) (node (lf 12953559213) (lf 950350790772703252) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976446263456) (lf 846764700271607820) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1139548161054572732) (lf 15839002732) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 26941055131685) (lf 9298113870836938735660) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 1071972720931880998) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 8707709956493916209164) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 113262784528419) (lf 6789194543922755797030) (lf 113262784528419) (lf 113262784528419)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 927848735286345744) (lf 8707655927592038826022) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 9150666019036560490540) (lf 24741897609229) (lf 24741897609229)) (node (lf 3837319128084159971336) (lf 1004399485335765034) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 136905372803303) (lf 1062953975060201484) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9597722763) (lf 1008911880586788928) (lf 8707691961886615994416) (lf 9597722763)) (node (lf 35737416605737) (lf 9372062987713613070400) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412305) (lf 1062972120760156228) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 828750302298963988) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 7084360451406527102992) (lf 129754989428796) (lf 88520417976457)) (node (lf 134702859460757) (lf 1004417075240370184) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 9002758780282980319240) (lf 2023623) (lf 2023623)) (node (lf 9298262528114529304756) (lf 11007164452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15100813457) (lf 1116998268757737512) (lf 15100813457) (lf 15100813457)) (node (lf 106115557138605) (lf 950362885400789012) (lf 106115557138605) (lf 106115557138605)) (node (lf 942183) (lf 1062937482385784844) (lf 942183) (lf 942183)) (node (lf 69827176611950) (lf 6789149506826970382372) (lf 69827176611950) (lf 69827176611950)))) (node (node (node (lf 1089541) (lf 107215269134376) (lf 114360350015526) (lf 1089541)) (node (lf 103915728511147) (lf 9298059832039456702516) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262142083443769540) (lf 1044957720908464176) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040960235) (lf 6789068429939049660430) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 1135017070347386952) (lf 8707908134668730171440) (lf 95117487743109)) (node (lf 131954281685164) (lf 9372062992111659581512) (lf 131954281685164) (lf 131954281685164)) (node (lf 132505178595473) (lf 1071986468652433516) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 6936723450620822208532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 9371810759746200797200) (lf 130855843250256) (lf 3422724115)) (node (lf 8120639541) (lf 1004399483322499084) (lf 8120639541) (lf 8120639541)) (node (lf 16711950553) (lf 7674692286165279014920) (lf 16711950553) (lf 16711950553)) (node (lf 545000433883217976) (lf 1044928582776586282) (lf 545000433883217976) (lf 545000433883217976))) (node (node (lf 88255274414894044026257412) (lf 1008922871206674472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691421857) (lf 122607895838776) (lf 106115691421857) (lf 106115691421857)) (node (lf 1925283) (lf 6494001588452941152268) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 93469494558756) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 878307491996762156) (lf 8707664936990316838954) (lf 11074183301)) (node (lf 130304812884133) (lf 9150666023434607001652) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315431437) (lf 14966734898) (lf 7315431437) (lf 7315431437)) (node (lf 139104396091627) (lf 6125057700878335901710) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79174434898054) (lf 1080987068958376032) (lf 9003074055346641010738) (lf 79174434898054)) (node (lf 33538661834789) (lf 9371954912317672259668) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 8707493781512778776584) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 6789203541226405904404) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 9298167898639304491024) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685041835) (lf 14161117196) (lf 12685041835) (lf 12685041835)) (node (lf 1826971) (lf 6051171644292049518604) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 104465551327282) (lf 2056315) (lf 2056315))) (node (node (lf 26940786663461) (lf 7379508371979579588652) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 1004399484933111844) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 93467883945996) (lf 15638241477) (lf 15638241477)) (node (lf 3309873) (lf 855785095276462116) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 1008905283517022260) (lf 8560226092389193351210) (lf 1122313)) (node (lf 7449436199) (lf 9150512907644345892928) (lf 7449436199) (lf 7449436199)) (node (lf 131405532717199) (lf 1044957721713770556) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211023) (lf 7231970431693979353102) (lf 7584211023) (lf 7584211023))) (node (node (lf 44533509398537) (lf 954842291477217296) (lf 129754720993336) (lf 44533509398537)) (node (lf 103916265447603) (lf 9372081032898448162936) (lf 103916265447603) (lf 103916265447603)) (node (lf 729159) (lf 936836692550746120) (lf 729159) (lf 729159)) (node (lf 139104664576181) (lf 9003074038853966594068) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14563942537) (lf 1135001672419213352) (lf 14563942537) (lf 14563942537)) (node (lf 1548349) (lf 950367283044712462) (lf 1548349) (lf 1548349)) (node (lf 6510280784) (lf 6936642381429482881036) (lf 6510280784) (lf 6510280784)) (node (lf 68727664902204) (lf 1556640) (lf 68727664902204) (lf 68727664902204))) (node (node (lf 31339370061833) (lf 7600959372857044434988) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302198343) (lf 14966620196) (lf 5302198343) (lf 5302198343)) (node (lf 16040911047) (lf 6936804511016068513804) (lf 16040911047) (lf 16040911047)) (node (lf 3195235) (lf 114360215797796) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335429) (lf 1080953530431176720) (lf 97867675353126) (lf 1335429)) (node (lf 59926403964941) (lf 7379562419573154644020) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 1004410480452206634) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 9002893890470824935436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403045515) (lf 1080971125838446656) (lf 8560136023695180660784) (lf 10403045515)) (node (lf 62126769446957) (lf 8855365006862502707272) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436416017) (lf 1044957723055947856) (lf 5436416017) (lf 5436416017)) (node (lf 62129856913457) (lf 1098966279941685268) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114909770817677) (lf 8264952072126085890064) (lf 15839248492) (lf 114909770817677)) (node (lf 9002857885867424759956) (lf 1071979315988381704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 8560054936911655288840) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 846768000148668454) (lf 991351) (lf 991351))) (node (node (lf 303139) (lf 954873077803057192) (lf 303139) (lf 303139)) (node (lf 1135012671898681516) (lf 1062965520469164052) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 106994141370981130044981282) (lf 6125057699778824273932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 69827176611950) (lf 8560036937906308562980) (lf 69827176611950) (lf 69827176611950)))) (node (node (node (lf 1409392645) (lf 123156241842216) (lf 129753513033766) (lf 1409392645)) (node (lf 95119232770189) (lf 8855364995867386429492) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 1098994319367241776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846282987) (lf 738678309348737038) (lf 16846282987) (lf 16846282987))) (node (node (lf 94567664820362) (lf 1008919579315667022) (lf 129754184122416) (lf 94567664820362)) (node (lf 1080969475564863632) (lf 9298113889528636407886) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353681) (lf 15839518828) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856689) (lf 6494019607249497178132) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013723795) (lf 8265069165716397735952) (lf 134155988795496) (lf 12013723795)) (node (lf 35737953542185) (lf 950362884863918092) (lf 35737953542185) (lf 35737953542185)) (node (lf 2040025) (lf 12751798280) (lf 2040025) (lf 2040025)) (node (lf 136905775554793) (lf 11409817642) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026919682631049378) (lf 1144030862041055272) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115557171377) (lf 127558315409512) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 8560036924712169029644) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 855780697229885476) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1105927) (lf 954870334929666092) (lf 101166478721066) (lf 1105927)) (node (lf 8707709976289488486564) (lf 9372062981116543303732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59378594512908) (lf 950367285863284792) (lf 59378594512908) (lf 59378594512908)) (node (lf 132507057823917) (lf 6494001589552452780046) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113259362508934) (lf 1144037463741677664) (lf 855787295641927736) (lf 113259362508934)) (node (lf 64324987412517) (lf 9298276022413756923988) (lf 64324987412517) (lf 64324987412517)) (node (lf 396363501956268052) (lf 6051171642093026263048) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 2007157) (lf 97866467393556) (lf 2007157) (lf 2007157))) (node (node (lf 10805764245) (lf 9372026932528314974224) (lf 10805764245) (lf 10805764245)) (node (lf 16845873323) (lf 950349690858405902) (lf 16845873323) (lf 16845873323)) (node (lf 2056395) (lf 6936615359831718608908) (lf 2056395) (lf 2056395)) (node (lf 16980599027) (lf 846777895753318456) (lf 16980599027) (lf 16980599027))) (node (node (lf 31339370061863) (lf 8855247897879028072492) (lf 31339370061863) (lf 31339370061863)) (node (lf 5704851525) (lf 1004406082002976804) (lf 5704851525) (lf 5704851525)) (node (lf 15906676901) (lf 855780695619272716) (lf 15906676901) (lf 15906676901)) (node (lf 3277107) (lf 101166076067876) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740205152082650513412) (lf 1116999922052169780) (lf 127554758180906) (lf 9740205152082650513412)) (node (lf 60476361064462) (lf 8855392024062220468288) (lf 60476361064462) (lf 60476361064462)) (node (lf 8781650092566125297806) (lf 1098994320172548156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735783) (lf 12751847438) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 360314359609671688) (lf 1134986279256391696) (lf 12752224316) (lf 360314359609671688)) (node (lf 103915996995749) (lf 1004380791356112904) (lf 103915996995749) (lf 103915996995749)) (node (lf 64877092290630) (lf 6125057697579801018376) (lf 64877092290630) (lf 64877092290630)) (node (lf 139104933028021) (lf 747687708834709540) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972865490509791368) (lf 927840484519739432) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8389140541) (lf 1062972117136277518) (lf 8389140541) (lf 8389140541)) (node (lf 6510280784) (lf 81373255860236) (lf 6510280784) (lf 6510280784)) (node (lf 139105067180221) (lf 13154648132) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1400875) (lf 9298059827641410191404) (lf 1400875) (lf 1400875)) (node (lf 13490512007) (lf 950360687585460262) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 8707691942095406694412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178861) (lf 9003074047650059616292) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1335431) (lf 1134996725959720976) (lf 101166210285606) (lf 1335431)) (node (lf 33538393350157) (lf 8855301945472603127860) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107132035269) (lf 1099000916034355242) (lf 128107132035269) (lf 128107132035269)) (node (lf 1117024664621465828) (lf 114358605185036) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624500363) (lf 1135014321366990912) (lf 1062953977476120624) (lf 13624500363)) (node (lf 62125695639569) (lf 9298113886230101524552) (lf 62125695639569) (lf 62125695639569)) (node (lf 62128917192777) (lf 14161674320) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 6567779561946705330196) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559497) (lf 9371756716550672252944) (lf 8707800059272789360708) (lf 114910844559497)) (node (lf 3825623079) (lf 950340894631034892) (lf 3825623079) (lf 3825623079)) (node (lf 6510288969) (lf 7674638242969750470664) (lf 6510288969) (lf 6510288969)) (node (lf 16712130791) (lf 1071947981517602854) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368227) (lf 1135017065582231592) (lf 1368227) (lf 1368227)) (node (lf 35738222010417) (lf 14161182740) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876163) (lf 6789140486433576091660) (lf 1876163) (lf 1876163)) (node (lf 1148555359906676926) (lf 6567806592340562624548) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4630814725) (lf 136350381572136) (lf 6789194546121779052586) (lf 4630814725)) (node (lf 130303739125901) (lf 8855392017465150701620) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772278987) (lf 950362887414054962) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 801728704132038670) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 1144027568137027662) (lf 8707691962986127622194) (lf 1140973579)) (node (lf 16308936883) (lf 9371954909019137376334) (lf 16308936883) (lf 16308936883)) (node (lf 1080987069898670224) (lf 16376291444) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1085498367919587504) (lf 9002776801278559600660) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5704425477) (lf 9371873810140984098832) (lf 5704425477) (lf 5704425477)) (node (lf 12953526453) (lf 950367282910494732) (lf 12953526453) (lf 12953526453)) (node (lf 8187953226) (lf 8560226073697495678984) (lf 8187953226) (lf 8187953226)) (node (lf 136905641107641) (lf 936845490254381104) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1368103) (lf 1144037459110920232) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 134154579869812) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 6567806579146423091212) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 9002803831672416895012) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 1116987273641484332) (lf 8707709972986590625834) (lf 11208302727)) (node (lf 8707709976289488437388) (lf 8265042170506912530496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 495439944778072134) (lf 1062972119954849848) (lf 495439944778072134) (lf 495439944778072134)) (node (lf 9298240007368016167084) (lf 6936768483318561112078) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 26939175854093) (lf 1135043458626453624) (lf 9002857885863061717048) (lf 26939175854093)) (node (lf 64325524332597) (lf 9298240000213807661152) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206597) (lf 78074452492296) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329169461) (lf 101165002326036) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416458903) (lf 810742494416699432) (lf 12416458903) (lf 12416458903)) (node (lf 12013887643) (lf 792711605313208334) (lf 12013887643) (lf 12013887643)) (node (lf 15101305045) (lf 78074720927756) (lf 15101305045) (lf 15101305045)) (node (lf 17114816747) (lf 12349341752) (lf 17114816747) (lf 17114816747))) (node (node (lf 57728185999399) (lf 7379562415175108132908) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907571875973) (lf 1044951123033391140) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 8707655913298387664908) (lf 7449944167) (lf 7449944167)) (node (lf 3277117) (lf 8707709969688055742500) (lf 3277117) (lf 3277117)))) (node (node (node (lf 110510650499207) (lf 1144021519816441908) (lf 6789203556619568693296) (lf 110510650499207)) (node (lf 3288702993) (lf 8855446067257749012544) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 129757338910828) (lf 5436465225) (lf 5436465225)) (node (lf 140203773452495) (lf 129751902421006) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97316511015053) (lf 7379472327789397770256) (lf 107764756545596) (lf 97316511015053)) (node (lf 103916265447589) (lf 1004392885984198664) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023641) (lf 8781388844198808289288) (lf 2023641) (lf 2023641)) (node (lf 139104664461525) (lf 828752502127525924) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 972878685320413320) (lf 1116991671687872552) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 8389107757) (lf 14966439950) (lf 8389107757) (lf 8389107757)) (node (lf 8302034753247350751392) (lf 792721504743063564) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104127525053) (lf 1099005863165591656) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15771984011) (lf 8265096202707324796972) (lf 15771984011) (lf 15771984011)) (node (lf 1646665) (lf 950367284655325222) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 7231970430594467725324) (lf 62129453998121) (lf 62129453998121)) (node (lf 3252619) (lf 6494019617145101828134) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597579) (lf 94568939094056) (lf 12752044070) (lf 1597579)) (node (lf 59927477723173) (lf 7822320306140008218676) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595131529) (lf 1004403883784994864) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621449416) (lf 129751768203276) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 139277) (lf 954873085252239432) (lf 8707746005082144538672) (lf 139277)) (node (lf 132504104607917) (lf 9150666034429723279432) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178595529) (lf 1071984268823871592) (lf 132505178595529) (lf 132505178595529)) (node (lf 508966138500743216) (lf 9002749779680795328532) (lf 508966138500743216) (lf 508966138500743216))) (node (node (lf 7674638247921714299016) (lf 8265006115321614434320) (lf 130855037943876) (lf 7674638247921714299016)) (node (lf 7919255590) (lf 1004392886252634124) (lf 7919255590) (lf 7919255590)) (node (lf 14564368585) (lf 8560090965708674318344) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 828755800662409258) (lf 2039929) (lf 2039929))) (node (node (lf 29140078370853) (lf 1080977167783411752) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362534960) (lf 122606956314666) (lf 4362534960) (lf 4362534960)) (node (lf 1892547) (lf 8560027917512914272268) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 7674611236765148987428) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 138551552344104) (lf 8560081977201117233194) (lf 13221568645)) (node (lf 103915728511117) (lf 8855446060660679245876) (lf 103915728511117) (lf 103915728511117)) (node (lf 5033730061) (lf 1062965522482430002) (lf 5033730061) (lf 5033730061)) (node (lf 68727060930605) (lf 936836692953399310) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301739535) (lf 1117009268907638868) (lf 103366038880306) (lf 5301739535)) (node (lf 33538930286643) (lf 9372081009808703979598) (lf 33538930286643) (lf 33538930286643)) (node (lf 1745107) (lf 6124949611188743929864) (lf 1745107) (lf 1745107)) (node (lf 1085497268139327664) (lf 6936768486617095995412) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14295408787) (lf 9298113855443775946768) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261812) (lf 1062965519932293132) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056413) (lf 129751499767816) (lf 2056413) (lf 2056413)) (node (lf 1121531563521802424) (lf 1098975076840013872) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11208507526) (lf 1135043453861691432) (lf 11208507526) (lf 11208507526)) (node (lf 869298094524989600) (lf 1004393987374891044) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7852564517) (lf 7231889365801174908940) (lf 7852564517) (lf 7852564517)) (node (lf 3260715) (lf 8707664933691781955620) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355835527) (lf 878307492533633076) (lf 12752076842) (lf 13355835527)) (node (lf 3288653839) (lf 9371846814931498893376) (lf 3288653839) (lf 3288653839)) (node (lf 495439394686681102) (lf 116011228954684) (lf 495439394686681102) (lf 495439394686681102)) (node (lf 1135039063399366828) (lf 97866064740366) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 44533509398543) (lf 810727101253877776) (lf 114361557975096) (lf 44533509398543)) (node (lf 33538661720085) (lf 9372081019704308629600) (lf 33538661720085) (lf 33538661720085)) (node (lf 8117540287063797563540) (lf 765699906710355976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028083) (lf 103364025614356) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12416360585) (lf 954857684640038952) (lf 12416360585) (lf 12416360585)) (node (lf 1126004373065187482) (lf 1004403881503293454) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1843423) (lf 6272559594774731063308) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 1062952876890751036) (lf 2072701) (lf 2072701))) (node (node (lf 57727649128485) (lf 8855301941074556616748) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026930679425286276) (lf 1071972720797663268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 8560090967907697573900) (lf 16577798375) (lf 16577798375)) (node (lf 3342661) (lf 12752027684) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13490004101) (lf 927848738507571264) (lf 6936804530807277813808) (lf 13490004101)) (node (lf 7583703081) (lf 9150666030031676768320) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412361) (lf 1827006) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374734) (lf 747685509006147604) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114908697059465) (lf 8855211853688846254096) (lf 8707908141265799938108) (lf 114908697059465)) (node (lf 134702591025317) (lf 950360685572194312) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728663) (lf 6567788562548890320904) (lf 1728663) (lf 1728663)) (node (lf 9298276040563618513108) (lf 936838893184614436) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 163852) (lf 927847081589604392) (lf 163852) (lf 163852)) (node (lf 16980123837) (lf 1004396185324437524) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 104464343203852) (lf 843877) (lf 843877)) (node (lf 1139548160517701820) (lf 15973220462) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33538393350187) (lf 8855446056262632734764) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259970569) (lf 1071979318001647654) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 8781496932788888633356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 107212047712272) (lf 6936768496512700645414) (lf 107212047712272) (lf 107212047712272)))))) (node (node (node (node (node (lf 1106053) (lf 954852740864573456) (lf 96768163708966) (lf 1106053)) (node (lf 59926403964965) (lf 9298239971626505338924) (lf 59926403964965) (lf 59926403964965)) (node (lf 3837319128084159954952) (lf 1004403883382341674) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 132506789404873) (lf 12751831052) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403029131) (lf 1008911876090257472) (lf 9002839867066505691184) (lf 10403029131)) (node (lf 26941055115281) (lf 9372081002112122585152) (lf 26941055115281) (lf 26941055115281)) (node (lf 62127843434513) (lf 1071972722945146948) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946257) (lf 846764700808478740) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316510998665) (lf 7379508356586416799760) (lf 130854501072956) (lf 97316510998665)) (node (lf 134702322458773) (lf 1044951121154342920) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 91268592222216) (lf 1630359) (lf 1630359)) (node (lf 9298276040562678857908) (lf 792724804620124198) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15101075617) (lf 1135012667535654952) (lf 15101075617) (lf 15101075617)) (node (lf 139101174472885) (lf 116011228626964) (lf 139101174472885) (lf 139101174472885)) (node (lf 942187) (lf 1071944681640542220) (lf 942187) (lf 942187)) (node (lf 8523825270) (lf 6936723459416915230756) (lf 8523825270) (lf 8523825270)))) (node (node (node (lf 872488965) (lf 109964249595944) (lf 8707908129171172032550) (lf 872488965)) (node (lf 97318390292621) (lf 9371846808334429126708) (lf 97318390292621) (lf 97318390292621)) (node (lf 7969930299079227113608) (lf 1062965522348212272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846266603) (lf 6936642382528994508814) (lf 16846266603) (lf 16846266603))) (node (node (lf 774698310208405636) (lf 1144024269602144328) (lf 9003056039848619868208) (lf 774698310208405636)) (node (lf 131953275011216) (lf 9372081006510169096264) (lf 131953275011216) (lf 131953275011216)) (node (lf 132506252353737) (lf 1099008065611399276) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 7231871355800711905300) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 7822320286348798918672) (lf 134154378182736) (lf 10134659219)) (node (lf 4362543145) (lf 950357387305697292) (lf 4362543145) (lf 4362543145)) (node (lf 1843417) (lf 8560136001704948105224) (lf 1843417) (lf 1843417)) (node (lf 4464643554372395663416) (lf 1062942981286101034) (lf 4464643554372395663416) (lf 4464643554372395663416))) (node (node (lf 99517413499013) (lf 1080980466318344232) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389105) (lf 116011094507580) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990851) (lf 6789149493632830849036) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 6567833613938326896676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 900827139401121836) (lf 97867943788586) (lf 13221666949)) (node (lf 130303739076749) (lf 9298239976024551850036) (lf 130303739076749) (lf 130303739076749)) (node (lf 59378997215300) (lf 950362887816708152) (lf 59378997215300) (lf 59378997215300)) (node (lf 132507057873069) (lf 6936714440123032567822) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 927820697673220230) (lf 1117015863829921888) (lf 129754318340146) (lf 927820697673220230)) (node (lf 33538661834773) (lf 9150666041026793046100) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 76974940848136) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 6936777493816350752788) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 9371954874934276915216) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685041819) (lf 14966423564) (lf 12685041819) (lf 12685041819)) (node (lf 1728715) (lf 6124958620587021942796) (lf 1728715) (lf 1728715)) (node (lf 8523849851) (lf 1044932980823097394) (lf 8523849851) (lf 8523849851))) (node (node (lf 31338833174565) (lf 7600869300864496861228) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 1004400584444756004) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 6567833600744187363340) (lf 15638241445) (lf 15638241445)) (node (lf 3326257) (lf 8560118002699601379364) (lf 3326257) (lf 3326257)))) (node (node (node (lf 40134926016521) (lf 1008913530995081268) (lf 8707800044979138199594) (lf 40134926016521)) (node (lf 7449436175) (lf 9298086860234290741312) (lf 7449436175) (lf 7449436175)) (node (lf 131405532684431) (lf 1062965523153518652) (lf 131405532684431) (lf 131405532684431)) (node (lf 8523735119) (lf 103363622961166) (lf 8523735119) (lf 8523735119))) (node (node (lf 216182128902242312) (lf 1008885487810969616) (lf 134152767569976) (lf 216182128902242312)) (node (lf 101716973740197) (lf 122605076635662) (lf 101716973740197) (lf 101716973740197)) (node (lf 974937) (lf 1044923083607834632) (lf 974937) (lf 974937)) (node (lf 134706483601589) (lf 129752305074196) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14564139169) (lf 1144008871808172072) (lf 14564139169) (lf 14564139169)) (node (lf 4362575925) (lf 1004410478573158414) (lf 4362575925) (lf 4362575925)) (node (lf 6510280784) (lf 8559955859918876213260) (lf 6510280784) (lf 6510280784)) (node (lf 68727262249020) (lf 936856485370658884) (lf 68727262249020) (lf 68727262249020))) (node (node (lf 57728186064937) (lf 7822320301741961707564) (lf 57728186064937) (lf 57728186064937)) (node (lf 98531217785703672605851654) (lf 1004396186532397094) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 7231952416195958210572) (lf 16040911015) (lf 16040911015)) (node (lf 3211625) (lf 8707908128071660404772) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 1080971122617221136) (lf 855785095410679846) (lf 1597573)) (node (lf 33538393350181) (lf 7600923348458071916596) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107132035271) (lf 1044957720505810986) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 107761535320076) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 1116998271643877440) (lf 8707709976285125509168) (lf 11476787339)) (node (lf 62125695672337) (lf 8265096218100487585864) (lf 62125695672337) (lf 62125695672337)) (node (lf 7584096337) (lf 1062965524495695952) (lf 7584096337) (lf 7584096337)) (node (lf 62129856716849) (lf 10738630676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559501) (lf 8855247882485865283600) (lf 15973466222) (lf 114910844559501)) (node (lf 9002839869819446395028) (lf 14161084424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288981) (lf 93467615510536) (lf 6510288981) (lf 6510288981)) (node (lf 1040503) (lf 104464746020902) (lf 1040503) (lf 1040503))) (node (node (lf 352291) (lf 1008916274136809512) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 1062972117538930708) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 6272631652368769122316) (lf 1892581) (lf 1892581)) (node (lf 140204310388927) (lf 8781397866791225835556) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483134469) (lf 123158389325864) (lf 130853024677926) (lf 2483134469)) (node (lf 130303739125925) (lf 9150512901047276126260) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 1099000916437008432) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943819) (lf 747685508603494414) (lf 16040943819) (lf 16040943819))) (node (node (lf 94567463469188) (lf 1080977173353726030) (lf 130853695766576) (lf 94567463469188)) (node (lf 1466419) (lf 9371900865823608832078) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670280) (lf 1099009165123027054) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057660081) (lf 6789167512429386874900) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 8855364976076177129488) (lf 130857722298476) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 1004406080392364044) (lf 66524816023605) (lf 66524816023605)) (node (lf 680011) (lf 7674728314962298044424) (lf 680011) (lf 680011)) (node (lf 136905775554745) (lf 828759099197292592) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1026915284114751620) (lf 1080987063388209192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115557171361) (lf 129756533358700) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315726437) (lf 8781397853597086302220) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 7674638258362913259556) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 1008900885470511148) (lf 7231970447087142141994) (lf 1006706695)) (node (lf 8707655931444491223180) (lf 9372080995515052818484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59378997166092) (lf 1004417078461595704) (lf 59378997166092) (lf 59378997166092)) (node (lf 139104396091565) (lf 6936723447322287325198) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113259295359110) (lf 1117024662070427760) (lf 7231970454783723536440) (lf 113259295359110)) (node (lf 64324987412501) (lf 9372062998708729348180) (lf 64324987412501) (lf 64324987412501)) (node (lf 522465940991524884) (lf 6493893499862860808200) (lf 522465940991524884) (lf 522465940991524884)) (node (lf 68727597867093) (lf 6936804515414115024916) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10134659209) (lf 9298275985030361579536) (lf 10134659209) (lf 10134659209)) (node (lf 12819259563) (lf 1004392886386851854) (lf 12819259563) (lf 12819259563)) (node (lf 1663131) (lf 7674485122781442850828) (lf 1663131) (lf 1663131)) (node (lf 16980599019) (lf 104465953980472) (lf 16980599019) (lf 16980599019))) (node (node (lf 26940786663433) (lf 9150395803058917769260) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 116011228758052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 7231916387398939181068) (lf 16443547845) (lf 16443547845)) (node (lf 3309875) (lf 7231970443788607258660) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205152083120300038) (lf 1135006073083625524) (lf 9003074050948594499626) (lf 9740205152083120300038)) (node (lf 1450033) (lf 9150539929242110165056) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 1099000917242314812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 107761669537806) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 360314359609655304) (lf 1143993478645350416) (lf 7674728343549600366652) (lf 360314359609655304)) (node (lf 99517816152213) (lf 950340894362599432) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777875) (lf 6493992579054663139336) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 765702107344224292) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 972878685320429716) (lf 954862082686615592) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4094074925) (lf 1071979316391034894) (lf 4094074925) (lf 4094074925)) (node (lf 123709890896033) (lf 738678309214519308) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104664527069) (lf 1062963872007028816) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10994736873683535806474) (lf 9371846803936382615596) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15503843527) (lf 950362886608748582) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 9002839847275296391180) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 129753378816036) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 1135014318145765392) (lf 9002857875967457067046) (lf 1597575)) (node (lf 59927477755949) (lf 9150449850652492824628) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912455598217) (lf 14161362986) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 8707908114877520871436) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7453250302387237781643) (lf 1144019869408149568) (lf 12752126000) (lf 7453250302387237781643)) (node (lf 62126769446929) (lf 9371900862525073948744) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750363153) (lf 14966980688) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129454063665) (lf 6789140490831622602772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114910844690577) (lf 7379562399781945344016) (lf 114362363281476) (lf 114910844690577)) (node (lf 7986421799) (lf 116009215295500) (lf 7986421799) (lf 7986421799)) (node (lf 8120967257) (lf 8560081958509419560968) (lf 8120967257) (lf 8120967257)) (node (lf 17114783987) (lf 11141382182) (lf 17114783987) (lf 17114783987))) (node (node (lf 1400995) (lf 1144024264971190312) (lf 1400995) (lf 1400995)) (node (lf 35738154893360) (lf 14966489108) (lf 35738154893360) (lf 35738154893360)) (node (lf 1876131) (lf 6936714439023520940044) (lf 1876131) (lf 1876131)) (node (lf 1148553160883421374) (lf 6789167521225479897124) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 9463472261) (lf 136352529055784) (lf 6936768498711723900970) (lf 9463472261)) (node (lf 103915728511141) (lf 9150539922645040398388) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 1004406082942500914) (lf 13893197963) (lf 13893197963)) (node (lf 9224444023324234301610) (lf 846764700405825550) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 1008922875703066708) (lf 9002839868166017318962) (lf 1140973575)) (node (lf 16308920467) (lf 9298239990318203011150) (lf 16308920467) (lf 16308920467)) (node (lf 8855446076609906933904) (lf 16376389748) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 93468420816916) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5704687637) (lf 8265096187314162008080) (lf 5704687637) (lf 5704687637)) (node (lf 136902151184565) (lf 950373879980359692) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827037) (lf 114358336749576) (lf 1827037) (lf 1827037)) (node (lf 136904835801273) (lf 1044931881311469616) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 335911) (lf 1117024657037197352) (lf 335911) (lf 335911)) (node (lf 869299194305118368) (lf 1728672) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 6789167508031340363788) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 96768029491236) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 1116999921515298860) (lf 9002857878166480322602) (lf 13355786375)) (node (lf 3288686631) (lf 8855337980866691924032) (lf 3288686631) (lf 3288686631)) (node (lf 360331405865566222) (lf 1071979319209607224) (lf 360331405865566222) (lf 360331405865566222)) (node (lf 1080994218402152620) (lf 7674638246268285353998) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44531361898509) (lf 1144050657881211000) (lf 103366441533496) (lf 44531361898509)) (node (lf 31339638464533) (lf 9372026976508780085344) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206549) (lf 720657313366704136) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434528969722038816768052) (lf 855787293226008596) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12416376969) (lf 864785690750451752) (lf 12416376969) (lf 12416376969)) (node (lf 16845791403) (lf 1004399483456716814) (lf 16845791403) (lf 16845791403)) (node (lf 16980386013) (lf 720657313635139596) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 882808891795603516) (lf 2089211) (lf 2089211))) (node (node (lf 57727112241161) (lf 7600923344060025405484) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377182341) (lf 1044957720103157796) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 9002803818478277361676) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 9002857874867945439268) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490004103) (lf 900825489529700416) (lf 8707664940288851722288) (lf 13490004103)) (node (lf 7583703085) (lf 9150593972437638709312) (lf 7583703085) (lf 7583703085)) (node (lf 6510223439) (lf 130856045232238) (lf 6510223439) (lf 6510223439)) (node (lf 9372026984762366017742) (lf 130851414065166) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114908697059469) (lf 7600833256674315042832) (lf 8560226102284798001212) (lf 114908697059469)) (node (lf 103916265447573) (lf 1004393985495842824) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777815) (lf 90169080578056) (lf 1777815) (lf 1777815)) (node (lf 139104664461493) (lf 846766900637040676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269907) (lf 1135006070465789992) (lf 1269907) (lf 1269907)) (node (lf 11658900736126696718380) (lf 116009215361044) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1013431976714764448) (lf 801728703997820940) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703836) (lf 15570567272) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1053936882281627786) (lf 8855392013067104190508) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729259987013) (lf 1044957720237375526) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 7674692288364302270476) (lf 66527500509225) (lf 66527500509225)) (node (lf 3187075) (lf 6936741474914936373286) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 107213926793256) (lf 8560172046994641551398) (lf 1335443)) (node (lf 59926403915789) (lf 8265042163909842763828) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668971721) (lf 950362887279837232) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 130851279847436) (lf 1925227) (lf 1925227))) (node (node (lf 3020038157) (lf 1008916280780783688) (lf 107763951239216) (lf 3020038157)) (node (lf 132503030833297) (lf 9298239987019668127816) (lf 132503030833297) (lf 132503030833297)) (node (lf 114912858284177) (lf 1071984269629177960) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507192107241) (lf 90169885884436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7674638256168252850316) (lf 8855301925681393827856) (lf 134153572876356) (lf 7674638256168252850316)) (node (lf 1515577) (lf 950350790235832332) (lf 1515577) (lf 1515577)) (node (lf 16711885013) (lf 8560117987306438590472) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077753) (lf 846770199171924010) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88253503491431971867082756) (lf 1117005965339246632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738154893360) (lf 116010289201200) (lf 35738154893360) (lf 35738154893360)) (node (lf 1892515) (lf 8707601870102859120652) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 8560054952304818077732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 139648916504616) (lf 8707655929791062081578) (lf 10000375941)) (node (lf 130304812916909) (lf 9150593965840568942644) (lf 130304812916909) (lf 130304812916909)) (node (lf 7315529797) (lf 1062972119552196658) (lf 7315529797) (lf 7315529797)) (node (lf 7584194605) (lf 1071944681774759950) (lf 7584194605) (lf 7584194605))) (node (node (lf 647183) (lf 1135023665269669972) (lf 1044939579100823602) (lf 647183)) (node (lf 31339638579237) (lf 8855446078252865290324) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 6493884492663606050824) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 8707655917696434176020) (lf 7852679219) (lf 7852679219))) (node (node (lf 12147925125) (lf 9371900831738748370960) (lf 12147925125) (lf 12147925125)) (node (lf 12819341491) (lf 1071972719187050508) (lf 12819341491) (lf 12819341491)) (node (lf 1810587) (lf 130851011411976) (lf 1810587) (lf 1810587)) (node (lf 9187586568371679461560) (lf 11812470832) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 15436406946) (lf 1144050653250650152) (lf 15436406946) (lf 15436406946)) (node (lf 1597507) (lf 950352990869733412) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 7674611223571009454092) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 9002812838871671652388) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208417415) (lf 900827139937992756) (lf 7674728333653995716650) (lf 11208417415)) (node (lf 7449485351) (lf 7822347334334842257472) (lf 7449485351) (lf 7449485351)) (node (lf 131405666967755) (lf 950367286131720252) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 855785093800067086) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 864770297587630096) (lf 8707908139066776682552) (lf 26939175837705)) (node (lf 64325524299813) (lf 9298276037806919712880) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406036) (lf 792721504474628104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320661) (lf 12751896596) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14563844233) (lf 1008900880973791272) (lf 14563844233) (lf 14563844233)) (node (lf 1126004373065121946) (lf 950362884998135822) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827023) (lf 6493920523659648335884) (lf 1827023) (lf 1827023)) (node (lf 68727732019261) (lf 1098981673909780540) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31338833158153) (lf 9150449846254446313516) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 1071979317867429924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 8707664920497642422284) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 107763145932836) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490069641) (lf 954868685058244672) (lf 855785096081768496) (lf 13490069641)) (node (lf 4362477585) (lf 9298239982621621616704) (lf 4362477585) (lf 4362477585)) (node (lf 62127843434569) (lf 950373883738456132) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788341966) (lf 765699907515662356) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 97317584773263) (lf 9150359758868735950864) (lf 9003056046445689634876) (lf 97317584773263)) (node (lf 134702591025301) (lf 950362884595482632) (lf 134702591025301) (lf 134702591025301)) (node (lf 1827015) (lf 6789149491433807593480) (lf 1827015) (lf 1827015)) (node (lf 9298276040563618513076) (lf 1044925284241702948) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 491540) (lf 954868679756480552) (lf 491540) (lf 491540)) (node (lf 12685058221) (lf 950356288330924052) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 882793497290637324) (lf 876645) (lf 876645)) (node (lf 9335178535360133824700) (lf 16375873652) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 26941055131661) (lf 9150593961442522431532) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874249) (lf 1098994318696153126) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 9002857861673805905932) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 810737552788455440) (lf 855780697364103206) (lf 810737552788455440) (lf 810737552788455440)))))) (node (node (node (node (node (lf 1138821) (lf 954870333050617872) (lf 6789203551122010554406) (lf 1138821)) (node (lf 33538124898317) (lf 9298276000423524368428) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614661) (lf 1004406082405629994) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 7674728317161321299980) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476770955) (lf 1008913531800387648) (lf 101166881374256) (lf 11476770955)) (node (lf 62125695672361) (lf 7822347338732888768584) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510223433) (lf 1098994320709419076) (lf 6510223433) (lf 6510223433)) (node (lf 62129856946225) (lf 1044923084413141012) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697043081) (lf 7600869285471334072336) (lf 134153036005436) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 1044957718224109576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2023575) (lf 7231889363602151653384) (lf 2023575) (lf 2023575)) (node (lf 2023543) (lf 801732003874881574) (lf 2023543) (lf 2023543))) (node (node (lf 123708011454609) (lf 1144019866924613672) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472877) (lf 950367283447365652) (lf 139101174472877) (lf 139101174472877)) (node (lf 876611) (lf 1098966279404814348) (lf 876611) (lf 876611)) (node (lf 8523825262) (lf 855775199671664676) (lf 8523825262) (lf 8523825262)))) (node (node (node (lf 2483101701) (lf 113262784528424) (lf 8781695105466144456742) (lf 2483101701)) (node (lf 130304007577771) (lf 7822347327737772490804) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560226109437932765320) (lf 1062972119417978928) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 855765302590472206) (lf 15906726091) (lf 15906726091))) (node (node (lf 79174300680324) (lf 954876381639639118) (lf 127555160834096) (lf 79174300680324)) (node (lf 1080969475564863632) (lf 8265096221399022469198) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709085524113) (lf 1099008066416705644) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507191877809) (lf 8707610881700160389140) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 9298059812248247402512) (lf 129757942218856) (lf 10403094675)) (node (lf 8120705081) (lf 950360685840629772) (lf 8120705081) (lf 8120705081)) (node (lf 16711885001) (lf 9002857859474782650376) (lf 16711885001) (lf 16711885001)) (node (lf 545000433077911608) (lf 1071950180540858410) (lf 545000433077911608) (lf 545000433077911608))) (node (node (lf 125906229502117) (lf 1117009263874179112) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691389089) (lf 14966833312) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990819) (lf 6936723446222775697420) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 6789194542823244169252) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 927848737165393964) (lf 7674674290458467172394) (lf 13221798021)) (node (lf 130304812884109) (lf 9372026952319524274228) (lf 130304812884109) (lf 130304812884109)) (node (lf 43985431724044) (lf 1004406083345154104) (lf 43985431724044) (lf 43985431724044)) (node (lf 139104127639725) (lf 90169483231246) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 927820697673220230) (lf 1117015865977405536) (lf 130853829984306) (lf 927820697673220230)) (node (lf 64325524299827) (lf 9298239993616737894484) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 5460875831733246869512) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 8707664924895688933396) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237139) (lf 9150666003643397701648) (lf 1237139) (lf 1237139)) (node (lf 16845873331) (lf 950340894765252622) (lf 16845873331) (lf 16845873331)) (node (lf 2056403) (lf 6272532573176966791180) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 1098976176351641650) (lf 8523833459) (lf 8523833459))) (node (node (lf 22542605918217) (lf 7822230229749414133804) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 950360687451242532) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 6789194529629104635916) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 8707691955289546227748) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 1080962877555081268) (lf 114360618450986) (lf 9740061023700435124228)) (node (lf 7449403407) (lf 9371873836529263165504) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125297862) (lf 1062972120223285308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735787) (lf 936853185627815950) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 360297316978098184) (lf 1080943082922639376) (lf 882809993186279484) (lf 360297316978098184)) (node (lf 101716973740181) (lf 950336496316022792) (lf 101716973740181) (lf 101716973740181)) (node (lf 974931) (lf 1098966279136378888) (lf 974931) (lf 974931)) (node (lf 139104933028069) (lf 130851816718356) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14564139145) (lf 864790088797028392) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311925) (lf 1004417075643023374) (lf 68723839311925) (lf 68723839311925)) (node (lf 794712) (lf 8707529812508821061644) (lf 794712) (lf 794712)) (node (lf 139105067245805) (lf 1044942876427747396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727649128457) (lf 8855337969871575646252) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 1004399485067329574) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 7674674273965792755724) (lf 16577781927) (lf 16577781927)) (node (lf 3309929) (lf 8781695104366632828964) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 1116982327450206224) (lf 7674674288259443916838) (lf 1138823)) (node (lf 26941055082509) (lf 7822284277342989189172) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 1062965521945559082) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 8560226075896518934540) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13624270987) (lf 1116999922857476160) (lf 9002857881465015205936) (lf 13624270987)) (node (lf 35737416572945) (lf 8855392028460266979400) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510223377) (lf 1062972121565462608) (lf 6510223377) (lf 6510223377)) (node (lf 62129722695761) (lf 6272631656766815633428) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97317584773257) (lf 9150395787665754980368) (lf 16376119412) (lf 97317584773257)) (node (lf 9002857884217955877012) (lf 14966390792) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973385289) (lf 6789194527430081380360) (lf 5973385289) (lf 5973385289)) (node (lf 16712130803) (lf 936839992696242214) (lf 16712130803) (lf 16712130803))) (node (node (lf 417827) (lf 1080973869248479272) (lf 417827) (lf 417827)) (node (lf 17047224511) (lf 1071972719723921428) (lf 17047224511) (lf 17047224511)) (node (lf 1925349) (lf 6493992581253686394892) (lf 1925349) (lf 1925349)) (node (lf 1148555360443678942) (lf 91270471270436) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 131952334995496) (lf 134151559610406) (lf 2483200005)) (node (lf 103915460059277) (lf 9298086853637220974644) (lf 103915460059277) (lf 103915460059277)) (node (lf 1663051) (lf 14161412144) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 765699907113009166) (lf 16040943787) (lf 16040943787))) (node (node (lf 94567664820356) (lf 1117005970372755534) (lf 134152230699056) (lf 94567664820356)) (node (lf 11289920812058490978322) (lf 8855446074954330406990) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1008921229322158224) (lf 15973638254) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 132506789224625) (lf 6936741465019331723284) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 9150512881256066826256) (lf 134156257230956) (lf 1220629)) (node (lf 66524279119913) (lf 116011228561420) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007699) (lf 8707745983091911983112) (lf 1007699) (lf 1007699)) (node (lf 136905641238745) (lf 846773497706807344) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1026919682161262724) (lf 1117015860944044072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115557105825) (lf 130856044986478) (lf 106115557105825) (lf 106115557105825)) (node (lf 7852597349) (lf 91268860657676) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 8560081973902582349860) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 1008913530458210348) (lf 7674692304856976687146) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 7600959383852160712768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 1044951124375568440) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 91268994875406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1187857) (lf 1135039060579942512) (lf 7674692312553558081592) (lf 1187857)) (node (lf 33538930286629) (lf 9372081013107238862932) (lf 33538930286629) (lf 33538930286629)) (node (lf 522464291522641940) (lf 6567680476157833232392) (lf 522464291522641940) (lf 522464291522641940)) (node (lf 68727597867061) (lf 8707691946493453205524) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416376981) (lf 9372062961325334003728) (lf 12416376981) (lf 12416376981)) (node (lf 12819194011) (lf 1004393985898496014) (lf 12819194011) (lf 12819194011)) (node (lf 2056347) (lf 8559928838321111941132) (lf 2056347) (lf 2056347)) (node (lf 2072827) (lf 1044936279357980728) (lf 2072827) (lf 2072827))) (node (node (lf 57727649128487) (lf 9297969755648862617644) (lf 57727649128487) (lf 57727649128487)) (node (lf 125908377215173) (lf 122608298524708) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 7674638245168773726220) (lf 16443547813) (lf 16443547813)) (node (lf 3326259) (lf 7674692301558441803812) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205152083120300036) (lf 1135014320561684532) (lf 129753781469226) (lf 9740205152083120300036)) (node (lf 3288703017) (lf 9298113881832055013440) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 14161510460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 114358739402766) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 79724190736521) (lf 6641602564839673528336) (lf 8560172059089269456956) (lf 79724190736521)) (node (lf 134702322573477) (lf 122606285029384) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827033) (lf 6789140484234552836104) (lf 1827033) (lf 1827033)) (node (lf 136905641205941) (lf 792723705108496420) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 972878684649324680) (lf 1008905279020367912) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 68723570810925) (lf 1098994317085540366) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622460577) (lf 747685508469276684) (lf 123709622460577) (lf 123709622460577)) (node (lf 139104664527037) (lf 13959954512) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11611234443) (lf 9150512896649229615148) (lf 11611234443) (lf 11611234443)) (node (lf 13893165191) (lf 1004406082137194534) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642313) (lf 101164465455116) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277173) (lf 130852890460196) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1204363) (lf 1144021517400522768) (lf 103365233573926) (lf 1204363)) (node (lf 59926672416781) (lf 9298023803242437673012) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 14966669354) (lf 128107668906181) (lf 128107668906181)) (node (lf 1117020816129425608) (lf 127552744914956) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1155085) (lf 1144021520621748288) (lf 7674728336952530599984) (lf 1155085)) (node (lf 91882494649641645356941328) (lf 8855446071655795523656) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62128917192721) (lf 1062977069569114216) (lf 62128917192721) (lf 62128917192721)) (node (lf 508967238280806448) (lf 6936714443421567451156) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 6493974569610265067656) (lf 7600923328666862616592) (lf 127556503011396) (lf 6493974569610265067656)) (node (lf 7919304754) (lf 122606285062156) (lf 7919304754) (lf 7919304754)) (node (lf 8120901705) (lf 8707655911099364409352) (lf 8120901705) (lf 8120901705)) (node (lf 17114783975) (lf 792727003643379754) (lf 17114783975) (lf 17114783975))) (node (node (lf 1466531) (lf 954876376337989672) (lf 1466531) (lf 1466531)) (node (lf 4362567736) (lf 122606553661476) (lf 4362567736) (lf 4362567736)) (node (lf 1925351) (lf 855774098549407756) (lf 1925351) (lf 1925351)) (node (lf 9408965512754617893054) (lf 6936741473815424745508) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 138549404860456) (lf 855780697632538666) (lf 10000343173)) (node (lf 97318390243469) (lf 9298113875234985246772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053955576127045770) (lf 116011228872754) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 104464343220238) (lf 1941613) (lf 1941613))) (node (node (lf 139279) (lf 1008922877850550356) (lf 101167015591986) (lf 139279)) (node (lf 1089970077883973778) (lf 9298276019115222040654) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1080987069898621072) (lf 5239505895649074839560) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919390896) (lf 6567833605142233874452) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10182981059645083369476) (lf 8855391997673941401616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 1044951121422778380) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 8781695088973470040072) (lf 1810643) (lf 1810643)) (node (lf 1121531563521933528) (lf 1062946279820984368) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6912548903) (lf 1135039055815114792) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305052832) (lf 1826976) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315693605) (lf 6936741460621285212172) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 6789203550022498926628) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134610055) (lf 1135014320024813612) (lf 103365502009386) (lf 10134610055)) (node (lf 3288686607) (lf 9150485886046581620800) (lf 3288686607) (lf 3288686607)) (node (lf 495439944778072078) (lf 14161477688) (lf 495439944778072078) (lf 495439944778072078)) (node (lf 1135039063399415980) (lf 96766553096206) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 26939175854089) (lf 1144052856904466556) (lf 12752191544) (lf 26939175854089)) (node (lf 64325255864357) (lf 9298276029010826690656) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 81372987424776) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 8707709960891962720276) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10805747849) (lf 900814488306286632) (lf 10805747849) (lf 10805747849)) (node (lf 855787295240175770) (lf 950357387439915022) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980353237) (lf 6051198665889813790732) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 936852087324147772) (lf 2056435) (lf 2056435))) (node (node (lf 31339370061861) (lf 7822284272944942678060) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276696404162) (lf 1062965521542905892) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 96766418878476) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 103365099356196) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9731907717) (lf 900827140743299136) (lf 9002812845468741419056) (lf 9731907717)) (node (lf 4362477609) (lf 9298167925027583557696) (lf 4362477609) (lf 4362477609)) (node (lf 7583965263) (lf 130856850538606) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374758) (lf 134149948997646) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 88520417992841) (lf 7822194185559232315408) (lf 8707800054874742849596) (lf 88520417992841)) (node (lf 134702859493557) (lf 1004396184519131144) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728711) (lf 6272640657369000624136) (lf 1728711) (lf 1728711)) (node (lf 139104664330421) (lf 104464611803172) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269899) (lf 1144013269854748712) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 950349691261059092) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714698912) (lf 828750301762093068) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054703804) (lf 1099008062188847212) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1417261) (lf 9150539918246993887276) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1062965521677123622) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 8560136003903971360780) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3219847) (lf 8560054953404329705510) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597587) (lf 98966985670696) (lf 107763280150566) (lf 1597587)) (node (lf 59927477723149) (lf 8855337974269622157364) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035209) (lf 1004406082808283184) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 134149814779916) (lf 7449976939) (lf 7449976939))) (node (node (lf 368653) (lf 1080973874818842696) (lf 8560226095687728234544) (lf 368653)) (node (lf 132504104607889) (lf 9372026963314640552008) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353743) (lf 15571083368) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 6494001592850987663380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638256168252850312) (lf 9150449830861283524624) (lf 127557308317776) (lf 7674638256168252850312)) (node (lf 4362543157) (lf 1004393985764278284) (lf 4362543157) (lf 4362543157)) (node (lf 1777877) (lf 101164197019656) (lf 1777877) (lf 1777877)) (node (lf 545000433883349080) (lf 882798996190953514) (lf 545000433883349080) (lf 545000433883349080))) (node (node (lf 88255274414894044227608610) (lf 1135020364117164072) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115691421881) (lf 122607358967856) (lf 106115691421881) (lf 106115691421881)) (node (lf 1990891) (lf 9002749775282748817420) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8707628904894762926116) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 139651063988264) (lf 9002803834970951778346) (lf 11074117765)) (node (lf 130304007577741) (lf 9298167918430513791028) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436383245) (lf 1099000916571226162) (lf 5436383245) (lf 5436383245)) (node (lf 8389500973) (lf 1098966279539032078) (lf 8389500973) (lf 8389500973))) (node (node (lf 113809185431691) (lf 1135023667417153620) (lf 12752142386) (lf 113809185431691)) (node (lf 31339638579221) (lf 9150593983432754987092) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 6936606350433440595976) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 9002803822876323872788) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408773) (lf 8855446040869469945872) (lf 14295408773) (lf 14295408773)) (node (lf 12819341483) (lf 1071979316256817164) (lf 12819341483) (lf 12819341483)) (node (lf 1827019) (lf 134149546344456) (lf 1827019) (lf 1827019)) (node (lf 1121531562716496056) (lf 828760198708920370) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 126455045701766) (lf 1144052852273938472) (lf 126455045701766) (lf 126455045701766)) (node (lf 565315) (lf 1004396186398179364) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 8707628891700623392780) (lf 15906709733) (lf 15906709733)) (node (lf 3244337) (lf 97867541135396) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 927848737702264884) (lf 8560172049193664806954) (lf 13356032135)) (node (lf 7449485327) (lf 8265069192104676802624) (lf 7449485327) (lf 7449485327)) (node (lf 131405666967751) (lf 950373883201585212) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574799) (lf 7674674275065304383502) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361882121) (lf 900799095143464976) (lf 127555697705016) (lf 44531361882121)) (node (lf 64325524299797) (lf 9372063014101892137072) (lf 64325524299797) (lf 64325524299797)) (node (lf 9002984002601856041108) (lf 828750301493657608) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641320629) (lf 107762072190996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14564139157) (lf 1080958476085461032) (lf 14564139157) (lf 14564139157)) (node (lf 1126003272882405530) (lf 116011228577806) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2089183) (lf 6567707499954620760076) (lf 2089183) (lf 2089183)) (node (lf 68727329366077) (lf 12617777212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57728185999397) (lf 9298023798844391161900) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276495052932) (lf 1099000915631702052) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 9002812825677532119052) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 8560226089090658467876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 954870336271843392) (lf 7231952435987167510576) (lf 900799099506311300)) (node (lf 7583834161) (lf 9372026958916594040896) (lf 7583834161) (lf 7583834161)) (node (lf 44535523123217) (lf 1044951125180874820) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144045712696983758) (lf 792721505279934484) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114909770817679) (lf 9297933711458680799248) (lf 127555966140476) (lf 114909770817679)) (node (lf 103915996881045) (lf 1004406080123928584) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023647) (lf 8560036922513145774088) (lf 2023647) (lf 2023647)) (node (lf 9298276040563618382004) (lf 1062939682751217700) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 491532) (lf 1008911876090232872) (lf 491532) (lf 491532)) (node (lf 16980091061) (lf 950357387842568212) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 936836692819181580) (lf 942181) (lf 942181)) (node (lf 1139544861982818492) (lf 6272640672762163413028) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 59926672416811) (lf 9298167914032467279916) (lf 59926672416811) (lf 59926672416811)) (node (lf 3837319128084159971396) (lf 14161330214) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 108807751488355205487591464) (lf 103363488743436) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 864780748316999696) (lf 7674638259462424887334) (lf 864780748316999696) (lf 864780748316999696)))))))
set_option maxRecDepth 524288 in
private def p39446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x485e3378466a42b1234243895f0c1e255a909c7530ea216a2904c4bf0ea21b224acc9592411482e25d84dca3db12ec26c495983721c4429587370e7647b418e855f0eaa1e3c32e839504fe257c307866f12ae2564902c3e3017a10c422d51ed8abe0d8c1b589630eaa1ddc3c791df8c461a748d851c78b8644628a5c5550ef1256e13e8398903318248ef443b8bb216fc8a541b9887625943aa920508762594388855f238e206c3c7921512b620640dc85910dbe1b0c0d58953026a42ec7eb8edb057a056486a4819a41625541b5836523d906e6295920b240a10ec4b28711238e1c6c40d8819103a484c8f8866b0b5617042e685cf0e7e43fc8798fd702c206840de8d290f5e405c1fd87f703721f942fe5215a416255421d8965238e206c40e86f10dba1bb4374895323e2258c1b3921392be2554151827f2121484636f86ef0b51483e13f839aa3fb1c442af86db0dce1d248fe520d89721332902c43b12ca48248e3843b12ca48144ae855f23c6258c1b58f5ea41710ec8f38964a40b10ec4b292052413479c4aa5205a38e44f44ad86f10dd2254c4b183671ebd47f63c791f18cce19ac2d451e98a5605b28e9c55b23f910ee8e9895b087625548f889530dd6258c1b591e8a3e310ec4aa836523a647a44ad44cf8a4e183c39f443ba3a6256c25c86cb240a48244ae855b23c647c44b1874502f6133c21d8532a413474c89e895aa40b474c902895aa40f183c35d5205830a44f44ae5203830a2572900c74523fd47ae09a91eaa3ff1c343c251d38dd2258c37889530d960dc48e451c7a38e256c37489630de20d8c365838b23ce474a8fec51d0aa615d28fdc6610f0d47e62ad91e2a3ef0c741cb51f587ce10aa8f9c09b0c72360a8f8c523097204bc19c818502da05a42bc85070e7e107c4ab850f23df0f2c26451ed92a61bac4b151c7a38e25941b191e8a3d712e428684cca3d31b2c8e489630dd6254c8e8c13502f9471e1b1855f0e221d548f38955227a2574291879102fa04d44a982f70dbe1bbc39f91d1238d479e3aa871123cb157c1c68790a3c7148c8eb51e18bb21e3a8efc7110abe180c2d487530cce1e3a8eec4bb0dda18ac2d451db8db61b9c2d451d78aaa15d28e5c95506c60e5c18e8327063e25844a991cb23ae4766097817ca3af14ac0b691d58a0e1cea8e5c3630d961bac4b191cb23a747244b251d1a39e2584378895b073244f413e895d030623628e7c327072d472e3aa8955239647344b083271e9947362af87110f21472e3aa855f12aa0e5c19389610a561b7c3778711238e1cfa8e4c7450ec1471e4aa881b103a0e3c3c785d90b52199c4af82a304fe3cf232dc55b0cb5471638886f12387147439d41a1806606828e0c08722c517a62f485e70a1146fe3178676a37b466c361801f0b5107060c985e9038146ee01e80aca373021c05251b78b9a135c38251b58b7e184a8d9c5c10c2546c62df8654a35f03cc052476b848e1daa8bdd17b0f5d46b63b785c70cb102be14f80ab8156001c05751ab93820c944a951678bca18bc8b351a98a0e05ba8d3c5cd0df91fb62ef917c8adf13c4279856e8fa71fb43e951a58bb219da8d1c55309b9468604681f48ed700f4056876b0715467e89d80aca33b0014061519b832e0ba436182b68fb31f7c3ec519987d210aa8cbc76f071546561d282a88c831a0c320519387d600828c8c3bf098e0f328c7c129028946360c585bb05ba067a8c5c51b0a1146262e08614a30f011426b8144a2971a7430a41c180be07023fac04522951ce639c84f30e811fc60bb817500411fae2cf86768ee7172c329476b8ee61dac89d47e18322010c17f81b08f8f1fd43e3479f8f3e1fc2320c61f0ba619042c587eb0fea1f823bbc7770a761dfa8c2c3c307bd460e2ec8614a303176430947ef8fae1ea63f687ee8f37048c3eb879b0f5204da8bfc191007e09040d4517d80b206fa8bdc7f70f7945e60088144a2ef064402385d1035d45d61e2805b08ca178c1f851738d861bf28b8c19122de06b42c6858f22cd45be0028007037e165c0fa516d8c5207d23e5c79b0f9545ae1e180470ba20f6a3d5c3c3008e17441ee479f8f3e1eaa3dbc7f50f6d45a63148654a2cf06fc00781f4a2cb064402385d103591ec63f987b0a2c718bc0fa465b8aa614642b946578cae163c32d40cb8b921dd2064c0c9001e032a8b0c6c305de1c028afc90f12721b4c4a65131a26244aa8aec9610be627a28adc9b7136a1b344d25131a25e1a0c8985159812615428abc6c30b821bea8aac5e50c4619fa2b7c55b0ade1e3c2a58466a2a7156c29084a70ae5186e00a80050b9a0f7230cc61b0b1a1862678c1cf038633c28a8c55b0a4615d28a2c55d2289453e04382250149105e20b84090a112cc63178678965f2cbc59885088c6318c40fa514d86be10b63ac87570b51109e21684f1084d452e1e184d70b9a0f7a315c62d0c561542300c52902dd17fe29481708af718042bd85fea29310c422351478a42156c24c91430a7215c28a2c3e708d9450e1f3855b093211a233ec7550f2519ee67c8d0f03a634521acc67d0b2e19ea0b9c6330aa105a60b984f502d10d5e1ac854f06ad45062e08610a27f191c32785a890d321ac43485a8a27b14342b3513b810a02242a851398b46163c02181b0a26f04a415b513583160682899c03d014d) (ReplayFast.packedGroup 6 0x1e124f1c6eb138b0cdc39c48ef84f206d478247258bea01941e5840489bb147c95244d98972132a195c09b02fd03b626c83cf0ca903ae0dc872509ba03b42ad91e30aaa4a1c0c180eb11f60e6c19591aa873b14242ee861481d714942aa855b0ae211c48f18183250e257424f8277073a23bc19589c3138a019405c80ea91df0e541b2923313890e76477832b06ca0e72076c725037203b427288f5864a49c2266c62312c503b626e85250aaa156c2b884710aea060c392874f037223d447d89e311fa0c941ca836306ca1de44e686cb0dee27dc25c84cd02f203a407680b900ca27bc24c89e893c71374292855b0aaa15d40c1857111ea0aac0dc872511f60cc4055928b1bae05e41cb48f588e21c9426e81b9093e23d447e89ef051e48ca47ac0ab09ba15544ae8725037223d4147928513c602e404d82a101923522942c28f24eb01945a9c09b01d923d60dc88f511e60f8c150827701921c2c05e8b5309d5472e2f885f513cd34061e591168e4b13742aa855b0372149439291e3250e15c40c189c111e23404155855b23c6060c47885550a4a15c468089db052649d44e980651a32055c8e58ec1026a275a93ac49913aa48ce05c927c9a0311c44ae849f13a6275403280b90136039a392c4dd0aaa2774392851713a6213447881b912ba276c15580ab05263402392c1b909ba277494285250aaa156c3a791d70ae2060c47883290e16100c919833b06fe1de43658724a46706e447889db05260aac055809b1b8d27ce0b0842a8807257424f89d308062752426c18322a5212e28e91ca89bb4aac4f981b90a561374426884f254627241bf86eb066e49d44e589fa89bb27cc2b3850d03724aac28992a3256a14ac26e884b246627d44e5c3251091212e0dc91ab13962126148839a89bb4ad4295874f256e13e426e89c7109621241bf833724e94ade295873b0e6e0cdc30789c2a56b1bac37489c6a5671cfc2ee8508a56304d490652ada55a1cda957c7110e754ab634e833d0eed4aae4ec89f30e9e14ac89e89d709761ba426e529586124a5418552a7859a0b1c0be49f383724a4495389fd2556272438589f2a5570cc490c49f386620e6c18c81cf0e4e1c8428585110d9648cc4f9479d80061f7c3ce52a9864a0e6a953d23f252206e495189cd0ace44f428589f7254b1bdc91952a386564862950c35702ee458e0ca9162a53f16fc2d449618976155c4b0529d80fa12a408f529b8d3a1dda26ec5570ef2137494cc36323b14a5e0f48cf4a5234a444ec5295808606b2949c70b06521c9a948d23f13b9485e1f39216a51f14a403e8121023e020c0568041007a1094946c50502d54a2e7608159210d4a2630c8f749a03026c6eb4cf39a6e33cc0e48d00a50f1d3c1bf86eb0ef123ee148828f11f545b60ca916ca50b15542f885f513b625744e952838cc21a62940c737241220628e5c4bb239549fe25c8511026a1b44266527d813611e407444038bea145c03283e308fe100a8eac4f523a949ee38986030e6d49e61e784d8a4ef0cdc37592758eee49d439d51cb8dd2472a919c4bb0aae48ca33dd00103d219ea93ac6490c86488a939c277073949c60da8318a4df126c8a2526d83d60d7a935c4bb246549a62ab877ca4cf026c0bd52658d961dda931c40f0a11498637085a8a4bf1d143c2525d8972144436684cca4b7147c0b649558abe255292cc53b0a7a0d6a92bc4bb0dee1372928c55b24a1495631c8f70a4a7118406452518a4a15d2924c07d0bfd48de2ad9236a47b01dc0388020a4730a7c1dd51ef897247ba901c0350151258e38a87170b51258628f84dc92bf1b2c391495d8ab61294290857092af0b0c77941b9a47a06e4924920292ab1d243c848d98dee155c3bc41b9a47206e44b08955064e48f4385923f12ba156c1cb839b06c60dac4b1874f0aaa060c46c829512be1de42b886cb094a1c8c28b8956a47b48e491e524f8aaa259291cc1b912c248fc91c523da49225742ad91d7247a2364926c0ab2497026c6c45249837248fc4b052478136360a922c33302d1490e1c28333077549061c6837b076d48fe28a8566a47b258c2ad81b912c215e425584a70cae257c30c8957247718e42f79126a47314944ae5237895615da91ac5ef0c7243ea919c14109b948c628b922f8bde1c9a2b1c5130926158a90ec4bf0aa1486e89d8020a42b0d645d8496586f648724acc6430e9a1dd240dc5c5035506e64ac8965037248044b141b98372486c39c881b242a06140c0895d11b248844ab860f12be48b624b8568a443144c24a8564a42b06e490d852b0e7613fc39c85070bda206c0b691e3025e25740be836307761ddc13686370d56257c90a869aa397155c26e51a384fe0e624a9c4bb234520767a58f5d05ae3bd240dc1b9243620744ae85230e761c3c39c85db239625544ac8965030648841cb831f23fe254c3a2881b12c520760dc921b0e7248542b4481b86fe23644aa881b103a1ddc2df80ab0b52026c3218dff05560e4c6eb51cb92aa48b44b1836b23963d7a916c95524363d4c0dc87390a561cec28385db02e20c7c4a9837f1ebe1ddc1c985bf1e7a1aac155922b80fa1852914c54f0ef1489e16e8fbea4370ce490d52258c7244ba911c7130e1e16a290dd21b12a948861b1836b12c6487e2aa921d8e9e1de290dc31d066e254c90cc365072d)) (q (ReplayFast.packedGroup 6 0x111a993c5d90cf14c9602083daa6471b1c89b5321810602a298fc49b25fd4c4e3a2870926254c7632b80ab263318e498c531b8eaa1e4298cc09b1c354c5e3c7865d08ad1e0e3a28782a62b4b6c21453138cbe1e0a988c5550ae14c3e01e80a493af0f244eb530d8b524c2e219866908cd4c263a287090f054c1e1aa8550a60b02348b153038e121e12980c6650f11118e3158463086d4bfe1f38468a5fb49ec9518778a5f70f8c22a458b8bf2162c3f252f980760f6297bc5c70ca54bd604180aca5e7148c2b852f187961362977c5cd07b51c162aa85768dff1c142c886fea5db148c2bc517ba26a45ec14b52eb8bca06fa974c62b0cf14b9e2e183daa5cb021c05652dfa5be1c7a971c5530a3215c292fc70924bd4b8602385d103614b7e27483fea5bb1d243c749dd93ba1e3a229c43108a5050e8f6920b02860f6a96dc5030e7d4b6602283daa5af19843c452d58cbe114a8fdc74523f54af62e183d6a5230f9c21152558aa615d290bc5c907b5477601b803b09b5472602a8508a37b010c26f516f88ee18e422251678dba4772202c51f080903b625d80ec99e314ac948479b85821e6a47dc52925791c9628787248fef1c3493847f386d647223f4c19723791f8e16f92548fbf126c90b4283850623ea0d0c5bd03411f760ca91668fab073467843cd832a45ba157c18f055d07b60c681ec877f0efc1e6419f8316067a0d1c18b0345132625c84c8833b062c0ce47998fe61e623d1c7f30f45162e3fb858a8fa31fdc3e847af8fee1eba1f2c7d507c91f6e3ea87e88f4b1f543ed47a18fbe1e922c5c7e30b150f963ee83e480071e8400147998f32000a969c2e925a31b0c095c12b056d47862ab91e093c3157c4f052cf830e48da8ebc55f23ad46860ca91a0a2fb064c8be51c1832a47028b0c5cf22c118c60ca86308cfb157c33e41b1832206c20d7c191035d0f5e1e183d687bb0f0c1ee46c9897e1b22096c4c1025906ae0c881aa835b06440d641a9832206a22bbc55b0aed15d62ad85748ae7156c2b945718ab615c20dfc193037d06f60c981bc8377064c0dd44e18976138226dc4bb09b5137e25d84de886f0f1c21b43d987860f621edc3c307b511a62ae84688af3156c2bc43f1878a0fc20fac19503e911ae2ae846a88cf1574233446d8aba11b2237c55d08dd1e5e2af87968f1f157c3c747938abe1e4a15bc197056d44de0cb91368f23157c3c847958abe1e52966c7492399482638a92088fdb064c3f65171844245c2965c14702d51c962458724a5930f9c24e842aa58f195c31c8f78a58b149c961c60f0e6d49e62cc8612a3c312ec379927893c31c5c8f049dd8de61b848f849d98c86258a3bfc5db0c2d186e32486f50efd100e0dc80eb08060e744ee89d90c3527062ae83e70a11186e28e84bb0c36270437881410e761ce426f85070836180230dc61b13bd276607589df08060cdc4e0837107160e7428e84bb13b21cb47af910702b2137c76d916505c23f5a4ecc0eb13be100c19b89c106e20e2c4ec81531ebd276607589df080627744ec839d0a3a12ec90089e10eaa157c3c785090cba0f841f389d5017a11d422c49dd93ba276292ac2d905c23f024eec9d31087144c2b3461b85720dc41c5832121a910160b68171027648f21efc4110a110e760758403073a10141ef861b030627723a0c4c71855186e0758403073a10141ef861b13b90f7e4ef8527099612943078843030623c404d817f02f60dc409789c1066e1d0439f86ef0a0e140c300842300f60f7a4eec9db01d627740dc49d78bda108a265c55b0a4e12942bc440593ae44f44ec439d880614ac4eb92c313a6143c20180eb13be06e420284cb073a27048e3c6d325610e760dc89d3030623c403289db05260aac2ad833724022784388873f0e7630bc68c85c102a20e72265c9d70372274c0758403258610148e389d313ae10144ed85f30995471e4ef86d313820cdc36589db13a6495439c87130cae185431c83cb238d132e4ed89d313ae277c42186570c720f2c7b88f771ed217041eb44058a1e12e4962818311e201941e5848b099604d44e083370a1e12e420284c90bda1b2c39c52c58ab615e423884ab093e23c44ea83cb01364522961c9d313b24b062878566a57f171430a52b5836a405a948c711066e1cec39f86df1031495636586d30e760cdc4e04e0f8be24a4a201c4030a1614942b389d88c37129c151928e880703ac20189db252206e430d818313bb23c4155829311e2276c4ef8657015618e404d8dd28c3706e420189db252203ac4ef861b0aa6277447882ab0526195c31c8f3693bb27740dc89db0be2277c42686570c32495230dc9dd0372100c4ed85f113ae1444949440393ba03ac4ef929103724ad4201855313ae1b3429c855f0c36060c2b688f10156026c707921713aa11e405c80c91a99383e4eb884313a617d41e5848b1c1e381c2e183d68c37275c0dc85790956129447880ab13a6019404d83cb1972361c6be803b0c3601fa95ec4a900fa05ac95dc50508554ae619492b78e161c8a95ac9e101d648044ef52ab8e8a0dc43b0c6cf0ec1100e2ad85750ae2060c20188f09037064440d52a58dd61cea951c74d0e9616a294dd29b0e7149ce3249272a50b0d8c3bc52738c8616a2919c55512b9478e2ad91d6a3570c9493947c98fe61f224f7c56709ca) (q (ReplayFast.packedGroup 6 0x524e28a8722a92341ac1008fe8a91f07240e78fa8a91b1a748da408b8116030aa45c01b001a02b2950c2ad06f61d24950942fa4b21dea950c7490f26188c1bd82ad254250baa42c8c70bde2272a29c5cb28a606b2a3fc5cb03594a86950837b0e9252143bd947f044e522619983b2a90f07240e78faaa90b0dec1569258a5430ab41bd92592541520e2868564a5430ab41bd895509e61d24966936f0ef651fc0ca84cd0786136ca408227254152061bd83b702b20ecaa3fc2ad06f60d5aa3ecdff0406415aa3dc18523c551e62e781aaa8ef489c30954759ae208046b65473843a3e5aa38c03f035151be0c083b6899b0dec4aa84f30e921e4c966936f0ef6032c26652a186f61d243c992a106b551b689d930ea8d741e484382c1057e0af48578ec1277e3ed2065c5570de6032c8f64feb9f423fac0ff8fb2a8d3367c7f582171f65519e1658ee8a8cb3ed46d082171fd9518e6c48f7904163caaa30c2bd1e05517e82d909503f207fc0fe8fdb22164ee4702545d83aa3e02a2dcf4d057a3bda821d0791f7e08448624f939f26410c83a81f91f75410e0ff82051f4940c600b81449f27410c81882111f253b0e761945b1f7a0b64749545b85ae0b547644ec3a16a3b0c1708fb69b8b516c6c881f91b89516e10181fd1f49516600e801f12c536ce6d99031041e3e4aa2bc5cb0355515601e8144a8a7002c0068962a8a317948be45db8bb61c62a27c045004151362ab86490de61dd2a25c7930f2a1c5c9095449891a1592a23c041288b020c0535443810e029aa20c6bb08c21acaa1fc04309c150f6021804709b550ee2cd85a10cf150e62c786788f2f1c5c2f28796a86f0f3c21449dd8ef627743bc5435a142042c6eb522f8a2a48baa19c6390c7a273aa18c37302fd50be1ab835b02ee07d2a16c197032a0d5a296c0b907c613ac2968454a8571b0ca14c5c70df9509e89f877aa84b14ec29e835ca84717a40df5421886a0082a0fc51b085550760fa862f0c521adaa0dc25b1e2550662cb8610a82f00f402084daa82b19949f154138bde44a24eec74913b22772991c35d26460d5a9dcc03f277147963aa91e4a82317eca07c7db0f69503627a85050851502e1088f98a813167c38053d1a8124f4416482c51de950267408f4105b63bc2a03c2c7062d50162548120a80714f492c835d056e005c0fa44d98a1a05ec26c843f0ac950062fd806927ff1e843f353fd88c212ca9fdc08727f300d405353f78862115a9fac2b706b54fce326877aa7e31d3c1ad53ef8cbe1e229f6c55526dd4fae24880b7050203a29f4c175056d4dbe4aa87490e2a1de49b7877aa7cf1b1c15b53e589124b529f1c3e308a54f863328e3c955b198c55653df8a42129c21553dd8d9a13229edc521094e15e29ecc6cd1ef94f5e3268776a7ab0f2c7b553d38b3e19529e8ce85058639e29e7cdd5040640fa9e6c6cf0d9a28c29e5c64d04a54f169e293cd279640d410c8db0a79b07e4107820d1b6d4f2e10082031b914f169e28fa91b1e081c7c853c5a78a36341098f96a79307e4108820d20a54f1e100820521194f160fe81fb1b294f0e0fc820f1b814f068478dd5040e40fa9dfc043277b173c0d853bb8bde4a0a9d3c0452309103620e840d0a114e262ee85db0a11489e2e0938898db08041069040987f30fc6369227217531b616382cb1fad30fe7f893a7220d2f7e6368bdf058e30fa9dcc5cb048a06c2636cf5d18da3d1a9dbccab0ebe32d29dac6d112214ece05c939e8c630d6c3188356a763001c0fa53af8e9e1dec9d4835ea75b02dc71f53ab87964522636c2c31e0130fe16e8ef097bf2f7c7a04c35893e15da5efc2cb1de92f165e28c6d17960b2c61a4bc597be30fc16e8bc497bf0b1c1618bdea75308cc8b65371810e4dc29d3c2c321914e960f885a8a7471b3490653a187f63daa9cfcd4119920374718539d87ce126c215539ba6fe108a9ccc6f50eed4e5e04d83cb1c194e5605b8e6aa7270ecc3508776a723149c3078422a71f1c3496b52f18a1e4bc29c6c03f01494e2e0468020a71316fc3bb47738c521dca9c3c5390ae14e169c08776a707021c0fa53818d561ce29bfc03b23094df63378466a6f7176490953798bb217042d45377a4261e3a9bac633012607d29b9c03f03614dc62c781f4a6df171c380536d8b8e4dae31185a881cf02e40735369835a00140df536783b2421a3d2c7a50f694d9684e84c71d814d8e33986710b51495690591ed0eea04fc90b48f1826a4bc2201c78f0cba11621cec4030a4a23c492a839ca5ab10c41f192d4a6c3026c31c8df8a6bf0fc428449db8da604d41b88ed893ab49f4343844891e303ac47849d38aaa4a1a478c9db08060e742a9818311e24b8c4ae8471093e274c4ea92fb886202e497d51418b82450498ec5990df9277e2e683d693b7276c4ef840303064c7447846c18d821bf29aec14900fd4d6e281842aa6b30f9c233535786464ada4ecc64913b14d56279850702d54d4e02083d8a6a3141c0b6534f808217341ee534d8a1a4bc29a5c0c100414d262fa9292a68f17d40dc5345813637ba9a1c7110e7d4d063a4933f8e221e3a99ec4f10a0a05ba99dc5d12309455e183915706214ce62838170a66f0f9c25953358c461952999c6d3225d4cc628c9254a65f14842528578a65b0f2436591eca657018c07253298792) (ReplayFast.packedGroup 6 0x2b945b3843d08722d948c2853302f61d140979257136152e639f873b0c064842a5ac2410aba150c2a0855f0ab614d427794b513662684241835f05da0bbc9059483135552d612082450a8615042ad8535296a0d7c177877d296f48044d854b5848209142ae85430a8214d4277835f05da0bbc3be920b2402267c4d48483290552ce12b8c16a963179433f54af92fe11d44bd54a984b62f92a53c7a30f7d52962ae855b11ca11d44704bb1962e08ac11b8b9b173e09645d88b9f04ae09545a4945117315286016819ca93f1574046805901995266295873ea92b0b4416a8fd4a91b009c89a54818c52089c8d054118ba616cca08945d805a44d2a29c6650f0d5116292818502d9500e36182b6a7db00d40779444a7570b5415f8fa4951711d42438a8aa727188c328536f88ce11bc07d84b6a1b73a3478182d51ea53b867708fe305aa436a9a3c51d0aae1ba48f652a18cda0fb423343dd8836170c01d83dc81cf11e407351ef80fa23ec0b5860b0a0a461421251cb8a1e47ba8cec5bf0b8e1cda8aec5130ad519062d686408d6b0a7435a50bd8a2e17bc96f50258a3e01dc09f816a9f3b37247d4821d21193a2601d85c308360f6a4aac6290b9608b432a48558be217bc4c64845845600fc0564835845a515a057c74912aa1c5c1bd8e89015e006c2d088450ef61ddc41a885507660a6c8ae48558b2616843f49258906b255438a92cd06f621143bb8e89015e164c3a4877b0aae1c042aa80150e2e06fca3b8333001a006c1d988550532029c7ce923f106a52944084f9d9186231c41685f1065206d480848558b42006c8ae48459d1202bc1e1895509e6140c96687490f261c5ca468845204a164c2d0865506f6005400d83c70aaa19e482883b7076606040b08f9c908b40943b68e89015e0f0c00685a1003e006c2c992a106f6255438a850309e61d243c992cd0d42193434e869f272607d405681ad08460ccc9e28845056e42f49a38854a0a3089ca1250259d1202bc4aa87490786168400f859306f61c542798793259a40949b782b709b652043508655044e0d5a812c9551d1202bc1e387490c6e00342d0801b002a0dec3c9865d0e2e140c9668333076a0ecc0c0826d0d42029c0df8679018611a42388697119a20c44068329013606d46d24f9d818610a425b84689d4b002c00c80ac9d1306541bd819706ad376e2e485cd0eed33e624393aa99db25c42f78968899b13340ed81cf03ce33aa266cced03c2072467c40af8e920deca50858f259a1e4c4aa87150e2e02bc1d984cd1d12376c7ce87790eee44fc1998ea4a0134024812909099db517467650259f6a08646eb501d9f6608646ea5009a0123f5c1078dfea01308341098da09f3b1d241bd858f07660edc4aa87170a0613cc3c992cd0b8e1bd42e6877b27da51bc29c81610852356433c84b708d23a9412582531d4f021c8ce80a69d4b0dec4aa87150e92500a744d22723e251da6edc7170e2a376c3bb8623227e514a6edc5cf05f61c026cdc009014d362e6c590511fa207e48454d8b9b1607ec1068f9c9b173ebc100903a9acb35947e88df7041e422a6b2cd651ba208346cd4d658432084c7d744cd86f61d242ab88d90999356633784af0d7502bea4c92a106f6255438b87150e0e13cc3a492cd2942489c06580af293e402489f82990ef61ddc2aa86cb0dea17342e78d591b1606d47449495026a359404d88e5239623a26b2cddb226e3592744c8db0136385a6c5cdab204a110c80e4d5986f61ddc36587490ef6155429e89550e2a1c1c966835b226e3a24a538d8b0be206d46ac809b127204d47544d8b86f6362c0da809b126e04d475384431d49362e0da8d599b16356416d8da6a94f529c4868a4301360ca40da8da5076235baa53c5f1121e529604d81b51b5d3a2674488db01363812744d495026a3a747448edf088635aa744ced7059e3b3c1d88e88a92b269c4d191cb8646524a804d4a529325284a4a895506f6163c38a9009099a496415b801722bb07d4a1250098e921e4c4aa87170b1e527c0c0837b0cf206e49138503259a1bd43bc87770a72172c2e494b11a3650948d084690226339478881c71df9346e0dc91cb22ba280a67dcd1b03c2072467d4d1ba012071c68d4f459de23c1c0e48f44a94b5284152949f8e9225541bd858f0e2a1e4c350829b294d02bea4f829b015d527e3a4895529420dec2c787170a061e4ca54877b0a725294112837b0e92527aa54c58f0c9e171c055877901e6043429c84690cf15256a50858f06f6255438b85030e921e4c0fb94a913b2171c3bc8539295e525405554b18a0613cca5854af86f652a42e3858f0b9652bca3e54b1893a108aa3ed47d1f46370c10c9056a8fb51f410382011b4151f6a3e8fd6a09f413c7e782031be9413e10382011b3136f68278dbd04323e6aa57c74906f61de429c81f712aa1c5c2818793234207d433c808708d20a9408a8f5f295b3624a55c2191e0552a60fb858f06f6255438a8749294f1dec3bb86f5280552964aa87170a061d243c980ab053e5256a4a8678a9430dec4aa87490f2652844b15473a94a51cc6db82051b2951ce1059472a94b37e47e9820320a5528ea51820704323e7aa51cdbf04023672a50c6230c5e527ea12877aa93b50943bc549b828a05baa4cc9550e2e06f2a4bc5cb0eed5256079810d08d1)))) (q (q (ReplayFast.packedGroup 6 0x18d49088c6315dd2bde5c68b49005e2b94574826518120ea45cd4aeb805e2ba42ae855f05360d640cc8aeb16062bdc58481df04ca303257bc02f0aba157c14d83591606177c0df805315ee0774584c26518092bde1328af696072c0c62a4ae985360a641108227044a2ba2581c1df03ba327459f8b0a95d32f8c2ae855b15d2314c594844109663132574c55d0ab6077c0ee8ae900a606fc2ef8b39193211042598c8a95d315742ad8ae9161211042598b0295d72d6c5a681df03ba2da459f8aea95cb2e34017855d0abe2b9414d8359169d2d265a483a916c12d3e5aa8b4f16da2fec1308c10969f2d3c133826316a12d3e5a7826517c92d561108b551802099c5ad81c516992d565fd8c55038a2f72572cb8d005e2d5460d8be703a6308c133826118522b946014b8d805e157405880c90532306c5fa8be703a2305a57fcc1f15fe2e346234c638a8213fc616c2b30d912fd65fa8bbb16a9305e57c80f7173d2fd65dd8bf516d2302e2ef81bc97eb079c5d88aea977701640dd4af595ea2f9c57c81c717852bd657a81c3039a2bca57acaf503b22eea5f7c053037d2ec602981ba971b072c5f74b7398b2078c0f281cb161e2d9e64f8b3f18012d665878053037e177c64f4aff983e311c0f181e515fe318c59fc0530fa7177c0df47c1a76e31c23dec7bd04962b945d887ae8f7b15742af94a522aa1ebe3d787bd1776076c5fa47bd839e070c5ea47af9786308c0e48be689af150429a93f2805f135c3de8b67072207dc2ae855f16b200bc3e987c1167e30c2017c4d70f7a1ebc1c881f7057200bc1768305196a0dd43de87af06fa150c2a0875f16e632aa017c02f02f22e525b9c22d06bd2d9e2ae80cf016e52c23decc7b09ae157414c829b075203243de80b716911ef62ae855f06b2032447688e111ce198405e8b6c8f5f135c1c8837d005e025c0fb855d0abe09243d780c9011a03345c680cf0f7a2d9c59fc2970d020d64658855d0abe2cfa5b5cbbb04ba2f725b3c04b019e0ae43df87b10f465284579802500cd1ef602580cf05722f0c57c802d29421ecc3d080668f5f0df401780970492094c26b839103ee0ae42ae855f16ce2dcc658835917621a045b594a10f5e1ef461880d3052d2dce0fb809704a62d9c12f8c3096cf0e445a68b5529421ebc3de8c1701c22dcc5b38b69185a302c5b64c2d8aba157c34f8358982f15742af82970d020d645b68b3f8cc62cfa5b9c55d0ab6033c06e80e115d62d9c3548b7298170e443458297019e302a5acc37d18e12c7e19a92a490530e9c5db44d796b2135c1be802f012e20a4124834d18f520a64148ca70a8615041be835c905300bc1138bb71052045458f4c138a2629425acc37d16212cfe33089a0963f32542208caa9053156c0c444d786fa150c2a0855f09ae0b9421c44d786fa150c2a084d7194e0d7226bc4d7034a06441be855b0a6a13bc0f78b1105da0ac41a6920b174e2c7c010882d227a20a258fc55b0a0213bc0c4807102dd2c462a185410abe10e2577c1bf002a16a226bc37d0a8615042af82ef087112d63a289ee88730e3c1ad419f80a64baa017c37d182e00bc2ae819f019e035ca58419f83ee305c01782b9185a009c0ce87af0f7a15742af819f06b21a0414b8391071e31ea0cfc4d7196100be26b8c1704da10e42ae802f0496092425a8083033e033457b805904aa2bd225ac55d0abe12d48aa8aef16a209545a74aef84ae52a225acc1104ae2db20cfc55d190500be26b8c17005e08cc59f8ae90aba157c8aa8b1f04b62c44046819e805f135c60b826d185a10e40fb82b90aba156c1298087005e1ebc3de8aef1616328c5c68b6d18ee2d6460986810d221a4c64e8c91083e041c25a4c13816e0a5a5acc55f07220e3a577c0870aba2ec45ac8af504b62bac06480f115dd2d665d88b8d1802096c5b0834d16b2157c189838f06662d6a5c6c55d033f0144066402f833e00bc2db8c6696e7107c25a45ab8aba157c1ac44d7982e30b490a84d70b5500be0c581a1033a067c8c6802f0b6616dc5c644d784660ae426b81f70aba097412f8c8f16e6032406780f518260a5a647c55f0722323c1c78b60991f157406480f1293e2e62609c68d0d0e323a605c55d296116ae60b85ab24292dee2e985fa8b57157412c825d04be2f945a880590106033226bc18b03ee1efc3d881a1033a067c013802f0b5616cc2dd85b7171a08cc12c8c0b16f6304c26b93a6971b2e3464c5215982e09b421c824904ba097c58f949f1621305e6188c17044a2d1260bcc3118f615742af8ca705320a6c1d480c9242a305c1328b72994f157c1c74c8381de03225c6cb09171a329c64184d707b952c60648b72a94b15742af869d06b130b621c8be2976315742af8b6496d72eec12d8bc296cb18bca584ae58aba157c31785d90cfd10e621c822b168910e65a28245046e10e46138241183e2ec42ae85410a6a2b945b582ef16ca1df461681030ebe23ac05c899e96d7150c2a0835e96cb140427782ed05ca05ba572c23708722ec42ae8b5501e2032221cc245176252cca5a84390aba13f4277923f15ca23844ce8103021603c45b58b670d26121c4cd8b6513112b9657294a50862495e2b284e308a92d96307842a95cb042c078847516cd10e6a5a94b3048a2ec40d381a50abe156c29a84ef1366239408580f116d6) (q (ReplayFast.packedGroup 6 0x546e2e581b0a69702fc9a55519853e0ee2a8bc1ef06b954562e781aeaa27171c37d5511862e1b2c156830aaa1f415c820820d1f4554361d38f5eaa171d243bd55098aba0f9c23155078bea41b233ec38d0cf9541616d8f02aa070a6c1d955018c8a16a26accd590d6553fe1c683b4a9fb43e48338209224153ee1c683b2a66f10a499b8426a9f313cc98d54f787ce3022a7ac5cf0df953ce36686cf146550262c79408a9e3064418340ed8a3603b2a77c6370d961df2a76c291052a23aaa75c66327ed53a600280070185539e290849923e9539614182890371538e21880b908a90a2e148828b0371538636794df8c721d92a6ecfb107ca40f2a6dd4db0d9e1b3450754db942e1b4453754d9878a12f428454d78142028c01052cb8a3e04ec965506d8a221ca281fd1b50b7e2c22256c3ef09590ac6158812c9fd713b427d816a9bab3fac6ea821103f241b26ead0a9040a40fa6aecdd5098e3572a6ac58f0b2e185a096c14702594d462799350a1d305240304d2b9a5644240f08fdaa1cf422484784c71d753b5676a90e7098e43a2946c4f12519534e1f58060a96701f4a59918ca9a310ac21285c32309533e028803500fd24ae248848d08ee24aa037c4b90a6501b628b83cb07fd0006036800100dd1c8639084e50e51533638493eea997052403a816aa993145c1e586d109914bfe24e92fea5bf17bc96f54c78e2a0adaa4ac521093215ca9eec3cb27b94b7e28b86cd07964b7a613c629184d2a2e2468a8aa78f0b64a4a43e583f24f1a1e0c3c107c952ee2af94ba870b0e14a5a4845810e2112a62c03903511f7e29192ae8343157c3ef418b83160682601c519180551ee292947aa77f0c149df54c38aaa4bca8f0c51b23c153061bf88d8a4130acc904542188da11ac1f79420a97f0614998518b8e2e1c5490991f10f25118e25d918a811f1544047846280ab015420583f0a97b10c4222516f886245baa5dc4bd078a14ac38885089f1b0f0c1e2859b0b26146c7c654b58dd61dda42bc85110ae18f446754b1a9622184366886ea967166c2c9861723de184aa58c6d10d9e22fa428c6390c7e2142a54c5190aa647b29d4c3c70b420f142cd84a1275152861e183c50b36164c29084a71f1b184c2114d3785320e0c1dd4cf39a6e33cc0ea81e11f19527e19c8711293152161e185a50b26147c26d91ed02821bf2a3fc3390a564aba9dbc14d0a114ea633b8466a7233b0c76882bd1d354da62808170a04f19dc237454f8a9e1dea7f3c6630cca234269bcd37204e071c7f3529184ea4a0a90ad485118547be2548c8a98c706bc3eac4cd18c61f547c581d919fd46361e183c522ab14a4214504fa81a17fa6ded04f1b7941261c38cb185320eea655c19928e6086ca514ca7869e1542651cc9f209208448194c9f83f208148414c9d8e9e1dea64cc3c3025e324628f84da991f11d4243889899170f0c1e2807d0a521092641c4a318e531de29491ee98e70f1c1e2937c98cf19341c4877698c7133468a8faf038e400262ac3c3078a4e42626c51d09b5311e19c91e898530d948e84c27844e1952611c13506ca3a1260fce81059639e260bc6eb0a560cdc9574c11879621fa606c8a507962302604c0bf086a11a2603d3930ca218943c74c0589364a42601c55309b5300629291d696d706040554b0f961e2dac603820d177d2dae0fd8b6a961f307c5e1820118052bde57b8bd5005e20a40dc4af797aa2bdc5f18b0f03b230c257bcbd515ee30c25b4cb691802083410d8c2698032f0c10a8bd89797302c3de4b3980822c462e491848f832f540178aeb073a1f045918b11183e2f0c100821b18062e346134b1197aa00bc575839d0f822c8c5888bcb03f608545df8b8d17b12c465ea802f15d60e743e08b23041a07e45b48b8d180d20a65f18c71041a30c23e0c7c105ca2c423e0c02f15d62f543e081ad008600e459c47c18a8214d42e585cf0b8a1de43e0882913092fee4c1897d0d9a26125fac00517cf001c0664be58bbe17149b44bd597aa31ea5eeca830cca298a5eac55f176e0ea41c74ba783ea0d7a5cdc197032a0d7a5c6c08727512dce36485a895e718d42d447bd95e61ef25b6c59703e92dae0fc8bca96d3319c60f821117952d9e01f947e96c3163c0d64b5b8b8a2d6601f81ac960f2c1c5e74b2f80a60462583c4fd09fe14042778b07165d2d5660d821718a52d3e07e80c8965b1af41574b23969e2c8c596820d16352d3e5a78bc304262f2a5a8c00f03e92d3e1078219183d2bae1c88aea969b08746554af995f2068a414c82918612d262e28b2896731404277816e965300e40d64b0b8f421eca584c5970ca92c1e10e8c72960716ec0d181230d7a2be63d687c7055d2bce5798b0703b22f52579c1db15e52bde5f181c303b62d9a414cc5903ca327a3decbc315f20784611402f86fa1ef401782e50abe20a42a1854106b52b96176835e805f00bc5b98ae4905320a41c747bd95ca09b401787bd15ee2c0c0e18b6a960700bc5728c0115ef06f40dd85df00a62bdc5ea8af383ce2bca57bc1db03b22d62572cae515d52bbe542866514c92bae6538c7a95d317940de4ae595ca30c41d283b1174d2b966188ae5171a00bc2ae855f05360d645748aeb15ee31545ee8aef193a07a45d88b0a95df177c0df80150aba157c1ac81930a8214fc0d382390c26) (ReplayFast.packedGroup 6 0x263e094878580860512297c21d1e6d0bf6193898f065a0bf428b8f73247e2a7c3858c770bde26e44d685550a4a15cc3c284a10a5e13ac1f1899a98ef0bf41f9871b131e4a2254fd23f05fa263c1968f73180226b43859230931f3dcc17e8517239e0d8c1b480eb0c9a4994ac7433189b64bbc905432d86620cb2424c04303510cb613b839a85fb0bf47b985550a4a15cc2509153246e3004196898f0662300491b855522a614942b984a1131e15548a99237180221224c7c995131253344c74849953e21243848c77151d2a7e4248a9e865b0bf47b9855522a613741968f7309ba0bf42aa91530a4a15cc66f80770226553c0ad908704ee570266fcf7309ba0bf491b855522a61c6c30c95c106763d3c66f81e707355706aea896885fb0bf4a72529399d23c0c0e38f1498ef144463b42b182720ac263bc39b0632073c94942fda47e586c38d82fd2c2d319e08b8121093a033217ecf730e9e13741bf832705fa23eeac3839a85fb14a403e84a91ea60bf409e9355251a23ec3c784250d4a0104a0242fd895214a403e8c7729a20bf42818c672b821ddaaf2c529027e5792b0bc3272c2d586e7b9923f0e160c9c8e7839b06ca287426e8319151a1c9c0e7898c865b0cb419889688163045c09080b108e21152633c4a918ce4a3a91bc555246d49a637b9268ac070da4afc4f73abee3dcc4c2961d2bee3dcc53e960314de14447075619a27a29bab01d5f71ee6580c32d8471094e12ac2508a5914fa299428b85ef07c61c2cb0c86cb0e3d58662f7851729520f241ff56118a761e42b01d5f71ee648fc53b552786b23dea9eec1791b113dceb0896030a22549c9ee8f72aa4f1b34288870b2c353dceb01961d2c3257dc52a863914aa1b3438d861912f217c47b995271ee1580eb0e96192bee29acb0f8a5112fa17bc38583292c05587e9ed9610ac3b0a2cb08561b80fa1c8c38f831d0bda492428293de88030f8c2398400ac334cc4b08561786763d4ab0ac37129c1584e2e485c723d95846afb9611247e0ca44bf5611abee48fc385927112fd4d5e3679356abd711f4af5560f8cba4812b06c3732bf14ca62189328ac1717bc2fa8980ac13165c329560780a20082b02c6cd2b79580e28b8726ac0312a421253498a2e4d22affc93b0796249a158c175056157f61be81b8abf709f413f8948abef0c9cafb95fb07353d9e30c8f731eb23a1c0bc84c71b024d4c7b355fbab9e57ec2928aeb2ba62ed42bc849f2aa2032478a825b1c8157ee13f8277136d57e604f817eabef48fcae783272b0957d603894d7023957ce2c98020a9cb0e3c7b1428b8a4a574a141c28329ca0a2c47355f183de0d7a2bfc2af0afe068aaf7c36b12b557b60648e40abd7198c34c55e98c761d92af3d417014d57961e891dd282e50f402455e38ade19bc24f85390a76119c281878eabc309fc13e890cabbf129c32d55dd88be14228d3c4db234e482aaedc7630a621112aecc4a90d75575e79e8ce903b23c0a05fc4a90cde45141f380bf018210941e880208e5317bc28b872909d248c2aeac365065a0e5aae9c4ab0af157463678f7cab9f0dac8e755a98da228ba197c32f2b5155162f79544ab9b17c42f78978ab970c8c48155bd879656f2ae4c49914a9571e0a48462ab8b375c68c80d11cad56d6ada93cd147d570e56184dd148146e611591b8ab831a843c755bf8b920f5aadec517099156ee14e9404ab730f9c24e94d0ab6f42fc76e82c91fb556d615c93cd0da22b02ad9c49f25c556c628884c8ab5f02f420155ad8faa06e2ad5c521093215c2ad4c5f10e4118ce3198436ab4f11e48a455a584fa03a2ad1c27d2b430c9c1cd557589164bea4a9c51912a553ceaba94f31489567e29083e7093210928c9c3c5232556762d481f12299566ea758916ab331464a0b954ea73712641f385212736539a996c06329cd1ca6394932d07fd565ea7689b68adf19bc24f8c350ade15c2acad1f10f1d564e250865aab2307e47eb558f8e160c9c391558d852a0e6aac5c5bf0c21562613f827113f5561e13b827f135956164d895838e1649c2ac0c49d228955fe3a493f2a9d711dc05e94eaaafb04842308116aaf700fca8a531d8b1a4c72abcd0d305b63f22abbc5930b4a1bf2abad4f30da22b1aab9c5930b36184aab8c5092a3e1c64a9cc58d2a7155be2cd85a50e325362ab6c5930b361842813c59b078a16841e39026aad716349d35569844e195aab3c0510185501603e9404972b2f8c5ca82c918854cee023933a9a0317bc68055658d3e1e3aab1cddb07ad55862c785970c25557e17c955d808606baaadc5c7184d556620f8618aaaf010ca8d55558b2a168c32a5553a71246d2aa8c1bb037a01742f4554f8a32254c9778c02aa9b18f4146809d1ba5552e1d28f6288c70fac23153d38b224f4aaa4c20d1fd9551e0c88195049153e61c694f90ae955162f8898aaa8355042e485510eb21942aa1c6810be233b2973c41325cd0b9e09482e7056d55062e486270ca154fe2e581aeaa7b18a4328553b8b824c7430955398b2e1942a9bc29b077554d62c7859f0df954cea8f9428aa63163c2cf86faaa5f173c11b8b58aa5b08e432b552b850e428aa94c5cd00824612a93d51f2a2554962778550aa471b0ca7a55218b8e1724270551f8b22167c328551d88624c5a546c5110a2e2a322b5c4750ad5))) (q (ReplayFast.packedGroup 6 0x1bf2434c68b0d2244b2093c07d03020a64434940d06660de40938117178a463c6334bc5800e54ea093c18105320de41db838d27b62f9cb12940d29660ccc965924110d201f429480a30142577cadc8145231e053c80a80cd0982049c94e835923262f141af85410e9e1bfc9d3953f035e17146938ab129d62b42693d5b51a4e44c41b88ad2a74f554c1254bc583e20d444228437178a14d42ac87d5271251da8c9d69b135d2f169d785510dfe2f128c7c00500220514a654be7a81a52cc199924110d2060403e82990a52463c5f394cb02d6051c15b85910b32464cb00918497cf01f40c0829910d24904a0683332966463c090849d022e56ec2948129226e16442cc8613274e10a41f58be70289463e051918f2bbd5896a068333259606049ed896f2c3e28f2229c47708a5577e03e8529299605ac0a394d6aad758941295015837e55acaef4d2798d6349c84781e7039a43f480a9389037d5896a9c91b4a81b0a640c0807d0bfe051c92081492966535c0b4886918ce001c69b8144a59749040c0807d053252cca0681470292535c9655601800e060403e8c66abbf07040df85df085154ee0469648a81b0a6403e8529030205ac097817b012e4b2e09084710ad11c9e3858726a48321a40c0807d0a5216542ce800b003a46149208333232605140b5519380fa14a428291932819490603e85290bfe413c2829193ac02184a434c18100fa4904add809710d205a4097817a90d30a640c092412b76025c8c9831d066621a49659583103d4b2e1bc85a7032a06442ca81970496193437e8bde90d3169c2d181910b3a16540cb886902f604bc9e8836302fd490603e829923260604aef92410322064c2ce85951056184c3ea5241a32606440c9859d0b2a065c0c0807d0532490418e83330c261f5440f88330e16524c36586cf106e0e1c5ef52418322064c2ce8595032e17fc0b4812f0282184ca0687d50fea207cb12817ca32752cc8c947278a2a1c9a8c9c07d03024b2c8c994d7299604bc04b817aa3c30dc40be4bcb979655428c9c18100fa4b2c14c85292b76045c8f09241066654ec1bc9649011a464cb4f82530c5219441e79539236a10a2b4fd1772d3b06bc2e28428abcb1b3c197553b80fa14a41e89025027e137ca9d940ca483060414c83790775478603e81810532048424e84a7022e56ec29491e10aae579426e8387259612ec0d7825304920234920802102920164aa9969b136a4e3c4de569b8e1648fc4d989ad27de2662aa9caf52aa61f52922c18100fa4912b4cd53f049e06a2b4bc15b252557ce0c895f3035d5a5601c96938b8a06bab48c1b512dd5a3e26084bb028933b6aa18ced0bea287aa26d0a70e3a42ba930c557289a49843ba4f9d860a5572347c5ad0bae0ff434785fa9b2b3e746ca526b8a3e49aa85ad68f1f7a42e416790b4ad1f5a3c7ea82bd21a55a3e15d82c31f915a36b228c40ab631c4c38785a923b656c2b45c66f26815a26314862506b95a1e233846b07de030ab42c52b0e755a0e3818c4d0df95a0617d9514acff08a417981a89f8b3e9c7e281cf1f053a5674a82cd1f913e76b3f8f9d041a083c6fc4f9dacfe374c10c8f9cacff086c10e82111b913656b3f8d951b1e087c7ce4d95842a3652b3fcfb11b3a084c7e94ef99e0239e42638ef8acfb1d248a543198e1a0c62b3dc389296959e62478568acef155c3a487749dd33ba487282d51fe159ce25d9672aceb2704a849673897e1c0ab38c3911ee559be2478564acdb1c448a892ed0a761a9c3c749d58b7e185a22bc43108f202e404d89d508ad59ae3aa878e9da308b4a8d4ecd9d9a3b4416e8e94acd304d41b68d62accf0ce4a4c56658aae1ba44b2566389564bb2b30c6292341491e0559246acbf0c7c1ca565d8c1a181c90944e38aca138c22c565b802600640614a8d8a2a2a32a67c0ef299d532e29494caa4ab155c92a546b857251aa296c47f0a595056239941491e3143c478565988e64522b2bc6070e6d595617796538d861c0a96dc4f125b5115e05c8456aca302dcb27c27904d706d4135564d890615a2b25d16306c15926127953f0491365610b8d94ac8f181c39f4e559a9a037472a5645898212fc15b47878e8a1e1ab21c3ed08d1454e05e897a88f7454c23d8a54a2a7124c8a947638c761d8ab20c60f084d58fe00a801b078a030c23455b18c121ce2a77d5b129de1112b1ec5e10e31569605b95a4a9ef1274a7b56398c1658e2b1dc03f237158e630285a8ac6f081c82055a9ab522aaab1ac5e30cf158ce7d18fed04163682a78c19729e158c603a8600ac5f18ec881562d85120a3c0dc562b853653eab14c0bd126158762418564a43b16a4216921ca6fb128c9be55c18216042435d53498ef61de4324870088f7124c23d4d339a663f7c0e39020a2a712045274f73ac3a3dcc2aa85250ae6128417e8c01246e454c9a495c0a2a70bf47b9961d0aaa149491b91530ae629542509627a9d6293a90dc4fb0292486a918c32324614a0e13d9282a5ab4b54506562586c62f7a229c65f08a5588e0228424ac4349fc534533989e64ce2b0fc70b2c35587617e870b247e25fcb0dc32924e1585e89e8a508163025c05855c1930e4f964c093e512f54bbe0bc844ca4cb482c270851b22d5462e8c5879088f711ec5304cdf840a3c7263bcf0303863c5254fc6cb2b1d) (q (ReplayFast.packedGroup 6 0x52a4b778142ae1b061c99840e78136039ab85c00f014d11363af844cae13026cad357078aae1542b82c5250aaa15c43749347109604fcb5a92e70e715c0e3328f7aae03060c8fc56ff8a560cdc0b756fd830658027b2c3f30796122c6bf93531ec95bee0b49351083e5262b51c1850a4a0ccc0a096a302d15be61998d36adef1c4c387913eadeb1bc4935417586ae0d740ba9402ade70614199837729fd50c604c9430ade30604658462d8c5a10dab77c5c30e6d5bb62c685d90e061cdab75c14723d15ba6293842aadcf11841ac4f9d8b9e3e741ab942505de1b0c8bb9682adcb173c7ce4d33adca3e240ea8d32adcb06640f08d329a7b34f489483fb2235417628184f1066e1cfa684d05d07f63422b71d02304ce39ba3cbc79703795b862df8650adbf1d4435856dda20a415c1319016ad6b4cc40ac89528273051c09c96b4adb704bc978521f86fe487ab6cc2bd21850a3613e894685070a0c1ce96d913020a3446e56d9850a0a1c48e56d790b60c8c447486ba96221aab6acd7301a23372b69cc1110ed47260a491c8ada31b4c4dd56cfab96247a9dad3b51ddd58d61058f90ac131634b0453b59e2e080c6b9515fa2be4ed440254dba9b62a0453686d3142921ae45d886b0da6234aa79d4f315ba290c3698ac48c5714243159634ad97103c03f521b828e486a9dac6cd27693f4e1b583969f53026c6a9461b86fe186a1f2cfa927920f9481a4fa99f523f4c0ff8f96ad7b43547eb81c5202d55e63528750a8ff0c14a3f4ecda20e1c7487f47e39d9a1f8cabc50b185ba3eda7e0c2c721693ee67e082c105ae3ee27e0cfc1059642c2acac38d015d545e01087f12a2d51fe1dd816905362ca29ccc649273127d6334935888b30f8c23f80b908b124f6b3385c128fd24ee18f8396927301c403e815526bd24de1b2817c926b1a8c3a8492582ca054c2844919846a5312484c5b7043a517247bc5552d79186e3a485552cfa1dec30d86e313b25652471c63f0c7227d23b0c7450ec1201647188052c3e24e23b1c3730ec5201e0f78020900b249448c96cb12120ddc47b893523ce24f44038805240224ec4f989372d9b12342b456cb924a24648f3893d0e1a24a447156c98b1a177c381873c92530c8493848f7924a24640c2892512320ce449289190a4647e449d91e7127a5b241bc892911ed5b26b6491fb126d5b2649289190af254dc1dd88f701561ab4b63c09f06e618fc6fc4929815618fc04f8d8311ee148c04f863f0af211c43ad8657093e24a4b62c4310891540e1c39502ad53276435092dcac1f31e4aa8901aa4ef49dc1d0839f210d49de86b83ab212927ce2959276924b5aa449b960f13e624d42b3923f0a2624e4492860f13c6486448456a9ad524e3c49e56a9ac1e5b14b548938ad8b27cc91f8934acf71934b3d560f9276583cb6289372d8624eab62c9f307225b1449c81892bed5b164f983912d7619bc06489292d7302f40c48e40ad53305cb5c890893e75aa449d89f32c1f480449e49f3ad5224ec4f995cf127127ceb0796a90eaa24ec29187112cd61974b6189370cde24a405e8431262e11c4239892508b6183c26783e113e55b0e13f96c186d60e62b07d6a9127657dc49c87112cd60dacb0791a3126d583e2918579099659b434f86a32c1d5aa62aa96c12d52483c49b56c1864e0c7c49c928712115af6b5e94c2ad7f017c0df56bd8e921c44ab291fd0ee9583eb078924ad771c44b35475190321d4499f560fac1e1aeab5cd1e71232486618f9218ad6f166438156b5866e47a2b59c14900ea17fab58d1031fae081482b560f893e1accb078928ad5f1554b56c64d2d571d3c1c0877aad531554b55890906ca5ab4afc96a8ad5b580c1c088f6ad5715543a7837f27e6580c47b56a991ee1d3c9f956a7813e37fab52d1dd06615a8e2a991dd2a9d5a86377969b8b7e1ce2b12c7110f292be62be858515f15486a9084e12416146c9924af3897a12fc2a2854715e51fbe3f78e851eba0b647a547ef8fde3a0c1698e8a8fdf0b4416f8f508b7316e43f756018a4a15e2174c6190b824b4c17486c30c264e2428d8700abbf07dc32a47ef898e46443f786d88dab131c8c887ef0da956ee08680aaa9670b241668f008aff1ee43d887c90afd528e11a82f3035551ce6a08d7104ca3612a0dc0810c4318840f6405d838206fc02e8508a17306d47164fbd883652ca79ccfbd1e72506c71e4fbd9f7a097c1338f049f7b38c412e8e2c826f355409b8d749d93003c003807e9d8b3b1473f8e79038639ea762cec51dea05e46b64ec59d8a05e46b981c31add3b1679781c31e153a4e74990b91d8a0b741618ec89d273a4c7de8fd5059a3ee27dec2c505be3ef2749ce931d2e0b1c74d4ec5a1723b141658ed8a1730b8416d82c921711cd6a3994a3043e08246c6441d8e6a107430c55b5a88e4fb421255539ebe3d8c1d08f3caa7719bc4b19376a5970a7c0c092cb251d52ce2e18616a81b060c928535d830a494292bc0bd24ad05b60b6935d02d11e7e3868316826f048c26386bd026e1e7c36b53afa75e0b5416490b6a75f3b4c15e8ecaa74f071c0ec9004a53b3a341648f4898cf319c99b84b6a483490494e8e9d058a3efa94ec2db05863b2a920cfd71db60b2485d51939a520fec8795015803600340544d2785e244da633c5270a4612da5f3c5c10e56) (ReplayFast.packedGroup 6 0x23ce340839d11e602acba857538e1a1e22ba8c09b052a0a9c6b95741940e474c4fc573da49a23cab90c49f0af14b1e96389e68803026c0558d7c8163100403180b0a6ff148c4ae84a50c1e133c2a987390a064dfab59cf1725f205a2b2cc09b1a81589625096fca77b50f49de452d8e1614b29bfc4232dd217349bf530d8a061c3c98655bb8a1e0f2c23983e307fd491e06792469e7702dc79d52e7a5c6254ca54804525cd54be307852b2932140c39c842308561ba4373937ea89f1c3cb42417382e60d82803cf830592401a693c6c31a4d4e1629d86349e233c440ef8eeaa6f71c4c301873ea5fb1c4c38786bb26da1ae2677cd0f19fa070c67752f78dd64e124abcf3f12ae3d2a965c1812471464603e92492d6605a40a3944ea09f11f49f14f3b8502026c0744f2d8cce18d2791d01103b63fe2790c1812a313c76388962526f61e423a8c7110ea25262729cffb1ca6098481a4f1b8796596278cc55f15d255442a3933e9e2f01141ec4f0f8306598a776c60f273939fe9a386e90aae376c97e4d8589524b2a6c0c1bd15d21c5c96e4ce789364d62671c5990c2d3356a2b94790eed2cbe29281532662478c4fc8c29139d27762ab874913b91e9e25292e28db31b748f8456f8ade19bc36bc53b267d17de02683fb00d24ffc2bd45838c461a8497b42ff8c461a8432a42ebad0e0322033c7a300cd04de3d38f03026e1ea47b541378dae082c3d381f70bee160c09b8f0305e6206c8bf8d80826f1e9c78186d90b0617dc36b820b026e3604b9e82ff22fd04de36c80290bee16d436b820b03ee17143f087d710360ae418082eb026e361a3ebc1f716b51b662c186d7041607fc0fb86d90fae32e45ad8ce48faf07dc5a48f351b021b5608297228b0717dc36b820b03fe1e9c0fb858307e60fec1fb8b2f0daa1f5c179917f035200e465c47d79dde35b41d587d705412cbe5978eef1ada33643eb803d2ea52cbe5978d7319ba3ccc08380aa965f0bfc597479b8a3e47b236ac58307f60fcc2fb86d7041607fc3d386d51cf233547418d551cfe00e448c810500fe0bac0298e81062639ea36ac7a71e06160c1fb83fb0bee1b5c10581ff0c6e07dc3cd86d5165f246465c87d701551e6e2c183fb07e617dc36b820b03fe07dc180879b1e76339c6c380392ea91e6e2fb82eb057200c42c183f707f616d436b820b0f362cbc09bc63f026d2cbeb9187d7820a0434671479b8b060fdc1fd86d7041607fc31b86d59ae63374b908f328b0717dc36b820b03fe1e9c0fb86d51dde35cc01f917f2e3e0ae417f82f31e7639fc2c18f2c8dab17dc36b86d50db1160e38e85828dab082c0fb879b1af60e8415082a30fae35bc2eb82611a8203e465c802903aa1b523ebcbbb1a8209946c285e50d4e2cbc0df479b83ee02ac0fb803f035a1634079810d015a003c0df843d1e1e098471d46d98f4e3c0a36ac04f2e8216d4ba845f78db21b5a2c1c0310b6a336c2dc86d50fb218ec2c187e70bed1b661048f5e8daf1e9c31b81f71dda1e6c1f987d71e3e1b6478d8f192e663c7401f82151e2e1b5c0d482f91cf93c6636c8f1b0fae3c7c3d38eed05e645fcbab46d98fae3c7c2da879b07e61e9c77681f7063a3c6436c81a9035600e42e2904e9e3318dc3eb8f1f03ee5ccc78e82151e2e10f4add8f208daf2d6c79180310dad336e01891908db31b6417f80311cf91f5e3d38eed0f5307dc8b246d985fe0c0473e8f290db246423cdc7a71dda07dc8b28f1f0f363c8c5ad97568f375d6466d87a71dda07dc8b28f1f0c6e0fec3cd8043277e06a479482ff05f23c7478d875f03d21ddc4c9479baeb2336c3d38eed03ee459478f83fb00525d6c73e86d72ead1b661808f29098e1e6a36bd1651e3e16d401f952f03523ca415c84c723221f5c3d4879b1e3a1d7c36c86d70e3a1af478d82e51e311e6e17582f31e321e6c78d575baeb21e9c776863703ee5c7478b971b042a00fc78e81a905fe0bcc0b457598f4e3bb431b81f716923c8c2d697591e2e085478e81f700725c7c794971d2e362d24791916503523c7c15c82eb05fe0bcc78c8e7d1e361af4018871d0daa0fdc7909721820e5c82bacc7a71dda07dc01c8b290ba23c7cbaa9757888635c2baac1052ea73b240524b2d82462cb28d7c083235d1e9e1028f2a80d7175c027806b0f4e1f6cba8c63d0bf55cceb998d791ae208246c1574f9dda3bfc1048ef4ae9b131c7b54cdfae9a086c66f574d9e4a08047ad51b18d5646c2ba5cf2b04063c0aba4c5030e6d5d1e39b870f056d5d16ba28eed04323c72ba2c20704063bd2ba1c59f0e055d069ff806aae7f0bfcb9d573d80c605a2b9dc1f710915ce63b795350cb15cde02181acae6b010c17f81a8ae675ccc79282071eb55cce10f820b1e395cc67be8f750e3a3d4ab97c30128f15cb6b968d7103f235b2b96c20f03fa3bb2b95d7232e53362479e81fd1e555c9e2cf8658ae4b0274402572383ee02aab90c1f72e3a02acb8d571f86024ef2b8ed71d042e082c78b571d9e4a07f479b571b9ae6360c0ff8d70ae330a3c954571783063dca98ad16509bd1e960a089528b7b148424c938726b10efe2939314831716f41df87a503155c5602c80c6a87f011ca1f5149870e4fca058c3e3086202c48a452818e224a02b89c6870d22326ab88cc1d0ebe30aab87c7112635050e2a985190de2))))) (q (q (q (ReplayFast.packedGroup 6 0x47e4388970f268222b418a834f06821a8c3538f0f27e605447e440b5a74602cc44c88cb23ce221c9f0875b016a30a460b8864a7c3479c44388c906d646ac4164899a4024e8c9f088870166000c05a88c906f60ce4a1d8865026a2262a1dc3390a560dec3758b1f23aa50ec0978899a4ce20249658898a8774d440b7818100c6039c40453e1a74602cc001920111921d6c05a870d18522194b01884f2cf64f829f7c1371e6d4fae006801b014d4f869f788c2a747000c9d0c4750ad14e4603e8428a5bf1a7c70980d32141495e2218e12a3e7149c214518d902e22ee05e866509c502ce45d80030166231c8c688a108e622ec0c18003017a168400d859b002a033471d84ab119a3a5633c8e94a31b47bca5040b3800622ec059843124ad39a63328e689177000c45d88c72c9a204245dc811000602e400a801b018a22ec0c2888f1c7309f493e48bb800602e42d0859b1176235433f93e0917714941e185a50b26475c46984c511761bec71c8e3f1c6e131c1c6817d06d6223a858c6cd116d38be05e8e749c5b38b471782631c793f26006801b0b2602a40d693c52b593bb645c86cd119d3b0e7f38e3c9d2b198c71e4e77901a52844614e07890612044064d6f879622da4f3c9e723c5337e7f68e1b040641ba655c0b91ced323e82b909103fe440a62ac6cd10fd279e279943b25b9257e29281832dfa4f6c99891e308e212ac43b887f11264b7c44548b398064efca5448b187864b8c6088e06915f16842cd95190cf10ef61de8ec305820b2c74a48ada8764d0239accab0e6922ae85a88ab21623ee2455d0b505a63ee2454c2d51e7d22660c08339078600342d0859b0b264d1c8248655070a3bb49a881692456599a43dc0b92cb1217e2528c54908f12a462a4827a7423dd2401c3c311824d1c46b40b5878623249a388b68007209c45580b510f6257c4588555100622b400188af24324a1c42f480393ce22a44af88b1104e22ac423818310060f0c006801b2466226405393968007000c4598c8b8e124b5a4f3c95f116202d443d83c3268e137445795d510bd257e41388ab108e060c40180b52bde21ea423c0031166209c45585252402478c4584003904e22ac05a887b0786000c4548c03025e050449b885e800702d443d8827115630a442f8847115e52ec60b88b100065b0c4564003904e22ac7878002908f02d443d8c2910be144438583272b9e22c44af921e904f48fc45780b510f60f0c90c885f227a22a4099c6f1078102d609988b1016a22bca3d8826826702d44578133104f48fc45547f98a2a4e8a099c7f92de604ca3fcc0b50eb6131445788a924fe217a262c55329090f0628f89e6877b3b0c9c882bf05923f2218ac55b0a46536205ac0b5062a00342d2801f0b260ef44558145067251eca22870323a90ef618a913d115106de66f974e816b0c5445481b711624a1c2aa88ab290602d40598802862b0f0c9a388b1036f479c099d201116504c628791c68007000c40140b5802a033c00d80c5001a029c04d80b71aa502ce2388c8b191d000e27a800d0036033c933832b014e04bc00183c31156123cbae856509be136c28a8557115e22c4378837110bd000e933812f002a006c06780c501361fe41e183bd0b36300c45484b9026204cc4238d411afa463405a80b3079613140aa80031aee06fc4138d6f036e0c541e084ea908f0cac1b1809b030a21ec1b596031162211c3a7855527e64fac456518d878646346be83cb113146361e1850509ea463421284a7094a22b4401800d0b42006c8f180a711625b848f9575d9152520c45545418a8e1504284575b8a6a14dc9c4454f8a7a153aa17c74f285d5d663318a66aeaf066c7d35755846a5cbaba8c55723d95d061bd83790cad5406325950099b7171c2d445af8b5e0fec66d52bb8bfe14a495d573d8a461cda8b7c3cb22dd59562e79654ad470eec07b9566ac5b08845944cb981a632e2a64d6810e6d36d66e38d9303f236d2a4bc3012a29496e199814124b539fe73f83c3268d02c623983cb016139fe28e8e7ea8b70beca4b81ac9ddb007c0a246318c6207d42cf82b6940f075c8024a059ef62ba478a49f9880251ec4fc49ff89223cea4fcc0eb080127c6374877893db14948f149eb838a42024e7c45f06b123fe255865a8803273c47f84012cf227fa4f3c14109bd273e20089ff13d627b2200c401030627c2200c9e7140e100447f839d2c5a5682200c18511e628144e783f32d4627e41e583332d66100447f49f191e60fcc4f8839d140a273c19996a32d664f544fc4a0593ce281c47994c9266227e24f8c39113d6281c4f6971713fd27ae29589e713fe159c2b4851313d601f42468475140a3bb44f849eda47e281a4f3c9e713da060c47f52c789162cbe04d95a493db27b4067839d0156026cb1682a11bad27b60c289e791e60fcc38d89e7073a5d048e983cb06725acc7b549e78a4623cc1f9933113f20f2c7b58f1725f25acc0b58337165d23ce47993db0a4a478c47980ab26624cbcb008d890cae3de42218f6b2676104c20a8f031eea33a40f085b328ba1ecc3d0809b00012796a2d8f4291e727b44f292c713d25c5c47989e693cb27944f389edac0212acb9e49e58d0251ec4f592c713d25d444f6933113ca1b3432b8639225e5bcc37f5751a8f648044f552c7a3f227ac96396632e79) (q (ReplayFast.packedGroup 6 0xb241668ff0913f4d94857489b9136227c7d681cf1fbd227e0e481c3213d226e8108fff03b63e2243dcfc7042e364a33dc87b113619ec0f281e319fd226e43d8cfd1ff2079c808487b90f6226c0e681cf1a39226e43d8d0f03aa420243dc1cb03a6074468a486190f621847e281cb03a63eba43dc87b1e46075c0ef900090f73e0c7c081e51f1521860e181c913d5217631491ac909f163cba1482da8ce3a72412c475125920366b08d690582357a2dbc5b729191fee26f85588d0b42847098217224115ae294807b02d513167099121043a3f8a224c44904ba096c6a844499b5a097c6a24405859222a2066cf7b1ede1a147bc40c58b2249e205ac183051502ce0a2802102921012001c0b3247e02cc06680b50006221cae788c88007000c05980cd016a1c6c2d2801b0b26005426286fb2e2e0314224889310fe20043668caa88935c5c22495cf10291126b8b80b90ff502d62b580b5019a02cc91f84488ad702cc91f838d016a0334059871b119219f42b58181115e0cccabb95d110c915ae05a838d0006006c00a80c5101202e473544499192480446540f1a162232205ac5a5019a164c059871b016a131437d40b5819a02cc38d800301e202d4a508449102a02d422b88ce889302cc00180cd01e21124366801500361c6c05a94a1018a16842c981851c7e194405c8f770c722032224c3c329521c6c05a94a1100a115c45c40f1878652a406680b3001a169400f818501e222fc90088c10eaa0e34a7c96f323ca14f44128861028a0adc9a88e8b24b23d1c1b0967f296503c600180b3019a12e428880f107c61c2c27540f18a22228c8e3885d2de6480445240cd889221ec06680f10166000c2d0859b0ad620b4aca829f2746232c427864d0cfe1adc33284a9240a2272416d23f110d15ae43d80cd0166000c2b580b3000620b428a961d08ea56548c6482d801a006c0539595002a031443d80030b42166c40488cb0172026c33f86651aa1112643d80cd01e202cc0018449013e48fc40480b908f203a4142882c8ad7221c40085152c3911268f7844908ea11cc44e4449813e07dca4583c3113e11242ab8a8d113615ac6b781811af9226e44e9483113511261bd809f08621d3c3bd86370891227e443887719f205ec43f8557193121ee06680f10eb6000c2aa92332d5e27e4a45887b259e12ac43b809f08e622c243dc0f1019a000c00d8015018a5abca45875b13f2027c43d80b91aa521eea3d8800819b03c43ad80cd102f5abcb0189f88ceb149498842fd8aaa5032066c01b002a03c4066800305fa47bc9d1889d086202f422ac3e308e6115217ec3912d7103c6059800301e2205c33a959510f6230c44582fd2c9a203243dc6752b2a205c07880b30b423dcc00a801b018a000c2cd887b01723a5243dc00311a2202233ac0f10b42166c33a8003003600540668fe71159205e07885a10b36227c33a881710f602cc001801b002a51ec44b865f1ee6031440080b91c7921eea3d888a902f16842cd86750166000c00d8015102e59c4062880d01723b0a40bc3910b42166c33a80b30006003400d80151ee6031405388bb10f6205a45dc65f1159227e4f380f1816622ec07893a3181a257c46b91cf113e0d8c28b8a9f2cf93036461895f864e483a078c0f12746230c2aa88d7281a1494258931091af230c059871b0006003400d8015294239dc05380c501723ea2078c5a10b3619d49d180f101661c6c00188d70cbe232c4af80b30e36000c00d80152ada22942f79717018a205c05c8e7091af5334465871b11ae257ea508457102d235e38d956d2826229245dd3a301e202cc00188871116115c4af880081e3060407895951176000a078c5a10b36565433a88d701e251ec46548d7a8f6230a078c0030cbe0f0c88d801b002a38bc06280f101fe387421f9122917722ecb2688169177381c45d48d1890215a244cc6ad0af121ce8f6830509b5217e6ca81b8904b169400f94b10e9e0dec9fa4803898e35aa1a7c37b0eed0c563668e18816b061499740b3816602d400183151006209444b87112cd60d3c32e885f1e1e21dc22c8800904b200c05a80b30006479ca3d887310be209445283e329c6205c0c3966290e702cc8f38803016a000c9ae88d711a20f0c2d085930aa6194431c8457102e061c9ed8c0d1ed1200e4018873030a02d2439c01b10e600540628781000619940018899115b02f471e48998b42166c33f4873816a02cc4018781000616842cd81872cc619d4b81483b830e4f6a412c471030a4bb2401c315016a200c2a9887f000615544498745086201ba401c0b5281a200c4128003062a200405c80150036031405a80b3078620ec42f8877182239b2412c3150166209405a483b8f02000c2d0859b111619d432f8e74904b0f0ca5486f110b6300c097934723c2224a401d35d01691fee006801b014e3ea21a7c0b30b42166c38886792cd50c5600180bd07220c541b59201235620fc05980b5000616842cd87112cd6197433c8f0f10be1fec22c8824862b02cc05a85a10b360c541a787112cd6197433c8f0f1076593c40a434f8036005406680030b42166c33f838f1cd2235a18ac0150b3606fc00d80cd016a02cc00183c3001a168400f93470aaa4a1c0a283150cfe0e3c7348e27100604d443943158e9e0f1c05a855b097a15542a880b32986) (ReplayFast.packedGroup 6 0x5e4982837d18dd06360e1818c809705e43e7804b06fa2ba45f6404b809616041868081182a06743cc82b90b5e0b8c17b87dd17fa2fa45dc820f160516be3ee8bea833b012c2c0830d0102305462b8195097606740e181cd039e2f4c5788fc508730f745eb844317a1067615c87b705c60bdc12d8b4b16ae2dbc107819d0f5a1f1c596404b861a020460a862f032a1eec3e482e505f60bcc5748439186631ac5c18c6117da073c3db802b032a18bc3dd8c61097a12ec260808d260a06940108b2d009601443e686210fb21e8406e85af00d23f9c62e44398f96152429b87c905e60bec1728081182a065431787bb0a8e12fc25e85bb02f22e245c881cf0f3a4c1411681a717161df4348875f136e47c45ba83a708711f3e12d8b708b772ba42dd47cb8f920bcc17285490a8e0d6a3e4c30d1892020460a830d17020cfc0bc8c448f7712fc25e85d90b8a16a23ccc7dd17d90c361868081182a1e6411483430fba020460a833f17e20c4c61b479995d21e641868081182a1eec982825b06262d7c1a68b568f77020460a8195097a13040d281ef00421eec02887c880cf0a5c03387be8f9313b418e90808f771e740bc87b784b62d723cec25b168d0c36186831d060e020460a834d18b605e45c2479997da16ee0bc8b78861b0df41864589971616162218b86861b0c740408c150c5e0654982858906860c343ee8587063a09b42c2820f1696096c5dc458981023054317819504da0c443ee85870b0a083c1098bc88b0f12fc25e93788b0b21840dc41ed86fa0e72040c08103da0cf463c42af89764cea0f6c2af04aa095c2c2817903d916165f6945116b91606016802b16ed00ee25d84f709da00ea2bec57d172500ee58895bf007610aa2bfc43f1e4515f60bc8c6e8103020462042af84b232ba040c1eb0a92151c156808106c60d7a0f6cb7904b2095c5c79451168d068e25f84bd26d906360e78bd2810315f40c68081034640bc179825517d9068e12a8bb882471f2459640818afa07f404082b9033200b40f6812303462e020c6c57d03fa020415c818d055e2e045e3802b024607b2157c18d03fa020415c81a30056048c0f682571696514412c8bda83db2be42bf81ec834707f404082b917062ddc17b802d172216ec0d187ad0b02409a0c6c57d031a2e041798b82831b07f4040818d0056048c15787cd0f961eec0f685870f6e1e72157c123005607f4040818d05720abc2c4858503da1ee43cc87b7809606ea310cafb05e62bf22bec1fd0102063415c857d0b021eb485886210056048c3db8b2d055e16242c2831303da1ee43cc804b25d642323dbc18d0f9a1f2c3dd81ed0b0e09543ce804b25d62ffa310c57d06262de4a28861d84ae2d1a2c0c7b70f8e07b412b858504aa0abc0918b4728a22de22bec25903fa020415c8b8f18d2048c2be8bdb21621eb43db87c703da1614157457d83fa020425f84bd03220c046568b2d0f9e1f2c3ed87bb0c4207b45d78ca10c3a15f42c082550b96090c2d48bf918ea177c1d18c9b073a079438e827f0bf142c601681d7033942365f68bfd06022ee2840c4fb02dd40d627d84ed02dd40be12a8beaa04f09645c750218a92151c1af501184b23052800c44319512fde1898bf69fff12ec26084fb09da526a7fcc4bb09821e127f3c3f30f553f162ec8fc49fbf04542b84fc9897e12ec2e087310e0127de36986cf13ed271e4e686cd138d3f1625f84bd0b7e4daa7e0c6a11f73188c33c4fad809a035c0344fa9807a5a3a79dc76f1e75303e01a84bd0982020cb034bbd981e2f5c1048bbc981f086c1008c0e9bf313b4a924dc983f637e26cecd9d1f5236c41048dc89f53087c10590349b3b374c81e8207211936366c6820f042e07f47cf4d8d9b1a36740fc8dbe9b1b07fc1088d8c9f17083c10b8bd69f1345acb7291ec9f0712249dd4f7785ae5b6263ec44318f93cee2e396729e5b16342c786769e4711046404ed9a05e44ac0ea8d3e9d87005400d80c29d371f8c19e83bc9d2f4cb40724e958a061e342334e778916569271fce3f1c1a445422091189c7f38fc890843f1c3538fe21e92569c4f02340614d2d891634b25a7c3a9169e03f471f81891bcf578c1c74de59bce37946f547e38fc6389c9e38e9705ae3b6273aca59079629ba455c8ab1f7242d2734c675031138fe07e83a90551379621e8de4915f22bc5218f3b121d38be0088017018522ae7e088aa9c4f1f8c9e382cf05a63a6a703c5552725329e1a88ca69b6b009406f80689b5b09f413f893e9abb35746e64d6f9b6a35bc7d381fd1f2935be1078203206535a6b9693b49ac302dcb144d5f87ae277cb774d51a6c64d0268ec3cb1c1116e604180f508c25c52018c0310b712f160418bc483171d4c79640338066062a49ec71112791dce11687729a1f1c44b9e4b2d859a2cb267fc0f5288d27d621989f497cf1afc5f34c358aaa30d24f5c3c713d533f63ad95f699f3409c0014cefa752000a655c0392d01326611b8b5a96cf09145b34633812618ca639cc730005320e6418002982309f4139839c981b45f42cb91a0817f320c05f4a9f8a224832546c51f24a927aeb1f800293cf15549f948d78aa65662468c7130bbe5262460d1271fda078469d48bb80860be40d448b980822ce4a0f92169163084410b8d6c915f290c248890e915b07340e58cee9153))) (q (ReplayFast.packedGroup 6 0xed41c68263995e4cc414c829b04c623b44dc89ab194202dc72080c929d25b9c2de83d927aa2652650c4911edd098eaa58f53103a0e0c1da82990536328413188e6994332bc14d86611ef63284b0096e7016e3902650c66105323282657c299053632bc47388ed0cc232863868ca0995f0a6c65789b9245a26ca657c81d0706552c1da8f5304c71c3405b8e4117763c543c4831304c63d241a68f2a995b19844d94ca18f1223b264dc14102d1325e64b82671c59325e7938f1304c238f2646c5e917dd31e64db85ef132531d692e8804988b5b8c891481d98ea31141d0954b05320a6c3f7897111b648b44b747ef858e31e440e87ef0012500a642d40318fb005c6cd4c79858e44dc69385912aba0b7263ac29b053231141c6947b18f231d44b8897723f625d263ad33118e931e647388ed23f623aa63ac9ff134a31a609a926692af4cc40a242c7858e255c7a08c69059e0b4c77896e51e8d255e15e82c105760afc7ae8ef52dca3a12163cf4b1e7e255c16282c71d065b947a84c699e7e3d041688e80903b1fbca8a881c8fd716643f54c6191ce18e44754c5b86ae4f9c1ae481d903a3d2c77a82d51d09207640e8ef305b63a0a40ec2cf05a239e216ec81d18b60b741698ef298b73d441678f0098af123c24688e6989f16440d74c45aa960de41da4c33a84a496459882b7226e1264008800900fe4d525ffc2c31e912ff60c0807702d12fe60a4963097e31d544f0498b900a262c97d899697db1d548c54beb8d9e550c8934be98a524b225edc49d0cf11e2e233865d0f152f4e0c4816897a31d541b04bc79b1a3ec481e82031ba52ee615e82c11fe12ebe28184f327212e3e0fa937502ee15425c4d71d2e352e165c28b891f32082c6cb4b89843a08146dc4b859c063f641019058970344ec8dd4b7f96fe2e0483b82bd1f652e0616b82c11f492dfe8428fa7059641ca5bbc5270e224b0a5b9d4a925b2254a5afc49f25d92cb6295833725492c361d68f3c818f014423080fb018d2c261779514818f02340634b05960a34d471d80d71e652c1658280db01c63322582ccdd01b238c2581c5b303c244d257ec58d16112bee79682fe95f31b6c3644af1832a0d345b94853826e360c79282031dfd20e6284805701851f662e286128f9f172c12187e08f9b1be490547cba4ee1f267ed82bd217d1f1e19190d28f770fec01947b7a122399412d90168f5b3f2c15f8fbe8f3b186487f430dadca0c320cecf0b033a3d623ccc50d238d16162c288aa8bef14742fb46bd878a000c6418ec30cde11ba2fbc5f70dda1cda310c53b0ae9187e28a93568b0b056474944f589ea16148ea45f78b8617048f645bb801201fa2c5c7110a461f7c2c2c5c10e7d16062f183f08aff1bb44a9457d8a3e469a25ec05928450f36a289016861b45dc2e796828603010cb49419d8bda07540e4873719c232ac77a418fa2ee136a0c6c57f18fa3232040c0ff031100ae2be818d005657f2025c41525f100ae107802b010230547c581f700962f6cb3085808057012c0c6819d0602063c0408c15005606e41168585097900ae27b84f903ee084c2c59165170631a463085cb061a3174015868b035a17ac01c8c0d15fa2d7406e85f6831f0c040ce804b0102305427b84f9031e07dc1e6858a831f0c040c68081182a06e4116818f087331940bc8b8a831f020460a818d037208b429b8301033a012c13685472e2610e417282fb0efa063c2dd85d382f231aa2ddc71b09761acc8ad418f971e2e245c18b7f1722063c35e875f1072190221cc18d0372069c38d8301033a12fc25d85bb0df610e45c48b910e3a2e0221cc71b097612fc37d8179087116ee29b85470602020460a818d037208b43bd458b8426162610b8c6488733184622871d18d50c060ce8081182a08a418082f3087216ec2c486290b96162a2c4c589192d16ee21c84ed033a0c0427c82f30e7a020460a8229031a012c25d84f722ca269c2d783cd8b960c340d683cd0bd516be5c58ca5098e32022c5c37f0cb11626652871d18a110e625d933b042e13b40ce830109f20bcc39e8081182a0d0c114818d0096110c21c8c8518fe30e46438c4b0c3e174c2d6818f0d7a1c74429858a8873110c3438c84833b06741579001191106762e2818d01023054314822d033a1aa40dc9165042619641bf8c5d087e317a0cec19d010230543b9837f18dd06760408c15045a063410981b8831b012c0408c1509ee13e40ce8589039a063421c830d045a17ac5a48b0c887316240e18be0831b16240e681c3097616bc0c6843915e116be2d78585855e32a40bc85848b5f16240e781cd0396020460a8621097a08a41798b49189d16260ce8bfe8b03097c5a5419d833a06f42ef8bb105c70b8c0ed81d916090b8e57881e717a506761718bef033a020460a82e3061a13ec27684bd05e605ba25ecc65055e0f762218c5c833b05e40ce430d832a12fc25e86290b9616a2171c19d0bbe0b8c0f181e7189e0bcc0bc8c6085c7177c0ce82e3160a07940bc862085c7020460a858d007206b425e84c1032a014c403419d8096020460a8195097a13045c7819d061a177c5c481e715da00e40298021011a0b8a186c04b171e2fbc57681e717121fb4171c25f168d06760ca84bf097a12ec5bb81db03b22e2457685df07ba1624314929e80972e4c0408c150096) (q (ReplayFast.packedGroup 6 0x45ac43950b5827e2ff255dc6610cc62aea842c34b20e70d2480ec6330aa13e26a1e8f892a2a49927cfc63d2a55210628c95332c262dca187c191032e0c3c7cf8840a00f4ee408d80392d313f5615b8e929f4b218433d80392a7d27de01f9692938f27dc4e34f9f832e06447494eb99a523f5c0f090fe9d4337fc881820b20ad36ae8ed877693d3401c75049c3940e21823bfceb9210a0b3483945f5983651522eec74f22b625922a0c77f03020a7c1bd8dab1f4a1aa42a08121171a4b2c7cf833921ca192430b864d2486515c18e947b18da06e457a85dd13d230fc2fa477f83020a7c6d58fa50d521504090837b25960ce487286490c2e1664326924323c11776324864d0eda1d9c7dd90b48a833e941bd92cb067243946d586490c2e17742cc877f053e0604921807702b605540b3975b0a820cc49a445f59392270c2fa87269f4b36ac3268fd51f4a0a7c0c0924324f241624f4c9e9108627f27eacfa51b5619341bd829f0302490ca2b90089b3f367c7ea820d041e37f27ead01d211d367e7ea8fb30426367a7d2cdab0c9a0dec14f81812486515c5c68fa4a16f0ce44c888f1134d40a628f815b2d493eee28f84bb282e467a7d2cc6d20511e363c686bf0e3136ae1bd8777053e060492192cb06723eec2ab94091f4a1aec2518dab0d66565433f4fbb853e0604921837b25960ce47d286bb094636ac359877b2a161d3433f493982ce24e26d5c7770b1a16646d587009f4b0dec3bb92cb0672060414f90e52486489c30b8dab21693dde7d28d9104223dda7d2c2bd058251a25dccbb9216e3efc16b90c89e47355c7918e909b2336447d282171f75338e2c88ce29e133c247c9529f940e06e2872c4a921ca0ce4a9750e583020a7c0938c9e9b8b3df41708e8c97732ee47e582cb21c936ce6e28db29e13306415f8f08a4af35bc92b8b7ea51f19249a39223008a4b1490b527997762ec408b5257857a0b0461e52559ef236242218f6aa41706fc8f7c005001e02b28f6c04f0bae5002814c29f037247bc81490a70392078480291ed1a3140a614f81db03b2070c69c91ed205147be14f8fe91f6a079c0e78cf51f1e47b6083805325d61ae28f0cc1b056d46b63f8835ea34b1d3c1af518d9b6e4244b1b8dd6a31714e429e8094a2b714f41af4db79b6e415c1098dc2a26b302c7d8d0952036095482d4a07a26a3ec459f8a07210e070c8094a07838a281a89acfcb1f6a078c0e58cf5167e3e3a891c1b922373ec47e58fb503c633d27d8cfb11a3e075c68c4fb183ba4d9a7cfc5df167e45f408f4c6daa1e31b4ac8909098db31b40fd8fb49f230f141e3846700050f961f2911b1f2207ec10a8f9e9f233ec41048f90a2370f949e4821b29b941ee83d911b1b8e08546f5511b843e084c841507ba0f6378c10b90d0a17f0f141e380030946415285ac5990c061c02846c0872119415682a8466a16313c4ba45055a60a4dd42345053a76206b27fac52f20b1372e6f88dcb041a365a513c475144d3e0635b85d90d753dfe2ab874b0dc21de26e4cf7f1f0207ec7c24dc19b823fd40fc8ffa9b8308341008ff29b57155c64ec37b193933069e08cc11bfa07f482a4cc1842607ec6e04cbb9976073c0e68cc0997732ec0f38daa9b7f32f46d181d51ba136de0fe81fb1bfd36766ce8db71b7e07f46e44dbf9b6e414c1098dbe9b6f085410b81ff1b6d424e7958f3d04ae390260dc01718353c267588f0916ab2d54748508d806a02b2789c25b1fe937567898dd4a10312ecb83505983723cf478a8c77039e206c7ba4c7798ee3cf281ed17f035200e408b5037a082084483750339f463a647da5031801600740a24c9f89524a3a60ccc19193d40be295937b23b656c4b42415d82ba5a3c9db4fc7802200140a24fb79162021c2974fa7a0e63edc10890b2993f327c7d34f118a3e3e82629cf1118a53eae0d4973517f922c609b8d8d11623cda792c6b3095253526c6c1371e4922c60fc8efe8a5f14bc4588eff041e360a297ceef0a5e35ca5e3cd8d178d3e862ab92e1277a5d427ccc55709c13e5616c8dee9ed34ef48f64e9983f207fc7f64db183f2083c6e14d8f9f323ed2651c6230d3a46925e3cbc719460874b1a4ca39b1e08146d84c539ed23eaa60ccca3183130f66cf81fd1f41306e00480ac98333e540ff8fc696ab3ac40ff8e9896372d5460c8b1a8f5b4ebc3d68e9c983330641088c3d057a314a60ccc1b057a30625aacb55205e2f6410b8bc2a05f0af410e8c3ca04f08447725001813206e27f3cfe720023ae41649072a0030b5415e8eb69fcf3e9c9d58e909fb3005c00480a49f3341041018dd69f1742ac7bdc21d1bad3dc6241896a9ed3424c10290369e9f001c8184f4b810e46ea7a1cda11f6a07f47d14f4185aa3f6a784c1eb03f23c22799c60323b53c9e10b8fc69e4707f47474ee985c23ae40fc8eac9da73ba47698f1385ae0b6474e4ed39da60b847e54f119e223f640fc90589e2307fca054f0b8b9e4dca784cc9f05aa3aac780c2051d79327e64f90329d633ac475582111d1d38f613680e301ae395271dc26d28ca08441078e1a9c5b3dc47b483f71ed9374e7bc83af2155366e1898f4299930e341db4caf85f651e2650d1e7071a184c8c087170f2920761c68f6283a7074c7888f0883a7074c7a781c51df9074e0e481d31de50e0eaa5881d0706) (ReplayFast.packedGroup 6 0x14ac26187df0e7e17b45f896c3158a434ca61847104fe1a62562d7012c4a2b143814fa58e221d543c7852b0b1a163c2c5919d0cf20c74b1290b71f49434e61489109f4b3f4c7d250b78aaa1b9c3ba4fa5a9da0e6a7cfc59915890c0e29583370e221cfc2f68303102759ac32e829509221a62181c2f1066e1f7c36f858b182e1c44b35827f2d822054409936329d624c2178c7110a560cdc39f858b0fbe060cb7e940d094214ec29e878f13c248ac0b4830305e22cc41af4d859852243269bd213267d346e614890a99630c9418f896e976b44f45da8cb1185228ea658cc1715a60dac8d589ac976b44f45da8c3384fe0e641b2839b064a25ba5dac27f0e222cb41cc836b07362c7e19289b0959350e430a430386060bd43ef4ac58b3e19e2047c559011d2afe1b2836b147d2ab621880bd262d2aa62aa93410e921bac687843b0ee9062e4b181f1031527ce3ad96af13f1262e131895f13162b1453597172b4620124c5c95f158a48fc55e495f84c6257c536920f064a269a4afc95f04c6262cb8b941e9317098c534896d8a2a5122219c4330c690a2e0c0828a850f06141da426384c60a1c4b68541131525b6131828712da262c8f3818124722ed49aa8a3892db098c4c58263050e06046c2881d10862a52143c2631316098c14389f306f606045548339209225b2554d6cd247e2b124f9c98b0666526c2b48475091a27cc5548a8f8a5201f4adc478383020ccc3c149f3891a121c547428784c60a1c4c5d67910090a1e131932d26ce5b34564426384c6262ca3d85412b2a2014561828714620cac168c70d24ce0b141688316850f098c4c5947b116a22dc1bd89f3050e2afa4c5c263155a06149979601093e12ac402809b019202dc6a080ab053638c413c898a959b00dc8bc807e955b2b041438abf23ce4eba4d1c32104de5d5a131c2632b2a51ec3e3cac3271e2af23c1c52b070a2c7c69b89e315fa5a849159338850f587c4d1426384c6479c6198287158e2b043c190b710091e0e976847123ce2b3c9ed84a1152619849f18aaa850f0a1c13191e718664ebc9768783159228cc1b8832b0f8e20123c1c63906722ab4402809b27c20de43c183ba955b4bb419c91e709422ab41ac912d2e8232c432b428784c6479c6198287158e2b0497690b7100a53ac2508aaa8f8f4f6c9f9428786ee098c8f38c3306724ebc97683bb277618e414388051a36026c3c1cf79047e3622143d48d0942195c55683592259098e1438c3304c60c7419994dd0f0620143e38acf146e0cac4c4c79f11c70b1493347c7a7760ccc3c18805159a3e7c86e4783a7b61e0c5638acf159626a454995450f8d1e0e3c18ac515924aac5194783959a1c2caa287832bca286c51c87c789124a0a131c2871866098c86987c7100a42dca0f93ba8f8f4f6c3e38ac7159e2b2c51b8a930e1a48c23e3d3db0f8e0a6430c865711c62b34a3493ba8f8f1bfc4c483791f4a2b1451994f306e21f1a7d2d3db159a1c2c9da95392b1606f47d28782a76b18e49ed95450c321e0c13d90a29313195c9dd88e3159a4f6c30c8988959b480456650dda3f626aa7cfd40b09220a4c7cf4d3da886092a68dc8050cae491a131c2871866098c68d49898e1655143c1832921b91e0e4d586610f05098e1bb83bb2c0209b42388989100a026c69e8263216e502c7cf93bca16f27fc5634f9fa81618e42f8869a9a7b195c05593e11c362b1c548c63d08012626b00949b27b6128408983d90c322ab41ac8d3d22522a3c4c48a909a374ed4619c18517d74ebc5604287a99a53649e694dd29f21d541c687910cfa1c5438b960117d630cc40283792e8250041434bebac024f6c250828716625092143c3792e820eac1438619158e2b2c20089a92a8a3e7a143c3ab2e820de430c86ff11c6449c89790ab1a3653cc5f58287216e28d2a6ecabd15822afc51895e513454f36a6694d90eaa0e3486994f929fe14f41bc87910cfa1c549a88f4f226e458c5e850d38dfe2af45608abf14624f3431c837106464384ba090d2a9b35bcc9da54cd830a0604a0f8abca8030fcc4799401248d52c61c39536a93704f45fe548d83025be29f9c4a127e551a6aa29126950f0fa433f498b900a262c23c848b150d519e6eb8d5301b6384aa22c0052e1550ee04d96c4955b2ab433286611551507e4ff8804a82712642bc540b9592497c562540191c618f45634aad955a2b229f9caa9282a2a3a9f3c711233a301a69bc3351a6d4f8632b80ab11c6386a9e4c1150212384a9e3c54b0a9a0d6a9e0c5390a961de291cc377066a48e223fc7390e1e1c0a201c0b907c611fc2014a95952a480454953bda3f62b329ddd20115914ede2ec873ea76b2b0440e93afa4022b0a9d5d091075243aa144c28907314ea610290aaa74717142e7873ca7274864519539186ca0dac51b5379a0124db65c68c6ca6d711bc0015367830220729b2c38d1e414d562b384e5125226aa996c9ef0e8a4e3c56352eba5fa1ce25dac9ef0e8a1c34975496d8a560ce40c08bb5176e3d4c66a95510fde3c0c78a81c512d94c4e19c92caa5d728dc49489a8a5b34a1c56252cf84e6375a961c2811e794a963078be980fa2fa27c4c36512b526262f8898918f126568728f88931317bc4c49313132931e663c89baa4cb18fc31e89b6a487094c12496132a7947863198ca6a1cb)))) (q (q (ReplayFast.packedGroup 6 0xa3222cc277135d0c3e13e827711d109c613e827111f90c0e7428f55098e3d720ced2dd0c8e258a0b6c39109860c0c0b680b50ad61d5499f819d0b2a169c818830f1a1e1c0ca6186a71b090c3e0058019014e06540c880130eaa4cfc30786d70d4a1a8c4098bc7049a530c398838b061d0676181816d0ad61d5499f866b0cce15bc00180b50e2223dc22c8d0f29322ba40ce86370b8e3f04ab286590fd24bb497981610a7a217c1b182430faa4744201485f8c6e0d7c41a87d51852100e46d896b072b11e4a1d419d86060e440b684c30ad61d5499f84590e225264687856f000623dc335865d016a0674136966d0d4e0a840b092f30a6e14f41ca9655046a08841af43958e22526418e840306c60e52201c71129320c74261885f084e54a4201825090bf1d5429587110abe3aeca01835f080707ac42f8394833b05b41c883030ad61d5438884591a1e4cfc57494990ade000c47b866b2e1e02d42af86bb094a06741b1833f0716100c55a95150b9e32ac002967307e2249413b8ac59e0a3cd40ea8cdc956b09343ea86bd806a3b2405344038eaa4744201419d82da0c0c22c86bb094a15ac3aa933f15d21c44a4c8d0f0ade000c47b866b0cba02d4295855f0d7a55eca8a94790b9e557c12780052ce607ac1f8892518461d54388840304ee067442fc36b1ac209a235ec16d0606116435d84a51a1e0e44261856b0eaa4cfc57487110ade000c47b866b0cce02d4295855f0d7a494429b853d1d76500c1af885f04a607bca2a80a7006a1f549e8840290bf02ac0fa885f1d921f5235ec711060605b42b58755267e2ba4a4c856f016a03240b081590faa100c09a83650d7a3a8a22cc56f000624d42af87110a560e44261856b0eaa4cfc335860f103212fc75d8d5f2af21b5c30488f7016a1974b878fa515d22b143ef86c308b20d8c19f8ab52af6371c18f8d589b8f371c8e8875504ee100a6e3cdc720fe110c8414ab589860934a2a8ab50f5a35663aa832508052ad60648ab5026a3f9c71182571d592ad60648755156a100c13b907f087a420a201c8db12d6100c4b44ab59cbe403c130904688b32ad41b2836b145e288c22c8910956b2ad485d8313202d2ad686890cd087a433a2b5c56f000602d4388833719e24dfca4c80130032002c0c881950dae5aec352881282db0c0c2b584c3156a40c42d3859502da0e443aa933f0a5635643818d850d423fac1c0826d063a0e44075836907293fae2a78b9a9b0b06540c8800b00323614326876f015a4f140754d85832a36141c08bb49b0b06540c88d849ab306540c883910eaa4cfc38887370d3a1a946ac8777070236167528bc701d535661c88755267e1c4439b86a50d3a06540c88d59119e09341b1809702fd35660ca819107160f941874d1b9d7206e22b5c30302da0c7455a8755267e19bc001852b0e223e9439b91fd0ad609b41ca836906ca0dac55f8a2f0802593414e90d28ad70c0c55a816d0a561c447d2873707221d5499f866f000647f46c28ae90cd6199c2af8d590b8e068cab287e90ad65454a3c8cab048608b45fa900703122c140ce836b21a515ae00187d502c2056c0aa8939239214241f8856b0fe204b4010865903de45341b1913d0656346a6c2cff523a244f44b74d5986060e4455a8755267e19bc001852b0e2205b47d2873723fa19ac333970f0abe130c35d847120b247446ac957b2a2a51e42e78cab17ea59cc6c28189290628a49d98d1a9ab30c0c55a83910eaa4cfc0b6866f000614ac3888fa50e6e47f435d847120b25c3c18e84c31ab23fac1ca9483051e346a82cd483157d3fae7f58ff586ca0dac4ba4feba3a2520c4b74d598d762ba4333866f0abe57648918ff51fd60cfc1a08d589fd72ed47f582529feb0e2c82c8ff523820f92891c1612b821f5442f824d067e094a42fc38b10bd43760c4816a9ab31aec3aa855f049a3564001810b020e028c0508559086e486c2a8968f02d53fae0858107014615648f0968f1fd542de0b08f5e9f4b1d5499f970f15d219bc00186090e621a743529281067a0d343bb88cf03560f9420081b906d63f5c84881c3202d233e12589f7049d05b61c88ab50eaa4cfc33586670cde5c3c388855f09865a14a4c86090d3a1a940b68191032a169c467870306c60e048e880eb103e0c9460c416d89865264352869d0c12133cb428003072240bc2c3816d158a0d941b58abf1b0a434c9108a2282db5264352869d0c12133cb4280030a560e448178587158a36140c48f5f0682156490e8437000e3d3c0b64ebb8022051c9af4d85800615648f08bb50682487421b8007014206bc1264bb5849655ec1274ac5871606ac467929f2382365255ac711066e5264b5d869d0d4a1a646788191032a233c1be929f1d4a2f1a467c24b07ca4a7a409c0a700fe2f1c12691228daf1aa434e86d725e51af6712825b1d751a661e386bc86072ed4181869910261c443aa878f0cba30a405b964f12e1204e34c83370fbe1b7c388852b0e7e162c60b87552cd62784409867124ce0cac097836306d653c446785a89027033c4ad836b2bf62ad46b0927c8d331c4434c87550f1e19746c281832c4a4f6c6148a2b240a287a34cc2f1182e25241b591ab11cd0c0e5da83030e2214ac34c873f0bda1c444094699863a5632181c303063a483a181cfa50e220c0c3aa878f0cba) (q (ReplayFast.packedGroup 6 0x22d64538325157e36b41cc46d9a0fe1b62453c391064a06240b688a70e7a201445a87812cf22faa45ad679158622dc45a48a787220c940c4816d0e7a2014af78ac08e7b0cdc29586f1028204cc0b493510e790c964b88e89064a2a9425a88a706ca4162453c4b523ee229a552ccb11fa61fdc4d848a7872e05f42b3812f0a262c7c18f8a22864b3a244538971064a0a241cb831f1549432e00184a31f2141fe28e86ed0c121cda58fc07d0c1e4cf458f4325a0fe5aec33790cb064a0d941b593a1145d20668d58974864b320c28e8397063a4d0c95786dd10320c9490c881ea1972afcb5d866f0cba46ac4cc80bd240a10c422d898d07c2420e3078b1ea0ff0cdc8e2507d8cde5aea4b8ce8920fa48644098970a0fb468c1b2836b20b3204c4ba504786ae4fa41ae5031a4022902807d21914753a2645389978de20cdc8ea8e88914f05b4453900f152a265c90c8a36932f12d44cb92191471265eb5d866f2d824e8413b8996a01f05b44539391201b468c9c94a95a43228c2453c16d201a2a54b5d8c830cde22d467893a1114d22d645a8cf0952b40345f58a9506d6204c4d44a95866e14ac0be812f0ace15a42898471152a01f4307933d08554036560836b20192b0656096cd158d40368d18ac72d8209dc4d24e898de2050409983372dfe3a2439c4f058cde4cfa39ece890e793a1609d812c9cef098482b4dc784c2405a47ac1b5135911662348002879f4b848de428d879e137a144c36506d629320b6ce7708b205b447a8dc705125abc146827d2ea60e6c1928661136939de0b68dc7051a2ae613e8ab90735371e90088f482db23d422c828d1b8e0dac42f816d129a5abc9c7894682db116442f836b11ea0a340b68e7703060a741c896af137609dc1c78f309cef060c29291e303062b74b1286612a4d397e56e89cb1375371e47a8459051a371c8d18947240225340bf96af013e23f26e3c8f508b20a340c18e5f246e371a72fc28d11ed371e1cb920115730c944dd48f5851a05b422c88f506d6217c57185552d5e2b7c55c89ff129d2ae62928adf030621342b98aa309422ae413f95eb0be626f247ac28d02da0e5c19289bc8adf14f49144459a27a1164146c56f051a23d46e38c291cbe205e3ad88169cbf3c3c72f836b1d0a244272fc17f2402026c4884dc7851a23d489e8c2912de32c43fb4d858c1e4b142818b1f80fa12a4b7448f5851a15bc47a83371e1e20446c2836306d64dfc3868b1f01365c6473b8992963f249cb6d8b1e9b0b0cdc9bf8f0f10224804386817d2c0604bc4fc837d12b62c7e49388eb064a54448e549e3827a069418348f58ade204414689e306d644f44d8870d11e9278e900913d10222c7c1cb428d8ade05b4146881113c63614b8096af1cbe371a4f1c9e3051a20442868f0506ca0da44e8864d0dc615943988471091e1aec14e89129e0b30a4552d1ab12ed278e14688110a564dec1c8838f037a30a4782897690231d3c3758337165a278c1bf92870c124a6c3bb853d0c861aa45cd8f9124450a36408833705192046408828d954a0dac1468f0f12b6371a146caa5051a3612552cc2914990a363cc828c90232044787937f201a25449638aa4a01b3c3c1c8836b071e401c1be90cb064a256c476500782fe027c8d581b89feb488ca5c481190220dac89e91ab13653f06389870f2a013e9610e8d789e0b0c94751c1b520193a16b8c89748af715ec9ff8000965f122c93a465f86d20dac200456f8ade3a1432f9701298611c44e99219120f2cbc486465f8ade3a140b689d3120e198432f94c307220e3c88696e72729197eb80865e920f5c044e989071b8d3a1689e8e85102626b2742d13d02da4e3c40989b29cbf1d6c1444907852a274c483836507360c944bb4907852a0e6232fc74f0aaa371c71c836306ca1de4365870d0f12197c8e589072b56241271cd219072e0c9446d4dc79852244a6c2cc2914812d4e0a4807102e115be2b7816d1b0a371c5a9921914892d4e1c883372bf626dc154838f16a5388e2a3854924d9371e0b6856f1b0a371a144c85f051227e26e3c9ff271e25426c2d6c302da15bcaf79201129517a628485e92d7d2d4e192907c956b1cec8c4873e9277139496b48af8e1a13aa2b7c56f02da060c1c894e48adf05b42b7836b102244f49c78ad2902344f456d456f927615ba407c27f2cbd15be1c8838f051a43ac1be913d2b120e62146c28d227a480451f428da27a29020b6cc29101e15bc146816d121e2044af18a2d016e38e2408c28d02da22bc407cc290ade060c60080b5051a05b452496c314851b8e1c093d68d2f09fc13b89b4851b15bc55a8525262211c4600818302da0a3442f86970e920dfc4f38b2f128d1a5e2b78ab502da3004292931103060a3442f87490aaa0dfc3bd8637243e1bd43718471101e0a541cd9267063a04bc5a9869700c619740b785072cd5203e4078811033a4d8ca75892e851b1d242aa837f0ef60a34b5786ad04e24242146c28d07312ad60b68ab51ab30dac40989ba956b15bc55a816d061e0e62611c9472bc6032449780bd1cc92ad60b680b511ef468c1cb83251369217e1b4836b13f1062e37183890e921a64abf864d273214e47f591f1031659aa2b7d13d0add204e13b92a88adf05b422cc4590add1b8e37192088fd30e5c19289ae8adf4aa44d7428d84fe) (ReplayFast.packedGroup 6 0x526a4fac22f1e9527be0138b0293971d5c61649ab8e1e2be227ac50709e92176118885c93530bbca9149a7893627d24ced23f017d0a2638d828893234d04333866b2d16000c8ed49718202494a4acc4c31ecd24ee2e7947e926f130c7b249338b325b22498cc7b2c1d24b635092de924f0234b5142f385e6516a47fc713261923de1e19190918b3e44b6f48bf8a02486a174c73105d11dae7d4876a90db4f4c3bb48678b8e5ce240cc0631a6509c61389330902717c463c465fa73e5b5406b8cb888eb154c28c8253049610ce04395e684e309c418cc0bf064e0c62138c475086609c432f89510fd3568c05f47cda276579a23ac2710aa6146425d95e30f4e4b8c00184ab08661fa4872926b02821be437296a50662235c23a800b23e2578c001855b23c259ac3e685070e2e05bc4ad82f710be540412847e9886609c497184ab0f4e578c3e68d6112b60d945118399145d1f3649889271ac20e62069c0d319a511d6af180030f4e14642a987cd0662002c5f644559cca096c84842718866060c1384433ab9e02fa187d5a1017d09c605f95fb2b4105b697088b2817f05b414480bf04e2262c29284551596478c219830e88ab0dac138816d08ea05b4144827106d60c3c05f85252ba6262a187c27102da02fc0c1847484e31fa4138830f08aa27fc43347e984e20a24187836b15710c3e4ad8271817e154c13884dd281a0c3a138c0bf05121fa4340865f129a0c3c900836b2d82253c138837d18451fa614487e9128e5b0c4a647e9851202fc45b87e906d6219ca758ab68fd30a2447b431986320e6c12e97528d2f2534900894e8cbf060c47f42f585ea0bdc4a9463583e218d222ac0bf08670d8c42f874f13cd0c9633481f108650c3e1448818817f0c3c192865f0aae5ab405f8289243211541b489cc8cbf02fc34b8455817e0a2490c91ab12e50e662188454861f0a240b680bf243228d205fc289017e1e0440984dd061e202c25a8569091e2532187c813017e0e443c0851f15d60c941c7865f053a5d4c84a825d2c1d02fe40984dd051202fc57196c104ee26f205fc7e91026137414482b1017e0c3c45f8398817f13741448d590732147c144832510da01f48d58833017e4e844ce486d851209dc42189908cbf137432f90068fd3204c1448ad9051221b43f44813851205b440989a6917f0dac55c894c917b1d3c93448a7ad521ab4639486d85122314463832506c60dac4ee8ad690cf05b4144898b06ca0dac52184dd15b9206690c890e90172b649008ad68fe70f141e3936a864b0c94144880b064a5b343f9480ba432290a34bc2890d2d1fce144921914791a5e1b2836b14910c960b68289131613741928add0d2e5b02192c16d0512262c26e91a306d6397a178c71120fe1b74405428982da0c94178881910ce1ba436592e3093e11c42a9895d132e3c3c14487f310da2444475870d063e49c2436c32b06ca28bc97d8a228513219c37686dd0dd24b8c24f8003132e229c1b2836b051221b440548a792b6219c37492e3093e154c4ae8997266212ec78785230ab6229c3968159124a553c00283f10bc65aec48988ed04ee0a24b2f48a781920e44453838f122624cc18f80bd1cb9229e3aa933f0d464d0a433d2e72d6a1ce240ccf0f100a206445386cb0fe6580c19589f92d5e219a453cf0f100a0cac1b1885f27ae219e1b58f0f100a26a49c8828f066e4dfc5978a9290333c3c402886712b60d8c1b2885f10321554375957f1471219e787880512b60d8c42f93d710330dac9c888bd159e22fc678480ba3e25aea2bfc42d02e616a2178c32505e220642bf85532dea202cb828f891489202e2a9940d2e0a25222bfc8190aa65bd4900857f2432291a2bfc81910ce04bc4a98c03078615fc1b585530e221d543c792e3281a11c44ad865d0dba202c9b1892d017a4fda40cd6c310325c142a996f5114d2066b6185532dea105ca0695fb10320d944ff89109033597c40c48b78306564a453d219271e2932433c36b02f90bc619282f10aaa05b4b80880510ce256c1b292d91465219eb80941e85e30c940b682f110ce0dac563938f159d219e1cc886704fe2b1a433d1ab240226aa178c86706d64e4456382f1283d219e80682f108eb256c40243978e22148c8ce8e06864b0c941cb8475109604bc3748557114e137445b893710cd22de4f7817d0e864a12433c417109604bc43888668f8f4d1c37483c30a3a49ec2ab89590f8e212a453c4dd114e0d9445ad1d91095229e425812f10c6219e73f880f86c605f23e3d28f0e9e498223ac325072e05b423a87c72432159c2b48513144e123c50d92a510091f1e54a8475872259ecb0180ea872f0c940b683970f8e203c453884b02764d1c02283c3025e24dc2b397530ad2144c32e88b510ce287c9338475121a28ac9a59580916b24ec2b348a7882e212c0978937148e272c4bb480f9866403a20bd34710961ba428e84bb0abe1c449a09677255e1cdc0a7841708751f1e1cb87c72d9a4e4a3e3c39714622af41b2880e872f13741cb96cd102626921cbc4dd182e1f1a192c325114e22d41cb88b706ca0dacb3c89108db31c44b5d86d916ed22de1cb8391031222dc4ad9219122612d448848b7ad762ba433780c91e2a390412d8398872f2afc6588396916b0c9445388b5116e0d941b58a45245a244245bc95b1c71))) (q (ReplayFast.packedGroup 6 0x107620f841c9d130c4c85d4e5f818e16e272ec25520ad236699d88d925c138e6086823f847e02aa703c0fd1ebd2b2e0fb81ac8b73096c732441d8d4635f207fc0ff1ebd03d631186b880a705540298167284502a68488035020e46e482b8907212200fc04180f5015208ac82b8255202e16e456541c79fae34a46378c711d72071c0ee86af202e435420e955096f71a0c5bd4dad8b9608e459440fb81f601fa6bec5d9257d356663d90f89aab17249924d33821e3d7a669c25f220932e621f90f2996309948824c7b822a3d7a63ccacb20ad31ce11c8eb898671fb480b4c2d855246541d496bd0705105622190f3082a30a622090f8984709847324c17a1f22fae21e90f296ab45ac87940b18a1e02c2597c1d521fd11862308b30963f561c4bf827b14e52c360fb80a89607464c87f4af98aaa542a567c227159d0c3e879830f1bfd2bae2909412951311dc2448a88956719843318ab295af02dc05e8916959f099482b432d839e070c0e690ff065a3f5a563cb4f1cc914ce1018dfe84e3095412b825904e10d961b28a76886310c42994a91958e2a445694acb84b24412563c63f0c7227ea561cd551afa131c6c34ac19ee62a0255fcb551d6207e47804abd826e3d6a55cc20f1de92ade7ad8fa51de90a9e0fb82a6952b07dc0b685190aa64b8c99884ab021604541974a6983ea04da3b1c7450ec528e61a1946a93db07347c7499d841e3c9a1b5c36b2121257ea6281a9008605a21e7d479079e06a244ac19b06423f0a197c1f7065d22162c8972691034eac7af479f8a3e098a3b0d2e11ed11d1e04c817e8c8304a4a2a432f9b2a4f14b099168829757e40a543198c7e386a0a5c32f0632052c32089c9140248040be8401026a5994131464186320de4197814b0c820ce419596f112151a260c083ba8c830c64197814b0c821a243b096650e8d1d869c7920115a51a263448747a3a2098a344c33906f20a6c84890d50a564decb3286888d6b48044a14689837a405c0e594b68c830ce41bc90d5064226ca197c31902960cbc50089fd13920c8c3b0840106f6111634490d4865f0c64197826302961ad4222851124fe19042a08a3b1c1e25ba222c4450d6b474451e4445a4fe0cac485432f8632052c1978379088a155c3a791490d6a4e3c51d46b58d124354191938f15a11a26a8690ea888b0cbc40584450c8340c451f44458ec20c8cac2432f95b22904191958313650c660a5832f063202fc53491d114210c6645a8318865f052c05f8a1114ea58840a580bf14ea29e418c8a110a3e0c8c2ab875b017e2204442839d23fe5d4c3cf85310e8e19740be92a7025e1c8426d85ed0c820f241958445123611c43448a730c9a1ad218cc0bf14ee480453c414b863251ec3ad814b13f10c9e25d87cc829702fc0a59701064e5c04195970523a220120a5c0bf02962854b8b83278656240a0a5c9ed02960cac0c180bf123e28e43cf96af254e247419788dc8297149405f8897112a28642aa855b133a47e4b82814b14e10c6618c895f064e287e900840092bf0c644af832713a1257e18c94bf04c606141938401026223ca47bc8f708490c664af8a1f017e0cac9008a950631257e05f899d130e257c53f832b1246060c9ed96252662296c5338a710be656ea4afc0bf1e1e257a50fca1f017e0cac9008f0f12412a56b8b8a80943f02fc900938f14f9267605f8a832e2e257e1958922920f095c73248fb8cc2199453043cda1aa0dae1d88f5e863302fc18c891e86d306d44bf414b826a1d3c1c096ab0ef231bc76d864f0c8e05640a592232566476a1b2c63914e50cb6b4a8d28864f0de40c28f5e863302fc49089030ec2248a138d105079a39920c5c6cb0d9a49ac4c540bf933a02fa075d42b0f5902fe18c832d143e0da41b2836b04e202fc1c883272b0a03ac483818b04e202fc19388fa920f560c4b7432d817e09c419689b290bf0424082816a902f41e41648fb48fd3131c4c547238a3e5542256d5512009118e90b8252873712ec23184ad0a110c3e221910284e302fc1c89717063209c2144c49f0ce909c605f8723051209c44af85110fd20e6c1bf830f2cfa1b2cac780be861f205c391830f052223b21cdc7230d020e6c54a481793fe1c8e05f83270e4602fc40b870b24e2239a391c5250fd209c405f8289120e0dfc42f898b0a221c2c187828f0e461b2cb3e89b890bf1fa43ad96af10bd241e3f4839b262211c44838817902e1fa2555d11526a6384a552c3812d5650b489f4a8d818a176a42fc9f910be02641bf895b815637fa3f4c3190fd1047eafa811e8fd302fc1c89717017e1fa44ad870b064e49c4475495b92b602fc36685112b1d256e13882891316256c05a880492b709c4144898b151a578c04d895b06d62aac23c95a4951b09c4af78ace873709c46148391017e5c5c7c4880484e302fc1c89717151a1a041cd8270952b57841874a93a652300a546c271151a48cc2a9884d0737137405f832707352a365498a8d04e2137405f83912e2e48644864a93819e02fc1938a8d04e213741cdd2192bc20e6a546c2710e9e13743ad85190aa612ec2ad95b32d5e2a344fc885f1f423eec04f874f1bfe36843b78e1b040a41cc6e142f385e606a251cc3272b9528d67c89420945f1d3c7f5478d8bc21e32513c3ab16191a3e0ea868e943f473c05f4a1b8666) (q (ReplayFast.packedGroup 6 0x7dc64782171bfe4dc45ac40a99a52440c2d690910d2202fc7eb87b50422009c7e990f8800300b480b80672122440c05f8b5b015206e419680011a52031cb4a841313020cd420d824f124e16e220dc1b904564fb444044138d261a1c87c841d2209031e0008d29220642445ad8067015206e412980c721f2107c08386bc818f185c20d8bea8003019c8489103018e000487c825d220a35f420990f30b86110c6ff45c396b602a4210cc23037100060548b5b017e1a4c071825d052e44143df8d7d0f460fcc00040c7a20642445ad80a90372092c06383f304ba44142ec91830b8643cc21e90f908c216e2196d1030c320cb469495590836305a196c61907e6440c8488b5b015206e406390cf04e3097488240c7809e42448818fd70496009c2db87b30f4209740348fad220a038c73285d908c243e2054c1c3039a072c7eb8d2921aa1714655955f01523b6c88386190836108487984df0fd1019e84891030d02019c38d832d21fe1aec35985d70b5a073c12d85f91cca1f6c3e28271018e3972138d091039e175c05f8d290f6a09c482b8eb1260a37fc0fb80dd052d0cb68489103017e183c5ad80a903720cb4694872f2a8e094c12780392d2a096c7328051011a01fc1589313104648f2397d0910c2f533c2dc432d8c1e02a45ad868104ba441435190f901c60a5c3df87b10b6e10f45aa8fd68153072c196833721a9019e84891030c2e43fc35d86b3039e019c39780a91bfe085c0dc8e5f049d1cbe84881cf22063f5c10881b91cbe092a033d0910c2e43fc0e791030b5a175c35d86811a521ed403380cf2bb245ac87991930e5d019e340861721fe1aec2eb9091039e1ed4694804f220602fc5848dff01ba009410b8066961300fc848825b1cca308c99047b59a52440c2d69091017e3f5c108802713de06e48bd87b504a6035c3ed8e650bf633fc8c94617a122440c05f8617185234a461686a321f2440c2ec8b08985b440c8488b5b03721adc20f825b1cca03eca67803904a530a65ad81b90d02013c12e91050d4643e407182970f7e1ec42db8fd720fe3e946ff8c23845639725adc1f7042e08446ff8b5b1fad185e8489103038607340e58fd71a5243542e286171f0243e4584cfbd17d5185e6388c6f083e185c0b38155271122067898e528f3b00e4a8a472f805247b21efc72b0e5e0f7c8064495825a48f2249c92100ca2962016cc23202e37fc95a879d092a22040168299185900b6881802d1fae02fc4c084930442415c1308e65020230a2249c39d1cee18ec4c2402d817e0874016890903721ecc14c87a1130225fc2498d29022630a2249c0cf009e01a42498d589103125495a8c232001125605f8c231bfe3a243ce92b5017e308c6ff9017220612547eb8cb90136237414d91cf23551256340871b017e087487b81b921fe0a6c357860f12fe237487c849512f11e7695a8c231bfe405c8818b090f3a4004839826d110141ce05f898112fe110c87991650442415c1308e65091a040487c50019bfe09b461682a91a674eac1c14c2d813e06e23cecb09256a02fc6118dff202e440c7eb821d121206e43d987a1185a033c14c89830f3a34cc766c04f20e51e7605f83f32c161e72616d2b5184637fc8818fd7043a2c2461681b8961302fc6118dff16123a2614e829f013e0e72584d103184637fc95a91fd1fae400465c91c3216e00e480b90d51d9a2c247444cb98d0237fc80b91031a52009465c90ff0b5a482414d81b922ca02648c991eca41302fc46e809901be06e487c82210d4e5b7265ccdff0d5e482487c80471971400605f898311d20a6c8005209817e1abc2e290f9035a037c14d88dca3fb02fc10e81b9053a0a6c8fbc09b11b947c61d882a8a39f0cd4a624d339a6634a28e1c6a50b8a58b4b6e51ab96522d247c4c5cf0e713c9e0d581a90b1e4ec273bc7770dd63352611ce7718463e2480b91051e4e08941524c23a356405c82b80f3184546f605f8980a37302fc53951ab9cee0a9411b8c2d985a43aa73bce771f12405c88291ab1e4f03cc79351ab844a02aa8d1c3a5066a4fd273bd1a3046e00fc8d78e77202d468eb6e86a50d4e440c80b90571fae43fc87c8205039210f40dc826121e60a74a238e64950f149cb7491f5150d43be7c4867c9a4b0ea40db4d219a4a43bc1fe8d209a4b0fdc1fc8d24a343122c247898ca323056ca4c4b61a34253a45b05189837a06ec2c68005035943de2eb85b30bf2503ca2e4b6d837606f40078b6c9f9f43dc7e7821d1be945e63179326932b14644ca516987ce56d2891c339077544360b181510a112b262508ac8a1f71a8c4fb90fa8d9306449118ff524220b9436450fbad2a046a872c6dd238509f65ad81a9035a0cd4377873884ef09f413b8279123909f6473827d13010a0614088dca1a71664b7650d1a9921cfa867c5c5230143360c892112af519fe2f0867e9e273c4c72882551c993c4e12b8f12a0ff17642e286169cb3391472c82c91c4941e627c85470f1d41ce0128068a0b31b34131500f80562caa806c07f0a564722803cc6b18ba131c5c14feb842243ea7e9c0e322f539de73b8e649f8708841524fbb844218bc8294fa587e61e8c2218db521e6104c87c4f898c5e3d927b4c2671cca5204b6e4f67977639927b2c22527053c9e1338e649e0303dc7af4eb18456470207dc05101f5) (ReplayFast.packedGroup 6 0x34e0698cc48633027418c495b8886427247dcaa111e22922473c18326612386746974d1ef90df61be960d073914b628b852c91bf02fc5404823817e29923eec0bf14f90bde38885231a1e0bdc39f42f585ea47123e1c38f06c11efe1c089f88f6f0caca70890280ab015488647a38aa65bd2358c0bf12291a5619588fc8d17027c6c145df9ee6260a0c5c71b03151186a598f4705c23bc2228c58f28310f3647d97588557337479a81e11ddd0a5e1b1926b0d961d92138c34b2039071e365895329e503fe06d80e1196d01a606f8d48809b247c2458a56800303fc000804f1c0e0aa2000c0ff009e0a8c69481c721f20a5c87f83fd01fe3994138804d000207dc11c8fd71d7227bc5858068852f03fc02782a30002399411390571816371a0e3cd2901fe3994138804f017e00040e38297055631cc46e41c79a5203fc0008e6504e2013c0e39105052e2b3c155429798f603fa0e3c0ff009e02fc00088230556237411c81c684e30a5c00040ff809e34a4000909101fe033c06e80d701c60a0c6ff8e6521f208cc9fe8c7881ff42440278d29017e09c407f901728a244141e690ff03ce1a2c4c043cd84e230cc07fc04f017e34a484881cd12fe260413880ff091a43e207fc0bf01fe2372138d091009e34a405f87b704e243fc0f389810d161182138cc0b0f6d013e6948001009e09c41e6829f0d421ab4355829b21f243fc1fe869503721144a4089d920ae3f5c101895a88a3441473280d908a2177a34ac27100020f34355829b009e462475c45df91be49bc47043cd84e209b4027800108aa415c1e687ed13b23f5c75c85df1a660a922efc0f3053237fc10181b8879b0004027827108aa0f3482b4455844e0cb461343cd9cca32c4574804e852f036406890f91c7237fa138cd29212209c40f1844484e3013c7b382712122013c6948cd301ae013434080bf00021a7c34e90f921fe0ff403487a10f860a5c12b81f70fba415a138d0911a5209c487f81e7009e00041e69451220a1a2c22a90f907fa096482b966113362e340fb8fd7282237fa22ac04f079a4244694827121fe115406780dd1bfe33fc25b8529266d1156848800128a2441434581e7017e096482b9661133607dc3588fd6879b42447328cd3009e000431185e5158e19da138c04f0bbe09c48be9105079a3992138c8e70001013e000901708aa013c3508b50809f405c8488271202e34a422a90910d2a43fc0e68681009e02fc000869f21f2038c1fe825b1cca2d5414b82550f7e415c3d18b8d16111a56000869d04e1115680b800108aa1a5487f8afb16a33da48824afb9a520754136800121d64eac1c1838d15f51a5622a80010d2a52045a896dc8d2b399422a9017000216fc1308c2720ad115680b909104e2405c22a8d292122073402780bf00022d4487f8b5516b643e4071869507fa0a5ca53806896b72b1cb734b5583ee4c146368b671b6d2d4600085bf1942328a034c0011b6a01a46ff802716ce3f5a584cdb51bfd2b1e1c690ea952f07dc99a4a8b8b7e0bfa544c48f11bd276611c91889397002401e8fd48f6734843d9499b845a5982440c58d1101249e89f80aa920f209449f48e78fa600542ef91b50b7e185429381930c463f14a52922300b922062cb8658906b18a411685cb20a520c672882031c8920be27885032339208e31185d917b610ea3f4c0bf14f51f6e5458a9708e62aba3e2c0bf14e91ed62af8ca68f6743d469183fb21d91cbe2468a888d6316cc013917a88b30f141e384588c2f18a430b46938c52414a347c5bf0c5206543019223106a16a490889ca8ccb2f2460e820f1655185e3a78b8e8bf31d3c84045d18c1e01fa2e1d00f183916e66b18df3098e37f2233c4671d2a0fb49bb442193b24b72209c5c72d350676ba28d7880bf193c0ce400180022ba4000805f084244147b39171079b097c848405f80be42440008ae9220a097c7b3405f80022ba400084211fae440c882805f08260f342dc90ff0d06170c4dc8665133617446ff821d0372026c14c88e68ba308940558c0d26ea043423545c385360a7c0dc80ab0b6d16e660580008b6f08746ff405fa20a00042108fd7220616e42db9103017e260402f86b10b860e74112829d23ee37fa2e1c1f7043a0a840868dfe80bf441405f87ed0fa61abc732805f21f211b4228897a8b7300046058bb11d7116de3418c0b21fd0f367eb83cd000111865749104879b0f340ee81df08c1108682b8001084242442db9451120d16de2108c792121118687f8b3f1a5110860008ae920ae44147af8265158e43aa20dc6bf29e910562ef947688272ba433e402d805a3382196c58d0b1e2d440df425d83ee07d2033c6a300cd031e2db940f0d1d02a611b938c80cf1764230402d9af2034471a4025817e2472000c02d2206405c8488067000243fc01280a90072031c12e8dff065a096c732841501f50cb684881cf1bfe440c34890f901c2096c4738f011cc9097684890ff039e06e40338025184602a2063c02d202e019c00090ff004a424488180a9007207dc6478217035a4dc46ff40a9a122073c8818fd7042206e4129825b27da3992012d091039e440c3488831017e260441785ad0bae34a405480c703720974882832d1bfe093c06e80250c5e096c8f68e6507fa464c87c85d12dce258c8f2432d839e1082063d0912206)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x394e89e82629ca30ccc9654e39adca1e740b44e35820a05a217ac7d905e90a5e2f882969c0f06048244dc986fe3d7a6e3c27912cd370609a934c9b7f166c2d086771f2136de14e8cca9b6b4e243ea4db1ab9a582c52a4483890629826d5c19703220c2269ecd3d04a5363e00f83c3268e05126b1d32b02d1289e513836a9ab351847a44d339e2a2eec7204d2386523d4a690cf531e920c4c78a4cff800a00440594cdda77255ec3bb4cd3a7ba3a32667ccc51bde07a470b4c5b89e61c548d3486d856e500c436466d83de316a334c66d0cd236aa665c60f2bb124ceaa881bd097624ca318c63118b5118e05f9267100109be8b5846284d709bc1354cc795d2302c3594cb9836a406a658ce171bde1c7470f43cd8d020f32654c1c921ed09f601f827c8fb70dfc8cb476b86fe1daa397c72f0fb526562a98994982307dc6084ca786fe052a54ac0b115292dee2d68b7a864b1d6419249e386fe278a63dc28b2e2d0a1e058828687ff09b41ff486786fe219a63cc37f25ed31ce0589536987b13747884c338e1e43924f3c0b113cd0c2e1bf830a86230dfc188430986fe0c22183c37f060d0e2e1bf838a93571d2c4d54c2d86fe3cea614c37f1f5124661bf8918984702c4b3e4c1386fe53c25edc37f22fd2bde1bf8af68f830dfc3e04af18c5e2bc25a8c26d1eed21062a988408fdf0ae43f7472b8e564bf2563c37f252924ee17d893a9543130475d4a9d83aa47b20aec03702b92a6e1bf903c945b0dfc7d541738eb205ca501c2d71dd1262e38992b292671c4c49942f585ea455a3c1c5410f05241665d8dbe91ff37046e445dd86f61772456d3c318790ffe0d988ac86ff0dfc17a437d89ba29aa17ac0b107fe0df417a48fd817e221a409d6850e72182447f47bfa1ae24c40e28fda8f6f06f44e14695a8ca38ec7bd8dd28b7b38ec7c594648b17363c6d88f428a1f0ccc1dc43779b8608747d142f586ee0bd21ffc37706fa02fc1ff923f11bd0ffe4cb9618871302fc542437d817e0ddc1be43159d7a426c26390a885ef143460942f5817e29da14bc32921bd04de09b8f78851b07f483741ed8a360a32058c2971542479c14b837b052e0bdcb868263107607b417a80b107120c5447d4389a9e6472c54d4315852e0de40f6829705ee0bd431c883b2dfa11c4b1280b12e1a1bfc1318657266628845a88a2c816307b414b82f705ea5c34131883b062a02c4a7995bd153902c618a81ed052e0bdc41d86192c4a0bd4b8686ff04c6061c4098389053244ac36895a90162288a1c4c1ed0cae27e431e9126862b0bdc14b82f52e1a1bfc14b970d04c6061c9ec42f7852e0dec14b837907fe0bd414b8185297e07b41b1865701560c541c488fd05ee280a1ffc3ff06f20a5a1ffc2f5052e52fc1318185154207b432b80ab071a0c541dc831d071223cc4fc89c72a0e06e21c4c6ff013e0e248af8e190c7e18f44a44389813e1bfcaa694f31b0d0c56550829723ca1c5433e838d030a4d7429e853b297e0eac9a88f4f226e592a17bc0ab0cae553434a42f586ee0a5e14b83632bf21efa14bc29703da02fc17a940d2c4a2b3c2a982f7062a29aca758a5c862b02fc18a8389026a4bc4b134389941a45bc5054315817e284c4788a5485ef02fc50b8a6f026a308a17acaa103da0d8c17a8755267e148c9f38905017e2ba415489ff1242237431c838885eb0a5c0f68363185202fc18a87b712090a5e14b81ed15420bd40c1940d2c4a2b3cb7e93310a7611c41ff82f7066e4cfc2c5918287ff02fc53d8a6314ae262c1f183cb0a1e0ffc2f9898285eb0a5c0f68aa106c630a417b82f5066e16f456387df0d9602fc19591cb12292c2e8c1933e8b7b0cdc3ef89050c0e2c2c2de91470ce23b0cb2d9210961702fc195959a871309ec585429783da1c6c1c4898b09ba07b438d838913164cc40c181ed0e360e244c5855306c62d6c4828639052d2d6e05f87dd13fe24821c4c36316b61d6c1c495f913f12d6eb8b8363062a1b340f6836329be24161958024862b02fc195892083db0d8c18a8c2d17b602d40f6832b06f223f20f6cc2d030a4cbca5f8263154202d45ed81ed062a2d6caf1836324fe032437f826318f61b349d695bd12092f6e6168aa10a461c44b878bdb2d7530b655081ed0eaa0c54af180bf0ab60d8c1ce8525016a30b46198ac709764b8c2a987a7064e30a4388970f2d765594353899523c20932619d1d118e530b655080b506c630b456387a72bc602fc56b832b122e0e6448a4c2d83da0d8c93f8c7283db0ddc18a80bf03d9308e05f92f114b10c565508c2323ce308c61681f715420d8c04f8c790cfa0c54a5f8185016a1bfcb0080ab18661a7c31f8e19248e457a18ac67d013e07dca5f8185016a098c37f9601015649fc34f8c7b0c7e0c5263dc32b122131e61bd8c2298e702fc19580b5120530ce195894c985b0ddc6114c29817e0cac48f4c23813e07dc55095e3017e02d405580c915ae354a60bc0b512412fae6658cc70592333a5edc3a3073e4bb4351873e96b71d6c1c389f88f7f1d6c3df4b55875e3de24adcdd712b642aa5a8c3cb29792c2e0da900296133dac57dc4431ef12a862b0836302960ddc5504acf894e5bf2550c56106c62a840a54ac786562012550c36302fe02fc04f81ec93b3322465484431685266e24f8b5f0a464dfc307816123e9) (ReplayFast.packedGroup 6 0x9ee19c81ed00960de414c818719925c3413186d306665c3414c86ff024e0a2c30c85f111f649fc5118a4504f63e0a2f8cae3149a2b8436885f08da707b4025970d04c60ccc1bc81ed0532061c664970d0ab61bfc093828b0a4a18643699201144a581452546d386e21b4c4ed8c6b211e43f40ad9551039e079c681404b83da0614025466d837a302caa8858d0e2659cc39b440f9a7e34c42638cd6838f01fc67a81c31a0901fe68c93a71f69012e19c833303da012c99883a5071a156c1bc86ff0a4a4d74b00853700fe071c207814f1e9e3f1c899955f00863da432f858d0b22172c2e2895722be1c64284866d265e5c84550466d939e44c44a5894924be251a207c1ed0ab6012c1c685252c024d7429b807f038e14f429d93310dfe0e941bc816b0292051c7b4840f045600fc627835e881f197c8af8d86838f055401c81af0b1a164438c91c92d96142203fc1ed0a4a156c025935d0a6e5544b0093310dfe098c1d2838d06f201fc99797210192071c2078f4f2266197c12986a90faa23ac474925f11d9103e37f9293081e276c09a926711d5103e4b5897311b614b44b441c782b61af41248253069a18dc7498ec5080501fe292855b2aa24cc40e3812f02b63d3c7e3913300fe3da432f87d511d631d447441c78a4a156caa8960126621bfc0e392931d1a25da0e3c155038e1af42dd8f3512b1071e03d840f2ae234f2025c333009503164b1931a80ff44ccab5404b83da156c1bc852500fe19b47c5829b070652fc9ae82630a6e14e492c94252aa255a411096970dfe5804292804b251a05ac0a4814701860adc06287eb19e611bc75c88c11db21d7c55d81c68097012c7bb4959944225627bbc6ff11c119b60bb866c9ed32f140614f3584a63a4ca8f82b68cdb005c336497792ee48044ba4e318b220ada627cc4f056d01fe29283790eaa53e498d83b70f26580429c9259284a141c38b94c711de0a6c4b8816b00220024598914300fd23be36282e68e0f06f40dd859900220ada273c0b711de09e45dd8e3083db07b418e83331e6a139c3834f35863a0de40f6833306723cd422289bf096a48fc4dd49bf92ee0dc44df4f35863a3c4e93884e50acd32e6aa88f0c8e0f26c462d896e89cf052c938870709ca13a427388af15b5316e1b8814a979752dc4d9479797622f2a383c37120611a66383826283db0e341bc8f351e260e3498d87150e2e0de4a1691e703da0a6c34c83b72a02056419984db18b634f492c8009298d07b619981ed23ce0e341bc8797137625cc1b890ea8f2f0de41c687550f2e4c6c38a904703e23c4c26d84f319720ec47b296971ed132e626d875519ca32e279ac29928dd3c4e1c687550f2e07b48f381da9d3f394c4d741db9ca6076a672c01b19c9136e28f84db1d3d33960078007002e3d9a65ccf771e6a3c4a0edccb9135d076615581db03b23392383ce5317d907b619981ed04c614443838e5312de471c4d84707871a4c6c383831d24e12fb693f896e8be317c413d90a483db0ccc1bc838d285a479c0f6829b0d322fb41db931b0c9606040ac8c5b24b2531c0048fad1a7907b61c687550666147c8f3837926ce20740b081590f264c6c0f685030e2e1c5462d90470a7249640f88b31298e38bca2c8469286e12da7d6d6811d3d3e9614c8f8b86f20eda7aec25b2129361e7458f5d02f2361a5ffcf5f1d1a3c0c1738bfe9d1b3d7ca828e8c9eef579c9214f35a4b25094a0181ef0012029c69e85c71e69136e8bb96e52a2a136c004940324b13c4e28f92591e26137c09f91372a3e34f2789cf1307aa010479a4f13814e34f42e48f349d3f147c8bb879b09be496409f8c4f226d392e7618cf89b470de41d94c4d8a3a06448bb8c4d09be14f4376951500120034a01959c99db0adc4554a2199da25cc52185f314412a8e1108f9c8a1f00bc28783331ca60504609851f1e221be4551838d19431a645f64aa39ca60ccc0178f7b247e4804b068a08805f394c0a083330a1e0a6c4cb837f29f63284017923f0976147caa89201129e26f413c80b7036a3fec74f8e4b244205e40648aa31b46126c8b44bf98562050428f837f24d60f04188830b0a760f0c0d28f1317f23d9a650ce530282491425a923f0ace144c551450f8666394c6508f7b1eee143c91f82a51f1606e4a1888e88b070dccaf4450f8eaa0e341998f7b0282147c1bf8a1b0302491428793510c321e5c78887950df2160c0d681d303720dcc9328f5a9eef394c1998ca11ef60dfc0a08f770302326c1dd81051ed13dee0a0851f0de23c461888f11061532867bd8ca1247e0a6472989971f4a3eae1c687550f2e32e2650cf7b06660dfc1dd8181247e3eaa0f6c619194216340f64fab9ca6265c7c58fa5936a48b44744f8b871a1d543cb81b51ffa09ec13c89469ef7394c4cb948d1eef12d491f8adf245a253a7b4ccd31ebd3d9ea1695169e8715840274f3b88da1cbc88f81e7214107b665091b303d93cd6124825303e21942789c2ed22d6137a788c2ed26293bce3b286cb025e137c1e492ef2bb53bc677882bf1de539461bf8e509e030ea46eb4ee98652435a75ecd89075238122ddc0110b753aeeb4296f70eed3ac69168a449d2b0e341bf94889cbb126c72e4e89a47e243a169c2d3280d381e19c8e069cef04f40b48039006e0c4272fc37300013976267860f25d5)) (q (ReplayFast.packedGroup 6 0x394c4cb91e7076f480427341659ca6265c0b285db12210596729899723ce14ac02584cd06e2059414d83a9076e5af45d8800082cb479c266837100962bfc4998164899b12d448944ad9f5603ec02584ad07521334774880a899b03ec25683a90096394c28f825e895b3eac256961f101512b67d58e530976147c91f81b5070609e434b4383986212b217ac1b512610aae13186cd153e04bc17a816f2ace39c212fc3b70f7d06967f490df03ba34e209ec04b2c5504e6475920111d903ee1bc80fb0706133207dc2ab09b6474c8f391510a6e012c05883b50a7a14ec29c92ed18e6392c07d81a50162156c258825f027903ee05894e90b5603ec09c425f81622e6c295825f1a4e0d7c0f885f10a0a141c27a846f23061cfa2f8c55b0a5605c44c580370b7648444ab425f8e761ce428187130c2a3cb4237413d8a564d440b491e92d0a2ad409e84f52d6d069602580b10776454429e853b0a6e156c295955125da5bec12f822115ca12da09ec52b26a25bec80686bd156a278c0d2834d2a72094209cc139173614ac0b4933902e204f4b4281490042349caf84227816e089a2d5ce2f29d203ec4ab816889b70de426d82ab0b56012c4a1953715a6479c56d86612ca116ae02595371ca6479c39e85ab0bcf3ac42edc3211e2516ae4a8938f1291136e1bc84db0556479c0259537240225142b7c9ff15a9136e1558e530e7a479c02595372402136a29ac3211ea5139e789922d0642291a26dc7ef122648b452344cd80960eea25bc52b1c721ce439d969526711116764956685d35544174441586c6329a07dc0c9093203ea155c04b06f210541558c73053611145e5923f137a48044dd44458096587c3f784452402139c4a6444595b22b8c0178a4a882b012c1bc94fe876f2a8c5fc84da85570edc40e82ab240225344ff8adc87db394c5e543b780960de41cdc3bb1a460e0a174c3291d450aae4a789ff15bd07660dd81d884bf012c0ec42279cc2393c0e28e4683b33c5478181c51ea5071e1bc838d0eaa33920e1c4f10a0a05c20c7c647227e488cb2b4165a122013c80b81c3039e3f5cb4a90fe824f14448e3411f8032002c053954681df38740bc8ee680af0aac0ec8cd903ce3bf2025c18f0096015c1bc833328f60604077957b023d03be19c804b00ae1504a3d80ef0302049c199837903da3dfc30c8f7517fe2882077c3390096015c2a08127030251ec199818f053256541bc80ef19ba047eb4096e50072334c02740ef8c3203bc0c981bd176206ec5dd85e70b1a16642cd87bd0022052408f87010a3e0e6a077c6190e9e1ebc3ea815b00ee01c40b381552ade071c07787010aae40a2077c0770b1a193c38c877b176a059429b853901de041c0ed8938838f169c36187f1025a201c8d2418f8096063c4b2855704c615541bc8777074e015c7038333024e56fc11381ed038e54fc02188e083db07b4131422786f21ddc14c92790e0e08cc2ee41c780ae012c7038541024e18643a783790ade2e6c4b285550a6a1ddc9e082992b2a1f540ad807102ce0554ab781c70bba04b40f7923c838f1f541a6824901de535c08382b51136071c89f41ed9ca62fb44d7418f831e060402b41db88d211ac1f691be838f590c397418f9f4a015e199805680ff071c03f93a713d9015e0258057074a063c1bc874f02ea089c1d8818f0e9e56541bc877b285e155ca128d27044a394c669814a831f0de44b290510eed015e19c83790096015c32686e303b653a43a791490aae098cb57818f1ca62394634896e83b75a0469e418f80961d3c02b914906f219343718557031e49641d38bb503de076c13186cb198e5abc18e8e5303da197cac1894083db337489984cd27a241b451e41dba7f21e749e5418fa33645840048d3c80af0de40c78bc500ae012c18e94e92ace1114053964902ca08b40ed83a7069a33a479e8d891e063d2406e82c311b5076e1db8e0502b205e476e418f80960de40c741c187d20fb4258418f8e9e063c1d38f3d1c82097c12d8a04831f063c0de8ae903821c1c2f3835b0a92150c4928e371e62097c7b0418f9cd63d7480d41658eee5a04129405786f205945e2804b1ed20ce4a748bbb2ace016c02b80c90aba5654a3d818f074e0ba430c81ed03b50ba6294918f2b8e5a7c7bf85db0fa9076eab394e90c3212dc3ea82eb2d024f020c7d47b2b2a063c0ed41ed9e5a318a0c7c4bb0a3e136c2848a8d0fa9059619c804b02ca0e9caca8cf90e9e0de420a85ab15d21fac796963d230207b438084bb0a3e155c19396ab2a8e44fc2f1850902aa053c0c787d483db012caca8f2d23021facb1e8ae90b561d3c1bc856f0eee2e6c89f85e303da0ba42ee4415809605941d383791e7251ec20a81bd176206ec0e0858d0b3200140d787bd0be212ec39145f1800a098c8c78fc70e02461425b8f3b081d0ba61168c7682cb0ce40b241edac8a0adc0048147035e14240b387d482cb012caca8cf90e9e0de40f6925906b615242a181650a3e136caa883b71efe054c0b08db5154909ee9c7893e82cb012c3a7837903da0d6c2a1854928f60edc0b2955103b507b6025947b06f2591438383b702c205640ed84db12c22bd417487d483b7098c0ed85111ca649fc7078a3a809707b41bc804b0532061c664827b06725c3413185f113760ccc93f89748be315841998c5b12ed) (q (ReplayFast.packedGroup 6 0xba462d89c88f7f48044e842e9817e0e74a5f82e8883702fc1ce91e7024d0ba605f87bd0f7e0ba49ea88f285d302fc3df88f307e602c43d592f9257a4d4c78b8cd31a35049e17487e50fd610040938c5b139a497c4e841278fd60ba409387d1017e10043df86ff138e3df2093c2e90fd610043f289fd1392106c09387bc88371f943f582e9080227241b880bf073a27244fe8401071a1b3c88790eb139227f4191851f24ee09b41c691e517ce106c88481b9290e24c23f5c0bf073a56543f2875b13f227f417489c914020c8c384927103711f9691f82e9139a159c27287ea85d302fc1ce87e505d227f4403ce5309ba02fc1ce850f08010ba605f839d06661f94174840109ba1ef4729851103720ca470789fb0a8202ac9a288f885d3201c3de880b17aa02fc1ce851f09760ccc3f2881d10320e34174481d8282147c05f839d06663c4436581b90a2a4ae2405c0bf073a1f9474a880b10334804500480b8eb602fc287839c900f02fc1ce87e50986394c92f8a01017e0e741c6833323ca13cc27c855f05d30ba40dc47e593f2201c92f80bf100e1f943df839d06fe0ccc4fc83bb2c0249740978169022602fc1ce924d2de62402403c9f9017e0e74b79920114111fce0da81dc8fd724a40dc47e58f7a1f4699880bf0f7f06141ce47bd84c602fc1ce4419991e07ec10a906e8817102c20c85088f1b5ac43c68fed04123e8a3c6c201043641ba391c0bf11111c665058a1325aa2862371c0bf10411b4e0ca93a4845f08bc9c146bd903234d235accc51b42078470b46998aae1dea34bcbe3169a2d1233ec67d043608646c1467d9ada087c77f464f805e19f4324864f013e35c41008d6d12be06b449d8e768cfb00bc3bb81b71276257a327c02f0a8202aa31ac1fb1ab6131c6dd45fb8426081c75584c7207117c69f781fb1b19179e781955303f23caa285d4c50352515c40d803f0a1517562ea820d04363cda2eaceef042a3bfa2d5ca21175515be10f90aa8a17367408b8c0d158a241410982171eb5140e1b6819b1de91116a2b844489cf35cc6bc820d1ad9136e16b8f7c899b12d44e844ad813e37f223fc20b208111165ed8b8887eb4594439439b944e0dcc7af839b0a16159a1cdc02f079e3c0c1088391ae823de20ced74528ea06721c3cfe921fe086470b4379820a257c1bc838328523df21c1cf031ef208746c443798c323d4c4af8f751e060b5c5104375acf2240218bc6d12da10a664e18bb1223500be1bc802e809712747c6402f805e0a64025868885571c4c9db429b9ca6250213dc12f02f2358a0b2ce53119500be017947b02ca00bcb32826323ce09ec1c3804b05560a6cb3d811f1ca60dd432e9753062d0dd632686b70d66183c2578325205e3b0c3f9431798d22902155c16523ce00bc02582ab0dd636ac0178165070e012c7258eba85570594017966523ce09ec1318e530ade4e3c6348a3a84f700bca3d8165005e59943a791e7070e012c13d864d2d5a28bc29c839b1ca62024ba9902f0cba18d213dc39b1ca609ea134d2a3284d071e28f9177287a54543cd416584d20aac017947b070e05944a08ad907065d4c38693010c9a5ab432e8ab10eee14e42ab8ce70d96071c131416584d20aac017947b08fe0c5c261855709ba5ab40a5870b06ea059451d43758e1611140b2c32302c90c5e18b82ab005e51ec38582630972144427583e124fe11fc1c3875b009607dc1c884ad0d020a6c32684d72a065ab437185370d96132495c871f07ea17b42ea85b10bf61acc3f2878d0fa244341ba804e895b00bca3d89ff2c3e26b223fc2ab005e51ecb0f88e4888b4b5cae14383888a2b42155c02f28f609a472985572d5a59e41558382876f23440de4317876e00bc13483172cca11fc729804b23f202dca58938f11ea34ca23fc04b2cca47e4a588e530add0ede025802f29620c5c8fc83b704d2599413d839a876f00bc18b96651ca50e6e7298944862f00bca3d8317009600bca5883b7073659e4568439b80960e1c1cd4445a45a4e3c56c43b793fe0c5e017947b009600bca588317127e0e0e91f8946862f09a4155c2ab12da4e3c4a242aba71e253a134d595005d034eae280d301ae03746a941dda02634140ee8f8e838f472c54c416591c60c5a09ec47f0e7d04e66598c89098e2e4a07dc31102520c22017c16501f600bc4759679038d00be07d8185005e09a40b2813d0536012c5e5813906f2394c08f89972402593441f89bf134202dc0278e5d088a3992134c165005e04f45e59201247e26f20e3c185136100be0b2802f11d627fc4db402f81f606140b2802f179612d4476922d137100be0b291e7005e1d540e3838d06f2012c1c1826d23ca19f427985070a061c5c38a865d055602dc73582692ace07ac0b78141208d0aae72989ad135e1a6405b82ab1cd617b442a956712e210aa1c1c38d0096368a017c8e911ca187c01788da85eb1ce433d879d10c104f61bc813c82cb0de407d818502c9097e38985272c8d05960b284ad01f614ac8f3825f075214ac17a425f84be09e461781b50705097e35a894482cb12b472980fb0a56012c0b283b7099a0ea412f44cd9ca6265c29580fb0096136c72989970bcd0ede07d84ad02ca394c4cb91e7099a0a6c1db44cd9ca6265c29580fb0096133426dcc3326f606f43db8c4d02ae04fcb49867a899b) (ReplayFast.packedGroup 6 0x14d405281330b42166c2c986510b4a012c30880bf10ee224c91d888a809703c4099804b0005169605f85350f7a003400d80a70b26168432888932632222a29ac535005e049c2d085930cb2522c2d288c90c7e027c70d45a581e20f0c05888b30ec914d691f80a4870b00bc0938695075e0e0a052c133014a0e1446340a5900200bc31d80f1078600342d0801b0b2602c4b8688b3014a14d21c2c801005e04cc31d88d301e216842d2801f0036143c90082b711aa0e34a42853d070918ee099863b118e51ec400463b82662004aca88d50ad25d4c238865d1f2111be078855707861dbc3cd44598b260bfc3f5440181e256cc00140f1817e100431d8893005e049c07880b1000600342d0859308de12840c384591f224bd498286592e6511be200863b112600bc09380f10162000c00683c70b420f142c9846f093e415432c9015035a1cd2237c63b0802224c01785a10b26194c42b846e8c771bec3f787d120b200bc09387e50c7616842c984010ca603c409980030786166c40384a12942061c3088e2d1141201e017846fa02a11ba3f7c6fb0266315444747d181e2000cb1280f10006127c4f546fb8b261f44078813300061bec3f7957327351bee2c984010b4219442d281330df600bc428912e8fdf04cc447887f2c0a21da3e8c7d1000603c424f85a50266164c20086fb0786168488e9125087a44bc32c802f2da51f4600180f1093e3e4422c83c30b26567c9cd93ed0d3a38fa078c40100060f1c07887ef017e21fc9608877100e06843e84807880203c405f88930266223c43f86cd0b4a164c37d85a10ca248944454801826602fc44747ef81e223f23f5c6ad1f211f9620081331dda2332237c02f024e1694099859308021bec2d0801b1c3644bc435837f2206081c0fa906e81e3394c09988c704c603c41bf927f10c903c601781270802394c46483730266231c07885a50b261bec8834401826611bc05f8401118e394c447440188de100420dd23f11f91006237841b005e049c72984010a8236fc4618133000616842cd8593093a1954a458611242a18f404f8e14880300bc00685a1003602942008e4a88df106c2378cef1c9511be14480028837565405f887f0836222c099888f0a22000c23787e5289223f23f2c5552b5511be4458133111e0f0c2cd85930c22340443b441b817e000c1e183c7078a4df40d093eb0f7a4e5c43b440183ea000c1e383c508dd0e160fa8bd08267106c017801b070a16842c98655291604cc2004695805e1a5409341338266479c20d4133870a36fc1c28133020233e23e8c897096a224a20dc385083602fc47e96cd1115106e099962500050e160998f0f017e04cc641841b070a225a20dc0bf078a000c0998c8309460f1c3e888870a82106c46487450f151f4642187d0870b00bc14f8541217e00bc2d08593291619641c247d1817e04cc641884710ee22744528541096a228a3dfd67b024d1ef605f88008be3086c7da446f93d63b0c2f8846e8c9f0ebc42945f18d3e1a9c1c245358cb21d92200c1f5070b00bc093800d0b26093c5e3837f036105962f88abc82674fac0b28133070a0ce401780030b42166c2c980b116be47e432c8aeb0eca46ac95f933929310e160998385067200bc09381650b42006c200836303ea193caca8e4a880305946e48133070a0ce40b2800d0b4a007c15b8d8f26a205a4b338b3f1a410e160998339005e049c0b293eb0b4a007c1c288c9102a394c04c873d1aee0adc4378d7506da0afc0be4385826600bc093837302ca3d7c099802f024e05949f5800d0b42006c2c9837f036207d432c8852826702fc099838502ca4fac00185a10b2620044498371080202c45af888b0ca24d82200c0032402225c3aa8f05080104ce1c2816527d60f0c05f880110b604cc43f85351126000c1e185a10b262d7c44586510136124431c8e111c121264b694535a27a23f21c2c16523f20f0c9a388fd017e44f443f41658a6a0614017812727d60f0c00691e702ca4d1c1bd8263070a363c89e880910ca0264b344385805e16842c98385102219520b2c535030a4fac3de83c30266098c0b2913d240223223dec593005e168432c8127001a06c43b283af0d2914d629a81888ecb168400d81f504a114d62958003078e16841e2801b0b36005406189eb08de450c24f867729761c440a98ab4899b14ac8d49498849f36741278126883310646479041041242aa20dc70d11951006400888b245a221a119c23325c909461288735024d0e763a489f086eb12a4b2042e9a53a3c0a0dcd33b0621049e17481b90836280409383751391049e0dc841b082a049c05f839d05721f44b3287bc8373049c05f839d067206e429a92e1017e0e740938e532cca10048f387bf099a0dc40be812f1d361b2c3b2817f088215a23dfc1b90a6a4b8405f839d024e394cb32840123ce1efc1b8817d1e82435a29ac0bf100e0e720dcc127017e0e748f380bf073a06e472984150a6a1ef617480bf073a394c4e481270f7a0ce43f747bd8f7a04d405f839d05d2394c0c0926711f114d60dc80bf073a394c1748a0106eb0ba409392010e1a100440892d713f506e609380bf073a1f940939347080202fc1ce83750f7e0ce429a81b886eb02fc1ce8181024e02fc1ce83750fcb0cd47bd4375824e4d1c3e88375024e4d1c50f47d18802)))) (q (q (ReplayFast.packedGroup 6 0x19de01781271fda16f485581f920de17e61a189f50bf2410a326c6552e8200bc093831d0c9a02ac0c088b113ea42340b44655ae820e84136802f024e442c3e58fdb040a0d0c82d464f89aa1562326d741070918ee01781270c9e2f1a308cbbf17b207fc5e145f98592409c76045ab9b223a7415f887a8b4f0eb429745a587562ee22d0cb7f16a23e9c4ce8ded0596364a2cdd2571b65164e495859308f224ac4834593955e123c41245858162452a2b1d04b21c6082c6f74535915a4f3c7d944f5806e588a22cc2031f9500760098015017e007444888590322065c1b8817d025e1eb2009c0bf002a208418e8f13002507163268126803b02fc00a81c5111a21640098191003a002c0cb84f510fa051428681350a6a05f422c92b089eb005405f81c5111a21640c881970dd213d229ac191032e212c7408e7910fa0b2c8f544f592c211be097817d06c630fa231cf2b1e06080c6c4445986c61b2c2c244539e063d241658f7c838b48fc009c0bf002a220c05881c50ffe004c33a845313fe2222009c0150ffe21640c88019032e004c448837102fa030c09780b71cb1071600a888310b2060c0e24453a466127c43a957510f1106e3568250878b029c12841c5a66202c40c8801d0016065c0a281c51d250b3e454882c857706540c89547278a049a125c24b07ca049a0e2c5a70b2a1c0c8fc8700802b00541bd8015057600540e281910326207c16783ad18ed0b3e0e2881f0322064c4e141c5802a00bc0938191059e0f140cd81c5075a3bda1e2c2cf002a02c441b882b096a187c41e970f10650b3e1678015016200bc093839f078a106c415838d096a20f220dc19113450f160c889a3106d0b3e00a82bb87560ebc0c981971a4107160c88894802b50b40e281950322065c20d83a5078a005416782bb1f7d106e0178127032a064463643c5805e049c0ca8191032e3f5c85d8c6d057a0e9486a41c5a85a07141c68870838b1e041e283c3005e049c2d181950322064c2ce8c6d074a19dc40f80150cc23fbc0e2902c878b00bc093819503220f1414f8c6c878b00bc093801900261ff406180b7078a06d440f43c5832a06440c98e491c9a080472143c3878a00bc09383c3147651ec0c29601148a195c238863f013e491cb62890d2c4a28aa200c70d26010f1e2c6943887870f0c52280bf142648fc5219665227a28ca1e1c3c3078b02fc50943c38786480452343c3a3ce48fc5214297800606549c540c1a10e412c0ff90e2814b0fbc06090e8801f00bc1bd80a5001e05d40ecd457035200fc1274175805e31b4093404b837647bc93c401b80fa531451086191b15003e3a780a506f6003ca12817512c9003e017812706f6012c052800f03020e944af801b052e07643f9881e852f04140ce41d980061d3c1bd81691ca63dfc09f91372359006e0098071003605a2007c0030302064c0dd8bb10e0e003c1ab83a519fe05a2052c04b0a820604052807d00e201dc001802f0e9e4dd40ca87f11ca6599484086190b5502963a780a5009615041bd818103b21a6472941d9805e4dd48b6801701221d3c0ec81691e9e147c9b4908083b31d3c01783a510da0d6a052c02f00963c9c2a0812706f6060489180a503b236540eed661022d07660178b6d1e4e021c0fa858f0b2e184c3ea8133a47e25ca052c181005e049c1bd91231e4e150403e8619144242346b2404b809604cc05281d9067200bc1bd9691076e33544b781dd009604cc05281d9052e01f450e812f2cca4bc451842978006012c0ec8133014a0ce41bd83bb0a562d4c2a08a3b10c6311c0b48bfd26a214140a384f500fa044c010966723062874604934114522acc82741d9809603c2099c18101e1029602580a514761504078c0bf1421029602580bf1422029450e9595148200bc093863d01e23de4025807d0a5200bc1bd868127a61db409986551bb6489c2148be907c2114c51441338c521774095913702d503c602580bf1422029450e85290e9e00bc093837b0d0228f43bd896527a6171c32a87010c523e846368175074a25bc81f8296814b122402580bf1422565405f8a11005e049c51e85ef25222902025c55528f614940c18c01246e15cc4268471094202fc38c401f803e02fc50b401f803e25d419c8a49063a560a00fc02f0302257c4ba801f149214ac5a981d8803f587c4ba401b8006003c67f4015805e049c7e590d50402412a001c0a5247e03c41e284dd078a000caca947b005e049c432800d86da052a001c015017e006c006888b014a012c43b85ef078a03c40998003116e137447e96d70e4d006e05f83c501e2155c0528133078613743cd86cb2dae1c2c00d8c01292623f200ac00d002a392a00dc0f107860624601812f08c5005600680bf1116012c67788770ac623f2006c0f1078a029400195b3001a150420d400d803e00541bf83c508de003400d80a7000603c4ad98593078e049c0d8837b0312214a1e3c01507020f1200fc015078a03c4001855d078e0d242fc40158036168400a81f501e20f142ab96ac802b003400d83c5014e03c400f80150802193412888bd2be51006006801b014e049c200845923191006006801b078a029c0788c3d04a10f162008535078a1ef4006801b014e062492544018802166a1e2c0bf0b36432c32e83c500060f1c9be8535014a224c98488968b37) (q (ReplayFast.packedGroup 6 0x2cbc80b4199805e5c342fa40138026078408681db02ce006c0c0802f033214a421392bb08560e9494683eb0006010400e87f11e964c8a0ccc1db033204e40178503024d07860ed819902ce006c0098139030200bc09381e1005e049c8b28849251a455428141e18d6a14cc2db821919ea3e8c0ea84551f1d076e00d8139005e049c40d81db207e16da0edc1392ac2004c017881b0036049c81f8f650f190666009802f024e076c0cc94711fd106660cc821b2922449c3148f6483bf2e3468541db805e049c70b821f0432449ca2b8fe882cf006c0098139030200bc093810500fa059c1998339298a0a6430c8386834b077c0e48da480af015c7e74167802603e403b807d00e2044c082801b027206040178127076a5bf40b383a322ca2ca4a6285cf17aa0f043bb85592e66000c017819526ea1fc41c6835103b615443978c9282cf000c00d8139005e55549e9865715fa059c3138cdb2781059e009802f0272195c6d681132dfa060400d83b501f201f408281670b8e06941a683091156003a0d2c01b0026044cb7e8181076a03e403e8105027200bc0938dbd0e5e11ac1c68f2c82cf00bc09382ff184e11ac3978dbc80af17e410d821f1b31014e3f98c0b0097069402581df03c2347a025d2971f95004e009801b827209d2009c167067204e40178013207e00bc00d81670666004c40d81271b2a021c09c83392ac207d2009c01b02ce0ccc0178f270006006c0b3833300260ce409c802f024e1114043804b16d2015c03e923d0982014c37d8a210336140ca478f848df71bec7e88feb21151bee37d820d0436428a37dcfe5042a3eba02bc18100ad140e1b68a20888b006c0b38339066604e40c0802f024e359414c87d5181a045a14cc07d0a062882025c0030036059c1998013027200bc043804b183648f2025c02f0faa2bf4905401b805e006c0c0804a803700bc0b3833303b204e419c824b207e059c199802f03b2049c47f83390272362c3ea948f06da006a0f5c02f270505d6851908b043e37420b3c181077600bc5168298827339440b3844502720a7c0ba4167888a0a7c3db86fb100200bc09381390a82060464f880702ce314c44089d482cf060414f802f193e0a2c2a088610faa056c0b38077020e1aec90b886709be098c2ac81eb0f95201e01791ef0375200614f839f05311bee22281391001142e01786fa888b04e414f8181005e049c22281d882730a7c0c0802f024e04e428581390f6e0a7c0178809171a021c8e0880703e9202614f8495805e40240934139853e060419f8139077109c6001815b092904e63db802f16da0a7c0c0802f10125014793834905161504405916d000e023408e811709461aa40ad816710ba485c3d784df04c6156409c8270901700bc79385bd024d20261178087171a4704403cf2528392006017812703020a7c6b447b7853e060419c9239096e14ac9bd87b6801b0ae40064651a2c60942269c59f0b2200bc7bf865886cb2a4401780bf06c912ce125802f1a4a049a23dc47b14a6297c23e8a7281d72004075851d096503ae403929904ea0e2c121837f01d512ce00188070b8e20041bf801d0dba12cc31182ab0b5112ce0588275100e171c94c838b048654e432886270966134c0c490da89a71eb41bf80b109a61cfc26692db26a22ebc088936f0e5e3b82269d22b25a205ba259d53904ea02c494c838b04861eb41a288070b8e200425d84d32a82140427f84b302de48ac39f44059012101477848099d023a0c15e8e78900f4a6413a838b04863b4a401c0b1017e25fc4be8dc112f1200694c82750716090c1bf8ed30f5a1ff62e396528b37166c62c47efa26e2ee234cc1890d323d4a3f5c0bf0262248234cc1891ab1075e0eb81e319d519f662c8be3057a310a2cdcbe305ae32d226dcf5309b63c0a29acd6f0a6a166c16c82d7226e1a6433e8e908fcb0d8c3f2474198421d045be47e59ca6329a3f0cbe3168a083c61841eb805e049c0f5858b2a42098c44f81f91fe23f742638e9c8fa3387c4018e0c8f9741c475a84c720c11ef647082628ecb44dc76947359fe2080c70f4727875e00bc23181268e33385c7f4820320d51bee6b481268d3344dc15b8ead1d66002416b951b1d1d16b627784ff0e75164e2d68a9c89671574259859319291a565e38d6f0ede14d450182d91e4519f60fe8d568cef00bc32ac5e7024d194e00196090ca6168c3118d368a67195410085328cab3f5c1038da08b6f16dc7eb8da1043e3fb22dbc6550b6e440a32ac21b0ca9179e2f38f0304023caa32ac2191c3517e67f082191c210e8e33e8ab6851b0b347a84275805e09d41bf85f90352001c0d5858f051a29a409343918caa0e4485982cd21c10e4632a82d9057e430a146c39104eb09d42fc974106fe00bc1d683a31ba6438c1468ee5277e1f848978591058244dc862428d86fe00bc09382d9057e44bc8628f0b06860a3470d43a3805e0ebc1d683a304ea19dc5b58e048cef00bc093820b042e28e482046559dc63b1c1608ece84eb00bc1bf812707865d0413a802f06fe0deca198dd28c9b364483a820f1bb917e6ba085f906fe0f0c326802f06fe0deca19802f024e3fb485581f920de0cfc885464d8bf200bc1bf837b078650ccba08b548bf35d0432a864d0bf23f2c1cf8fda8bf319dc0178127040a08442de85f92081) (ReplayFast.packedGroup 6 0x5cac09340ef835a03bc01783030b9e2d64594837b024e51ec0278ebd040e3cac1d4905a835b00bc18185cf035a001c14d855522da327214dc37b005e0c0ca3c86f70dd645842e78b29009e03bc0d6800716b245b40178127285e0ea46c4821f1ef103be179837b005e0c0c2e781ad000e2d6459494790dee1bac8b093bf2b2a46241a7854f193a093c2ee85550c5e013c14d95610cf6394c0778cad13590a6e01783030b9e2ca41bd834f193a15540278b59049e06b400394790dee1bac8b0854f0bba18bc179812720f64624002854101860a6c349821308910a6e14d8e5306522392349c09d016e35221a7c02f06060dec2e781ad000e2d64093916d23190c0e181802f22ca0d3c2e581ad00863e640038b6706f6049c131916d0b710c0e0179165069e172c0d680431f322d9c1bd81270e9e098c349830307525272349c02f069e172c34946358c6a1cbc851463583f6085483445fb84c60c563958315042608547048e19098e359a2eec74f005e2e9a179c02f06f632bc17994570eed0bce01782f3005e32bc1bd80070eee45b4172802f195e1772181c3031586081c78f8e7d098e3ca22dcccc10bf6439c2dc81fd1d5e131c8264315862a087c6ae45fb8bf618d46ae4751a77e173c59481688e5f082481d472ba1ce16e410b8ed721e2131c8804715805e3c9c0ec46fb8baa3d6c77a82111e5d09a6317801e8007000c13446d380061b4a0c7c003031d031600180c48df3000c7b34669800619a236cc00310251a3e001868e8d93000c49344678006119a210c00308411ad600186c88d1b000c866468b8006512a344c0031a6d19560018ff48aff000c2bf464180061b62178c00305e118f60018fc080bf000c02f461b80063cca2fcc0032445179e0018af08b53000c395458380063542059c003016514a600195008a07000c93944b380063c7222ac00313b911160018750885b000c9a543ed80064a021eac0032af10f0600188be873f000c49a439b8006186a1c3c00324c10de6001953a86ef000cb1c43178006597214cc00324390a2e00194d683eb000c3f841ed80064d8a0f0c00319e1077600192a283b7000c90841c3800648f20ccc00323b50606001916682cf000c4b1413b800610b2029c00322990086001913e803f000c2d4401b8006008200accdf2c6608141bb401386e6052a007c01300a6007c00d80150666003caca802f024e0db491f8339136a26f4ba98a270d1a15a200fc01b002a0ce419980530026060401781271ca6007c4dd83730735007e0098053002a0ccc00d801f136e187c1e1401f8036014c009801506660c7401781270272007c1b6870b245e264c03e82751e8504e6017960d024d006e00a833300360ce409c970d0dfe098c01780530cae20ec30c80b10026049c09d801f12d20f0c0cc897282770db418b9265220104e600d801506660ce40298013005e049c4d6896f135e26c4367858280370054199802f024e003caca800c802b0054a3d8013003604e409d816700a6060474f89ad10aa4a220b3c053005e049c3c1800f001a1d24a4f893d161504ee009882b00a626b40c0852900fa070ca75899929ee127447b41399ca6006e00a818109ba003c017812706da3d7c1bd8015802a5c34131883b2e1a0604b59802f00a6195c05886892dfa043409c401582ce014c009802f024e005409d8e53135a1d8c4d84015805e014c32b90b5002a060428f8b5300a609d400d4015802a0504609419986e648d20b3c05323ce0e340b38181005e049c1da91e506fe141c99c871524920de20b3c181071a0ee209dce531365014e09d83390666014c145801303d904ee9b280530a820a2c00983ec80af0cfc19e8f0880a7014c14f813b00ae147c0c0802f12be286c0a08f110df206b202bc181005e049c7db852f00ae46ec5fe413b80a6060414f802f193e147c2a0813b17fa05a490b84df0b8e2ca401785c70cb218a432a413b80a6050401788490302049c79085e7053e0cfc344405383020a7c0178c9f0a3e15041998339079e014c09d921702ce2214a1484df0f36056c173853b0a7a0d8411981dc82cf0a7c0178127073e4de209dc0530a3e00bc19983cf0672150414f8127000e04fc09d916d18d904ee017812710ce137c1ea80410cb218a42c540538a3e00bc19983cf0672150414f812700a60f946ca8087015a46ec02084df2a6a07aa029c51f005e0ccc1e78181053e014c02bc02f024e3edc056852e80a70ccc1cf8541005e147c1e7829f0302049c09f90250b7a010426f92d31ef218fcadb801e80371a2400d8053021a0414b7e805682730a7c009802f024e04e4b6389b6827320ec009802f024e04e44c9863d013e347209cc02f024e0dccb174057853e004c01781271ca6397c4d84053853e004c0c0802f024e4994345401b8006006c14f8181005e049cb868c9b0a3e050492d807d022604147888505028e1be40108b2918121cbc02b401b80060604017895f003604140b48053027600843f8808709664c8a029c181020a05a40cc812f005e257c0098263028a19040a381710a561bfc74f88ab003e1fe44b7401b830200bc093895f0745004e017816700260ce40c0852b02d24ce402993a32e6d004e0c0802f00260ccc0b3805302d20bb48c48d208027059c00d8139002600046948c6f18e2149456795510c32))) (q (ReplayFast.packedGroup 6 0x8c411e837f067a1c1c7d847fb826a02fc4be44bd892e02fc421897888c3200c078415f88c2057a173c7fb0aa1057e60f8e8a81d703ac0af8159029e08c411e82e7185a424c7958bb71e7a12f412a8f1485cf03ac0ac838105ce090c46142cb81e20dfc165968c85cf547c17342cb97c20b2c65940eb81e20e0407547978f2e1f522aec55d2bb9205e40b8ec09197090c1e748c9827e0122461c45301e10b3e1678fbf11864322170d10f1fb60b8476e48c79b8a3c0a461c2e11d952306460891b092202aa460c48f091a2472241c4810906247245fc823017e480453348bd816202fc24044978162121605f897e8903120452f84851235120624b8481122d11ee05880bf08f50f3e17480f0870b2f345e795511f0d03c61bf80b1070a0f3c078426b817a09aa0d0c1a10a963c121e7c0b106fe0e141b1814b23ce28f4058838506fe587c4b7438586fe02fc1c283cf105b48fc50a43cf86fe0e1405f882d14320f3c45dc3632bf20e02416d70f070a0dfc05f913d141e14ac00e8363067a05f441688b385e20fb2416c38506fe105c05f8a170a3a0d8c1e18747891a18e477943cf896a285a1c2c00f1ca61d1c1c691e7005e0dfc00e83632e4609d48f28ca109e60e1441685c923b2137a1c2c4f306fe00bc1e783848e8f003c1bd837f0e8e244c90089108e8f00bc1b18746916338f472a80d11b9d21260b98848915b2d0c1098c2e915300fc01c811a914b354c12d8dae914716c41fd8a9c8a1b37846b582cd1c3d063eb09864a827304e4017818f06da0f0c1b980af1ca6137419988a30a19153e28e86f11139143691f8adc85a7027c017418f827205eeafc802e827302fc0c78a1302f629f41b8814b017e05ec53e84b5027105ee05f818f142604e43a7870d02f648fc53d837d14d6143495882d323a10df62ab884b0dd204bc407877882f702fc0c78a13027205ec1be8a7b02960c8c4c4437d8e4622920c7c0bf06fa29ec91f80bf031e0df453d813909ba497c53e437d817e1c8c2a7837d114b02ac076818e86fb44f41be41f783ee32ba3a8c1f70ea114d60fb85348ca307dc328488583ee2212329c1f70ca507660fb81d88da707dca3843cf83ee0f3a1fac1f707e9049e36981268ec307dc3b0411f823e049a451c1f71ef5228669e8126913b07dc788489b9b6e049a37cc6f9024d00be017812684df09bc093463183ee18c244bc1f7151522560fb9202912707dc793432d83ee0cb2447c1f716c1222e0fb91aa8c2f07dc30b488983ee2d62443c1f716d922060fb91de90ff07dc46c487b83ee30f213ec1f704f921de0fb930e864b0c94093416d83ee05b223ac475024d18f631e812680bf017c093487383ee45b2438c1f720a521be467812690db2ed4093486b83ee467a2fac1f70be9219e0fb8c1a90cb07dc752486383ee415242dc1f7153521660fb8afc90af07dc5c0485583ee51b2429c1f7116521460fb8f0a909307dc5c7484783ee3f62141c1f7050520fe0fb88ba8a5314a4093483d83ee598241dc1f72e3d20de0fb972e906707dc8d847db83ee1f6a416c1f710cd20ae0fb91ae85ff07dc17f482583ee2ca2410c1f725c1207e0fb8ac6903707dc40d481d83ee51e240cc1f726e52056b558126902707dc9ba481193ce049a405d57f024d20260fb951a900f07dcaab480183ee4f4a3fcc1f72aa90a2e14581268fe307dc81f47cb83ee2f923dbc1f71691135e26b81268f0707dc982476383ee458a3a6c1f728d51cbe0fb93208e5707dca6246f783ee515a37ac1f7277d1bce0fb91ba8d2707dc8e040218042049a323c647024d19660fb91388487090c0934245848a049a11cc239024d06c60fb81b0847b08f40934235846a049a123c247024d0906120812687030e04093422b8456049a11bc237024d08ee11d8126846308c4093422d845a049a114c229024d08861108126844b089409341f183e2049a111c223024d06ae0fb81aa835307dc0d442a183ee0a82151c1f705450a960fb82a48c8b1914093429d853a049a32bc1f70cad192e0fb8658815b07dc056425384a6049a126c24d024d0e2e3258126834f069c09342498492049a13dc1f70715028605081268147028c09341ef83de049a0c7c0af015609ec3ee818f13a61fa4b0f91bc831f05ec05780ab04f61f7405f85550bba02c43a7869314f6530c3bc877b0d9618dc0c74693a4fe0f0a13dc0af04f5063e1ca91cb2b922982076c5530a3202c442586e9268e3dfc34985850eee01143a69217031e03b2001c003024d1a4e0588ddb0de652a2197c32f2486049a2eec0bf14d505ee0bd80af004a02ac05797010a9f1f7413dc0bf240229fa0bdc0af01560094b8b87e8827302fc53f40b9872a0cac05c821524f902be0178127015600341e18139015e0264199818502fe05ec13980b704f502be007947b129102ae0558ad3237200bc093800f286224fa055d1b9005e049c04f817f06da0f0c0bd80af001e0ccc49f80ab04e602dc780827a815f02bc09791b9005e049c04f817a815f02bc8dc802f024e027c2a782751af617740778df11b96365c188821b04021bd47018c271b7117760178127076203bc6e5454fa3721126017800f015502be8dc802f024e0f0c1b680af02950d3e017812709be17ea181cc15060607ec0fc8bc8860730741008bc085e7085470a429b805e) (q (ReplayFast.packedGroup 6 0x295a0dcc0bf14b10696030801a82ff0dc44c2415182ae109a090cbbd182a31941028bc880f70dc452c406589162962028c0bf2bc60194144812102a201ec03282892bc602fc02880ff9246016e900892080a3019414485250aa610ccaf180bf02a21c6c02d849f0162026c05b817f150a01443728d4d1bea53a41b8833102822862028d5e3093e02fc02d806500a2054438d8289150a03fc25d85250ab6539c9fd8075191a261c71381b51a8905fe05b809b0e12497c933812f26061e2460185310cba0f2422584470c6e122c3598a5904da3a5a0a8c05b00ca01440908151017e127caf192e3100a29441c780b7013606e20a8c0bf093e578ca73899b02a2055c03a8a6d12a6389ca8491450d7e58f2090c0510a4a019402d80bf098604840bf94e72736266c602816127f601d42c68983037e247c99d8e27013602dc6a181a51a9d05fe090806500b602fc24f95e3032a05fc5418a5b25e623c429c8a19254241744e2930b03b505fe090829700ca0a2402d80bf093e1d140bf891f122a4bcc3f5853912064174386878a82ff048414b806500b61d1405f849f032a026c037943124ce05fc217813525420ac452b8a0b03e2076c4e242b189160f2c22691ca852f019414480bf093e578c54089211336026c05b8a59071e06e62458e671d4e3802090c4c300a21494032828900b602fc2888121124249fc50b9267025e0a5c26486cb03722964392898483731494a738c0502c206e214bc3c9180a39d2090c52500ca016c05f95e30d9a144438d84c92c0a0f2460286b481ff248c05b815102920e3ca738e270dca399a028c065051202fcaf18b5f00a2248c2368920810714140a48e2708d1014624f865b00ca0a2405f95e30106014403dca7124be29ba028c083093e14942b9853900ca0a2402d80bf00f6026c93f8937142e014452c407b8106127c29285730a722d7c03280bf2bc603fa028c2b129ce01ec98f8051052d03fe36685110136483449b812f0d6a532c713931e8107127c29285730a72196c5af80650512016c05f88df14da026cb06893714ae07bca739567263d019602d849f016200bc409972325c6218c27883ef07ce4c44713846b0c5e1d8c00383d900ca1a8471f4065ae461aec32585cb2011016e24f805b005e204c43184f1030a5c8202dc49f00b61a9404180d9011a14e4175405b8512127caf180b100b603fc032808d29d2228465188da80cb127c471828900b603fc05881211142001c12993f9093e23a432e83e7008211d405f95e309261d5c3c38a5b14e2261c05b83cb00ca33423c3c0bf00b602c414480ff024211d41f388e90cba127c450800704a64fe4020878709251d5e3c389228d6b1ad452b46e5809a122c35ad25f14b5124e52c8e75124226142498d2c8243127caf18ca3010503fe37287a480b70a2405f849f2bc602c4b1d805b10261edc43183ef07ce45ac4298e2708d601a46518921048e18fc1b990f080b7016c2e2849f032a03fc01c969502421ad48a3907e8d6b45142dd8a3481ff1714b1d8289017e127caf180691246248407f812108db497c48f4121893e065429180830c5e195207fc92122ee240cacf8995122a04c4402406980d234d407f812080b7127c04680c300b64c2ca749567045a17140ca969308da1ad413486b68d6b17142cc875719c6148c35a446d8a420ddc23694d091b7236c175412182423332474c49f0105238e23488db8a720366292857080d3036403444e791b6139c1098ab891b7139c79782191ddd1e9605897231b291b9631485bf0c95195619b865488db1b943d2408388da11ac278938680b3020c02c801a81ff03fc71e8d3491b3378415f8d6a91ab370c0ff8e1a91a736247bc82171e7903fe71e80fe84d317641344695821e040c34a48cf919e215a468c45d0c5921261a488488eeb1dd4467c5570be9232e7ab8d7f04323bea272c0f1005e187c2b384e51252260a459c0bf130a48044c347c9a1ae1f2407848b1986e312415e8bcc90c35b943ce816e902f043c081824c900703ac1bf801d0516006c12680fd01291ebea018d272dd51e5e5cb8ba3057a2e82399c1ef003518f66ac8f52892f125c05f8985096a261a1ffc52b0e6d03ae40180ea871705844634247900a0f2c48a416782ce59aa121c38f2269075e0eb8860847b2ee407840eba53203aa0ebc15b0fa90476402848f08f22a9a088c7ad01e103ae017837f048603ac078833b0f5903ae075811d0d52205c6168243047a02c401788cb031214ac08884a90f2e12f2071c0e301b234d4090c0db01aa32f206cc0d91161038e5f580699caa038c034411d848603c4058802f023a0624174411d902e30b4075838b0c8a07141218247047a0dfc00e802f03ae0cec31e87310e661ae4574811d0242046c3ea8153097a59d41ba8a8717ea22cc588411d95d205540b0807d023a12f48ba87af0a11075e0eb807d1762270c25e41d781e23f9c08d933d1776075c24b84bd017e420c4c2861f1305075e1ff81d713d1233607880b10312101240bc24304b30b3c078423181e21dbc16740eb81d608c4121823d01e2200c40b88cf119a3ad412c825504ae3b9c75494511c51233e078823d048603ac40b82311f46096412a82571fde3e3ca288e46919b03c411e824301d6205c11882c9208a096412a8257218e402ca288e5a9007) (ReplayFast.packedGroup 6 0x1dca256cefb1eda086c7ab41a589f613dc26081a488eb11d4104821b1f3511d683282011fc1106e077819c83d720c40f543d98b96010c565435b8af215dc2799610850b1e543c984f30c4107ae6a38d430402352a016c185016200b41dd829f005e5c8c0f582852e621aac1d1428583d60614058802d07760a143559730850b0614058802d077607ac14f802f2e464cbc38d973129aa1714438973283d70614058802d07760a7c0179723265e4cc438d81eb01de0a1420d973283d70614058802d07760a7c017972326621c6c1ad841b0b6d00b6007802d030a4cc40f5932f01620f6423a84ad03d6493a256c02f2e46098c38d84ad2bfe027c705833322bd12b6366837309590f660c2807f01620614998932f07b207ac1d2802f2e46098c299883f19a63b52299c185005e5c8c05883a287b300bc3d483d72b7e0f642c7844b000e0972016c02f019e5c8c0c2933104c607ac99780b10a4a4d74199853d00261b4401684751b3e20fc37b8314805b004cb90802f019e5c8c99780b1074a00b476485bb0c6100b606780c906da00b20f5c18526620ad438d802f01620d6ca98841b089607ac1d1444b805e0944125829f2e45106e442951286b700bc05892370e0a5c8c1ad83f5883611b21add1e3186a15543198c9d02661d9c0488df885d700bc28c855307e90ad60fb802e850b173c4ca953110e1089e1048e1a836714cc6e14055801e0a92009c0f1089600bc02a80130dee06a40d586d3000e163c35f97328027112c017878b019e5c8c078844b005e01543c58013265e06cc1d1801300aa01fa0d9c0cf01e211b41298133011a3b2432f41338c521afa03fc52511310156225818500270a1403f844b005e1e2c06780f106b60d5c383857d0baa1b1c1ae854d02ee004c0db86ad0d420bac0d98f14802701fc078835b06ae1754363835d02ee150c3c5844b0d8a479436182b50b3200bc2be87072c8a5094067801d07621de4b4281330f1a004c3f986ad0d42089c3ae816323ba559c51a80548bab1754225802f01e201fc1ad83570afa411c3a787590cee192c1284677889603c403f835b06ae0adc0048017005e1e2c0678b0c8bab112c01780f100fe0d6c1ab878b019e164415b801700122c3422585910baa0ec403f835b01e2411c3a7875506ae00bc2be942504a2104ca1485c9044e004a2eac0f100fe0d6c1ab82b7089600bc2be878b019e211c0ce457d835206ac0048e3086b7112c03f802f01e20ea41ad86f70da65cca1adc44b075201fc33b428581e201fc2258099005d089e3cd875c81330764636407f813201fc2258227067200bc3c580cf01e20a141ad8f65229e43bc2cf8009007a0adc92c942f0afa207a1adc44b005e089c1428893076201fc07883a2850b01fc2258227005e03c4142882103ee1b4cb9d879e850b01fc078876304a502663c5844b005e0264142807f044e03c41d383a521221c542ea40998896089c19c813280ff112c11383390f1601fc4b789730a2a59ba03fc44b005e221c225802f044e1bdc04c8161076201fa04ccb8d01323622113c44b005e03c43d28887112620bc431862910e6520400b817706b604cc113878a826704cc4b7486388961d8c017889301e216da417c44b0f4a0ea43b1844b005e1e944498887102603c41d19481105b112c017878b01e21ab435086ab08d6074c4658f7112dd1d8e225802f0ec61e2a40fc75d00251e96225802f11261e923cfc02f062a1e7c1a747eb90e6001c76847a5889600bc3c580cf2e46112c01780f120111d76729844a86b71aac350801d2702104c96d94030bf20d6c2f5813a8adf42442b78dd68133112c01780990f15112e05f844b142259e43c5444b8eba1e2c06780bf01e21e9450695e3093e014422592f28f4b02fc3c587a5094a48cc9718a17141e12e41ca47a58f1602ec05f839914151d7605f878b0eba283405d84790136371c074475d817e1d7450895e314322854144925f142d1d7605f8a150a2a59bc3c54395872a0cac3ae84308f171e2c05a80bf0f4a1fac50c8a11105a02fc83e93a114191fae05f87a50fd628443d2878b017e3c3c63d8a148fd702fc3d280f1003a12d450b913d141e39fc41647a5801e1e2a009c013147d1e2e3c58911017e240c3d2947b12151e963c58911017e240c078801d1d1239fc729478b817e240c01780f12e460dccb5347899ebe3de410d8f028f0f021c12e4763819e5c8a233cf050a9619bc251937d118a20bc2334757a6824abc1558671033106ce0d98c968b4700fc2d14751911e08823a5c02911451c960fb87508c7718ec12843f587ea1d82322d70d2e2d143e3ad850e84fb09f40174193801e5c5a02cc19300b109a60ca8268864b191419240a580e202921cec55707391b965e3824c8d7f097401746b59b5600720cbc1970d86007a345c749239a26441f6933f0e224ab22f0c3ab234502ce00e80b28b470ae44e5446788ce1a2a2b9c6a521f513c62f090d2892736ac40f4475ab7e4cec9a9825288db4634124444d819211e473744478a4602c498886eb0f7e111c3bb97230d5a0aea225c38f2849111e29180b10b0a1ddc93d874b0a05094e6ca8252886702dc05e892e87df14ec8ad43e58b2a06442d1864b07c90cc605f8a4e8563305415881fb04123092158cc1d03fe319214bc0bf06e60db450b4205817e))))) (q (q (q (ReplayFast.packedGroup 6 0x6442a38537048a08ac0d3877d051e303c60a825716e101ce039828a851f00bc25d84f709da10a421282dd01f6201408580bf175a1d7c53740fb81f60a3c1498a6a81f725f414a89a4810301d41bf819109ee13b40408429084a03ec169836b16420d447e286a912aa404459e436b886600ac21c42d389da13dc04084290b8a109403a837f0d5e0b4c6438b4118d6110c1b58ca485a703ec25d807506fe098c27684f70102109421486af05720fcc20d82d30b8a54b411c836b0eb61fc45c1841318b9106e5898b3306a254b411c875b0fe2104e38d803086a312ec29b82630a8e1df459d82df058f02fc53740fb89da13dc04084290b8a109403a83510e821abc16380fb00ea13b427b80810852171421283510e821abc1bf900706d6074c01782d2858f0d443a0837f200e2d041b582c70b5d0dae6138239040e30521a8c26d082600ac5a041cb845a0d7a040c07506d636b4219804706fe15242a384bb017e0d44209841b010208b44be835f05ca072c590843982f22df20e5c02b164e07940e58b37167e2c72219c37f0b85106e03a837f0a6e151c3bc44138e8200ac07d436b80ea0dfc2a384bb0a6e1df40e9802f017e0d441b582df14de03ec2a3853706fe1df425d80bf14de00ac3a0809b031a044c490436b88722cea16fc2df0886321c3af8c5c85bf2cac3af8b40858f321c2218b4083a7151c29b877d09760d440e982630101074e80385af043e03ee58984c71665020625d80bf013e29bc1b98b2a80eb0b7c01c81a9032203ec16f803909ee13b4b4a8423058e08a4058802f0a92151426080750036025404081d286ab32ac39f42c785be00e4a9f80fb058e0b7c01c81910982093c03a873286a32e442e98b4083a703ac0e942df86a200bc16f435189da13dc40d842885bf3fe427d860105be0d4411685490a8e12fc26082b706bd0d4627684f708520b7c16380fb049e12fc2e281270c0e0cea16fc4ed09ee10a47fc80fb01e2206c07583331f92591416f830908860cb2199c4fb0c010cb65898b41059a2c92184cb8b194a0b3461d42df990e2e1c1668c3885bb1a8c3028af2858f03ec27b84ed058e10a421286af103600bc11c82d383a6045415442c7807224642a380fb0a921cac11081910a8a130403a801b012a0b1c5a786f8858f03ec6d681d3962a2eb42218ba881f713dc2768fa901f6326411b872b085103ee07d86d3005d03ee01f84f709da03ecb4e41ad8ef659ca07dc4f709da5a5421181072e460904b1d8c150322303c9dc957b01f64ee4120957b0a8e14dc3be81b3007e12ec27c84ed21a206b207dc5470a6e1df425d8b7d183a3094b88874101f506ce12b8b6e835b02fca6d40fb98560b7c51b408b83a61992023c2d301f6112401781b3058e011c35086230c960dec8c64047808e112404583ad1bde06b401781b301160dfc0d8800906f622143e780f108920adc46c408b805e112407d918d005e112407d81ad058e011c1d783b107520a7c0d980ef0c962b2c002800705ba189c35586ad06ae26a4658968901165a1c2198d5285bb3e749c042c7805e09d407d804708920b1c1d4918c858f112470241ad81f6011c224802f035a112407d820d8b1600ba0d9c5cb01f61124017858b005e172c07d8047089206b61d781b281f718a40238449005e06b41d6837b10ba0ebc32585cb01f506b61068629005e172c0d6864a841b011c224802f041a0ea404f8e04841b112424a41d39642083458c40fba01203c41a18bb880ff001c43940558c6203ec09488ab0025011e0238629005e015432585c70b9601fc078834308a501fe0238629005e015432585cb0892139c0238629005e015432585c70b7e172c32b8885089209b414f86a129021ab4409887308d6005c048807f0a760b1c01781d303390b1e2f0841283a700bcb988d8929560daa03fc07f008e00bc02a86290c9617242e3879a833b027c2dc407f808e00bc02a865700fe18a43258449005e21cc1968813290209b42e485c70b7e172c0ce841305ba20b40e997310a1d06761318017000e00bc1b585430666051203fc0470c5200bc02a864b0cae112403f85cb06110156023819d04ea2554224802f00aa12520cec19d06660b1a184c4e7005d0b1e02386290d7e024c048837b000e1924368801306120d44163835517bd0d4618480470c521afc003826316223d3c4704309808e18a435f8093012206741bd80070c921b4400b8449005e1d9c16390090eda1d9c1d293f10d8617849a442c7832a112401784d32102140c27f84fd16461a8435588870bd506761bd80470c521afc0488093089200bc1da81ad069a0d44163801315ee0c243b6809f162a1542023c0470a16112420d802e808f00bc2858449033a00bc2e58acb0892142c0178885008e0eec2a086cd089200bc14f94e9013e51ca2dcc4331a81011e2e586d1008e010c38283ef0b720becb4147058b961b4400482e5056d16e61f78357074a16e2368cacb005d142e28586d108921c9a285c6d10892142a368c37f0dee00ba2a0c62308921b34350802f0a16172c32585412e5516e6236802f287e011c02185b904c51b3601782750cae1124077947c8a1f26bc28789ba8d8f05046484677ae4600ba318c3110fc6004a310d733005d17565d48b75098e2eca2a6cc570156124447245439df20864561453381de) (q (ReplayFast.packedGroup 6 0x1c8c0ca81910016165438893e707b6050c128887d0c7212241e5810d2225072e05f8890836700742ce8711066a2ad20a8cb5d16ae0b0c5a540e39ac20d9c56b4065a3ce06cc07180652bc61c4429180b1016a072c064811f03a612945bb860f09961fd40a841d3900a357c35883cb1cc506ce2b5801d0c8206ca0e5c0b101c615acaf180b50192019408f8e25002604d4402411f817e2b5a071c56b23ce02fc0328523003a004c3458371182d019605f80650eb6033c07196bb016219ac33381d303961a940f0819507ca047a0e5c5230162343c0e5934283a7199c33587110a4602c434e86a1233a192c687811f0dbe14a2071c0650eb6074c06795e30e22148c058855f00261d54b5d80c90cd6199c0f2869d0d421a7c8ce8d0f26864bcc9769673032e14f40ac8161124a16041af9445106a038a0f2c0cf2bc6479c56b80c900ca1d6c38881d30a4606cc6af81e5045658ec7368d53088639ca115c0650eb6079406780132e1e02c41158253010e0d34899924084575aec33595e3002600740e987110a4602c42af966d07aa343c9a18aa12806056492041e5ad7619ac00e81d3019e578c38885230162157c0f2825104965114b3683d50d4e0fc49a192f30a6e24920f2d6bb0eaa00740e981b30162078c12783d50d4e343c979965522b5078eabd89f71a1d01960e995e30e22148c0f1801d0eaa1a2c8f38065155a29920f1c0cf0a4602c4223833703c24d0c0c8819511221b5c22541d38e222ddc4ae853b267e19ac33384cb099e183c25280b1066e05640b08013084e45dc2e681972481072e17d81db0032002c0ca83c483671c442a985f702862dcc00e82f0835b18fc881418d81e20d8c05f9201031a05ec49091d1116a20120bdc36302f506360c69201035a0dec91f894c835b063405f81a7a47e247a0d2c0bf123d06363c0841481f7148c058802f0762094c15a87a9107e0d3a054d37f094a0ec490340618c5e1aca02cc02b01f601640828ec90151016607d803f00b240d47ff82ed00c103ee07d802b09761eac4ec40fb81f601646d6903480e715242a2807281f70f6411c4073812a0692030c237007e06442a48547098213dc27d8c2906be01cc8b880870b1e006c412882b00c1016602c8bdb046e1b4c172803f1596163c039c5490a8e3d941af405980e601d402c80f1046a5d54b9d818d01f603c425f84c1056e0cb20c6c4bf09820adc18440fb80b201cc11a81a9000e528c2c7820b04ba305202cc07300ea12ec26080db0f0a016206dc5470a6e173c0d6405980e601d425f84c1056e016203ac6f7047101ce2a4854706fe0be417282fb00b220d41af40598a9212ec01587ab0a8e074c039402b855e15242a3807506fe00ac176805901f6069c06d8c210886063459040db81b6069c03a805900560bb4182837f0a92151c16f818d84560d7a06dc07506fe00ac17c82ed00b206cc0d381cb005e036c115902081b706341c980db18b9063631b898503ca078c1168b3318fe2c0420f818c845b10f42218b35166e107c57341cb9896388c60a822b08862c9a0d9c5470a9201d401582ed06fe0164182853703961df20d3c07500560bb41bf85490a8e0d7c03a805900560bb417c822d18a230ec5fb84f709da302c5d8842881f701d402c802b05da0dfc2a4854700e708841af405980ea00ac176830505f213dc27680fb048a10a46d6807506fe069c02c821f07b9016603a80fb00e60dfc63281b300b245c460a42458b8a124a0d9c07500560be462882ed17ee30ea0d3c07500560dfc07d807305da0be45958b25164e016460a917106262c7207dc073005601d41bf83d901f62cac59d8215164103ee07d8589183903ee109821f184901ce03a837f09ee13b407d81a7056258ec03981070fae10a20d3c4f709da32642148423020e5c8a07dc3d9005501661048207167500ae03a805905f613ec300807500b20bbc1bf85490a8e00ac0e580590b9e2092015c0590b9e209401580fb182a08844228c21184a110c59040fb80ea0dfc02c82ef1c45036e2218b2a805701d402c82ef06fe15242a3835f01b601d4015826d00b20bec2e78845164e10cc07d8b3b104a08b207dcb3301f610f459a40fb842a00bc20f8b370d2207948de84a9094a062458a40db80ea016417d833281031aa44aa40598102211403a837f09f6016481082e50c01016606d80590102211460a8c2b0322303c0d940db810213dc2768c99046e1b5421440598102211403a837f00b21d0406d8b670561036e017837f183a151c25d8537048a1df4612875f058d01660408845182a00fc03a837f0322151c27b853709da036c62e81fb005e09140d3877d19021d7c147829304ae2d8c6078425098213dc2768c0f00b210a45808bf305ba0a5206dc08100ea0dfc148900701b601cc0858ba480e7064426084f709da109421187b700e5036e03a837f032212ec27b84ed100a03ec2128c5f181e036c5ae40fb897620144228273182a01d41bf8191097613dc276802f048a069c07d825705ba2d746078428852302044228c15007e01d41bf81910a8e14dc0fd802f048a069c147877d0b5e131c3af82930522303c30e4291898213dc2768429084a2bb416e829101ae2d1c02c8b79052b0734acb898485233184490829112910a4e26084f709da01cc212810b0ba90a3e040807506fe) (ReplayFast.packedGroup 6 0x4bc409a890281db1ffc076800c80b74e3c491400d8ac203fc26e8903001a27cc2a98525123e248c06c805b2d9e09da13fc489016258141e589210aaa47fc298874329dd09de238891d0e522452139c70b2c36237202dd38f123a48cc02d412f8136499c0978a9284af468412b848711c909a601f872e84af2a244c642499c8203546c442479fc60864709422d80aa33b4009422ba1c6087c6f7420b866e13320f2c60f077d078e29c938483a7222404388770c6107062958654836f001c56541b3863e0c84191898283473fa47c781d519e90636286820b225e061e86282cd1dc9050e8228eb5059a41c208fc18d1245023600e85f907fd019e1fd87e70f4202747664065805e019404683a507620a1408f86a700ce0434152406780ca00bc04683b1074a0a1402380b10286019c317973282870194017808d07620e94142811f0d4e0a92033c06500ce00bc08f808d07620e94142829f09420f1c43880470162019404683b10c41047e032808d07620e941ad408d80ca00bc03382eb107e4cec15a8047016211242fd4067808e02c4033844904a5019e0238065005e02c41d283b1050a019c12891e509e61c5c2bc86a716621284152406780ce0192034c0870159019e023802f01620ec487781b680cb0e341434053840e3caa012d12f0e3a449a00cc10d2e45000e8f3800280173e7c38140038006014c03282a88007014c00c800b00ca148c05880030042019c29d853d0aa6473499f80250dbe1bbc0f6806904a6092c043834d22660cdc18340698e22595417d873f22f20d7a012c0670a764cfc2a98537000600848f380530032019438885230162157c278811f267604c440e957b10da2cc4046959f00d200945ad4131ad2a0d52034c0690ada197a012c0bf004a240c123863906e243c2046c465011a20e208fc0030042019c29d933f0aa6148c27891cd23ce014c00c80650162094c12580872a524fe48999445069a2cc4acf81bf023e17048c1411f8faa047c9208974823f02fc4bc8967026225f2033c0030a4602c42b8811f00ce094c12580872d7623440d94067ad76148c38880670e7e047c2b891510286054c2ae41518abe05420a1c5230e22019c39f801905f6000c058806500a6008408f8143049e173c2af8f9f0e0605463aa8326828718cc0d94067828600642e7800b0e62148c2b880030042019438880b1061a207443785990d122ad48bc8067228d050e00c87310016173c36f80b10a46000c2b8830502862fc400f41438b2e1d4c344841d04d2093c01f83c102dd047e00c800b00ca02c483c811f0b0e050c0158d7c823f000c00c87110a4602c439f811f01b70bec06d411f985e148c02987110e7e479c032811f05c609dc13f8280823f05848a8402181622be2001c11f0042148c03281510ae2014c25893e70e9202c40c3800b00321b6c388919d000627840e080ed2a5210a48a8934102c20aaa08fc5230e22467400c800b00ca4f9c36d85828043148c0a88065023e02c40c38021034609220d9c7b52e1d068e2af93e723c24b32010c75502a2008429187110e7e019499f89e11f710546032853b072e4cfa010c52300ca02c4010839d27cd008629185710032061c029800b00ca4f9c655873126821b6c010933b0962178c214411f8a461c448ce80530016019429b84bf20f215c40f6811f005612c208fd0790a46006400581a3055612fc388919d03da17947e281870c6e0194058824927ce00643758547239a0d34029853722a203248f380b102c21f54201811f02a1061e2918711233a01943298a972681022e0458665042608645e0405391ce589429180652e024f9c0c3801900161c44058940d0a7a59ac7cf83c70e060cdc39f82ab04d2092cb2a8052830f148c032818727ce47e408a94c2830f02c457c801900ca1c4429180b103664b8c9768571030e043c07e81090a7214ec29e933f03a64bfc7cf83c70e06078c39f826904a259541af41e381621cc417d93df04a20a8c1f4812683a706cc97681090e224b8c2918d5f1c7d06ce03287110a4602c40868115094e12848a8853b267e3e7c1e381b30e7e0aac13492bf04a106ce250811522a214ec99f9331003201947cf83c7066e1c0a00cc0650a46343c00c81d30a764cfc4f081b30af24f6c56441b383a614ec99f81b3239a343c4f0855301620064291806518464f9c38881150212078c30685e704a24cec71f41e3a57a38fa0e9c1b30032148c7ef915083671c44b3580b11a1e1f7c00c852300ca308c9f381b30496093c6be81e3109a0b941f741b39a1e019400c862f0bb2589433c41438c5e188c1254019828600643ef8d0f00ca02c419b83390eaa4cfc8c1843b1afa1644129824b0d2622842d180bf120627fc1e141438fbe01940a1853b23e245420a1d195239900663ef8d0f0016019430684b3232a1c440328d0f0c1a181c005831709661a242f387df0a46308c9f380b10496093c0f1801905ca0fbc8a8401980ca343c00583170fbe183425983a70552181c344852318464f9c38880b10bce092c19b81e28017019429180b10322065400e801902864f9c128824b001604249ed41438dd6308a00cc01d032a0644032852301622aa400c93e70495006600e8aa900ca148c0588143001706540c8800b00324f9c1e241438162148c032801d155206cc05f88750396))) (q (ReplayFast.packedGroup 6 0x3c43b2837f005e1ce440d823c811b033404680d308de03c2066c08d01a60962046c08d07fe1ce4477818c811b023419e970f06fe591413d80eb0a56061c09c818d226e16442cc859f0e1e185439d8159029e270433c80cd176e10320c6c0f101a606f20c3c08d04f6061c14e824301a60632121c37f0e0e023419e970f01a614ac89b870f0e7605640ad9293092d063607880b10312231a0c3c343067a44d2069c37f22ee034c067808d04f62f6c07580ff8162062492a40d3811a034c1bf9645068e0d1413d823522ee03ac29580b101fe061c39c83ff2e8e1acc35d84ff11de005c46882e6830f0cf413d8229046a44d207fc08d01a60cf4b87827b046a08a409c9135011a034c19e970f023e09ec0758bdb06fe45dc11a822912b614ac39c83ff2e8e050c0c3871311de2ebc00884df037e03fc0b08afb031903fe075812319761182069c08d04f608a411a837f22ee2f6c07580d301fe0c0439c83ff02b2056c389871102724b0c08f811722fa256c0a181870246063670d86911c2d061e837869120d5050e88c8691222d048e2218255205503fe046827b04520dfc8bb8bdb01d603c40a1850d01fe061ca0d84430f723b7c09190c0830f061c07840ff81d644bc221911c81a7023413d8229046a0dfc295801d07da090c046827b01d642c41bf83ff0e72007429583ed22ee2f6c07880ff0a1a034c0b08b0881a7023413d82350a560dfc00e83ed0e720ffc85880ff22ee137c07586b30cba1aec5ed80b123e6063408f84af2882034a0c6c4a3117e481415b40ff84f608d407586b306fe2f6caaf804302b2056c2c7969f031a03fc08f418d8d7602c406784af2882197a07fd57d0cfd02361bf808d070215f44498bdb01e20dfc37b973b05210236046837b01e20dfc3a78381059603fc0cd8be3031a0cf419f82cf0546233c2c5418d81e20e0407f819b1fb503fe3a7837b01e20d8c05f91d106fa25f2046c37f003a14ac93d838101fe190c3248503011a26ac4198343067a517a07fc37f003a1f1c1c0818d01e203fc2fa82cf037b0cf417040ff87020634295927b01fe0dec07880150b7a0d0c15082cf1b0a06f425e81592d2d0636078837f17b60e0437b857d2e7606344498142856f02fc078836323a2294207fc52b06fe03c4b42873923aa1c3c07f83010fdd03fe1bd80f106fe4d440b79695077a0d0c15b83810d2a005c07f82a10a6a0b1a184c293005d0c1e0ab863c860b254c99d85fb005d0bee1098cc285f3085410f8cbc85d72c545ce821317490b8e176898e85bf084c5cf42bf807220220b3c16705be3a2c15f8f4685bf0b0416c8e8085a72e645d58b9719522c5a147c5b1051d0b361bf86d28533120c24080aa851b03c45f485db097905de5eb81ff1781059e79f828d1d05057612e887b1e9d02a6054932e8127042409b405d82ee44ec2a88093002900ce1c082df01e20dfc0b38033177204a402e8fc7028a00dc0ae87d30fe50176058802f01e200cc5dc83430b360b7c075837f226e01743628129003a0a64169824c853316642c8829d0c250576017849680bb062426d403385be0dfc2e091b72ce61bfc98e8be722e61bf426880f10cfa130c67182df005e03c41bf83f30366017401987f308220572019cfcb006643620b3c2df06fe0074078855f0eaa278417182cd177217048db86ff2a6a2f9c8a086fd09aa134406281671f3e0d04a8483e70532053422e8424859b0b7c1bf875505c603ac017801d05d61704b39953517ce328437e8167067e0d0435282cd04990bae16f8755047a0b8e1bf8129067a531c3c842df81e23b4c2e080eb06fe04448b98771102906c601f85c50361047e05f811e855f0abc07842dd8a5e3edc43b4091a276024412642cd86fe1bfc3aa855f04f6007474282cd05a70a2cae38ce2859b0dfc37f851f119a13543e642c79baa306215ac2a1021238d2158d4f707ce127400e84f5014a006a157c0bf01d90a7e0588a7509ca237a14ac391052a085c14f877e841f083c7f34295852a2032155c0bf14d90aa600983c2835338ec1548217042607f4881906f01e220dc89781a900860d0c0c341a9842e084c881837f03510aa671d88d51c3608546ff883701e25cfc1a1850c825f11e4097420f8b56083c1088deb057a193214fc29f05b20afc83b429f9d7e0b0475b4295852a377c15f8dec852b0b641668dd8852709d413d4291831a050a147c3fb0bae019c2fe428787f6447a048c09122b10a167818f6b2bae33a43dd8f7485031d3c13fc33f0686212213bc3372dfe1edc188427383220654125417d8e6a41c207fc50709e6225443b816e81db03b44908371034e246c0c487990c3e201448f817d01fe147448d89210e8e24720d3c05b000609cc48f40ff80b61d5478296bb15ae032446e8ae9217103b607682b92d9e03fc40288bb0aae247c02d87490ffe115448e87790d96069c28b8515122a246cad5959a834f4adc48f40ff81da49fc48f40ed80b6000c48d8417100a04d426c405b801a246c0d3800d1236016c4028923023e1ffc9008569124239fc460405b801a44f448d400d81fe047c3ff805b100a003473f80ec80b7016c140891704ee245491994eb123909de13b805b8972248c48f8511115e016c48a83e3122e0a2413f891c80b748cc02d891c85030a2407688050aaa56ac48a827793a6) (q (ReplayFast.packedGroup 6 0xdfc005833d2e1e500c0a380092c8a349c29580b103121ebc0b5872d0b76270400b8139176e22f401b8f6e802f0dfc00587070d0209ec075808d06fe002ca0180092a2a005c1a1807304760122039c0b1031209ec046837f0016500c00495150e360b4c046837f001602c40c487af0e5a500c0a396450a56349c0b585bb04f603ac20580fe8093029c126402386f61dbc1bf940307020d0c15088470dc9002e1bf808d0092173c0d580eb22ee2f6c011800b067203fa038c0b10311012694c83cf00160ce40588023031100de931900c80470dfc01b808d00161cc419c807100922f6c8bb85cf03565d54a4b8229000a06ec01188b3120a01cc047825501d6048c80f408f81d6256a039c0eb011e256c0e781cd1a15008e0469497000a06ec011837f0b9e06ac075967304525d548bb8bdb019e1cc4396855f2cd6015c49280731152117c2c083f312b622940488123088641ba048d117203e050c88c85931a61023e67b8ff703ce3fca039d66b08ca2fd202bd66b022e55f45fa404980160ce494c8057006e002c19c827b00e20dfc00e9299011a1cc439680f101620d8c2af970f2cd60d0432e812d01220a2c03980490b9a59cc0478485017e4744174828d12fa24941e88580811f023400580710a561cc478c808e812314ac78c833904f602343988149014a05ac04887d5053a03f408a94d308f61af2048c37f0abe02343968339003a03c40588363090a02fc8e8915312fa25ec27182f12b8e11ea039d29906fe5c3c1a0812d067e002c2958f19006e0ce413d80eb00e20074046873101620a2c372829d00e62d3c2168101251a023cb74848508f615a2039c03700160ce413d80eb06fe5c3c19f9299068204b400e828b0dca0a7400d852b1e320234396966b0abe01c439880b100e602548c584350c56054c08c8471011e15a4242408f81e2203c0d182c919f501c6295837f003a4a6401b808d00161cb419c879d00ee01c40aa81f5025a09c413d80eb051607bc372829d01f202548c585450a7e152c21a83610c561e3c1c7403786fe007404680371322002c37483390a5603c41c0881d011e1fec407408f81e2066c1c781b5070900de046876f0dd2002c19c837f006e0e0440e80571e9e1bcc069405781e20e3cadb4037811a1b6c373800b06720dfc00e855f26824b342c187690ede1dc41bf8341067e0e0440e82a30dca3e4c01b8551227618b201bc6e501e230546148abf059205da005c08d0a560dfc00e80f1006e003c066855f0e2252642e084b30eaa59ac1a0833f13c2002c37487710ede1d5c1c0899125d2207415184c10dca515402b400b806e0334388949906fe007404685c109660d04b3587550abe003c058827b2ce603ac0058467053a0bc43338559011e15442b98091086d002e01b80cd001e09ec075808d0e2252642e0837f0eaa278429580b10c2a48ac0058bdb22ee2184baa8505084a11c44ad8569163d002e0668711293202342e080370eaa27849158615001e09ec075837f003a12cc19f83412cd6157c00586e50146044408f884f151e19e2005c0cd0e22526404685c1006e1d544f0922b0c2a003c13d823b024a002c1e888c8801700dc0928009019a1c44a4c875513c202342e0861506fe0edcb35852b01e2002c15887ac824b03343889499011a170401b875513c248ac30a800f04f60dfc00e84b3068259ac2af8111023e2a3c005411f819a1c44a4c875513c20dfc00e808d0b8212cc19f83412cd6157c01b8e850302571c29c8802822302341bf801d016217fc0b481250c9e06040a240cd806e003c1db80cd023e044429d853d0f85047e1c0800f0452088c4e188b2822303341c08037001e0234295837f0222173cbaa81c7071e44d409e4111a5320442066c037001e023429580f106fe207413d86e90ee21dbc08f80cd027e17d415a8f08827f0dfc00e822f050207cc27d84c11852070c0b740cd811a0dfc40e80cc823f023401b800f04f61b6c373876f0ee20dfc40e852b003a034c9bd811f06920cfc09f8b070afd04fe45880f0823f00dc007837f011a207413d876f071e2e12069c2a30b79033633e80f0806f047c01b814f0fc900de1bf808d023e00bc40e80370a56034c9bd801d0dba1bb400f813b008e04fc0b483af019904fe25d802f06fe007409f84d5029a0ebc1d081710a0205240fa8172829b03c40a681f304fe21dc58d414d8dca3e4c60c8855057a1842066c37f011a047c017881d01e25c8c066411f811a02c40c6803786fe02343ce80f1006e04440ab818707422792066c047041d00de1bf808d0f3a053c078803706f60e0408f8c111fce055c066403786fe02343ce80f10f5a14ac069937b17de0dfc046814f003a02c40ab80372d1e053430784cf05ea13fc2d4849b0c9e421414d88b2829b0dfc01b968f02ae053429580d326f62fbc046879d029e00742dd8ec9028a1bb426a813b047a0f7c17a88b3005e21dc13f8d68847b1e5c078414f81a60234295837f003a03c4058899126860f54222839f0cde479c1578189019212dc202814f1609034e13a808d0162034c0c6cbd32dca1a6407840d381a600bc0c3c37f011a1e7407880b10d31053e01b814d011a0dfc2af871129321704b3983de81a703c413a82a105061d32066c0f11fce09ec3b782dc811b0dfc046802f06721ce440d96850e1e) (ReplayFast.packedGroup 6 0xdfc9dc80f1037a08c2038c09301f500e601c80a100e200bc1d78047019901c603880a0816707a489340a1807200d40058d891e5633a405082af01a2390405984631e0603ac7bc941b0f721ec448489ef25261fb47ba40b38072362401a8ce901420abc06e8f3d046a00e4050800b05425ca2050c00b06fe00bcb94813700ea118a01cc0b3014200e4004803501e20dfcb91823b07021bfc26180c105d203fc3fa86c10b820a1207fc37f00121bfc28f80a1007203c40588bb705d2193c19340c186fe3214059c03901660cf47b140b3814200e446140a1ae46090201cc67700e100d608081570182044407884db0182044401a81190202055c07880b1025a1a6201ac0390202055c07f80c1006a0444078837f014202cc094863c820303c406081110f5a0404088833d21ad040607880c102221eb4080833d1fb5040607882d5018204443d6833d1db903fe060803901fe0414081811e81ff5c8c01c40c180720444005837f048224649dc80c1007209041bf93b91232214409e9695001603c416c8125020203fc0ff906a82030dfc01c93b9123209044288119022203c476081010e990496078803904820dfc9dc891910a204f416c82c102323b94862810184f60d1c3ba40ff81e200e4120837f27722464428813d05b20b0440c858f0b1a0464005801d03fe1a4475a904504f60d1c1719677070e04e201cc11102020dfc09f80392a2a387c09280fe827f04040888def01e2368416a8d6b024b055c6c441198016049408c80470c750466092802f123200e408c4125805e5c8c092802f06fe4ee40058103026d04f60059071225e07fc8574125808e002c01780fb075e04da088c11117b6028c01783ab075a047a07dc00b206603ec81b411f80163cac78181f91e79044608081611b11040608f80a5020203c408883070f59044608f8111024a00bc0384125824a047c075810106fe04f40949187161104f686d80f0825b03c469390da824b0404078812502b60e2a092c10101e23b4c0ab84da823f040404b800b0b161c9c08f4123801605f208fc0970202002c2c582a10223047c0808097001604442c58203021e3c0a088c11f0222040404b800b01d6093407c8e7304ca44b40cf82612055047e0888101012e002c83780eb0b16043c23141118202002c04b86370dca0054089881708823dba080c123023e0dfc8bb80971232058408881008247025c48c80390232047c0ab837f2a2a03ac078912f1dca0b640b08100823f24641bf8097007204640759177161104661bf88090199044601c837f2a2a055c22180f1223a0b6476f410180160dfc843904b03fa03ac1268039035e163412a8bef202503fe0788f951ad503ee00590331d324ea2066c00b035242ac23f8dd6814f227c20780dd0fa1002e1bf800b005e002419d800b067e0d0c11487c8814b00bc051c37f00120cea02ec0a52252449c34390a68017002c02e87db014d0176023800b819a03c41a1805d014e002c2d2405d86960d241bf881300ba20ec2e7800704ba167c00486fd0e021dc46fc876080bb204c1a58349019a0dfc07d8771001237e402e80871eca5024a0b80ac80bb03ec004877110260d2c1a4834306fe1a5c840940904ba3d3c0788b950146017207dc27b06fe0dec1a180cd07560ebc41b80090dfe12ec1a580f10f2e101426a827e819b03fc06687db01fe20dc07d85bc81ff033405340fb819a029c07d837f0012502411740fb897603ec3b88069282e13bc14040fb84f603360238009019a20dc2de80cd06fe0deca9a822e819b002c1a180f1019a169c2d040cd80160d0c07880cd010e1bca066c3bd075a057a005c0a7005e0dfc005881b075603ec3c180cc81f71acc13a40cd814e002c1d683ab005e216c017963b11a5002e1bf80a7005e0dec1a1833f01e203341dc829300165cec14a400b801658ea066c0a7068603c41d7816706fe029cb9d802e814f0dfc0538229019a19640ae827a81a7045471f40cd814e08a404f80a7068603c4422850c814f0d0c078846f059d029643490ab0d061a4485640a381e231045f082c9172502560d9896706522852048c2a30471023e279935a811b1d3c2c2406180c2093a039c073005e06ac02380b1030a00bc22483a280e700bc039973b012202c403985cf0b9600bc007808d2e460c147e19462811b00bc0079723005e01cc0b68263011a02c42e785cb0b8a2084007831507621ddc047809514920c644874095813e32c2048c0b100e600bc0b68013005e5cec3698263011f027cb34408d816201cc2e785cb0b8a00bc410816d0a461ce413e82630afa5cec18a80fb074a49642ba4073808e163c01780b100e61e1c3c64073805e02c42db40498a321554058874929822a5400e87612e461154153846c806f060c0078a7506521212011c1a90add005e1098e16802342741098e0c80170dfc9dc81b12b810026005808d0a560dfc693940306860cf400481472a2a00443b780230702005c42f8b84802f219c3724011811a0dfc00594030012545419e970f06860044007827b116603ac00b87311ec609ec07588171a55005ea0181471a4e14ac3d7881702dd0046046837f0016500c0a380090022349c29580b1002e1cc43d7816f031217441844017811a0dfc0059403001254540a383431a4e005c0178c47108e0ebc1064017811a)))) (q (q (ReplayFast.packedGroup 6 0x20920a4c8450233011c005827d029101ce299802f1f860092011c02f00e61b4c011400b808e00b4077802f0016173c444811904520ea41114119805e002c2e7881d111203bc4d4802d0f5221c4a9886c703ce0ea4012400b805e002c050963b0049002e0a7802f2e4600b41d483b1005e1ea40118119061609140bb917102ae002a0a7c185005902be35f8228805b00b433b802f008e518a016c02f0f5202bc429802d107e07dc3de402d815e19dc017814f054a00b43a88051054a06743928098815f058c33b814f015e05520b1c677023220d401787a9107e07dc0b181e709c21ef20b1c02f074a234a005c00b009d02be0178d89043e081c7bc80751e55017602e80ae828b06a46eb411980460b94023802f00660d340b882ef05da04640b187a9113a098c3e881450336131c897821f02cd066e0e3821f223105160cd821f1dc90466023802f00660d340a2804e80eb172c314811880b3008c17782e505da00bc2d6854f00ea00bc02c8047006615641a98813260d026639c86ab003501d60178099069a08d2011c02f0afa008c03a8023005e1cac027881b10420994019917100150996011802f074a224c0bb400980121eca12ec00905d5096e00483f480c3002403040db8012036a0f5c00903d5096600494b484ab0024139408b8012022a129c0090959094600484e6849f0024581424d8012202a125c0090ca1076600481d882eb00240ba4243801219a2120c009278108f6004887e8477002455e423980124f1a11ac009231908c6004886e845f0024436422d80120cba115c0092a1508a6004824e844f002422a422380123e72110c0092481085e004825284230024a16420f8012558a106c00929f90806004882883ff002426b41fd8012376a0fcc0091b1507d60048dbc83d3002423641e7801249620f1c0091b4d074e0048f8483a300246fb41cd801237ca0e3c00921e5070e004904c837b002484441bb80123d520d9c0090ef506c60048dfa835b002488241ab80123e5a0d3c0091f990696004825083470024125419f801231c20cdc0091db5065e0048c6e832b00241ae418d801232fa0c3c0091af106060048ce082fb0024722417b8012352a0bbc00906ad05ce0048de282e300241da416d801237fa0b5c00921f105a600490fe82cf002488341658012399204cc0090765008e004802f0046202400381330131057e109821702010576108810082b7002404c415580123d7a0a7c0090775053617c8d16829300cc01740238012008c0174147842a17c2019c00900663a820a2d10b043e38120a1d067040e384a09fc5270c0e4662000c009000104f6004947c81670024398877680d702fc446402980124de2005c02f0456002c667821f016634ea005c02f0052087c815800b103a0bbc18990c48053383470d8e17198a36bc2da83fb005201aa09dce0d040e418209bc0a9026e0fe468681fb1a3104de84e81fb20c102a685081fb20cd003609b813b0152008405f800d0d3e19d209bd47b015304dc09e802f2e46011c039813f01520cd400d86f10dde0f5c0a183732bfe027c70641438012011c187413f80125c8cb63894c827b04ec00181a4827702fc02d4137817e00b40d3400d826e00b400687ff0842008209bd47b001a000c48f404f8012013a096c0091a5104a60049090824b002484881251cca002412d8cc7202d049633780c88247002480b412180123f5a08fc00904de0c3a08cc871044104462e08196820300248814049801212ec2af950b0c2e0122078c0090aaa542c3a4858501e2027cb9182bb2cd20e6c00940ff8ae2042c2ba40fb80124022078c0090dea03c4804401f801212fc18181950c52007a078c0090dea4db2075c0090aae42046fc87c10ec22c3a069c0091fc643e41009066819b002463640c180121e3434985b6816300247ac40a580120592051c00906de06b2050c0090831024eb91803880e300243bb405580121e2200dc01b0e7100f6004878c806f002437d401b801200dc3eb801b0496021c37986308037002401b87d70c6200f402a86b50c061824352809300e2021c00d80090a56074c0848b5281270024a27822c80e3002409085ad0c621ad40e081e30276215a025d019043e36a2021c09f1ac2379465b81d11a8900de01b8039801216da01bc6091596010c40d803723aa09da01bc337103500d6004838f06ad00ce019906f043e370a019c207044d00960048022802b124424780aa801734ec88c91271c3640ac012828e80130024005802f006600e405f80351ee6005411a8381006e03c405f800b005e02c453b86cf007203ac9ab87210a2e17b452995d92c2a02aa01ad23f0067002c05f802f0065005605f800b005e0054019c381053d005600a800b014a00ca00ac0150016029200ac00b005e00d4058804b247e1212005c0f106fe05ec13d80710126028c050800b0ede201c09182d7013e3682005c09300e2002c00a40a3812601c4005801501260564038800b06fe201c2314015ae7e0052050c00b06fe158c6f7904b100e1162049c0a101260dfc37b80a100e2002c23140a182f609ec050876f01e203040518ed281830dfc37b40a180e200e4005837f002a033441080d28127002c09b4071859a024c01c800b00e1024e0bd827b01e20dfc9dc876f01261dac2cd8159176d024e0bd827b0ede) (q (ReplayFast.packedGroup 6 0x12945318049025e020a057c0af279250d2057cf3d1ede04346c4406fa6b2012202fc74f0365003602f80b5001a04bc003805f016a0034af1809b00de208c0018a630aa64cc428c80af02b20504009815106e20c8c0b940af800e578c43c92e30aa612ec2af8c0312a6235c8b585cd04b64784650405f800e578c0018049016a02bc43c8a6314ba017cb028822815f001c0068003015e14b415540af80f60032041ca6d00f7026c1e595a680eb001c7b9406f8e92530400e822680cb01d43444049817e001c02486b1010601bc52c970100c901be00380af000e01243588083000601960c9820480bf1554115824d114e03c2024c007010601bc52880490f4608140608a5b13fe2954af1812f00f501260038a0b009201941954049800e020c0378a510a32154c06788752e0a08140608a5b044e475c611822b009239a42e386e100be07b4258406f800e12e404188750186295c0018a5b017229648fd874528622954037842f0862499c03d8135064a127c50592a1066e076c36c40b9800e020c0618a570006296c38680b88187031400380c114b612e452c80c30106578c1ca807a818b001c0608a5b010621d493f8a0b0736030e4ff8a548183001c384925f14b202e6003808325ae4c0452a828900f5020e0038083017248fc10240b98182001c041887500e602e43e396168183001c52a96cd010502e60038a59015f480452d409f89460a740e282430d6d020e00380bf14a501ee0038330804302fc01040758e2219c433981db2d0901ce0f080548043001c0398021090a1b8c89e897d0ace48fc289898312f21904b6691bc80e7001c03989870042121437192010ad244f44c2897d0f8e12348de4073800e0084242923f1305008600380bf00e623742928075130200844c285550ae2127c4bd80b913e50086900802080eb001c05f807b00e701cc0c192ed000e02fc2ef4073800e008405f84a7094212ac9f289788043001c0418073017e261c03a91bd0006260c6d88619013e265401085190aa64b8c99880ff022a08b2010c00700ea02fc4c38083237a000c4c18db10c3201cc04f89950a32154c25d855b0dc61d2401094c101964c448eb80ff152a128408a864703d24784062409f800e25e42448003130625f4b0283cb130a083c88895bb094225ea039c007017e01d44bc89870006260c039897d2c0a261461186cb239501ce00380bf23ee261c0018075010618644c18db10ab6154c28c80730e9253041938095067637a2039c0070aa6020c8de80bf00ea25e44c380031306261431c809f12ce21040398100813f1224363818b079242f2041c007017e01d44bc89872bc625ec05a91f711ba3c6c097897c80eb001c05f8075130a1554919808280eb001c05f80750aa61e9c041d1bd109a01ee4ff88dc80eb001c05f897d097201d400380bf130e000c2ef88dd072a25ecaf189ff237901d600380bf12fa12e43ad898700062fec2908983030623741ca897b0932144425c870b09d6132438f83e113ad015e354805680e7001c05f817e80cb001c03d836703710176003806480b304a406e816c80af071c09683f902d5015602e801d0a561c44001855f002641f4b5d866b0cce015426793430e760e7c34e82f10e76044455080570f5a515410b4057800e1cec180868d2a2a04c45fa811b17a50156b8796bb00ba14ac388801d00aa1cdc1f6869d069a068c0ec823080ab015c067873100aa05a402e8129032e0074295868b05e25aec335907d0e22157c340871b0cda048c49c81cf025a1d2c2bd81c707e6277a02bc00700061cc402a816900ba04a400e852b0d165aec83e855f024a1a7c0b5866d024602fc0e794ae80ab001c00e852b0d16004c001907d00ba5c3c178807300b2157c33687310eaa1c4402b815302c201d43ea805522a652bca8e897a80eb5aec83e801d0a561a2c388855f21a245dc2e7800506ea59cc2c0850880af004c001801d0a561a2c83e805d2e1e0bc403980592d76199c335871100ea4344346813100ad01d6003801d0a561a2c009800320fa0174b8782f100e601642af866d0e220ba48c881d70fea121402a8375295e0bdc2b24059800e062402c4073869a59543fe81a280bb001c00e852b0d161c44001801307aa1cdc39f907d2d760bc402e802d053a062406480e300b2349cb2a8e2105b638aa02ec0070d42017414e80658312055202ec1f70181016600380c901c638cc16282c31c425b94715405580060d9c4d893a1133d013e02782c305b607247a28d271d0d013e77582c305b63c1c6938e7a808f001c1514043800e2bba017c10900a900b60038296804722b40cb400f866e5262003c00f000d006e014800b8016006c0ae81208037051caa4400b8252051c8554007808e001c049802e800f00bc07787a9005a008c00583350232001c1d49171111609f40a78059009e01d411c805d03ca006c2e786f510e22b2c0f98005018614ac105816f0d5e020c1b980431ac2027c12b8d4c80bb0464005827d00e5001e017805d0b8a2b2c08c8007026601863eb802480bb00bc08c81570046002c19a8149008e018402e88870cf501860118335005e018439c80af0b9e06da02ec04702ae052408c802300160cd401787a90322058c2b085230e721cfc2e785f90c5e019402e416398ce153434241578046002c19a802f1f12) (ReplayFast.packedGroup 6 0x16404280ed01c2485a044c0850b92009c3fc885903ba08f2042c0270cad01fe2e48007004e309a027c5c907ae009c32b80ed01c2013a02cc027009f0a94003402780ae001c35686ab0076009c03f933b0279009e35686ab004e05a40cf816b025a0ff4024808f0a36013c2154057800e355402b80590d5a1aac45c40598cae216440087f901da03843644057967212ec6aa80410b92001c27e83eb07d2102420380570cae1fe407681dd10d5015e0df8026800f016407a8057008235542e48b390a3621940568233010a022400380d701fe13f41f4840901be420407540078cae21640ee800681ff016407a805701ae22e43eb802881af016407a80571aaa12a406b405780ae03fc000411f891a11dc061c0bf018503fe02b80f50cae015c07a885901fe530c07a805701da002408f884d2b1503fe07f811f00ae01b407a80590216129c32b91f910b2012401a958b0bde2e340fc40ff80b22d9c07a4057823e03d402c8057009212a407f801a823f5c8c02c40ff8fae002207ac05900362114050405980b20092076c555000103ae07a864a81bf14ec31281dd031d016611a805912aa03ea02cc0df00b203ac2548049003645ac02b40eb82361e0c35c40e1909a000206fc5bf0c52016441e811b0d52577a02cc05b00b202740c640d780b604a4096801b01ae09a40b240b1830202c41fd81ba804f031c013804902d204b41fe816a818f05a409681d50245009e1f980090d02031c067829d0f5205a4090812d004e048a063c0dd00b605a4096812302d6037c0b68237047e0484063810080ff01fc58840db87e645ac12740278b66009c54e40d981fa0552065cf4d1b363c3202bc057049d00262138009009102de97693db0c31022e0f487e10116185a02dc0bf016e016c00180352c3e036205bc0ef017e036c06580ed016e1cf489e8804819700d405f923f01b5028e91f803480df1224037406d80da032c05580a3247e0492051c1390e920df4051814681970bf40364077ac3e0082036c07700da04d2051c139000644f4055406d827201b4051803480db038407596fd2c4a2b3c3228471019601240a383e301fe01b2070c0e1024a33f40c180eba47e02aa070c1390147000c4cb80ab227a051a03bc2a9026a04e41b891d1028e147c070803500064f9c0aa80010146040c03e810f00ee047a070c6450c3e02aa065c0bf01950356a3380eb01aa038472b40eb925a39ba062c0bf0189001e00380ea8123001c04840ed800e03b202dc00700b5053e00381ca8293001c1c44147800e17720a0c007053104d600387dc8267001c4114131800e39d2095c0070799049600387e88233001c5604117800e2c7a088c00706d103fe003960a81e3001c3e040ef800e0622074c00710f10396003897e81c7001c44140dd800e0a8206dc0071235036600388dc8197001c53040c5800e299a061c00714bd03060038a768173001c53740b7800e240a04dc007142d02560038a108107001c5424079800e0e3a035c00714f101460038de7016a01ac29e853b00a20652035c49f01b101763ea802080a7014c6c4404f8a0a17a2002c00500d6001c0e287bf004201c437386db00aa004c3ce81a50106183c9198bb100f205841c7805d009e3bda041c1c500e21efc3ce808280d727cc00381c5102a01c436d852b0f7e0154035838f03cd01ae89b809a800b14ac0e280710dce1b6c3df801d03fe01ac14e809f042e08a40d7879d000a2fd408b809500e2036c39680b3124a1604359409b800e04ac86e4083838a01c437487bf0b762b3429581c500e21b9c36d87bf0026020c04ad37b024d020e038816123360ba203cc25f024d01ae0e2889a809b0cdc99c8b2c806b02fc003806b018202f403c8035123e013433187e909520e64024404d800e01ac06080bd00f211c401a891f09c602e4253804c80f3001c03580c100f22a0c5ee80bd28a64c0429884e908b501e6003807900d6030401a891f0e92020c2aa9311109a13cc024800d07c61fa423e95ae810701ac04180c080f3001c03580c1006a247c03c8183010501e603580c100f2020e9d080b880f3001c46f865b0556001c03c806b018253ac99787e880f3001c03580c1009245bc3f4800d282a2a0a035c007006a247cb1280790172520c0038083009201ac3f480952d9a02e204ac007006a247c0418049093a4b8c1554083800e0aac03c8035123e22dc8ae80b880f301e42388007006a5bf448f407980f2012442180b880f3001c03587e900f2123405c4079800e11c401a891f25c62a3c003847100d600d448f884d0a420f9c03c842507a64b2429c918126b101ae03580b9000e578c54192332402237a035c007134e00d448f806b01062fa4305860506f1020e0038a83000e12d45408021227a1fdc15584dd012900d601a9679017101369f18048806b001c01a89ff0fd100d600380c3019e01ac04d80b70106149473488df018a11e402680c1134e578c028802104f20cac072837100c628549ce8377056600d2062c0b7013603a413c80208187031406180c0818b001c04d80c5093e196c1558937265e0122062c0070136033c3f48491018a1484a4a849907ce14e46bf95b508d1031604d800700924cc46c482ab26a64f52061c00726620aac22b87e9265e01ec02440c1800e02fc53140b9800e1f12041c007093e))) (q (ReplayFast.packedGroup 6 0x96014972301ba0092014c557001600642aa85390eda00a402d97230916012406e805b267611c411a8955008e1ae467387b707b2029c08e4047846a1e0c06a40298aaa002c01485390032172c023804b906a08d2023c471004e0bfc036806f023d00a65b3800b8032155429c8047001603bc02581090051012e09e80fb2902009c036811f008b4bfc018400b8032155429c80450015011e00d801908e2155429c80470096009c036811f00624d6497f82ff110203e40fe84268097016cb91813d29020922023c0190aaa14e4022c09308e2009c036811f00624d6497f94f701e6092a018c489009100660228019008e00c408a809d00b500c600c8045008e012c000821f00623de2025c11301b9011e00c8031012e0092018c0450032025c02380310096172c412404b81f61ab408982a4808f011400c80970aae4cec0fe80fb027a1ab461340318032000410c8045012e00c407d813d19ea520472380d100b60454a5640318032000410382130eda011404b875b0096011c354808110b241c43ec92bf10361c6c1f983d9057200c475a404b827642743568954808f006400082130eda011404b8557008e08d48578d19214e25541fd8005009200d4254944d2e4a131c9458f3c808f172c00c8001008a025c3568c2701ba045402940458032025c022816b0426091c0a190a10b9645c4a4082ff1889011600c80970d0a00f606e8039804e011a00cc0392e46155c01e804926a601140858019020e012c422801a80975c8c0ad8075009a00d2022d11502d6011402580d3015232646d682871a69012e5c6804582d64484106821b108a3f8a01ec039007a006c4228b67014100f6b918557004e0434082803d1672109c64c85bf184e034a01ed723020a0434084803d084e3264129403dae460414000810d267601040348474807300f406e8039007b00f40a240439b9a382410a81cc807b00f42ab8e13046a03ec040933b12aa172c70b8e0d095201241fd8825198900f6967805a807309b4057400f8e220154039800f066e06445038020806702fc01e80c100660524022805b0072159cba98513008619840248be90c1e04e2022c0bf007a59e4060403d807a04d4019938f029100f60288133008a012401e804b00b500f605f804908e612ac971803d02d602e40bc92f0809702fc097807b0171011605f80390ac200cc0a4937f016a0cdc02d809b05a2052a01cc0bf0146030401c8183023100e602d80bf0146030401980390272014409980350292039c097806301725c2425c8511079204c429284a5084a0f84457403da5c604c455540398066052464580348067007405f80c1029e48fc01a80732d9a04d200ec003002701dc01a4005800a004c027804500961bac00e8039045d0016009804f007a02cc35d804b000a01143748ccb2b82041c024934f006500f6009804b009e011402b80050dd600f411740578026012c002804f008a1bac117957b0042021c9fc911a8027012c00280450dd6004c3748027046e31f4a2a94030441012e02780450dd6012c00d88510049013e02286eb038a013c02b801b0fd608d202bc04b0389013e0e28b670052012e01380dc808b01c40e280452e46011403881c501ba01c40e2801b046a1a3c4e287ea808b01c40e2802700362d9c11a80710c8619240c885f90d1e0ffa01ec02704aa027c12c805500e21b6c37381f1108a049c30d8f810d66041c5b2805c8073071403886db0dce00140f881ef108a0894093861b27f201742f286b28067209c674402d87fa0fdc69782091a0d009e14e802706da004c010802d005f587c01a402d805a0cdc63c402d80420a74016802706e6587c01a96bb20fa19741358132805b0a740138079017e02d4010829d005a08441b98083018248fc0da870d006a49c418e831b01320ab437781c1076e05dc06586290212012a013c001021e0552004d09707f6427a003c11b107a08d2000c027000e00cc0008c99001100060038033004e0004004c0190011000600380dd0066001c000804f005d00060038033021a042405b8000806700cc02c803d02fa00e40d5804504c2074a022c027008a302c0044045807a00cc01c8057025a01640be80d100b6019c003403d80fe00e60228039007901fe02b812d00b200cc0f580d100b6080c01381c3000e10fc0fa8067822a5d2a02cc045000e520402b803900660a9407e974a80af001c02b817b00720a9407e818680af00e40038057019e0a9202bc00700b601640138045000e002460581e3112e099c0d84045804e00cc0808057008a10f42624045806600e400380450549016608a818680af073410e81a6807300cc01c804f804e015c0034033804e001c019804f00af1ab43558008809f00cc04880068067013c000804f004e00cc004800700ae012425382a480af013c0198007054a009c0048007022a02c2027c0270066002400386a70202013c09680c701b6071c0b4816d024606b40338b7a806700cc02780070b8a03747dd8123035a099c06c8164809f001c8b880dd009e015c08a823a80af009c3e58008809f001c01380470f961ab4004403d800e000432b955b0119009e01387a9009e0104034803c809f1ea40138038808b04541c140278112172401395df010a016403f804f00ae01b4047804507a2212c0248451006a17bc38c408f804e) (q (ReplayFast.packedGroup 5 0x31400091fe800b000c0028007001204e402880c480130074003c005000602fc00380090a2e144c01a80e300e602aa004c005000e000c05f856701c602ac0398012800f02fc421806a800b1e040018139000a48040194005800a004a000c7430e8a00cc00088108007000c01a800703260022001c009000e060c00180790d0202fc0058577094204ac1ac8f608017001c00180790a4600840da81830ab614dc65c400993fe016a003d6cd000e1a0405f80e313fe53ac02d80c301ca045c088961f006a00249a08d81200a19c4339819904823c5407e8115008a408a004c0bf01ca587c01a94eb018627fc02d80070012002c04a80bf01c6127403e8be9066e04fc3068064801702fca7580c3001227fc02d868106ca00cc07280072bca0dc401a810117d21c443068c0680131a041b280bf022e039402480310be61a6a003c0bf271e5b3403540018032001c01e800b0002022a003c03d000e1fac0ad400180025c8a003c0012e4603c40114001803200f4000804b0035000600c80071aaa01240128103021600f45c681370001001e00c80070012181c30287f0801300f400c80070b7e005c008800901e24ee410040178056007a004c03d007e0022008c019000e16fc01e81dd0322006a004c00b10d5001e00c8025000e042c08180091aaa2ce402085c9117200ec27e83e910ca146c00580df10d5002601280070206000401e810b001207ec21380490032004400b802907f22e348314029971a417a00bc103000207ec0ef4011820600040fd810b084e012400883f707fa2e3468340118206042c5c68d088013109c0248011002e0024689401787ee0ff46884011884e00dc0244007807a001c005808b0031001e00c85cb104a004400c803d046a001c2548954800f006401e80068023012400c85cb007a21ec41287ab0002005c00883fb005100de84f8d1507f2426200bd0a7002e05a2014cd1904263312012c03d004a02940128029007a211401b40258052009401c403f807e006a01cc03d019a2d9c014c03d0052234a016c005006900a6014803d001600b4b94825d0c2d008e01e800b0046185c11a402d807a03c415f800105be2c5a014c03d04a1009604388728033002c02f4015802a016a005c025007200a42ab800b26760064023804f005a012402983f7008601340af81bc80a705d40af82f303a100b600c800b0aae4cec0148047005a009429c8555009e234c07b847125fe047c35d806c809f00a400c800b0aae4cec023802d004a211408180a4805b11c400084270092013c422802d0c69013e000804d07f2053417c82fa809b010c0af821f2135011e005802900c1) (ReplayFast.packedGroup 3 0x2fc000844f0006001405a805b0176001c00684a50899001e000844f0006001405a80c900f2016c05d84792aea399c2528048800b000c002805b004e02fc0038001080201ac0078012800f4e840004005800202f422780cf01de57b2001c001089e000c05f806d000a02ac0a08568800b000c0034001800a000c0008007803a04e2002c003000201b405580150ad1000600280490002001c00480c3018a159c25a8515005a00ca004c0790042587c0da803507ce126c30790832dd203bc5d88f0c800f00140248007004206840174007800202fc06180e900e6028a000c01d00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39446 : (runProg 6 (evenMask 217) (s39446,get4 s39446 0) p39446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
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
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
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
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h16 h23 h27 h38 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u31 := (R u27 (R u23 (R u15 Z1589 15) 23) 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have u13 := (R u45 (R u15 (R u14 Z622 14) 15) 45)
  have u143 := (R (R (R (R u15 (R (R Z747 u11 11) u13 13) 15) u16 16) u31 31) u47 47)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s39446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4012,Z7507,(R u1 Z3 1)⟩,⟨Z1100,Z5502,Z1100,Z1100⟩,⟨(R Z1859 u164 164),(R (R Z6400 u64 64) u128 128),(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨Z2654,(R Z7010 u31 31),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z200 1),Z4569,Z7647,(R u1 Z200 1)⟩,⟨(R u23 Z1211 23),Z5786,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2057,Z6638,Z2057,Z2057⟩,⟨Z2840,(R Z7177 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z389,Z4812,Z7792,Z389⟩,⟨Z1351,Z6002,Z1351,Z1351⟩,⟨(R u107 Z2237 107),Z6803,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2996,(R Z7305 u16 16),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z820 76),(R Z5378 u84 84),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨(R u93 Z1554 93),Z6194,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2495 49),(R Z6927 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3211,Z7399,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4274 u84 84),Z7552,(R u65 Z34 65)⟩,⟨Z1122,Z5622,Z1122,Z1122⟩,⟨Z1883,Z6466,Z1883,Z1883⟩,⟨(R u49 Z2688 49),(R Z7037 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z276,Z4612,(R (R Z7677 u64 64) u128 128),Z276⟩,⟨(R (R Z1248 u84 84) u87 87),Z5814,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2084,Z6690,Z2084,Z2084⟩,⟨Z2870,Z7205,Z2870,Z2870⟩⟩,⟨⟨Z405,Z4866,(R (R Z7839 u64 64) u128 128),Z405⟩,⟨(R u27 Z1415 27),Z6054,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2273 107),Z6849,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3074 u64 64) u188 188),(R Z7326 u16 16),(R (R Z3074 u64 64) u188 188),(R (R Z3074 u64 64) u188 188)⟩⟩,⟨⟨Z906,(R Z5402 u84 84),Z906,Z906⟩,⟨Z1653,(R Z6252 u16 16),Z1653,Z1653⟩,⟨(R u113 Z2516 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3327,Z7421,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4318,(R (R Z7577 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1138,Z5646,Z1138,Z1138⟩,⟨(R u38 Z1959 38),(R (R Z6530 u64 64) u128 128),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2756,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z333,Z4692,(R (R Z7717 u64 64) u128 128),Z333⟩,⟨Z1311,Z5855,Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6726,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2924 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u76 Z501 76),Z4895,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1495 93),Z6094,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),(R Z6885 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3104 u128 128),(R Z7344 u16 16),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5433,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6302,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),Z6969,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3548,Z7444,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z139,Z4448,(R (R Z7617 u64 64) u128 128),Z139⟩,⟨(R u23 Z1160 23),Z5770,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2032,Z6582,Z2032,Z2032⟩,⟨(R u23 Z2796 23),(R (R Z7136 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z369,(R Z4792 u84 84),Z7764,Z369⟩,⟨Z1327,Z5871,Z1327,Z1327⟩,⟨Z2206,(R Z6770 u16 16),Z2206,Z2206⟩,⟨Z2978,(R (R Z7282 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z608 76),(R Z5324 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u93 Z1518 93),(R Z6140 u31 31),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2435,Z6907,Z2435,Z2435⟩,⟨(R (R (R Z3181 u46 46) u64 64) u190 190),(R (R Z7374 u16 16) u31 31),(R (R (R Z3181 u46 46) u64 64) u190 190),(R (R (R Z3181 u46 46) u64 64) u190 190)⟩⟩,⟨⟨Z1005,Z5472,Z1005,Z1005⟩,⟨Z1784,(R (R Z6346 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2612 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3765,Z7475,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4032,Z7517,(R u65 Z21 65)⟩,⟨Z1104,Z5507,Z1104,Z1104⟩,⟨Z1866,(R Z6420 u31 31),Z1866,Z1866⟩,⟨Z2665,Z7018,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z227 65),Z4574,Z7653,(R u65 Z227 65)⟩,⟨Z1215,Z5797,Z1215,Z1215⟩,⟨(R u38 Z2061 38),(R (R Z6650 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2846,(R Z7184 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z393,Z4832,(R (R (R Z7811 u31 31) u64 64) u128 128),Z393⟩,⟨Z1355,Z6016,Z1355,Z1355⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3005 43),(R Z7310 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z5383 u84 84),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1563,Z6214,Z1563,Z1563⟩,⟨(R u49 Z2502 49),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R (R (R Z3236 u31 31) u47 47) u64 64) u191 191),Z7405,(R (R (R (R Z3236 u31 31) u47 47) u64 64) u191 191),(R (R (R (R Z3236 u31 31) u47 47) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4292 u84 84),(R (R Z7560 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1126,Z5633,Z1126,Z1126⟩,⟨Z1887,Z6484,Z1887,Z1887⟩,⟨(R u113 Z2714 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4652,Z7683,(R Z296 u102 102)⟩,⟨(R (R Z1252 u84 84) u87 87),Z5839,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨Z2094,(R (R Z6698 u64 64) u128 128),Z2094,Z2094⟩,⟨Z2878,(R (R Z7214 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z4883,(R (R Z7847 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u27 Z1422 27),Z6064,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6855 u64 64) u128 128),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R (R Z3078 u64 64) u188 188),(R Z7330 u16 16),(R (R Z3078 u64 64) u188 188),(R (R Z3078 u64 64) u188 188)⟩⟩,⟨⟨(R Z930 u84 84),(R Z5406 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1659,(R Z6266 u16 16),Z1659,Z1659⟩,⟨(R u113 Z2521 113),(R Z6951 u31 31),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3417,Z7425,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z4346,Z7593,Z87⟩,⟨Z1142,Z5650,Z1142,Z1142⟩,⟨(R (R (R u38 Z1967 38) u46 46) u166 166),(R Z6538 u31 31),(R (R (R u38 Z1967 38) u46 46) u166 166),(R (R (R u38 Z1967 38) u46 46) u166 166)⟩,⟨Z2771,Z7082,Z2771,Z2771⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4704,(R (R Z7732 u64 64) u128 128),(R (R Z350 u79 79) u87 87)⟩,⟨Z1315,Z5859,Z1315,Z1315⟩,⟨(R (R Z2176 u46 46) u170 170),(R Z6732 u16 16),(R (R Z2176 u46 46) u170 170),(R (R Z2176 u46 46) u170 170)⟩,⟨Z2942,Z7246,Z2942,Z2942⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4899,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1500 93),(R Z6108 u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2324 109),Z6889,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z993,Z5438,Z993,Z993⟩,⟨Z1731,Z6314,Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z6973,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3557,Z7451,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z164,Z4458,Z7623,Z164⟩,⟨(R (R (R u23 Z1172 23) u31 31) u151 151),Z5774,(R (R (R u23 Z1172 23) u31 31) u151 151),(R (R (R u23 Z1172 23) u31 31) u151 151)⟩,⟨Z2044,Z6590,Z2044,Z2044⟩,⟨Z2816,(R Z7149 u31 31),Z2816,Z2816⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R Z4796 u84 84),(R Z7774 u31 31),(R (R Z377 u16 16) u136 136)⟩,⟨Z1337,Z5956,Z1337,Z1337⟩,⟨(R u43 Z2222 43),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2984,(R (R Z7292 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u76 Z612 76),(R Z5343 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u14 Z1533 14),Z6152,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R (R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64) u176 176),Z6915,(R (R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64) u176 176),(R (R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3191,(R Z7379 u16 16),Z3191,Z3191⟩⟩,⟨⟨Z1009,Z5478,Z1009,Z1009⟩,⟨(R u107 Z1818 107),Z6358,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z6996,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3800,(R (R Z7482 u64 64) u128 128),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,Z7526,(R u65 Z25 65)⟩,⟨Z1108,Z5612,Z1108,Z1108⟩,⟨Z1873,Z6440,Z1873,Z1873⟩,⟨Z2675,Z7023,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z237 65),Z4582,(R (R Z7659 u64 64) u128 128),(R u65 Z237 65)⟩,⟨Z1219,Z5804,Z1219,Z1219⟩,⟨(R u38 Z2065 38),Z6664,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨Z2853,Z7190,Z2853,Z2853⟩⟩,⟨⟨Z397,Z4836,Z7818,Z397⟩,⟨Z1359,Z6032,Z1359,Z1359⟩,⟨(R u43 Z2245 43),Z6822,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3031 107),(R Z7315 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5387 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,Z6226,Z1625,Z1625⟩,⟨(R u113 Z2508 113),Z6935,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3260 u128 128),Z7411,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4300 u84 84),Z7567,(R u1 Z44 1)⟩,⟨Z1130,Z5638,Z1130,Z1130⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z6492 u64 64) u128 128),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u113 Z2725 113),(R Z7056 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z4668,Z7688,Z300⟩,⟨(R u93 Z1286 93),Z5844,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2098 u102 102),(R (R Z6708 u64 64) u128 128),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2887 u128 128),Z7223,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u14 Z466 14),Z4887,(R (R Z7852 u64 64) u128 128),(R u14 Z466 14)⟩,⟨Z1431,(R Z6072 u31 31),Z1431,Z1431⟩,⟨(R u45 Z2309 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3093,(R (R Z7335 u16 16) u31 31),Z3093,Z3093⟩⟩,⟨⟨Z934,(R Z5410 u84 84),Z934,Z934⟩,⟨Z1668,(R Z6284 u16 16),Z1668,Z1668⟩,⟨(R u49 Z2525 49),Z6959,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,Z7430,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4356,Z7600,(R u65 Z115 65)⟩,⟨Z1146,Z5755,Z1146,Z1146⟩,⟨Z2006,Z6554,Z2006,Z2006⟩,⟨(R Z2781 u102 102),Z7098,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z354,Z4720,Z7737,Z354⟩,⟨Z1319,Z5863,Z1319,Z1319⟩,⟨Z2197,Z6741,Z2197,Z2197⟩,⟨Z2962,Z7255,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z596 76),Z4903,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u93 Z1507 93),Z6120,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2328 109),Z6898,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3143 109),(R Z7360 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z997,Z5442,Z997,Z997⟩,⟨Z1772,Z6322,Z1772,Z1772⟩,⟨(R u113 Z2558 113),Z6977,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3599,Z7456,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4466,(R (R Z7632 u64 64) u128 128),(R u76 Z172 76)⟩,⟨(R u23 Z1203 23),Z5778,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2049,(R (R Z6600 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2827,(R (R Z7166 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z381,Z4803,Z7778,Z381⟩,⟨Z1343,Z5970,Z1343,Z1343⟩,⟨(R u107 Z2228 107),Z6788,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2988,(R Z7296 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z616 76),(R Z5348 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u14 Z1538 14),(R (R Z6166 u64 64) u128 128),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R Z2482 u128 128),(R Z6919 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3203,(R Z7388 u16 16),Z3203,Z3203⟩⟩,⟨⟨(R u93 Z1077 93),Z5492,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,(R Z6370 u31 31),Z1833,Z1833⟩,⟨Z2646,(R Z7001 u31 31),Z2646,Z2646⟩,⟨Z3848,(R (R Z7488 u64 64) u128 128),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4253 u84 84),(R Z7542 u31 31),(R u65 Z29 65)⟩,⟨Z1112,Z5616,Z1112,Z1112⟩,⟨Z1878,Z6452,Z1878,Z1878⟩,⟨(R Z2679 u84 84),Z7032,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u14 Z261 14),Z4596,Z7668,(R u14 Z261 14)⟩,⟨Z1241,Z5808,Z1241,Z1241⟩,⟨Z2080,Z6676,Z2080,Z2080⟩,⟨(R (R Z2865 u64 64) u184 184),Z7198,(R (R Z2865 u64 64) u184 184),(R (R Z2865 u64 64) u184 184)⟩⟩,⟨⟨Z401,Z4862,(R (R Z7829 u64 64) u128 128),Z401⟩,⟨(R (R (R u27 (R Z1385 u11 11) 27) u31 31) u155 155),Z6042,(R (R (R u27 (R Z1385 u11 11) 27) u31 31) u155 155),(R (R (R u27 (R Z1385 u11 11) 27) u31 31) u155 155)⟩,⟨(R u107 Z2269 107),(R (R Z6828 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3047 u91 91),(R Z7321 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨Z883,(R Z5398 u84 84),Z883,Z883⟩,⟨(R (R (R (R Z1649 u16 16) u31 31) u64 64) u160 160),(R Z6240 u16 16),(R (R (R (R Z1649 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z1649 u16 16) u31 31) u64 64) u160 160)⟩,⟨(R u113 Z2512 113),Z6940,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,(R Z7415 u31 31),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4307 u84 84),Z7571,(R u65 Z64 65)⟩,⟨Z1134,Z5642,Z1134,Z1134⟩,⟨(R u38 Z1946 38),Z6506,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u38 Z2748 38),(R Z7061 u16 16),(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u15 Z309 15),Z4680,Z7703,(R u15 Z309 15)⟩,⟨Z1307,Z5851,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2891 u128 128),Z7228,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u76 Z488 76),Z4891,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1458 76),Z6084,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2315 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3100 u128 128),(R Z7340 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R Z5414 u84 84),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R Z1676 u128 128),Z6294,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2530 49),(R Z6963 u31 31),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3521,Z7435,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4430,(R Z7608 u31 31),(R u65 Z126 65)⟩,⟨(R u23 Z1152 23),Z5759,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R (R Z2021 u47 47) u167 167),(R (R Z6568 u64 64) u128 128),(R (R Z2021 u47 47) u167 167),(R (R Z2021 u47 47) u167 167)⟩,⟨(R Z2785 u102 102),Z7119,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z360,(R Z4784 u84 84),(R (R Z7753 u64 64) u128 128),Z360⟩,⟨Z1323,Z5867,Z1323,Z1323⟩,⟨Z2202,(R Z6764 u16 16),Z2202,Z2202⟩,⟨Z2972,Z7263,Z2972,Z2972⟩⟩,⟨⟨(R u76 Z603 76),(R Z5320 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u93 Z1514 93),Z6128,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6903,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7365 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1001,Z5468,Z1001,Z1001⟩,⟨(R Z1779 u102 102),Z6336,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2602 113),Z6982,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3639,(R Z7464 u31 31),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z180,Z4562,(R (R Z7642 u64 64) u128 128),Z180⟩,⟨(R u23 Z1207 23),Z5782,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u38 Z2053 38),(R (R (R Z6626 u31 31) u64 64) u128 128),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨(R Z2836 u87 87),(R Z7173 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z385,Z4808,(R (R Z7786 u64 64) u128 128),Z385⟩,⟨Z1347,Z5984,Z1347,Z1347⟩,⟨(R u107 Z2233 107),Z6794,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2992,(R Z7300 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u14 Z688 14),(R Z5373 u84 84),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u93 Z1547 93),Z6178,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R Z2486 u128 128),(R Z6923 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R Z3207 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1096,Z5497,Z1096,Z1096⟩,⟨Z1850,Z6390,Z1850,Z1850⟩,⟨Z2650,Z7005,Z2650,Z2650⟩,⟨Z3946,Z7502,Z3946,Z3946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4024,Z7508,(R u1 Z18 1)⟩,⟨Z1101,Z5503,Z1101,Z1101⟩,⟨(R Z1862 u164 164),Z6404,(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨Z2659,(R Z7012 u31 31),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z221 65),Z4570,Z7648,(R u65 Z221 65)⟩,⟨Z1212,Z5787,Z1212,Z1212⟩,⟨Z2058,Z6640,Z2058,Z2058⟩,⟨Z2841,(R Z7178 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z390,Z4828,(R (R Z7793 u64 64) u128 128),Z390⟩,⟨Z1352,Z6008,Z1352,Z1352⟩,⟨(R u107 Z2238 107),Z6804,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2997,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z821 76),(R Z5379 u84 84),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1556,Z6198,Z1556,Z1556⟩,⟨(R u49 Z2496 49),(R Z6928 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R (R Z3232 u47 47) u64 64) u191 191),Z7401,(R (R (R Z3232 u47 47) u64 64) u191 191),(R (R (R Z3232 u47 47) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨Z35,(R Z4276 u84 84),(R (R Z7556 u64 64) u128 128),Z35⟩,⟨Z1123,Z5623,Z1123,Z1123⟩,⟨Z1884,Z6476,Z1884,Z1884⟩,⟨(R u113 Z2708 113),Z7043,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z4616,Z7678,Z285⟩,⟨(R (R Z1249 u84 84) u87 87),Z5815,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨Z2085,Z6692,Z2085,Z2085⟩,⟨Z2872,Z7206,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z414 1),Z4867,(R (R Z7841 u64 64) u128 128),(R u1 Z414 1)⟩,⟨(R u27 Z1417 27),Z6056,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2274 107),Z6850,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3075 u64 64) u188 188),(R Z7327 u16 16),(R (R Z3075 u64 64) u188 188),(R (R Z3075 u64 64) u188 188)⟩⟩,⟨⟨Z908,(R Z5403 u84 84),Z908,Z908⟩,⟨Z1654,(R Z6256 u16 16),Z1654,Z1654⟩,⟨(R u113 Z2517 113),Z6947,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,(R (R Z7422 u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4332,Z7584,(R u65 Z69 65)⟩,⟨Z1139,Z5647,Z1139,Z1139⟩,⟨(R u38 Z1962 38),(R (R Z6532 u64 64) u128 128),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨Z2762,Z7068,Z2762,Z2762⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4696,Z7728,(R (R Z347 u79 79) u87 87)⟩,⟨Z1312,Z5856,Z1312,Z1312⟩,⟨Z2155,Z6727,Z2155,Z2155⟩,⟨(R u113 Z2928 113),Z7238,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,Z4896,Z505,Z505⟩,⟨(R u93 Z1497 93),(R (R Z6098 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6886,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,(R (R Z7345 u16 16) u31 31),Z3105,Z3105⟩⟩,⟨⟨Z990,Z5434,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6304,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3550,(R Z7445 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z4450,Z7618,Z141⟩,⟨(R u23 Z1161 23),Z5771,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2038,Z6584,Z2038,Z2038⟩,⟨(R u23 Z2797 23),Z7138,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z372,(R Z4793 u84 84),(R (R Z7765 u64 64) u128 128),Z372⟩,⟨Z1334,Z5872,Z1334,Z1334⟩,⟨(R u43 Z2212 43),(R Z6773 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2979,Z7288,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z609 76),(R Z5325 u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1519,Z6142,Z1519,Z1519⟩,⟨(R (R (R (R Z2456 u46 46) u47 47) u64 64) u176 176),Z6908,(R (R (R (R Z2456 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2456 u46 46) u47 47) u64 64) u176 176)⟩,⟨(R (R (R Z3182 u46 46) u64 64) u190 190),(R (R (R (R Z7376 u16 16) u31 31) u64 64) u128 128),(R (R (R Z3182 u46 46) u64 64) u190 190),(R (R (R Z3182 u46 46) u64 64) u190 190)⟩⟩,⟨⟨Z1006,Z5474,Z1006,Z1006⟩,⟨(R u43 Z1789 43),(R (R Z6348 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2613 113),Z6992,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3767,(R (R Z7478 u64 64) u128 128),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R (R Z7521 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1105,Z5608,Z1105,Z1105⟩,⟨Z1867,Z6424,Z1867,Z1867⟩,⟨Z2666,Z7020,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z231 65),Z4576,Z7655,(R u65 Z231 65)⟩,⟨Z1216,Z5798,Z1216,Z1216⟩,⟨(R u38 Z2062 38),Z6656,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2847,(R Z7186 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z394,Z4833,(R (R (R Z7814 u31 31) u64 64) u128 128),Z394⟩,⟨Z1356,Z6020,Z1356,Z1356⟩,⟨Z2242,Z6813,Z2242,Z2242⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7311 u16 16),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5384 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1571 u78 78),Z6218,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2505 49),Z6932,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R (R Z3237 u31 31) u47 47) u191 191),Z7406,(R (R (R Z3237 u31 31) u47 47) u191 191),(R (R (R Z3237 u31 31) u47 47) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4294 u84 84),(R (R Z7563 u64 64) u128 128),(R u1 Z40 1)⟩,⟨Z1127,Z5634,Z1127,Z1127⟩,⟨Z1888,Z6486,Z1888,Z1888⟩,⟨(R u113 Z2718 113),(R Z7053 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4656,(R (R Z7684 u64 64) u128 128),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1253 u84 84),Z5841,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2095,(R (R Z6700 u64 64) u128 128),Z2095,Z2095⟩,⟨Z2879,Z7215,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z446 65),Z4884,(R (R Z7848 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1424,Z6066,Z1424,Z1424⟩,⟨(R u107 (R u76 Z2278 76) 107),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3080,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R Z931 u84 84),(R Z5407 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1662,(R Z6276 u16 16),Z1662,Z1662⟩,⟨Z2522,Z6954,Z2522,Z2522⟩,⟨Z3418,(R Z7426 u31 31),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z88,Z4348,(R (R Z7596 u64 64) u128 128),Z88⟩,⟨Z1143,Z5651,Z1143,Z1143⟩,⟨(R (R (R u38 Z1968 38) u46 46) u166 166),Z6542,(R (R (R u38 Z1968 38) u46 46) u166 166),(R (R (R u38 Z1968 38) u46 46) u166 166)⟩,⟨Z2773,Z7083,Z2773,Z2773⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4708,(R Z7733 u31 31),(R (R Z351 u79 79) u87 87)⟩,⟨Z1316,Z5860,Z1316,Z1316⟩,⟨(R (R Z2177 u46 46) u170 170),Z6733,(R (R Z2177 u46 46) u170 170),(R (R Z2177 u46 46) u170 170)⟩,⟨Z2946,(R (R Z7247 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z592 76),Z4900,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1501 93),Z6110,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2325 109),Z6892,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3137 109),(R Z7353 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z994,Z5439,Z994,Z994⟩,⟨(R u38 Z1742 38),Z6316,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2555 113),(R Z6974 u31 31),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3559,(R (R Z7452 u64 64) u128 128),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4460,(R (R Z7626 u64 64) u128 128),(R Z165 u12 12)⟩,⟨(R (R (R u23 Z1173 23) u31 31) u151 151),Z5775,(R (R (R u23 Z1173 23) u31 31) u151 151),(R (R (R u23 Z1173 23) u31 31) u151 151)⟩,⟨Z2046,Z6594,Z2046,Z2046⟩,⟨Z2818,(R (R (R Z7151 u31 31) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R Z4797 u84 84),(R (R (R Z7775 u31 31) u64 64) u128 128),(R (R Z378 u16 16) u136 136)⟩,⟨Z1338,Z5960,Z1338,Z1338⟩,⟨(R (R (R u43 (R Z2225 u11 11) 43) u47 47) u171 171),Z6779,(R (R (R u43 (R Z2225 u11 11) 43) u47 47) u171 171),(R (R (R u43 (R Z2225 u11 11) 43) u47 47) u171 171)⟩,⟨Z2985,(R Z7293 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z613 76),(R Z5345 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u14 Z1535 14),Z6156,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R (R Z6916 u64 64) u128 128),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176)⟩,⟨Z3193,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z1042,Z5479,Z1042,Z1042⟩,⟨(R u107 Z1819 107),Z6362,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,Z6997,Z2626,Z2626⟩,⟨Z3810,Z7484,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R (R Z7530 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1109,Z5613,Z1109,Z1109⟩,⟨Z1875,Z6444,Z1875,Z1875⟩,⟨(R Z2676 u84 84),(R (R Z7026 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u65 Z239 65),Z4584,(R Z7663 u31 31),(R u65 Z239 65)⟩,⟨Z1220,Z5805,Z1220,Z1220⟩,⟨Z2066,(R (R Z6670 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2856,Z7191,Z2856,Z2856⟩⟩,⟨⟨Z398,Z4837,Z7819,Z398⟩,⟨(R u27 Z1362 27),Z6034,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2247 43),Z6823,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3033 107),(R Z7317 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5388 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1636,(R (R Z6230 u64 64) u128 128),Z1636,Z1636⟩,⟨(R u113 Z2509 113),Z6936,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3261 u128 128),Z7412,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4302 u84 84),Z7568,(R u1 Z45 1)⟩,⟨Z1131,Z5639,Z1131,Z1131⟩,⟨(R u109 Z1930 109),Z6498,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2726 113),(R Z7057 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4672,Z7693,(R u15 Z302 15)⟩,⟨(R u93 Z1287 93),Z5846,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2099 u102 102),(R (R Z6710 u64 64) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2888 u128 128),Z7225,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u14 Z477 14),Z4888,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u76 Z1451 76),Z6074,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u173 173),Z6869,(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u173 173),(R (R (R (R u45 (R Z2312 u13 13) 45) u46 46) u47 47) u173 173)⟩,⟨Z3094,(R Z7337 u16 16),Z3094,Z3094⟩⟩,⟨⟨Z936,(R Z5411 u84 84),Z936,Z936⟩,⟨(R Z1673 u128 128),(R Z6286 u16 16),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2526 49),Z6960,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,Z7432,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4359,Z7601,(R u65 Z117 65)⟩,⟨Z1147,Z5756,Z1147,Z1147⟩,⟨(R (R Z2017 u47 47) u167 167),Z6556,(R (R Z2017 u47 47) u167 167),(R (R Z2017 u47 47) u167 167)⟩,⟨Z2782,Z7109,Z2782,Z2782⟩⟩,⟨⟨Z356,Z4724,Z7739,Z356⟩,⟨Z1320,Z5864,Z1320,Z1320⟩,⟨Z2198,(R (R Z6747 u64 64) u128 128),Z2198,Z2198⟩,⟨Z2965,(R (R Z7256 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z597 76),(R Z5314 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u93 Z1509 93),Z6121,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2356 109),(R (R Z6900 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z998,Z5464,Z998,Z998⟩,⟨Z1773,Z6330,Z1773,Z1773⟩,⟨(R u49 Z2576 49),Z6978,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3602,Z7457,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z174,Z4468,Z7633,Z174⟩,⟨(R u23 Z1204 23),Z5779,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u38 Z2050 38),(R Z6616 u31 31),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2830,(R (R Z7169 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z382,Z4804,(R (R Z7781 u64 64) u128 128),Z382⟩,⟨Z1344,Z5972,Z1344,Z1344⟩,⟨(R u107 Z2229 107),Z6790,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2989,(R Z7297 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z617 76),(R Z5349 u84 84),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u14 Z1539 14),(R (R Z6168 u64 64) u128 128),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨Z2483,(R Z6920 u16 16),Z2483,Z2483⟩,⟨Z3204,(R Z7390 u16 16),Z3204,Z3204⟩⟩,⟨⟨(R u93 Z1088 93),Z5494,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1837,Z6374,Z1837,Z1837⟩,⟨Z2647,Z7002,Z2647,Z2647⟩,⟨Z3854,Z7489,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4254 u84 84),(R (R (R Z7545 u31 31) u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1113,Z5619,Z1113,Z1113⟩,⟨Z1879,Z6456,Z1879,Z1879⟩,⟨(R Z2680 u84 84),(R (R Z7033 u64 64) u128 128),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z4600,Z7669,(R u38 (R u14 Z262 14) 38)⟩,⟨Z1242,Z5811,Z1242,Z1242⟩,⟨Z2081,Z6678,Z2081,Z2081⟩,⟨(R (R Z2866 u64 64) u184 184),Z7200,(R (R Z2866 u64 64) u184 184),(R (R Z2866 u64 64) u184 184)⟩⟩,⟨⟨Z402,Z4863,(R (R Z7831 u64 64) u128 128),Z402⟩,⟨(R (R (R u27 (R Z1386 u11 11) 27) u31 31) u155 155),Z6044,(R (R (R u27 (R Z1386 u11 11) 27) u31 31) u155 155),(R (R (R u27 (R Z1386 u11 11) 27) u31 31) u155 155)⟩,⟨(R u107 Z2270 107),Z6834,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3052,(R Z7322 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z894,(R Z5399 u84 84),Z894,Z894⟩,⟨(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160),(R Z6244 u16 16),(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z1650 u16 16) u31 31) u64 64) u160 160)⟩,⟨(R u113 Z2513 113),Z6941,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3324,Z7417,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4308 u84 84),Z7573,(R u65 Z65 65)⟩,⟨Z1135,Z5643,Z1135,Z1135⟩,⟨(R u38 Z1950 38),Z6518,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2749,(R Z7062 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u23 Z310 23),Z4684,(R (R Z7704 u64 64) u128 128),(R u23 Z310 23)⟩,⟨Z1308,Z5852,Z1308,Z1308⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6717,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2892 u128 128),Z7229,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u76 Z489 76),Z4892,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1461 u84 84) u91 91),Z6086,(R (R Z1461 u84 84) u91 91),(R (R Z1461 u84 84) u91 91)⟩,⟨(R u109 Z2316 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3101 u128 128),(R Z7341 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),(R Z5415 u84 84),(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,⟨(R Z1677 u128 128),Z6296,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2531 49),Z6964,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3522,Z7440,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4432,(R (R (R Z7611 u31 31) u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u23 Z1154 23),Z5760,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R (R Z2022 u47 47) u167 167),(R Z6570 u31 31),(R (R Z2022 u47 47) u167 167),(R (R Z2022 u47 47) u167 167)⟩,⟨(R Z2786 u102 102),(R (R Z7127 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z363,(R Z4786 u84 84),(R (R Z7758 u64 64) u128 128),Z363⟩,⟨Z1324,Z5868,Z1324,Z1324⟩,⟨Z2203,(R Z6766 u16 16),Z2203,Z2203⟩,⟨Z2973,(R (R Z7264 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z605 76),(R Z5321 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1515 93),Z6132,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6904,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3158,(R Z7366 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z1002,Z5469,Z1002,Z1002⟩,⟨(R Z1780 u102 102),Z6338,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2603 113),Z6987,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3641,(R (R (R Z7467 u31 31) u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4564,Z7643,(R u76 Z182 76)⟩,⟨(R u23 Z1208 23),Z5783,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2054,(R (R (R Z6628 u31 31) u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2837 u87 87),(R Z7174 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z386,Z4809,Z7787,Z386⟩,⟨Z1348,Z5990,Z1348,Z1348⟩,⟨(R u107 Z2234 107),Z6795,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2993,(R Z7301 u16 16),Z2993,Z2993⟩⟩,⟨⟨(R (R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46) u142 142),(R Z5375 u84 84),(R (R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46) u142 142),(R (R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46) u142 142)⟩,⟨(R u93 Z1549 93),Z6184,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u49 Z2490 49),(R (R Z6924 u16 16) u31 31),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3208 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1097,Z5499,Z1097,Z1097⟩,⟨Z1853,Z6392,Z1853,Z1853⟩,⟨Z2651,Z7006,Z2651,Z2651⟩,⟨(R Z3988 u84 84),Z7503,(R Z3988 u84 84),(R Z3988 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R (R Z7511 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1102,Z5504,Z1102,Z1102⟩,⟨(R Z1863 u164 164),Z6412,(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨Z2660,(R (R (R Z7015 u31 31) u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z225 65),Z4571,Z7650,(R u65 Z225 65)⟩,⟨Z1213,Z5788,Z1213,Z1213⟩,⟨Z2059,Z6642,Z2059,Z2059⟩,⟨Z2843,(R Z7179 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z391,Z4829,(R (R Z7795 u64 64) u128 128),Z391⟩,⟨Z1353,Z6010,Z1353,Z1353⟩,⟨(R u107 Z2239 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2998,(R Z7308 u16 16),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z822 76),(R Z5380 u84 84),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1558,(R Z6202 u31 31),Z1558,Z1558⟩,⟨(R u49 Z2499 49),(R Z6929 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R (R (R Z3234 u31 31) u47 47) u64 64) u191 191),Z7402,(R (R (R (R Z3234 u31 31) u47 47) u64 64) u191 191),(R (R (R (R Z3234 u31 31) u47 47) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4280 u84 84),Z7557,(R u1 Z36 1)⟩,⟨Z1124,Z5624,Z1124,Z1124⟩,⟨Z1885,Z6478,Z1885,Z1885⟩,⟨(R u113 Z2712 113),Z7044,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4620,Z7680,(R Z294 u78 78)⟩,⟨(R (R Z1250 u84 84) u87 87),Z5816,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨Z2092,Z6694,Z2092,Z2092⟩,⟨Z2873,Z7208,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z434 65),Z4870,(R (R Z7842 u64 64) u128 128),(R u65 Z434 65)⟩,⟨(R u27 Z1418 27),Z6058,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6851,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R Z3076 u188 188),(R Z7328 u16 16),(R Z3076 u188 188),(R Z3076 u188 188)⟩⟩,⟨⟨Z926,(R Z5404 u84 84),Z926,Z926⟩,⟨Z1656,(R Z6258 u16 16),Z1656,Z1656⟩,⟨(R u113 Z2518 113),Z6949,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3357,Z7423,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4336,(R (R Z7587 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1140,Z5648,Z1140,Z1140⟩,⟨(R (R (R u38 Z1964 38) u46 46) u166 166),Z6534,(R (R (R u38 Z1964 38) u46 46) u166 166),(R (R (R u38 Z1964 38) u46 46) u166 166)⟩,⟨Z2764,Z7073,Z2764,Z2764⟩⟩,⟨⟨(R Z348 u79 79),Z4698,(R (R Z7729 u64 64) u128 128),(R Z348 u79 79)⟩,⟨Z1313,Z5857,Z1313,Z1313⟩,⟨Z2170,(R (R Z6730 u64 64) u128 128),Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z7239,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4897,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1498 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6887,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3108 45),(R Z7348 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z991,Z5436,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6308,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z6971,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3551,Z7448,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z160,Z4452,Z7619,Z160⟩,⟨(R u23 Z1164 23),Z5772,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2041,Z6586,Z2041,Z2041⟩,⟨(R u23 Z2807 23),(R (R Z7144 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R Z4794 u84 84),(R (R Z7768 u64 64) u128 128),(R (R Z374 u16 16) u136 136)⟩,⟨Z1335,Z5882,Z1335,Z1335⟩,⟨(R u43 Z2213 43),(R Z6774 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2982,(R (R Z7289 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨(R u76 Z610 76),(R Z5326 u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u14 Z1531 14),Z6144,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R (R (R (R Z2457 u16 16) u46 46) u47 47) u176 176),Z6912,(R (R (R (R Z2457 u16 16) u46 46) u47 47) u176 176),(R (R (R (R Z2457 u16 16) u46 46) u47 47) u176 176)⟩,⟨(R (R (R Z3184 u46 46) u64 64) u190 190),(R Z7377 u16 16),(R (R (R Z3184 u46 46) u64 64) u190 190),(R (R (R Z3184 u46 46) u64 64) u190 190)⟩⟩,⟨⟨Z1007,Z5475,Z1007,Z1007⟩,⟨Z1807,Z6352,Z1807,Z1807⟩,⟨(R u113 Z2614 113),Z6994,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3794,Z7479,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R Z7523 u31 31),(R u65 Z23 65)⟩,⟨Z1106,Z5610,Z1106,Z1106⟩,⟨Z1869,Z6432,Z1869,Z1869⟩,⟨Z2668,(R (R Z7021 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z232 65),Z4578,Z7656,(R u65 Z232 65)⟩,⟨Z1217,Z5802,Z1217,Z1217⟩,⟨(R u38 Z2063 38),Z6658,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2850,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z395,Z4834,(R (R (R Z7816 u31 31) u64 64) u128 128),Z395⟩,⟨Z1357,(R (R Z6026 u64 64) u128 128),Z1357,Z1357⟩,⟨(R u43 Z2243 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R Z7312 u16 16) u31 31),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5385 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1602 93),Z6220,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2506 113),Z6933,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3255,Z7408,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4296 u84 84),(R (R Z7565 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1128,Z5635,Z1128,Z1128⟩,⟨Z1889,Z6488,Z1889,Z1889⟩,⟨(R u113 Z2719 113),(R Z7054 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4660,(R (R Z7686 u64 64) u128 128),(R (R Z298 u78 78) u102 102)⟩,⟨Z1254,Z5842,Z1254,Z1254⟩,⟨(R Z2096 u102 102),Z6702,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2882,Z7217,Z2882,Z2882⟩⟩,⟨⟨Z455,Z4885,(R (R Z7850 u64 64) u128 128),Z455⟩,⟨Z1426,Z6068,Z1426,Z1426⟩,⟨(R u45 Z2306 45),Z6863,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3082,(R Z7333 u16 16),Z3082,Z3082⟩⟩,⟨⟨(R Z932 u84 84),(R Z5408 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1663,(R Z6278 u16 16),Z1663,Z1663⟩,⟨(R u49 Z2523 49),Z6956,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,Z7428,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4350,Z7598,(R u1 Z89 1)⟩,⟨Z1144,Z5652,Z1144,Z1144⟩,⟨(R (R (R u38 Z1969 38) u46 46) u166 166),Z6548,(R (R (R u38 Z1969 38) u46 46) u166 166),(R (R (R u38 Z1969 38) u46 46) u166 166)⟩,⟨Z2775,Z7086,Z2775,Z2775⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4712,Z7734,(R (R Z352 u79 79) u87 87)⟩,⟨Z1317,Z5861,Z1317,Z1317⟩,⟨(R (R Z2178 u46 46) u170 170),Z6736,(R (R Z2178 u46 46) u170 170),(R (R Z2178 u46 46) u170 170)⟩,⟨Z2958,Z7248,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z593 76),Z4901,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1503 93),Z6112,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2326 109),Z6895,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3139 109),(R (R Z7354 u16 16) u31 31),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z995,Z5440,Z995,Z995⟩,⟨Z1755,(R Z6318 u31 31),Z1755,Z1755⟩,⟨(R u113 Z2556 113),Z6975,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3560,Z7454,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4462,Z7628,(R Z166 u12 12)⟩,⟨Z1201,Z5776,Z1201,Z1201⟩,⟨Z2047,Z6596,Z2047,Z2047⟩,⟨Z2819,(R (R Z7157 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R (R Z379 u16 16) u136 136),(R Z4798 u84 84),Z7776,(R (R Z379 u16 16) u136 136)⟩,⟨Z1341,Z5962,Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z6781,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,(R Z7294 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z614 76),(R Z5346 u84 84),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u14 Z1536 14),Z6160,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨Z2476,(R Z6917 u16 16),Z2476,Z2476⟩,⟨Z3201,(R Z7384 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R Z1067 u29 29),Z5480,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u107 Z1827 107),Z6366,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,Z6999,Z2628,Z2628⟩,⟨Z3823,(R (R Z7485 u64 64) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,Z7537,(R u65 Z27 65)⟩,⟨Z1110,Z5614,Z1110,Z1110⟩,⟨Z1876,(R (R Z6446 u64 64) u128 128),Z1876,Z1876⟩,⟨(R Z2677 u84 84),Z7027,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z244,Z4586,(R (R (R Z7666 u31 31) u64 64) u128 128),Z244⟩,⟨Z1221,Z5806,Z1221,Z1221⟩,⟨Z2067,(R (R Z6672 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2859,Z7192,Z2859,Z2859⟩⟩,⟨⟨Z399,Z4859,(R (R Z7822 u64 64) u128 128),Z399⟩,⟨(R u27 Z1369 27),(R Z6038 u16 16),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u43 Z2248 43),Z6824,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5389 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1646 u16 16) u31 31) u160 160),(R (R Z6232 u64 64) u128 128),(R (R (R Z1646 u16 16) u31 31) u160 160),(R (R (R Z1646 u16 16) u31 31) u160 160)⟩,⟨(R u113 Z2510 113),Z6937,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3262 u128 128),Z7413,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4304 u84 84),Z7569,(R u65 Z62 65)⟩,⟨Z1132,Z5640,Z1132,Z1132⟩,⟨(R u109 Z1931 109),Z6500,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2731,(R Z7059 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u15 Z305 15),Z4674,Z7695,(R u15 Z305 15)⟩,⟨(R u93 Z1299 93),Z5848,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2100,(R (R Z6712 u64 64) u128 128),Z2100,Z2100⟩,⟨Z2889,(R (R Z7226 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u14 Z478 14),Z4889,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1452,Z6078,Z1452,Z1452⟩,⟨(R u109 Z2313 109),(R (R Z6873 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3098,(R Z7338 u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R Z5412 u84 84),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R Z1674 u128 128),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2528 49),Z6961,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3496,(R (R Z7433 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4360,Z7603,(R u65 Z118 65)⟩,⟨(R u23 Z1149 23),Z5757,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R (R Z2018 u47 47) u167 167),Z6560,(R (R Z2018 u47 47) u167 167),(R (R Z2018 u47 47) u167 167)⟩,⟨(R Z2783 u102 102),Z7112,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z357,Z4728,(R (R Z7740 u64 64) u128 128),Z357⟩,⟨Z1321,Z5865,Z1321,Z1321⟩,⟨Z2200,(R Z6748 u16 16),Z2200,Z2200⟩,⟨Z2970,(R Z7257 u31 31),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z599 76),(R Z5317 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1510 93),Z6124,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2358 109),(R Z6901 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7363 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z999,Z5466,Z999,Z999⟩,⟨Z1777,Z6332,Z1777,Z1777⟩,⟨(R u49 Z2578 49),Z6980,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3613,Z7459,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4554,Z7639,(R u76 Z176 76)⟩,⟨(R u23 Z1205 23),Z5780,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u38 Z2051 38),(R Z6618 u31 31),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2834,(R (R Z7171 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z383,Z4806,Z7782,Z383⟩,⟨Z1345,Z5976,Z1345,Z1345⟩,⟨(R u107 Z2230 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2990,(R Z7298 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5350 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1541 u29 29),(R Z6170 u16 16),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R Z2484 u128 128),(R Z6921 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3205 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z1091 u87 87),Z5495,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1840,Z6384,Z1840,Z1840⟩,⟨Z2648,Z7003,Z2648,Z2648⟩,⟨Z3866,Z7492,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4256 u84 84),Z7547,(R u65 Z31 65)⟩,⟨Z1114,Z5620,Z1114,Z1114⟩,⟨Z1880,Z6458,Z1880,Z1880⟩,⟨Z2681,(R (R Z7035 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u38 Z263 38),Z4604,(R (R Z7672 u64 64) u128 128),(R u38 Z263 38)⟩,⟨Z1243,Z5812,Z1243,Z1243⟩,⟨Z2082,Z6680,Z2082,Z2082⟩,⟨Z2867,(R (R Z7201 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨Z403,Z4864,(R (R Z7832 u64 64) u128 128),Z403⟩,⟨Z1413,Z6046,Z1413,Z1413⟩,⟨(R u107 Z2271 107),Z6843,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3067,(R Z7323 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z904,(R Z5400 u84 84),Z904,Z904⟩,⟨(R (R (R Z1651 u16 16) u64 64) u160 160),(R Z6246 u16 16),(R (R (R Z1651 u16 16) u64 64) u160 160),(R (R (R Z1651 u16 16) u64 64) u160 160)⟩,⟨(R u113 Z2514 113),Z6942,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,Z7418,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4310 u84 84),Z7574,(R u65 Z66 65)⟩,⟨Z1136,Z5644,Z1136,Z1136⟩,⟨(R u38 Z1955 38),Z6520,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u38 Z2750 38),(R Z7065 u16 16),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R u23 (R u15 Z320 15) 23),Z4686,(R Z7707 u31 31),(R u23 (R u15 Z320 15) 23)⟩,⟨Z1309,Z5853,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6719,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),Z7234,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u76 Z499 76),Z4893,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1493 93),Z6090,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3102,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R Z5416 u84 84),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,⟨Z1678,Z6298,Z1678,Z1678⟩,⟨(R u49 Z2532 49),Z6965,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3546,Z7442,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4436,Z7612,(R u65 Z128 65)⟩,⟨(R u23 Z1155 23),Z5768,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2025,Z6574,Z2025,Z2025⟩,⟨Z2787,(R Z7129 u31 31),Z2787,Z2787⟩⟩,⟨⟨Z365,(R Z4789 u84 84),Z7759,Z365⟩,⟨Z1325,Z5869,Z1325,Z1325⟩,⟨Z2204,(R Z6767 u16 16),Z2204,Z2204⟩,⟨Z2975,(R (R (R Z7271 u31 31) u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z606 76),(R Z5322 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1516 93),Z6134,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6905,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3167,(R Z7368 u16 16),Z3167,Z3167⟩⟩,⟨⟨Z1003,Z5470,Z1003,Z1003⟩,⟨Z1781,Z6340,Z1781,Z1781⟩,⟨(R u113 Z2604 113),Z6988,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3651,(R (R Z7473 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4566,(R Z7644 u31 31),(R u76 Z185 76)⟩,⟨(R u23 Z1209 23),Z5784,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2055,Z6630,Z2055,Z2055⟩,⟨(R Z2838 u87 87),(R Z7175 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z387,Z4810,Z7789,Z387⟩,⟨Z1349,Z5994,Z1349,Z1349⟩,⟨(R u107 Z2235 107),Z6796,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2994,(R Z7302 u16 16),Z2994,Z2994⟩⟩,⟨⟨(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46) u142 142),(R Z5376 u84 84),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46) u142 142),(R (R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46) u142 142)⟩,⟨(R u93 Z1550 93),Z6186,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u49 Z2491 49),(R Z6925 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3209,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z1098,Z5500,Z1098,Z1098⟩,⟨Z1856,Z6394,Z1856,Z1856⟩,⟨Z2652,Z7007,Z2652,Z2652⟩,⟨Z3998,(R Z7504 u31 31),Z3998,Z3998⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4028,Z7512,(R u65 Z20 65)⟩,⟨Z1103,Z5506,Z1103,Z1103⟩,⟨Z1864,Z6416,Z1864,Z1864⟩,⟨Z2662,Z7016,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z226 65),Z4572,(R (R Z7651 u64 64) u128 128),(R u65 Z226 65)⟩,⟨Z1214,Z5796,Z1214,Z1214⟩,⟨(R u38 Z2060 38),Z6646,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2844,(R Z7183 u16 16),Z2844,Z2844⟩⟩,⟨⟨Z392,Z4831,(R (R Z7796 u64 64) u128 128),Z392⟩,⟨Z1354,Z6012,Z1354,Z1354⟩,⟨(R u107 Z2240 107),Z6811,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2999,(R Z7309 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z823,(R Z5381 u84 84),Z823,Z823⟩,⟨Z1560,Z6206,Z1560,Z1560⟩,⟨(R u49 Z2500 49),(R Z6930 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R (R (R (R Z3235 u31 31) u47 47) u64 64) u191 191),(R Z7403 u31 31),(R (R (R (R Z3235 u31 31) u47 47) u64 64) u191 191),(R (R (R (R Z3235 u31 31) u47 47) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4288 u84 84),Z7558,(R u1 Z38 1)⟩,⟨Z1125,Z5632,Z1125,Z1125⟩,⟨Z1886,Z6480,Z1886,Z1886⟩,⟨(R u113 Z2713 113),(R Z7045 u31 31),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4650,(R (R Z7681 u64 64) u128 128),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1251 u87 87),Z5838,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2093,Z6696,Z2093,Z2093⟩,⟨Z2876,Z7211,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z437 65),Z4874,(R (R Z7845 u64 64) u128 128),(R u65 Z437 65)⟩,⟨(R u27 Z1420 27),Z6062,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2276 107),Z6854,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3077 u64 64) u188 188),(R Z7329 u16 16),(R (R Z3077 u64 64) u188 188),(R (R Z3077 u64 64) u188 188)⟩⟩,⟨⟨Z927,(R Z5405 u84 84),Z927,Z927⟩,⟨Z1657,(R (R Z6264 u16 16) u31 31),Z1657,Z1657⟩,⟨(R u113 Z2519 113),Z6950,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3359,Z7424,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4344,Z7591,(R u65 Z71 65)⟩,⟨Z1141,Z5649,Z1141,Z1141⟩,⟨(R (R (R u38 Z1965 38) u46 46) u166 166),Z6536,(R (R (R u38 Z1965 38) u46 46) u166 166),(R (R (R u38 Z1965 38) u46 46) u166 166)⟩,⟨Z2769,(R (R Z7081 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z349 u87 87),Z4700,(R (R Z7731 u64 64) u128 128),(R Z349 u87 87)⟩,⟨Z1314,Z5858,Z1314,Z1314⟩,⟨Z2175,Z6731,Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z7244,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4898,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u93 Z1499 93),Z6102,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6888,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),(R Z7351 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z992,Z5437,Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6310,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),Z6972,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3553,Z7449,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4454,(R (R Z7622 u64 64) u128 128),(R Z162 u12 12)⟩,⟨(R u23 Z1167 23),Z5773,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2043,Z6588,Z2043,Z2043⟩,⟨Z2815,(R Z7146 u31 31),Z2815,Z2815⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),(R Z4795 u84 84),(R Z7769 u31 31),(R (R Z375 u16 16) u136 136)⟩,⟨Z1336,Z5954,Z1336,Z1336⟩,⟨(R u43 Z2217 43),(R Z6777 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2983,(R (R Z7291 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z611 76),(R Z5342 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1532,Z6148,Z1532,Z1532⟩,⟨(R (R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64) u176 176),Z6913,(R (R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64) u176 176),(R (R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64) u176 176)⟩,⟨Z3189,(R Z7378 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z1008,Z5477,Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z6356,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z6995,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3799,Z7480,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4038,Z7525,(R u65 Z24 65)⟩,⟨Z1107,Z5611,Z1107,Z1107⟩,⟨Z1870,Z6434,Z1870,Z1870⟩,⟨Z2671,Z7022,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z233 65),Z4580,Z7658,(R u65 Z233 65)⟩,⟨Z1218,Z5803,Z1218,Z1218⟩,⟨(R u38 Z2064 38),Z6660,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨Z2852,Z7189,Z2852,Z2852⟩⟩,⟨⟨Z396,Z4835,(R (R (R Z7817 u31 31) u64 64) u128 128),Z396⟩,⟨Z1358,(R (R Z6028 u64 64) u128 128),Z1358,Z1358⟩,⟨(R u43 Z2244 43),Z6819,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3028 107),(R Z7314 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5386 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),Z6222,(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R u113 Z2507 113),Z6934,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3258 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4298 u84 84),(R (R Z7566 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1129,Z5636,Z1129,Z1129⟩,⟨Z1890,(R (R Z6490 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R Z7055 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4664,(R (R Z7687 u64 64) u128 128),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1279 u29 29),Z5843,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R Z2097 u102 102),(R (R Z6706 u64 64) u128 128),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2885,Z7218,Z2885,Z2885⟩⟩,⟨⟨Z459,Z4886,(R (R Z7851 u64 64) u128 128),Z459⟩,⟨Z1428,(R Z6070 u31 31),Z1428,Z1428⟩,⟨(R u45 Z2307 45),Z6865,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3092,(R Z7334 u16 16),Z3092,Z3092⟩⟩,⟨⟨(R Z933 u84 84),(R Z5409 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1665,(R Z6282 u16 16),Z1665,Z1665⟩,⟨(R u49 Z2524 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7429,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4352,Z7599,(R u1 Z91 1)⟩,⟨Z1145,Z5754,Z1145,Z1145⟩,⟨Z1996,Z6550,Z1996,Z1996⟩,⟨Z2778,(R (R Z7094 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z353,Z4716,Z7735,Z353⟩,⟨Z1318,Z5862,Z1318,Z1318⟩,⟨(R (R Z2180 u46 46) u170 170),Z6737,(R (R Z2180 u46 46) u170 170),(R (R Z2180 u46 46) u170 170)⟩,⟨Z2959,Z7253,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z594 76),Z4902,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1506 93),Z6116,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2327 109),Z6896,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7357 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z996,Z5441,Z996,Z996⟩,⟨Z1771,(R Z6320 u31 31),Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z6976,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3561,Z7455,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4464,(R (R Z7629 u64 64) u128 128),(R Z167 u12 12)⟩,⟨(R u23 Z1202 23),Z5777,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2048,(R (R Z6598 u64 64) u128 128),Z2048,Z2048⟩,⟨Z2821,(R (R Z7162 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z380,Z4800,Z7777,Z380⟩,⟨Z1342,(R Z5968 u16 16),Z1342,Z1342⟩,⟨(R u107 Z2227 107),Z6783,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2987,(R Z7295 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z615 76),(R Z5347 u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1537,Z6162,Z1537,Z1537⟩,⟨Z2479,(R Z6918 u16 16),Z2479,Z2479⟩,⟨Z3202,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u93 Z1076 93),Z5491,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u107 Z1828 107),Z6368,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2645,(R (R Z7000 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3847,(R (R Z7487 u64 64) u128 128),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R (R Z7538 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1111,Z5615,Z1111,Z1111⟩,⟨Z1877,(R (R Z6448 u64 64) u128 128),Z1877,Z1877⟩,⟨(R Z2678 u84 84),(R (R Z7030 u64 64) u128 128),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z247,Z4588,Z7667,Z247⟩,⟨Z1227,Z5807,Z1227,Z1227⟩,⟨Z2069,Z6674,Z2069,Z2069⟩,⟨(R (R Z2864 u64 64) u184 184),Z7193,(R (R Z2864 u64 64) u184 184),(R (R Z2864 u64 64) u184 184)⟩⟩,⟨⟨Z400,Z4861,(R (R Z7826 u64 64) u128 128),Z400⟩,⟨(R (R (R u27 (R Z1383 u11 11) 27) u31 31) u155 155),(R Z6040 u16 16),(R (R (R u27 (R Z1383 u11 11) 27) u31 31) u155 155),(R (R (R u27 (R Z1383 u11 11) 27) u31 31) u155 155)⟩,⟨(R u43 Z2250 43),Z6825,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3042 107),(R Z7320 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5397 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R (R Z1648 u16 16) u31 31) u64 64) u160 160),(R Z6236 u16 16),(R (R (R (R Z1648 u16 16) u31 31) u64 64) u160 160),(R (R (R (R Z1648 u16 16) u31 31) u64 64) u160 160)⟩,⟨(R u113 Z2511 113),(R Z6938 u31 31),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3263,Z7414,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4306 u84 84),(R Z7570 u31 31),(R u65 Z63 65)⟩,⟨Z1133,Z5641,Z1133,Z1133⟩,⟨(R Z1939 u102 102),(R Z6502 u31 31),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2734,(R (R Z7060 u16 16) u31 31),Z2734,Z2734⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),Z4676,(R (R Z7696 u64 64) u128 128),(R u23 (R u15 Z308 15) 23)⟩,⟨(R Z1304 u91 91),Z5850,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2101 u102 102),Z6713,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R Z2890 u128 128),Z7227,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z483 u12 12),Z4890,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1455 76),Z6082,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2314 109),Z6875,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3099 u128 128),(R Z7339 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u27 Z945 27),(R Z5413 u84 84),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1675 u128 128),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2529 49),Z6962,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3517,Z7434,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4364,(R (R Z7604 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u23 Z1151 23),Z5758,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R (R Z2020 u47 47) u167 167),(R (R Z6566 u64 64) u128 128),(R (R Z2020 u47 47) u167 167),(R (R Z2020 u47 47) u167 167)⟩,⟨(R Z2784 u102 102),(R (R Z7117 u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z359,Z4732,(R (R (R Z7747 u31 31) u64 64) u128 128),Z359⟩,⟨Z1322,Z5866,Z1322,Z1322⟩,⟨Z2201,(R (R Z6763 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2971,Z7261,Z2971,Z2971⟩⟩,⟨⟨(R u76 Z602 76),(R Z5318 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u93 Z1513 93),Z6126,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 Z2361 109),Z6902,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7364 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1000,Z5467,Z1000,Z1000⟩,⟨(R Z1778 u102 102),Z6334,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2579 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3637,(R (R Z7460 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4556,Z7641,(R u76 Z178 76)⟩,⟨(R u23 Z1206 23),Z5781,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u38 Z2052 38),(R Z6620 u31 31),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨(R Z2835 u87 87),(R (R Z7172 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z384,Z4807,Z7783,Z384⟩,⟨Z1346,Z5980,Z1346,Z1346⟩,⟨(R u107 Z2232 107),Z6793,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2991,(R (R Z7299 u16 16) u31 31),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5351 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1546 93),Z6174,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R Z2485 u128 128),(R Z6922 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3206 u128 128),(R Z7393 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1095,Z5496,Z1095,Z1095⟩,⟨Z1849,Z6386,Z1849,Z1849⟩,⟨Z2649,Z7004,Z2649,Z2649⟩,⟨Z3868,Z7496,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4262 u84 84),(R (R Z7551 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1115,Z5621,Z1115,Z1115⟩,⟨Z1882,Z6460,Z1882,Z1882⟩,⟨(R u49 Z2682 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4608,Z7673,(R u38 (R u14 Z267 14) 38)⟩,⟨Z1247,Z5813,Z1247,Z1247⟩,⟨Z2083,(R (R Z6688 u64 64) u128 128),Z2083,Z2083⟩,⟨Z2869,Z7203,Z2869,Z2869⟩⟩,⟨⟨Z404,Z4865,(R (R Z7836 u64 64) u128 128),Z404⟩,⟨(R u27 Z1414 27),Z6048,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z6847 u64 64) u128 128),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R (R Z3073 u64 64) u188 188),(R Z7325 u16 16),(R (R Z3073 u64 64) u188 188),(R (R Z3073 u64 64) u188 188)⟩⟩,⟨⟨Z905,(R Z5401 u84 84),Z905,Z905⟩,⟨Z1652,(R Z6248 u16 16),Z1652,Z1652⟩,⟨(R u113 Z2515 113),Z6944,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3326,Z7419,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4312 u84 84),Z7576,(R u65 Z67 65)⟩,⟨Z1137,Z5645,Z1137,Z1137⟩,⟨(R u38 Z1956 38),Z6528,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u38 Z2754 38),(R Z7066 u16 16),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨Z330,Z4688,(R (R (R Z7711 u31 31) u64 64) u128 128),Z330⟩,⟨Z1310,Z5854,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6722,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),Z7236,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4894,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1494 93),Z6092,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R (R Z6883 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3103 u128 128),(R Z7343 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z5417 u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6300,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),Z6967,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3547,(R (R Z7443 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4444,Z7613,(R u65 Z130 65)⟩,⟨(R u23 Z1158 23),Z5769,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2028,Z6578,Z2028,Z2028⟩,⟨Z2795,Z7131,Z2795,Z2795⟩⟩,⟨⟨Z366,(R Z4790 u84 84),(R (R Z7762 u64 64) u128 128),Z366⟩,⟨Z1326,Z5870,Z1326,Z1326⟩,⟨Z2205,(R Z6769 u16 16),Z2205,Z2205⟩,⟨Z2976,(R (R Z7277 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z607 76),(R Z5323 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1517 93),(R Z6138 u31 31),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6906,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3176,(R (R (R Z7369 u16 16) u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z1004,Z5471,Z1004,Z1004⟩,⟨(R Z1782 u102 102),Z6344,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2605 113),Z6990,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3756,Z7474,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4568,Z7645,(R Z190 u84 84)⟩,⟨(R u23 Z1210 23),Z5785,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2056,Z6634,Z2056,Z2056⟩,⟨(R Z2839 u87 87),(R Z7176 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z388,Z4811,(R (R Z7790 u64 64) u128 128),Z388⟩,⟨Z1350,Z5996,Z1350,Z1350⟩,⟨(R u107 Z2236 107),Z6801,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2995,(R Z7303 u16 16),Z2995,Z2995⟩⟩,⟨⟨(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46) u142 142),(R Z5377 u84 84),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46) u142 142),(R (R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46) u142 142)⟩,⟨(R u93 Z1552 93),Z6190,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2492 49),(R Z6926 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3210 u128 128),Z7398,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z1099,Z5501,Z1099,Z1099⟩,⟨(R Z1858 u164 164),(R (R Z6398 u64 64) u128 128),(R Z1858 u164 164),(R Z1858 u164 164)⟩,⟨Z2653,(R (R Z7008 u64 64) u128 128),Z2653,Z2653⟩,⟨Z4010,Z7506,Z4010,Z4010⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39446 ok39446)
