import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s40375 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 103365233541158) (lf 57349)) (node (lf 88521357582479) (lf 1135014321366990912) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111747289221) (lf 1008919578711687246) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925315) (lf 140751649783858) (lf 1925315) (lf 1925315))) (node (node (lf 40134926082057) (lf 3375437) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 7379562399781945344016) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688531386436) (lf 1044951121154342920) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040943787) (lf 1071984268823871592) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 3506557) (lf 43432789811215) (lf 43432789811215)) (node (lf 130854635782310) (lf 9371900836136794882072) (lf 130854635782310) (lf 130854635782310)) (node (lf 679955) (lf 1004410478975811604) (lf 679955) (lf 679955)) (node (lf 2007157) (lf 7674701293364533772296) (lf 2007157) (lf 2007157))) (node (node (lf 10268876947) (lf 900827139132686376) (lf 10268876947) (lf 10268876947)) (node (lf 139100906021037) (lf 7527172394363048755240) (lf 139100906021037) (lf 139100906021037)) (node (lf 614427) (lf 122606686961702) (lf 614427) (lf 614427)) (node (lf 139104664527037) (lf 936830091722686484) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204363) (lf 3227941) (lf 130854501072944) (lf 1204363)) (node (lf 123708011454609) (lf 1135023667417153620) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893165191) (lf 8265060184905422045248) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 134155384815672) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111941) (lf 3359063) (lf 110512261111941) (lf 110512261111941)) (node (lf 128104447402121) (lf 7379409281792660979736) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 1004400582834143244) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 720652915320127496) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706439) (lf 107214867136528) (lf 13892706439) (lf 13892706439)) (node (lf 1990835) (lf 1008900885134966814) (lf 1990835) (lf 1990835)) (node (lf 9003002017000365523092) (lf 14966587440) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 87970325921804) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 105564659540032) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 113262181318734) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 140751649685542) (lf 2056347) (lf 2056347)) (node (lf 9445881518900173848766) (lf 114359947362352) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 1071964470836232248) (lf 9463472261)) (node (lf 1315106069458231330) (lf 7822104113566684741648) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 110514274869385) (lf 8265096218100487585864) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 17181597884) (lf 15638257831) (lf 15638257831))) (node (node (lf 10403029131) (lf 3195235) (lf 10403029131) (lf 10403029131)) (node (lf 129205167038635) (lf 864785696656195608) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412365) (lf 950349690858405902) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958123) (lf 855771899257929736) (lf 1958123) (lf 1958123))) (node (node (lf 10035389090457605750796) (lf 900803493190197272) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103366039732372) (lf 9371810767442782191646) (lf 103366039732372) (lf 103366039732372)) (node (lf 1777815) (lf 130856850292846) (lf 1777815) (lf 1777815)) (node (lf 1693418338862694456) (lf 1071933684510556172) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10330573028832560971784) (lf 105565599064128) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028272) (lf 1144024268058640456) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826975) (lf 1071972721200316458) (lf 1826975) (lf 1826975)) (node (lf 3227907) (lf 107764757299268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 9002947964452679057476) (lf 10134560903)) (node (lf 10847144904496058220550) (lf 102266125287440) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7181295691) (lf 116009215262728) (lf 7181295691) (lf 7181295691)) (node (lf 15638241449) (lf 1044957722250641476) (lf 15638241449) (lf 15638241449))) (node (node (lf 95117487743115) (lf 3342709) (lf 95117487743115) (lf 95117487743115)) (node (lf 846771849111306380) (lf 7379562404179991855128) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206735) (lf 122606285127700) (lf 15101206735) (lf 15101206735)) (node (lf 17248919785) (lf 103363220209672) (lf 17248919785) (lf 17248919785))) (node (node (lf 936836693155233928) (lf 864780749256523806) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362543129) (lf 1144008874627416104) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 950367284521107492) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 78069084061710) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579275) (lf 138550948364323) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 954868686601748544) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 129756532932656) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 747687701855387684) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3440925) (lf 103365501911082) (lf 155655)) (node (lf 8191210140627843104910) (lf 927851487487967304) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 1135023666813173844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 116011630624824) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869320014209028) (lf 3490125) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061861) (lf 9371810759746200797200) (lf 31339370061861) (lf 31339370061861)) (node (lf 12249124497688531337228) (lf 1071972718918615048) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941613) (lf 140753059340392) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 3408255) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416572945) (lf 837761900271173662) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 1062965520469164052) (lf 1728659) (lf 1728659)) (node (lf 8389566565) (lf 8781587002582412951560) (lf 8389566565) (lf 8389566565))) (node (node (lf 117108257235077) (lf 954855485616750627) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091053) (lf 7822338313941447966760) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 116011094556710) (lf 1810643) (lf 1810643)) (node (lf 9445872513899808129212) (lf 9002947938064399990804) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 140750642249776) (lf 7158066364012550996100)) (node (lf 1008911880453079184) (lf 1144037459110920227) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 8265069192104676802624) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 116011631607876) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 3359067) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 9371657641756916432920) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 61028197523471) (lf 1004407179904008204) (lf 61028197523471) (lf 61028197523471)) (node (lf 16980484269) (lf 1152998479547695112) (lf 16980484269) (lf 16980484269))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308986035) (lf 900822190659272734) (lf 16308986035) (lf 16308986035)) (node (lf 680007) (lf 14161510560) (lf 680007) (lf 680007)) (node (lf 17114783987) (lf 1044923083876270092) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546503) (lf 113262785298510) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 139650460385406) (lf 12819325087) (lf 12819325087)) (node (lf 16980386013) (lf 950357389318963242) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002305) (lf 855781796473192498) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10000375941) (lf 3227955) (lf 1062977062656868408) (lf 10000375941)) (node (lf 11611218085) (lf 774706006990241808) (lf 11611218085) (lf 11611218085)) (node (lf 128106595131529) (lf 9371900864724097204300) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 950373883335802942) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 129205167022219) (lf 954857689203769368) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750412305) (lf 122605076414478) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 1098966279136378888) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417992845) (lf 954852741401444376) (lf 88520417992845) (lf 88520417992845)) (node (lf 1098981675118133396) (lf 9298113863140357341214) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1827015) (lf 1004393987374891044) (lf 1827015) (lf 1827015)) (node (lf 2056315) (lf 7674728317161321299980) (lf 2056315) (lf 2056315))) (node (node (lf 119307280490633) (lf 109964250529864) (lf 119307280490633) (lf 119307280490633)) (node (lf 141300197744801) (lf 954876382243618894) (lf 141300197744801) (lf 141300197744801)) (node (lf 193520556818520) (lf 122607492284464) (lf 193520556818520) (lf 193520556818520)) (node (lf 3293443) (lf 882809991307231294) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 15503532199) (lf 954857688666898448) (lf 15503532199) (lf 15503532199)) (node (lf 15772262603) (lf 950350789967396872) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 1098994320709419076) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787525) (lf 3424633) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062952877763625100) (lf 8265006119719660945432) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027432137) (lf 1004393986301149204) (lf 14027432137) (lf 14027432137)) (node (lf 140753462198504) (lf 7674647250169005228040) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 3422724115) (lf 954870333990141982) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 927843789094633512) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 1004417077119418404) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 936852086116188174) (lf 2072701) (lf 2072701))) (node (node (lf 837756402512576650) (lf 139650460008483) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412161093) (lf 918844287629230152) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 17181696048) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 1044925280483147812) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 114354578456624) (lf 1138821)) (node (lf 106113677910169) (lf 927853686511222860) (lf 106113677910169) (lf 106113677910169)) (node (lf 5302198343) (lf 1144052856300486780) (lf 5302198343) (lf 5302198343)) (node (lf 7852630117) (lf 122609505796152) (lf 7852630117) (lf 7852630117))) (node (node (lf 92919001325703) (lf 3440975) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999397) (lf 9371900831738748370960) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323533) (lf 1004380791624548364) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441399517284) (lf 1099008065611399276) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9731956871) (lf 3539327) (lf 9731956871) (lf 9731956871)) (node (lf 167130062790672) (lf 8264898036627138740254) (lf 167130062790672) (lf 167130062790672)) (node (lf 12544182333624451366932) (lf 140751649538068) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 139104664576213) (lf 639588116121894924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 1237015) (lf 1237015)) (node (lf 174826644299806) (lf 9298113868637915480104) (lf 174826644299806) (lf 174826644299806)) (node (lf 1827019) (lf 950373881725190182) (lf 1827019) (lf 1827019)) (node (lf 69827243663423) (lf 90170691354660) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 127555966140472) (lf 2483101701)) (node (lf 352291) (lf 1144052852273938467) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 9298113881832055013440) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 127557510332520) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 163830118498314) (lf 7379454317788934766616) (lf 163830118498314) (lf 163830118498314)) (node (lf 100949364644900102929432590) (lf 1044957718492545036) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 7674485120582419595272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 756688304778575896) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443220147) (lf 1008908581716361246) (lf 16443220147) (lf 16443220147)) (node (lf 974919) (lf 116011631378500) (lf 974919) (lf 974919)) (node (lf 2023655) (lf 140748226920460) (lf 2023655) (lf 2023655))) (node (node (lf 31337759301653) (lf 123156846370912) (lf 31337759301653) (lf 31337759301653)) (node (lf 140200551866527) (lf 954868685662224448) (lf 140200551866527) (lf 140200551866527)) (node (lf 1135030266232471756) (lf 122608164356138) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17249050849) (lf 104464342564920) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221666949) (lf 3211577) (lf 936856487249707076) (lf 13221666949)) (node (lf 15369314469) (lf 8264852992934283558928) (lf 15369314469) (lf 15369314469)) (node (lf 8560226109437932765320) (lf 9371954909019137376334) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274537) (lf 1071972722542493758) (lf 7047274537) (lf 7047274537))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 864793393237590040) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 950367283044712462) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718439) (lf 7674584199774221926408) (lf 17114718439) (lf 17114718439))) (node (node (lf 114909770817679) (lf 1144003925751349272) (lf 114909770817679) (lf 114909770817679)) (node (lf 104465551376534) (lf 9372080983420424912926) (lf 104465551376534) (lf 104465551376534)) (node (lf 1630359) (lf 950357388916310052) (lf 1630359) (lf 1630359)) (node (lf 8523833459) (lf 1153035863212032012) (lf 8523833459) (lf 8523833459))) (node (node (lf 972865490711134356) (lf 112163273785420) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1153027620231151776) (lf 1135023665873649748) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709622460577) (lf 14161510448) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 936856485370658884) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666164743) (lf 3293509) (lf 22541666164743) (lf 22541666164743)) (node (lf 1892519) (lf 864793392700719120) (lf 1892519) (lf 1892519)) (node (lf 8634004080183119200394) (lf 950357387037261832) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255299691) (lf 1044957723055947856) (lf 8255299691) (lf 8255299691))) (node (node (lf 918813498284261508) (lf 3539321) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819193999) (lf 8265042148516679974936) (lf 12819193999) (lf 12819193999)) (node (lf 14027432081) (lf 122605479002132) (lf 14027432081) (lf 14027432081)) (node (lf 140753327947984) (lf 1062924286098341896) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 7748434236364146507923) (lf 107213927809064) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 1144016571208810536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368537) (lf 1062972118612672548) (lf 14564368537) (lf 14564368537)) (node (lf 208915598884972) (lf 1153035863346249742) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 19059130380) (lf 900827140743299136) (lf 19059130380) (lf 19059130380)) (node (lf 97926681115941660810297348) (lf 1135017069743407176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 950367285460631602) (lf 1925349) (lf 1925349)) (node (lf 3178773) (lf 1044925280483213348) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 17180327984) (lf 1138823)) (node (lf 123708011454623) (lf 1008922871206674467) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893181639) (lf 8265042170506912530496) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 129757338239032) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3424597) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128457) (lf 6198817661073102192664) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707800064226900869260) (lf 1004393985764278284) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726093) (lf 140753461993582) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671480971) (lf 107213927612432) (lf 10671480971) (lf 10671480971)) (node (lf 1378164161560985618) (lf 900814494077878302) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9003002018649834406084) (lf 122606553661476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549861) (lf 7674512144379207122956) (lf 16980549861) (lf 16980549861))) (node (node (lf 2080563219) (lf 12483657795) (lf 2080563219) (lf 2080563219)) (node (lf 106115691405471) (lf 9372080988917983051816) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056403) (lf 1062972118746890278) (lf 2056403) (lf 2056403)) (node (lf 14093884494345342271550) (lf 140748898172970) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 140750239547448) (lf 4630618117)) (node (lf 1400995) (lf 6198790635077291409424) (lf 1400995) (lf 1400995)) (node (lf 99135754527523827993837576) (lf 9372081002112122585152) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927719) (lf 130856045215854) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 12550774955) (lf 8264898033328603856920) (lf 12550774955) (lf 12550774955)) (node (lf 8781650092566125265038) (lf 140752454778892) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 747685508200841224) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44533509398541) (lf 107214867202072) (lf 44533509398541) (lf 44533509398541)) (node (lf 12684927125) (lf 7527136360068471586846) (lf 12684927125) (lf 12684927125)) (node (lf 1777875) (lf 127558315409512) (lf 1777875) (lf 1777875)) (node (lf 7852597305) (lf 1153019370537369612) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330573011789929414664) (lf 139649520787582) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 918844286689706056) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 950373881993625642) (lf 778271) (lf 778271)) (node (lf 1157564759124213952) (lf 129753110380600) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1006706695) (lf 3244351) (lf 1062963873886077008) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 837761899331649552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 950337595827666952) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 140751649882174) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140957189) (lf 3162479) (lf 1140957189) (lf 1140957189)) (node (lf 103915460010125) (lf 954865385785163800) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858316945) (lf 1062965520066510862) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040960209) (lf 7674593206973476683784) (lf 16040960209) (lf 16040960209))) (node (node (lf 720655664502898824) (lf 102265184870430) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135252682260630) (lf 918828893258481704) (lf 135252682260630) (lf 135252682260630)) (node (lf 6510288981) (lf 116011094540324) (lf 6510288981) (lf 6510288981)) (node (lf 16980599019) (lf 1098966279539032078) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 116560715481155) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1144052855360962684) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 122608700391472) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178765) (lf 140751448309840) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 40133852209157) (lf 40133852209157)) (node (lf 31338833174565) (lf 954865385248292880) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 122608164077576) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1098994321514725456) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 16040583335) (lf 7822347312344609701912) (lf 16040583335) (lf 16040583335)) (node (lf 15101206673) (lf 116011094409236) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 936852085713534984) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893637) (lf 107214867333160) (lf 1677893637) (lf 1677893637)) (node (lf 106115557187757) (lf 7822284270745919422504) (lf 106115557187757) (lf 106115557187757)) (node (lf 680011) (lf 1099000915631702052) (lf 680011) (lf 680011)) (node (lf 141304224719069) (lf 936836693356052500) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10551960982613777399830) (lf 954870336271843392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 112713432342661) (lf 1008918479200059468) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1062965522482430002) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 936852087592583204) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 90117) (lf 3522841) (lf 1044926379994841126) (lf 90117)) (node (lf 105014166282383) (lf 1144019869408149568) (lf 105014166282383) (lf 105014166282383)) (node (lf 125907840311429) (lf 1135020368278290510) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990851) (lf 14161510456) (lf 1990851) (lf 1990851))) (node (node (lf 79790579942186610048679940) (lf 3391821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 7527136352371890192400) (lf 31338833174537) (lf 31338833174537)) (node (lf 12248998395249496195084) (lf 1044957718224109576) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16846250155) (lf 1099005866588143720) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789794827) (lf 3539325) (lf 43432789794827) (lf 43432789794827)) (node (lf 130853293572238) (lf 9371954879332323426328) (lf 130853293572238) (lf 130853293572238)) (node (lf 1745107) (lf 936830091924209684) (lf 1745107) (lf 1745107)) (node (lf 8389566579) (lf 7674728314962298044424) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108257235091) (lf 918826688060915747) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953559213) (lf 7600959370658021179432) (lf 12953559213) (lf 12953559213)) (node (lf 1007643) (lf 950357389050527782) (lf 1007643) (lf 1007643)) (node (lf 9445872513900345131228) (lf 1044916484390191124) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335435) (lf 3260709) (lf 134153036005424) (lf 1335435)) (node (lf 864779649745617040) (lf 1144030864524427348) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503777927) (lf 9298077853035035983936) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 17181597752) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 3424599) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 7526983234382605828120) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 122604942196748) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676941) (lf 630578717843881992) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892837519) (lf 864780748316999696) (lf 13892837519) (lf 13892837519)) (node (lf 12550824083) (lf 1135001674701570078) (lf 12550824083) (lf 12550824083)) (node (lf 729159) (lf 10738098232) (lf 729159) (lf 729159)) (node (lf 974963) (lf 103364831576076) (lf 974963) (lf 974963))) (node (node (lf 1253527) (lf 107215270019136) (lf 1253527) (lf 1253527)) (node (lf 17114341567) (lf 116560716202068) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 140752454991910) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 134151156957232) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3326257) (lf 1098986069003108408) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 9297843639466133225488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 9371900862525073948744) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 17181696188) (lf 16577847527) (lf 16577847527))) (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 900814493675225112) (lf 12550758539) (lf 12550758539)) (node (lf 44535523155985) (lf 1004392886386851854) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718439) (lf 936836692550746120) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605750792) (lf 900827138058944536) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 134153036513444) (lf 9371846796239801221150) (lf 134153036513444) (lf 134153036513444)) (node (lf 1728711) (lf 17181179987) (lf 1728711) (lf 1728711)) (node (lf 13872483031964266987576) (lf 140746884055052) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 88520954929289) (lf 107215270133824) (lf 88520954929289) (lf 88520954929289)) (node (lf 1441187619047669808) (lf 954875282731991116) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1843297) (lf 1098994318964588586) (lf 1843297) (lf 1843297)) (node (lf 3252619) (lf 114361827065936) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 1153035866970128452) (lf 11208302727)) (node (lf 10847144904496058220550) (lf 864785696119324688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 122606285029384) (lf 5302214667) (lf 5302214667)) (node (lf 128108474212521) (lf 1062972120760156228) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112709673787531) (lf 3252619) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763674276) (lf 7527136356769936703512) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085573265) (lf 950349691261059092) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906709713) (lf 936823494652854280) (lf 15906709713) (lf 15906709713))) (node (node (lf 936836693155217544) (lf 878307491057238046) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3825541145) (lf 864793394311331880) (lf 3825541145) (lf 3825541145)) (node (lf 794713) (lf 1004410480049553444) (lf 794713) (lf 794713)) (node (lf 16846315707) (lf 103363622862862) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550660251) (lf 138550948683900) (lf 12550660251) (lf 12550660251)) (node (lf 1630403) (lf 1008911882130292800) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 129757338239024) (lf 876645) (lf 876645)) (node (lf 3293455) (lf 8560036937906308562980) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 103366038798384) (lf 155659)) (node (lf 8191210140627843072142) (lf 954873085252239432) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1144030866067931220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 122608700391480) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432583) (lf 3539277) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786647049) (lf 7822320286348798918672) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1098994316682887176) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 140753059438696) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956875) (lf 3441023) (lf 9731956875) (lf 9731956875)) (node (lf 1369129474381381648) (lf 7084306415907579953182) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1744981) (lf 1062972117538930708) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 9002947931467330224136) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295441557) (lf 954855485616971816) (lf 14295441557) (lf 14295441557)) (node (lf 1135012671898730668) (lf 8265060171711282511912) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1810635) (lf 122608164323366) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 1153035863748902932) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3211559) (lf 936846584397103154) (lf 1089541)) (node (lf 1008911880453030032) (lf 1144037461594194016) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 57729259986953) (lf 9298086860234290741312) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 122608701374532) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 3391835) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127554691580040) (lf 774711505085333528) (lf 127554691580040) (lf 127554691580040)) (node (lf 100949364644900102929465414) (lf 1004410478438940684) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 720654014831771656) (lf 15906480301) (lf 15906480301))) (node (node (lf 26939175854093) (lf 1135014318145765392) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308920467) (lf 918836589168787486) (lf 16308920467) (lf 16308920467)) (node (lf 974931) (lf 14966816928) (lf 974931) (lf 974931)) (node (lf 2023667) (lf 1062937482385784844) (lf 2023667) (lf 2023667))) (node (node (lf 1302679) (lf 116559775957027) (lf 1302679) (lf 1302679)) (node (lf 17114325179) (lf 900825490133680192) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 116009885696042) (lf 14832804045) (lf 14832804045)) (node (lf 17249067233) (lf 1062947379332612146) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074117765) (lf 3277107) (lf 1099005860212703288) (lf 11074117765)) (node (lf 95119098552453) (lf 837756401773428752) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035209) (lf 8265096221399022469198) (lf 128107132035209) (lf 128107132035209)) (node (lf 9076870068535266164902) (lf 1044957721847988286) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 1008900884732313624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395977) (lf 116011094360078) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089199) (lf 738665108900970504) (lf 2089199) (lf 2089199))) (node (node (lf 114908697059469) (lf 954870333587488792) (lf 114908697059469) (lf 114908697059469)) (node (lf 134153036398740) (lf 9371900839435329765406) (lf 134153036398740) (lf 134153036398740)) (node (lf 2023647) (lf 950352990869733412) (lf 2023647) (lf 2023647)) (node (lf 8523849851) (lf 1153029266142167052) (lf 8523849851) (lf 8523849851))) (node (node (lf 119307817394313) (lf 112162668904483) (lf 119307817394313) (lf 119307817394313)) (node (lf 141300197728417) (lf 1135020367338766414) (lf 141300197728417) (lf 141300197728417)) (node (lf 193520556818512) (lf 5570494512) (lf 193520556818512) (lf 193520556818512)) (node (lf 3318163) (lf 936853186835775550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766215) (lf 1008900884195442704) (lf 11342766215) (lf 11342766215)) (node (lf 13758980235) (lf 950352988990685192) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 1099000917779185732) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819194023) (lf 9298023787849274884120) (lf 12819194023) (lf 12819194023)) (node (lf 114912724066449) (lf 950352989795991572) (lf 114912724066449) (lf 114912724066449)) (node (lf 130857723298000) (lf 103363220275208) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3422740499) (lf 1008895937332641822) (lf 3422740499) (lf 3422740499)) (node (lf 7010609527555859234970) (lf 954865386858905640) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 729113) (lf 1044951123033391140) (lf 729113) (lf 729113)) (node (lf 68727732084845) (lf 1062952875682791438) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1812111373) (lf 139650460311678) (lf 1812111373) (lf 1812111373)) (node (lf 55531042054213) (lf 927851486883987528) (lf 55531042054213) (lf 55531042054213)) (node (lf 942187) (lf 116010422566962) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 140748494602276) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 127550328602672) (lf 1204357)) (node (lf 123705863954585) (lf 954875282128011340) (lf 123705863954585) (lf 123705863954585)) (node (lf 6912811079) (lf 7527172407557188288576) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 127557509644344) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3457359) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 9298167898639304491024) (lf 57727112224777) (lf 57727112224777)) (node (lf 130305886822541) (lf 1004384090159480844) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639370194860933196) (lf 1099008066416705644) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 10671497359) (lf 13087752227) (lf 10671497359) (lf 10671497359)) (node (lf 1369129474381381648) (lf 9371702681051725103134) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 12544308436063486623764) (lf 140752454844436) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549875) (lf 846754804666581004) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910035) (lf 1135014319756378152) (lf 1677910035) (lf 1677910035)) (node (lf 174830805057599) (lf 9371900844932887904296) (lf 174830805057599) (lf 174830805057599)) (node (lf 2056415) (lf 1004417077253636134) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 855774099891798052) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 129754989428792) (lf 4630585349)) (node (lf 417827) (lf 1144052854756982908) (lf 417827) (lf 417827)) (node (lf 57729796874249) (lf 9371900858127027437632) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 127558315638888) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399558) (lf 3375457) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 163834346430498) (lf 7527028270378879615000) (lf 163834346430498) (lf 163834346430498)) (node (lf 8781650092566125297862) (lf 1062972117002059788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298226494919463764140) (lf 1152999579059339272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398543) (lf 102264782217240) (lf 44533509398543) (lf 44533509398543)) (node (lf 12013838485) (lf 1135009371282964510) (lf 12013838485) (lf 12013838485)) (node (lf 581655) (lf 114359947386960) (lf 581655) (lf 581655)) (node (lf 7986913385) (lf 1153011673955860492) (lf 7986913385) (lf 7986913385))) (node (node (lf 31337759301641) (lf 123158389948512) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564831) (lf 1008911881190768704) (lf 1564831) (lf 1564831)) (node (lf 794719) (lf 1004407181917274154) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 107762877497400) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221798021) (lf 3309881) (lf 1044942878306795588) (lf 13221798021)) (node (lf 11611185285) (lf 9297870661063897497616) (lf 11611185285) (lf 11611185285)) (node (lf 8560262138234951729288) (lf 9371954912317672259668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258185) (lf 1071979319612260414) (lf 7047258185) (lf 7047258185))) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 103915460059277) (lf 900822190256619544) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858317001) (lf 950373880114577422) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718415) (lf 1153011673687425032) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417976457) (lf 1144021517937393688) (lf 88520417976457) (lf 88520417976457)) (node (lf 135252682358950) (lf 102266125484072) (lf 135252682358950) (lf 135252682358950)) (node (lf 2023575) (lf 1004400584444756004) (lf 2023575) (lf 2023575)) (node (lf 8523833451) (lf 1153049057351761932) (lf 8523833451) (lf 8523833451))) (node (node (lf 972861642219094152) (lf 113262785413198) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1153027620231151776) (lf 1144030865128407124) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 141302345441441) (lf 14966816816) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178761) (lf 140750643003460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852209159) (lf 3342661) (lf 40133852209159) (lf 40133852209159)) (node (lf 15503515783) (lf 900822189719748624) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 116007603994632) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 1071972723750453328) (lf 7449960491) (lf 7449960491))) (node (node (lf 918828891648401546) (lf 3187075) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040583339) (lf 9371846792941266337816) (lf 16040583339) (lf 16040583339)) (node (lf 15101206729) (lf 950357387842568212) (lf 15101206729) (lf 15101206729)) (node (lf 7852679219) (lf 140746615619592) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 102265856000035) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 7379562412976084877352) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101272265) (lf 1071972720797663268) (lf 15101272265) (lf 15101272265)) (node (lf 208915598835820) (lf 1153055654555844622) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 19059081228) (lf 918839888039215168) (lf 19059081228) (lf 19059081228)) (node (lf 97926681115943859833552900) (lf 1144024268998164552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 1004410480989077554) (lf 1990885) (lf 1990885)) (node (lf 3227925) (lf 1062939679261130788) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 114361826410544) (lf 1204359)) (node (lf 106113677861009) (lf 1008922875703066708) (lf 106113677861009) (lf 106113677861009)) (node (lf 15503794375) (lf 9298059838636526469184) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 130856044576824) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999369) (lf 774706007527112728) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 950352989259120652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726061) (lf 140753462091886) (lf 15906726061) (lf 15906726061))) (node (node (lf 113810124955787) (lf 102264245346320) (lf 113810124955787) (lf 113810124955787)) (node (lf 1378164161560985618) (lf 918828892587393054) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 8117540287063797563540) (lf 122606687879206) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549845) (lf 1153002877862707212) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080563207) (lf 13087752364) (lf 2080563207) (lf 2080563207)) (node (lf 1581247) (lf 105565599924288) (lf 1581247) (lf 1581247)) (node (lf 1728667) (lf 1071972720931880998) (lf 1728667) (lf 1728667)) (node (lf 9445881521099734106334) (lf 10737877040) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 936856480001851448) (lf 2483200005)) (node (lf 1466531) (lf 774702708455309328) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 9371864833728054919240) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 130856850522222) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 11611234443) (lf 9297915701458217795608) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 950340894765252622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740300103782) (lf 765699906710355976) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 44533509398537) (lf 864780748853870616) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443220133) (lf 7600923336363444011038) (lf 16443220133) (lf 16443220133)) (node (lf 1827033) (lf 129756533358700) (lf 1827033) (lf 1827033)) (node (lf 7047159865) (lf 103363488710668) (lf 7047159865) (lf 7047159865))) (node (node (lf 10330573028832560988180) (lf 139651064365182) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 927851485944463432) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 1044951123436044330) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 134151156957240) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3326271) (lf 1098992670905106512) (lf 2617319431)) (node (lf 1368103) (lf 7084306408210998558736) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1004380791356112904) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 140752455188542) (lf 15638257865) (lf 15638257865))) (node (node (lf 5167521805) (lf 3285391) (lf 5167521805) (lf 5167521805)) (node (lf 130304812884133) (lf 1008908581313708056) (lf 130304812884133) (lf 130304812884133)) (node (lf 123709085573321) (lf 1062972117136277518) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248936169) (lf 8560036922513145774088) (lf 17248936169) (lf 17248936169))) (node (node (lf 7674566190327676371080) (lf 102265521422366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989973884518550) (lf 954857690277511208) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5973385289) (lf 122608164306980) (lf 5973385289) (lf 5973385289)) (node (lf 16980598971) (lf 140748226936846) (lf 16980598971) (lf 16980598971))) (node (node (lf 253979) (lf 116561320296532) (lf 253979) (lf 253979)) (node (lf 565315) (lf 900825491073204288) (lf 565315) (lf 565315)) (node (lf 9445746397716005191840) (lf 114354779979824) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195149) (lf 140753058922600) (lf 3195149) (lf 3195149)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 1008908580776837136) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 1004407179635572744) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 140751650029648) (lf 15906726059) (lf 15906726059))) (node (node (lf 17043571204107) (lf 3416479) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040386703) (lf 9371873814539030609944) (lf 16040386703) (lf 16040386703)) (node (lf 8265082710607389065360) (lf 122608164175892) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16846348531) (lf 1044938476770623496) (lf 16846348531) (lf 16846348531))) (node (node (lf 5704458261) (lf 864783498371137576) (lf 5704458261) (lf 5704458261)) (node (lf 139101174472891) (lf 8265006128515753967656) (lf 139101174472891) (lf 139101174472891)) (node (lf 1007699) (lf 140751649669156) (lf 1007699) (lf 1007699)) (node (lf 141304224719037) (lf 140748226986004) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551960982613777399822) (lf 1008911880586788928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 1135019268766662732) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 1062972119552196658) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 91263223595046) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 936852087726800934) (lf 155653)) (node (lf 8191075032088930599054) (lf 1144021520621748288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 1144027567533047886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 14966816824) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605864921497911300) (lf 3440973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 7600923328666862616592) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124497688531386380) (lf 1062965519663857672) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15772246187) (lf 1099005867393450088) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794823) (lf 3359103) (lf 43432789794823) (lf 43432789794823)) (node (lf 130854635782286) (lf 9372080980121890029592) (lf 130854635782286) (lf 130854635782286)) (node (lf 1728707) (lf 1044951121959649300) (lf 1728707) (lf 1728707)) (node (lf 7852679253) (lf 8560226073697495678984) (lf 7852679253) (lf 7852679253))) (node (node (lf 14295408787) (lf 918826688061136936) (lf 14295408787) (lf 14295408787)) (node (lf 16980123837) (lf 7822320299542938452008) (lf 16980123837) (lf 16980123837)) (node (lf 12765696389844098957338) (lf 116009617260582) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 9445872513900345131196) (lf 7674728321559367811092) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597579) (lf 3309861) (lf 17181409328) (lf 1597579)) (node (lf 1008894837821472912) (lf 1144030866671910996) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8486430125394151096454) (lf 9371864829330008408128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 17181696056) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 3473751) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919873962120) (lf 7600770210677578252312) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197556295) (lf 122608164110348) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676909) (lf 846753704886501384) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600770206283894702214) (lf 878307490117713936) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16308986035) (lf 1144008873956327454) (lf 16308986035) (lf 16308986035)) (node (lf 974937) (lf 14161281080) (lf 974937) (lf 974937)) (node (lf 1040503) (lf 882793497290637324) (lf 1040503) (lf 1040503))) (node (node (lf 10671546515) (lf 109964250415176) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117023) (lf 123157785968736) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 116009885630506) (lf 15101305045) (lf 15101305045)) (node (lf 17249067261) (lf 17181179952) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 140750642249784) (lf 11074084997)) (node (lf 10773348921001831055364) (lf 9371630615761105649680) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455598217) (lf 9371954905720602493000) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 950367286265937982) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 3260771) (lf 13624254603) (lf 13624254603)) (node (lf 15772115115) (lf 918828892184739864) (lf 15772115115) (lf 15772115115)) (node (lf 53331750412361) (lf 950352989393338382) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 1044923083607834632) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389090457605734408) (lf 918817891967852568) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134153036513428) (lf 7822347315643144585246) (lf 134153036513428) (lf 134153036513428)) (node (lf 2023635) (lf 17181696160) (lf 2023635) (lf 2023635)) (node (lf 1693418338057388088) (lf 936852085981970444) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 88520954912905) (lf 109963645616163) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926222979120) (lf 1135019267827138636) (lf 175926222979120) (lf 175926222979120)) (node (lf 1585320401457315920) (lf 1099000916034355242) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260675) (lf 127555966599272) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 1153049061109858372) (lf 13355786375)) (node (lf 1384615) (lf 900814493138354192) (lf 1384615) (lf 1384615)) (node (lf 99740291179273090748661770) (lf 950349690455752712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638012073) (lf 1071972722945146948) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552835723) (lf 3375481) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 7600923333064909127704) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448465) (lf 1004392886789505044) (lf 14027448465) (lf 14027448465)) (node (lf 17248919761) (lf 1044909887320358920) (lf 17248919761) (lf 17248919761))) (node (node (lf 1204243) (lf 918823944785068062) (lf 1204243) (lf 1204243)) (node (lf 1405158271937216536) (lf 900822191330361384) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 6510288921) (lf 936838888017231908) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 936826793187737614) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 138550948364355) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1135012671696896064) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 130856849883184) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 90163711967268) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 12616925232) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 1135017070347386952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 1135030263882940512) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 114354779979832) (lf 7852597349) (lf 7852597349))) (node (node (lf 92918464454791) (lf 3359055) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128485) (lf 9371846788543219826704) (lf 57727649128485) (lf 57727649128485)) (node (lf 130306155323589) (lf 1099000913752653832) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792429645) (lf 1071986467847127148) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 113809185431691) (lf 3473791) (lf 113809185431691) (lf 113809185431691)) (node (lf 167130062790696) (lf 7527028273677414498334) (lf 167130062790696) (lf 167130062790696)) (node (lf 64327135043605) (lf 1071972719723921428) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564565) (lf 1153035862943596552) (lf 7852564565) (lf 7852564565))) (node (node (lf 14295408773) (lf 954870334661230632) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 9371864816135868874792) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 950367284655325222) (lf 2056413) (lf 2056413)) (node (lf 9445872510601273245884) (lf 1153055654958497812) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 872488965) (lf 3227943) (lf 104466221613112) (lf 872488965)) (node (lf 303139) (lf 1144037459110920259) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 9371873836529263165504) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 116012436914256) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 3440987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127554691563656) (lf 837761899868520472) (lf 127554691563656) (lf 127554691563656)) (node (lf 100948774286038799349235726) (lf 936825693877698572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 639585917098639368) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 44531361898509) (lf 1144021517400522768) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685041829) (lf 927843788423544862) (lf 12685041829) (lf 12685041829)) (node (lf 679959) (lf 116011228725310) (lf 679959) (lf 679959)) (node (lf 17114783975) (lf 1071944681640542220) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237127) (lf 116559775957059) (lf 1237127) (lf 1237127)) (node (lf 12819325087) (lf 918839888643194944) (lf 12819325087) (lf 12819325087)) (node (lf 16980353237) (lf 122606955462698) (lf 16980353237) (lf 16980353237)) (node (lf 17249067201) (lf 140749435043890) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221601413) (lf 3309875) (lf 140753058463800) (lf 13221601413)) (node (lf 125905692598437) (lf 7084261372214724771856) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769540) (lf 9298113889528636407886) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 1062965523287736382) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 103915460059301) (lf 1135001674298916888) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388905489) (lf 122608164126734) (lf 44535388905489) (lf 44535388905489)) (node (lf 1958095) (lf 738665109437841416) (lf 1958095) (lf 1958095))) (node (node (lf 88520417992841) (lf 1008913529116033048) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819259559) (lf 9298167906335885885470) (lf 12819259559) (lf 12819259559)) (node (lf 1826967) (lf 1004396186398179364) (lf 1826967) (lf 1826967)) (node (lf 8389615731) (lf 8560226075896518934540) (lf 8389615731) (lf 8389615731))) (node (node (lf 720660063086346376) (lf 112162669617228) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115624304800) (lf 1144027566593523790) (lf 106115624304800) (lf 106115624304800)) (node (lf 123709890896033) (lf 14160429104) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326211) (lf 1098982773421408318) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 1135001673762045968) (lf 15503532199) (lf 15503532199)) (node (lf 15772278987) (lf 116007603929096) (lf 15772278987) (lf 15772278987)) (node (lf 7315742795) (lf 140751649931332) (lf 7315742795) (lf 7315742795))) (node (node (lf 112711552835717) (lf 3473785) (lf 112711552835717) (lf 112711552835717)) (node (lf 11476983951) (lf 9371810764144247308312) (lf 11476983951) (lf 11476983951)) (node (lf 15101206733) (lf 1004396185324437524) (lf 15101206733) (lf 15101206733)) (node (lf 140753462198480) (lf 936823494652919816) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10403094675) (lf 1008913529518686238) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 1008908582387449896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272277) (lf 1044957720103157796) (lf 15101272277) (lf 15101272277)) (node (lf 1711436586065756268) (lf 140750105985038) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 156132396138508) (lf 139651064479870) (lf 156132396138508) (lf 156132396138508)) (node (lf 46734143692805) (lf 954873084648259656) (lf 46734143692805) (lf 46734143692805)) (node (lf 106994141370981130044981282) (lf 122607492333618) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490065) (lf 103365099323428) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 130849266139184) (lf 1335429)) (node (lf 106113677910161) (lf 954875284275494988) (lf 106113677910161) (lf 106113677910161)) (node (lf 4899528711) (lf 7600959383852160712768) (lf 4899528711) (lf 4899528711)) (node (lf 7315693605) (lf 127558314950712) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3375445) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339370061833) (lf 9371954874934276915216) (lf 31339370061833) (lf 31339370061833)) (node (lf 8707854109071898132676) (lf 122606285062156) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441399468108) (lf 140753327775852) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 113810124972175) (lf 139651063988259) (lf 113810124972175) (lf 113810124972175)) (node (lf 168228701880338) (lf 102266125402142) (lf 168228701880338) (lf 168228701880338)) (node (lf 119311307415701) (lf 90170691575844) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662549) (lf 7674485122781442850828) (lf 16443662549) (lf 16443662549))) (node (node (lf 2080579607) (lf 1144021519011135528) (lf 2080579607) (lf 2080579607)) (node (lf 12953575611) (lf 9298167911833444024360) (lf 12953575611) (lf 12953575611)) (node (lf 1826971) (lf 1044951123167608870) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 936838893184614436) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 130854501072952) (lf 1409392645)) (node (lf 1351843) (lf 1144052856904466556) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 9298167925027583557696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 129756533588076) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399556) (lf 3408225) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130965958639626) (lf 7600815246673852039192) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8191291231262545068174) (lf 1071979316256817164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 7674512142180183867400) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 102265521373208) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443138213) (lf 1144016570537721886) (lf 16443138213) (lf 16443138213)) (node (lf 974871) (lf 122609506451536) (lf 974871) (lf 974871)) (node (lf 7986913337) (lf 103363488645132) (lf 7986913337) (lf 7986913337))) (node (node (lf 31337759285257) (lf 138550009159804) (lf 31337759285257) (lf 31337759285257)) (node (lf 2089151) (lf 1135012670757371968) (lf 2089151) (lf 2089151)) (node (lf 778319) (lf 950367284923760682) (lf 778319) (lf 778319)) (node (lf 141304224555201) (lf 114359947362360) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7231862348606289805445) (lf 3162431) (lf 140750643232836) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 9371657637358869921808) (lf 15369347237) (lf 15369347237)) (node (lf 8560262142083443769480) (lf 9372081019704308629600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258153) (lf 1098994320306765886) (lf 7047258153) (lf 7047258153))) (node (node (lf 1140957195) (lf 3309933) (lf 1140957195) (lf 1140957195)) (node (lf 130304812884139) (lf 918836588766134296) (lf 130304812884139) (lf 130304812884139)) (node (lf 123709085573325) (lf 1004417075643023374) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040960233) (lf 747672308155727880) (lf 16040960233) (lf 16040960233))) (node (node (lf 114909770817677) (lf 878294296917508126) (lf 114909770817677) (lf 114909770817677)) (node (lf 135252682358934) (lf 864785697729937448) (lf 135252682358934) (lf 135252682358934)) (node (lf 9076798002143725928598) (lf 116009483042852) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114833147) (lf 1153055654421626892) (lf 17114833147) (lf 17114833147))) (node (node (lf 972865490711134344) (lf 116560715481123) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 140750441922720) (lf 1135030262943416416) (lf 140750441922720) (lf 140750441922720)) (node (lf 141302345375905) (lf 122608297689136) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227913) (lf 1044949473497514064) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40133315338245) (lf 3375433) (lf 40133315338245) (lf 40133315338245)) (node (lf 1384489) (lf 918836588229263376) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 122604673761288) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 1071979320820219984) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3219847) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040419471) (lf 7822338305145354944536) (lf 16040419471) (lf 16040419471)) (node (lf 123709085524113) (lf 116008409301012) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986896947) (lf 855787292420718600) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677893651) (lf 102265857007656) (lf 1677893651) (lf 1677893651)) (node (lf 9224227823600260169882) (lf 7527136365566029725736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272217) (lf 1071979317867429924) (lf 15101272217) (lf 15101272217)) (node (lf 141304224768245) (lf 87970862792724) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1302559) (lf 918841539252813888) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 927853685907243084) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 950373882530496562) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 1098968476816965668) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 127555966140464) (lf 1335431)) (node (lf 123705863905425) (lf 1008922871206674499) (lf 123705863905425) (lf 123705863905425)) (node (lf 13490512007) (lf 9371846814931498893376) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 130856849883192) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325701) (lf 3490133) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 837756402310299672) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 1004396184787566604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 140753864745076) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13892706443) (lf 102265521307664) (lf 13892706443) (lf 13892706443)) (node (lf 1532083) (lf 927836091842150430) (lf 1532083) (lf 1532083)) (node (lf 9003002018649834406036) (lf 116009886548010) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 738678309214519308) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893331) (lf 105564659515427) (lf 10268893331) (lf 10268893331)) (node (lf 12953575583) (lf 109963646435400) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 1098994318696153126) (lf 2056395) (lf 2056395)) (node (lf 9445881521099733975230) (lf 12617777200) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 1044942872669356088) (lf 4630683653)) (node (lf 1351717) (lf 837753103238496272) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 7822347338732888768584) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 134154580099188) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3539297) (lf 2885804043) (lf 2885804043)) (node (lf 15772000427) (lf 9371702677753190219800) (lf 15772000427) (lf 15772000427)) (node (lf 1712209) (lf 116009215311886) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 87970057420808) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035244958226898321416) (lf 878307490654584856) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16443220117) (lf 7822284265248361283614) (lf 16443220117) (lf 16443220117)) (node (lf 1777863) (lf 129757338665068) (lf 1777863) (lf 1777863)) (node (lf 1693418338862825560) (lf 882782497342423052) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 84628054252196339615170568) (lf 105565599039523) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356228145) (lf 954873083708735560) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827023) (lf 1062965521945559082) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 17181179960) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 140751448539216) (lf 2617368583)) (node (lf 1324080283297005574) (lf 7822176171160722800656) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 7181279307) (lf 950340894362599432) (lf 7181279307) (lf 7181279307)) (node (lf 15638257833) (lf 1004417079266902084) (lf 15638257833) (lf 15638257833))) (node (node (lf 5167489029) (lf 3342703) (lf 5167489029) (lf 5167489029)) (node (lf 130303739076749) (lf 1135009370880311320) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 1071972719321268238) (lf 14027448521) (lf 14027448521)) (node (lf 16040927441) (lf 7674611221371986198536) (lf 16040927441) (lf 16040927441))) (node (node (lf 936828446616682632) (lf 102265185132574) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737953443865) (lf 1008900885806055464) (lf 35737953443865) (lf 35737953443865)) (node (lf 729173) (lf 950363985986175012) (lf 729173) (lf 729173)) (node (lf 17114816755) (lf 846766899428884494) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080595987) (lf 123157785895008) (lf 2080595987) (lf 2080595987)) (node (lf 581699) (lf 918839889582719040) (lf 581699) (lf 581699)) (node (lf 9445746397716005126304) (lf 122609505796144) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244301) (lf 140753864228980) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3539273) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061863) (lf 1135009370343440400) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162573) (lf 950367282642059272) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 1062977069569114216) (lf 16846282987) (lf 16846282987))) (node (node (lf 43431850270731) (lf 3441021) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040583311) (lf 8265096191712208519192) (lf 16040583311) (lf 16040583311)) (node (lf 696403) (lf 1004407180440879124) (lf 696403) (lf 696403)) (node (lf 16846315699) (lf 1098981672299167752) (lf 16846315699) (lf 16846315699))) (node (node (lf 5704425477) (lf 878307491728326696) (lf 5704425477) (lf 5704425477)) (node (lf 12685107373) (lf 9298023796645367906344) (lf 12685107373) (lf 12685107373)) (node (lf 679963) (lf 140752454975524) (lf 679963) (lf 679963)) (node (lf 141304224653501) (lf 7674584206371291693076) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10551960982613777367054) (lf 1008913531800387648) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111478853765) (lf 1144026468021420108) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 1071972721737187378) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 103365233475622) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 140750106181670) (lf 90119)) (node (lf 8191210140627843104918) (lf 918844288233209928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1008922877246570580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 122608297689144) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209030) (lf 3457357) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 9298023783451228373008) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124496039062568972) (lf 1062972116733624328) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023324234301610) (lf 140753058463827) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961593089371192508422) (lf 3383707) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130854635749518) (lf 774711505487986718) (lf 130854635749518) (lf 130854635749518)) (node (lf 1990867) (lf 1044957719029415956) (lf 1990867) (lf 1990867)) (node (lf 68727329415253) (lf 8707800026287440527368) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268876933) (lf 918841537642201128) (lf 10268876933) (lf 10268876933)) (node (lf 139101174472877) (lf 8265042157312772997160) (lf 139101174472877) (lf 139101174472877)) (node (lf 1827037) (lf 122606687027238) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345000124) (lf 1153029266679037972) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597587) (lf 3326245) (lf 936856480001851440) (lf 1597587)) (node (lf 1008911880453079192) (lf 1135030264486920288) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1646665) (lf 7822347334334842257472) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 122608298721342) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261177481) (lf 3539287) (lf 110512261177481) (lf 110512261177481)) (node (lf 127554691580068) (lf 7822131139562495524888) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028197556239) (lf 950363984375562252) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484301) (lf 7674476113383164837896) (lf 16980484301) (lf 16980484301))) (node (node (lf 1187857) (lf 900827137522073616) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 864793393640243230) (lf 12550824083) (lf 12550824083)) (node (lf 729111) (lf 14966587448) (lf 729111) (lf 729111)) (node (lf 974951) (lf 936836692819181580) (lf 974951) (lf 974951))) (node (node (lf 1237139) (lf 112163273670732) (lf 1237139) (lf 1237139)) (node (lf 1564859) (lf 138550948757628) (lf 1564859) (lf 1564859)) (node (lf 15101305037) (lf 122606955397162) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002337) (lf 103366039699506) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221568645) (lf 3195187) (lf 140751447654456) (lf 13221568645)) (node (lf 1315106069256880132) (lf 6198817656675055681552) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128107668906181) (lf 9371873843126332932172) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1004410481794383934) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403045515) (lf 3309923) (lf 10403045515) (lf 10403045515)) (node (lf 15771984011) (lf 927836091439497240) (lf 15771984011) (lf 15771984011)) (node (lf 44535523123217) (lf 122605076348942) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958119) (lf 1071944681372106760) (lf 1958119) (lf 1958119))) (node (node (lf 79724190736521) (lf 918841536568459288) (lf 79724190736521) (lf 79724190736521)) (node (lf 134152365310100) (lf 8265096195010743402526) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728663) (lf 950350791846445092) (lf 1728663) (lf 1728663)) (node (lf 1693417238545760312) (lf 140750105968652) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 119307817394325) (lf 109963645616195) (lf 119307817394325) (lf 119307817394325)) (node (lf 141300197744829) (lf 1144026467081896012) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457315920) (lf 140751649718314) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3285391) (lf 17181409440) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 11342766215) (lf 918828891647868944) (lf 11342766215) (lf 11342766215)) (node (lf 13893214411) (lf 1004392885984198664) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 1071979320014913604) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 7822284261949826400280) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085556937) (lf 950350790772703252) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248886993) (lf 140746615554056) (lf 17248886993) (lf 17248886993))) (node (node (lf 1543675923) (lf 954852741804097566) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 918836589839876136) (lf 105016045559979) (lf 105016045559979)) (node (lf 729161) (lf 950373881590972452) (lf 729161) (lf 729161)) (node (lf 9372081034555501134010) (lf 103363622928398) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12550627467) (lf 138551552852092) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1144019870951653440) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 134155384815664) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 103365099257892) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 107756703383600) (lf 1106053)) (node (lf 88521357598865) (lf 1144024269602144328) (lf 88521357598865) (lf 88521357598865)) (node (lf 1630279) (lf 1144037463137697888) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 116012436029496) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 3408207) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833158153) (lf 9371864802941729341456) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724033677) (lf 140751649439752) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590604) (lf 1071986468652433516) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 87420906365063) (lf 3506559) (lf 87420906365063) (lf 87420906365063)) (node (lf 167129056083984) (lf 7822176178857304195102) (lf 167129056083984) (lf 167129056083984)) (node (lf 12544308436063486623812) (lf 1098994317488193556) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13724936101522781798484) (lf 720654015100207116) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 954846693886673028) (lf 1008898686447255592) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 8265096200508301541416) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 1004410480183771174) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 90170691289124) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 114361826410552) (lf 1409359877)) (node (lf 319523) (lf 1144037463741677664) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 8265096213702441074752) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 122609506680912) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 3490139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 7084306412609045069848) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1004417075508805644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 846754804398145544) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175854089) (lf 756688302966595608) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685041813) (lf 954865386187816990) (lf 12685041813) (lf 12685041813)) (node (lf 778311) (lf 122608298491966) (lf 778311) (lf 778311)) (node (lf 2089207) (lf 1098966279404814348) (lf 2089207) (lf 2089207))) (node (node (lf 1253401) (lf 116561320181844) (lf 1253401) (lf 1253401)) (node (lf 17114325179) (lf 927847087897952320) (lf 17114325179) (lf 17114325179)) (node (lf 16980353229) (lf 116011094589482) (lf 16980353229) (lf 16980353229)) (node (lf 141304358772929) (lf 12617777208) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074183301) (lf 3178809) (lf 936853188714823742) (lf 11074183301)) (node (lf 11342749829) (lf 7379409277394614468624) (lf 11342749829) (lf 11342749829)) (node (lf 7969930299079227113608) (lf 9371900865823608832078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274569) (lf 1062972120357503038) (lf 7047274569) (lf 7047274569))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 1144008873553674264) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 950363984509779982) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718443) (lf 846766899026231304) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059465) (lf 1135014318682636312) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577355943) (lf 9371954882630858309662) (lf 16577355943) (lf 16577355943)) (node (lf 2023623) (lf 122606552743972) (lf 2023623) (lf 2023623)) (node (lf 8389615723) (lf 9002947933666353479692) (lf 8389615723) (lf 8389615723))) (node (node (lf 7969714099905612644488) (lf 112162668904515) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140750441922748) (lf 1008922876307046484) (lf 140750441922748) (lf 140750441922748)) (node (lf 141302345474209) (lf 14965735472) (lf 141302345474209) (lf 141302345474209)) (node (lf 3350935) (lf 140750240350270) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338247) (lf 3227973) (lf 40133315338247) (lf 40133315338247)) (node (lf 1368199) (lf 1144008873016803344) (lf 1368199) (lf 1368199)) (node (lf 13893197963) (lf 122604673695752) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 1044951125986181200) (lf 7315742763) (lf 7315742763))) (node (node (lf 774698310208405636) (lf 3506553) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040419495) (lf 7822320290746845429784) (lf 16040419495) (lf 16040419495)) (node (lf 123709085556881) (lf 116008409235476) (lf 123709085556881) (lf 123709085556881)) (node (lf 140753462165712) (lf 1044909887320424456) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 12013707411) (lf 94569275613224) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 1135009371954053160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368585) (lf 1062965521542905892) (lf 14564368585) (lf 14564368585)) (node (lf 208915598884980) (lf 9002947934765865107470) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 19059130388) (lf 900825489529700416) (lf 19059130388) (lf 19059130388)) (node (lf 97926681079912863791333380) (lf 1008916280176803912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 116011094655026) (lf 1892581) (lf 1892581)) (node (lf 3522833) (lf 936838887815708708) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 134148203675696) (lf 1597573)) (node (lf 123705863954577) (lf 1135019269370642508) (lf 123705863954577) (lf 123705863954577)) (node (lf 6912860231) (lf 7822320312737077985344) (lf 6912860231) (lf 6912860231)) (node (lf 7852564549) (lf 129756532932664) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3391829) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728186064937) (lf 9372080975723843518480) (lf 57728186064937) (lf 57728186064937)) (node (lf 8117504253868195217548) (lf 1004392886252634124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484331) (lf 1099009165123027054) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892722831) (lf 878285499884830736) (lf 13892722831) (lf 13892722831)) (node (lf 168232929878050) (lf 864785697058848798) (lf 168232929878050) (lf 168232929878050)) (node (lf 134704470204565) (lf 116009483894820) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 1152999579327774732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677910023) (lf 12483657763) (lf 1677910023) (lf 1677910023)) (node (lf 12953575611) (lf 9371954888128416448552) (lf 12953575611) (lf 12953575611)) (node (lf 1728715) (lf 1062965521677123622) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 936839992696242214) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 17181409336) (lf 2483134469)) (node (lf 1368227) (lf 5829855753602429288464) (lf 1368227) (lf 1368227)) (node (lf 99135164195684672269221896) (lf 9371954901322555981888) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 129757338894444) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3440993) (lf 1138699) (lf 1138699)) (node (lf 1342130965958639626) (lf 7822176175558769311768) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125297806) (lf 1099000914021089292) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 738678308946083848) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44531361882121) (lf 102264782479384) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443138197) (lf 7379562407478526738462) (lf 16443138197) (lf 16443138197)) (node (lf 103367511432038938879508502) (lf 127554087092307) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7986815033) (lf 936825693676109836) (lf 7986815033) (lf 7986815033))) (node (node (lf 10330428896601853558792) (lf 138551552737404) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325151) (lf 1144019870012129344) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 1004410480452206634) (lf 1040479) (lf 1040479)) (node (lf 17248821441) (lf 127554087092280) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1105927) (lf 3211583) (lf 1044949475376562256) (lf 1105927)) (node (lf 125905692565637) (lf 774711504548462608) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262142083443753096) (lf 1004379691844468744) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 1099000917376532542) (lf 7047028777) (lf 7047028777))) (node (node (lf 5167489035) (lf 3342701) (lf 5167489035) (lf 5167489035)) (node (lf 130303739125901) (lf 927843788020891672) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448525) (lf 1044957718626762766) (lf 14027448525) (lf 14027448525)) (node (lf 17248936173) (lf 747672308692598792) (lf 17248936173) (lf 17248936173))) (node (node (lf 114909770817673) (lf 107213927727134) (lf 114909770817673) (lf 114909770817673)) (node (lf 135251876954262) (lf 900814494748966952) (lf 135251876954262) (lf 135251876954262)) (node (lf 1777753) (lf 122606552809508) (lf 1777753) (lf 1777753)) (node (lf 16980599027) (lf 87970460073998) (lf 16980599027) (lf 16980599027))) (node (node (lf 972865490711117960) (lf 116560716128340) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140750441906336) (lf 1144037462198173792) (lf 140750441906336) (lf 140750441906336)) (node (lf 9445746397716005191888) (lf 116011630624816) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293449) (lf 1098992669026058320) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541666164741) (lf 3408201) (lf 22541666164741) (lf 22541666164741)) (node (lf 26940786663461) (lf 927843787484020752) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 116011094310920) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 1098992666072997968) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891648401540) (lf 3375485) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819161231) (lf 9371864807339775852568) (lf 12819161231) (lf 12819161231)) (node (lf 14027399313) (lf 122605479067668) (lf 14027399313) (lf 14027399313)) (node (lf 8255332403) (lf 882808890184990728) (lf 8255332403) (lf 8255332403))) (node (node (lf 5704425491) (lf 102265856221224) (lf 5704425491) (lf 5704425491)) (node (lf 12953559227) (lf 7600923341861002149928) (lf 12953559227) (lf 12953559227)) (node (lf 14564270233) (lf 1098994318561935396) (lf 14564270233) (lf 14564270233)) (node (lf 141304224719085) (lf 855771900063236116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960965571011592206) (lf 954868685058244672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840344261) (lf 954875283671515212) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1044951123972915250) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 140748494667812) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 129754989428784) (lf 1597575)) (node (lf 123708011454617) (lf 1008922877850550356) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503843527) (lf 7822338327135587500096) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 134154579509304) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 3539285) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 7084261376612771282968) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898083468) (lf 122604942131212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 5239505895649074839560) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671480967) (lf 102264245608464) (lf 10671480967) (lf 10671480967)) (node (lf 1466515) (lf 954857689606422558) (lf 1466515) (lf 1466515)) (node (lf 9002984002601856041108) (lf 122606956314666) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980628) (lf 87970325856268) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671562903) (lf 105564660326464) (lf 10671562903) (lf 10671562903)) (node (lf 17114341567) (lf 112162669690956) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 1099000915765919782) (lf 1663131) (lf 1663131)) (node (lf 9445881521099197104318) (lf 107762877497392) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 1062957271447273528) (lf 4630814725)) (node (lf 1315073083908046852) (lf 7084234350616960499728) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 128106595147973) (lf 9371873840927309676616) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 134155385405556) (lf 15638257863) (lf 15638257863))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 102815948431499) (lf 102266125352984) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523156041) (lf 122606285078542) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 103364831543304) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389073414974177288) (lf 900803493189935128) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443023509) (lf 9298023791147809767454) (lf 16443023509) (lf 16443023509)) (node (lf 2023641) (lf 130856044986478) (lf 2023641) (lf 2023641)) (node (lf 1693418338862825528) (lf 936825693676175372) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330573028832560988168) (lf 105565599850560) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028280) (lf 1135017068803883080) (lf 175926223028280) (lf 175926223028280)) (node (lf 2089183) (lf 1062972119015325738) (lf 2089183) (lf 2089183)) (node (lf 3219847) (lf 104466222415934) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 8560226106682844512324) (lf 9597689991)) (node (lf 1324114368224616482) (lf 9371702673355143708688) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 5167996939) (lf 1004384089891045384) (lf 5167996939) (lf 5167996939)) (node (lf 15638241481) (lf 1044951125180874820) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797105876965343236) (lf 3482023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884109) (lf 1144016570135068696) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858284177) (lf 140752454795278) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248936145) (lf 74770549178376) (lf 17248936145) (lf 17248936145))) (node (node (lf 936836693155233932) (lf 107214867251230) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4362543145) (lf 1135001675372658728) (lf 4362543145) (lf 4362543145)) (node (lf 5973385241) (lf 1004407181514620964) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 846767998940528654) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579283) (lf 123158390063200) (lf 10671579283) (lf 10671579283)) (node (lf 614467) (lf 927847088837476416) (lf 614467) (lf 614467)) (node (lf 9445746397715736690848) (lf 127558314950704) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293453) (lf 747687701318516772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926016521) (lf 3293515) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 1144016569598197776) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 936823494854443016) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1062977070374420584) (lf 16040943819) (lf 16040943819))) (node (node (lf 43431850270727) (lf 3473789) (lf 43431850270727) (lf 43431850270727)) (node (lf 104465014505614) (lf 9298113859841822457880) (lf 104465014505614) (lf 104465014505614)) (node (lf 942163) (lf 950367283447365652) (lf 942163) (lf 942163)) (node (lf 9224480056519836713138) (lf 140750105935880) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182981044251920580612) (lf 900812295390167080) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091067) (lf 9371810772940340330536) (lf 16980091067) (lf 16980091067)) (node (lf 1007691) (lf 950352991003951142) (lf 1007691) (lf 1007691)) (node (lf 141304224522429) (lf 936830091722620948) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 88521357615247) (lf 1135012670153392192) (lf 88521357615247) (lf 88521357615247)) (node (lf 125908377247941) (lf 954876383183142990) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990891) (lf 1098994319501459506) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 1044926379994775590) (lf 3473689) (lf 3473689)))))))
set_option maxRecDepth 524288 in
private def p40375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192632486470aa93c0e3b08f018e5e1e72771c7a50f413b7615e86069043208477c4ed991de20a645d8800904320840938ee310523c0418c8ed11dda0a241de825f103a207c47988f510aa21441c8836503ea06bc7618f0d0796088a410c82110523c0477183bd1dd920be422881c90433c3441788e3104120be771883f0621208677183191da22084424825f051a3c1407b8ee906323b443708f070c2a20ba75ac621087e199a758c12b1063207c47a883d061d20be1168315000a091a33cc22d0cf120a641483191da23b8c1448eec90530c64768822d10523b6417582f905ee3b747848eb1056a20cc415c8e31042097a414c8291dba0c64768825f04c2207475888f305fa4342414c2f31e1218e43fb882911e6207412fc3191da208b411f8241005600fc01d80370c2a18647818eb51d4e3c1c7858493214503de4158ed901ee2074479882f10523bb418c8ed11dc60a24116910d04be097476e85e721a920ae4188f0101ee2074479882f06323b4411682eb05f20bdc4158edc90633bb477183bd06323b4414490df01ed1e0618590f9103d09163c086250d6503de77c8eed06323b447718289048903ce079801101ed091618c8ed1045a0cc41978f0b1d6a186401d824490573c2475882b58ce60ad2130c05d045a20ac13085e10bce090488e82b4905708b4414882b11e623d440e88310482178c15a50b38a7a14fc85942b5817a0ad288fc5a50a390fce1ed847f07e5447686b881c90e322c44385119a1ea2072883c63d0c0d440e20e8028a1cf0f6c28683f0a1bf207c87c830ca1a33c2431c867321cd1a46335869091c315bc2aa48478d36181a3e7c22d0c1e091a3e1c05121451efe3e788e086333be419d8f0b21be0c64776829f21a11ef60f381e50051127e1cb836a86331ef476c8edd0462437c13a849f0f863ba412f882b0f7e211c77c87bd1dba08c419c8eb502d20c643799106a1cf08c4414882f04c2435600382b48f870cb477c449f8bd2437c3de8ed91dba08c413a8ef9065a0ce47748eb5093e05a400390d4893f1ef476c8edd0462437c13a85e70bd20ad441888330f7e1f0c4158849093e097286ac31921aa09723ddc7bb00191ef686f82751dc63bb43de83bd1df23c0419c833b065a3ad47858ee902d21bcc11990e71db20c6442387bf1056440c12f50e79dda3b8c3de83bd05d63c023ded1190f7a20a486f8275221a439a88dc22f0c72097a88cd0df04ea3b8c88bc83b06194456095830aa2270994155511183ca0dba887c0db061d440e31c9102a21b08bc12f825d0c72017478482f51d61442e11986f3062d10361f08493081944261ed86170a1a0fca883c33b1e151fce3f988e30fb944162b7851ca1bf437c77c484591e62112401c1bf0fa31f44401510385e63c22880c59d093543f642488e310651e3633586350d2217b446788f3117d1e163c2858d0f1943ee1f0840ca1c31a4418690f911a1437e86f8f0b046a3bb487d804b05b2438287dcea721f6433478190df1e16185c19c8eb5006a0f6c286832d1dd23bb487f83f302d23b8c87e87bd0fe220ec0bf80db06c60d8418550fd86723ad41968ee902d2437c78586f3046643f287fc1690de608cc43687bd21fb211418c50fb86723ad41968ee902d2437c78586f304660b3416d8edd1e0e19bc05d82b510661f0c4248318a1ef19bc11890f68fb71f6c87cc8f5107943de05d847f0d26233c3de882f0569235e3e788d6a1eb23cc41450f3919e1a4a416c7c3105943c62f687cf119119e633782b28cef19dc33c85a2a1df0ef418650ed905223cc41d42738c0e00a4139860700521cc4875c1ad06b143a605d82b0a1cf099476c50e59056438e47a8830a1c3096431190d0a1bf0cec77c484b82d20c523e3c7c710951f6686b87d8a1bb0f84029862f0811436e1f080530c5e102a86cc6370fef08bc12f47cb82fe1f2c3fb50d791e620ba86ac82b11ea211a869c233093d434639c8f04893f002418c4499893e162c24c50cf88d6126a3efc8b10fbd21be471886ea19b08d4029862f04b1432e2868ac8a193234c863c8e31041431630a803b048d430e34280cf0595230e3e188c30bd943062d2856d0bb142fe4838810a17b18ac20250bb8c4e1e0a85cc6f90c3e1c7a065c53b0a72031c06585a2a16f1c943a290b5878623a44758862a16716ec2e985d10f36167425950b191da42be46f887aa15b16ec2b984f50bb142ae2dd85030ada15526ebc5bb09aa119c25a44478b7a420221fc447087e1552654cdd91bae1552653cca719521552854c7650ec6181a853c6ad041a42960f0802888af115c29e8450a1470f8428b862b081919fe33f867d0b4542862bb81d2a13f15dc0ea509d916a426e47d8896a133078406850978a2242560f69093913223ac404509183da171c847c807211b23ec45a508b88b6120a844c46f0975421e0c581d2a10b0ae418250838eb60ae41c08370a103106425c507f8b76139c2d385d6a0fb1d6c3c5507b88ce125276aced51dbe0a147725079837e41de40889070ff141d63ca88191176243a1b6c6850b45075e0eb854103990dae1b685a106d541ce33786908d5b06940ef820c8d3b1a743568606a0e3078c103506f8152114a836c5b30ab21722835c4cf090517162d984cf018b15942e240c1818203142d15069845a090a833c04901e1) (ReplayFast.packedGroup 6 0x491e3858512a47b05cc0bd8b5b238b140c38d851c96b30eac78141cd96b22d540e685bb238a2aac9238b5f247a2c1c0ed924d16b615b42ed924b223f076c9268b5b0ada06542dc83610e4a0e3c3a58795223e23ac485524d8ad61c2c8c3524796aa471455581cd0b762d6491e8b0724822d6c2b69244a24707e489183c2a48306540ed8361233b15ac0bd919ca47b07342dd923ca38b07340d18575238a2c1c0ed92472481492e3d58b60a48f07342dd8b590aea49163d885daa38b07342dd81a3238949065af81d102e6062c5ad855d0e1644e20e6cb5516ba16cc90488b3120e20440e68aab24822c1c0ed819503f22d4c1c6838f16c216fc39792438ec24912920c5c1247b06ac8e241cd96ba25bc0d1923d160e076c9239241039a490c5a9524982560f02921c37f24860c7402283409dc71b2c2df872f1dc5491e5ae923d160e076c0d185b3241222d447d88f9100e2d7c0f7817303a215c45ad870b221a2d4c8948b60a48b1b2c3d1524386fe0c741a283410e320962920c5b3241222d447d8807247f05cc0f7523d834617048e2d1c516a548be353849c96b32d6491785a50b522c1c5ad8b5f03b615743859139230e05cc55591ef8346469e2ba81d096b32d545ae85b3241222d445c88b711f622ec475880710ce1ff48d38a5716b22aac1b0923f1e0a0f141df8135071a07c48bd81db160d2d668d38b5d0b662d5490488b511f6201c0d191ef160e076c91e8a570b5e2d6491cc0db03e1469e5ae85b316aa482445b88eb0ffa22e445d8867116a23ec40388b3120e204491c8aab06c248fc782806d077e0e348bd8b0703b6469c0fb517b8b1e161c8bd523f832206548f78b06a4732d742d98b55241222d447d8807034647bc58381db247248f65af81ef02e6074429f857116b61c2c89f8b6116a648ee1d5916ca47316cc90481a323de2c1c0ed88b711d621e445a88fb112e158c4b885af0b5a2d645ad84fd247205cc0e881d70aee01b404b8b57080e132c1f48fb3087a1ce428752398b6644b49045237814a427a8f7c58f0b0e47ba91ac5bb0f6e4812919d09b11cd48c604b808b005148be0d585c10b1e16942d4820716b62d7c1c683b70e162d84916c725228948ae2d98563226d48a64738740a44f02fc0145225a2de2392911c4111143241c4508536a4431ca43968606a2e745cc1e1521d91d6487290fc5bb09e615cc2eb521d916e1722434c86b10d12436486889391be224a90dc17b0e16450a90cd06b0b0207c290bc7550f39485603e81bea4271c6c2d68786a42301f4779520f82e61c041a2511f8ad623a43fe874103761c04385911f0a062d6a906c17b0375482e07980db1e6148262b185c8a40f1e548b885c8a40b13e42ee51ff8f6a47fa901c5c1076241c2900c7a723ff16a42ed51fd8b4a47ee0c5851ca3f30c741a251f78a0e168a8fac07d104147ce27284b8a3e314c421d51ef8766081a8f6c5a709da175a88fc17302f6447c5ad51eb80fa06e28f4c3e91fa143560f790d522790e662e08398a3cf17041ce91e500be082a8f2c5c1073a45f485191e383be00a28f0c56109a2171a1ccc39920e1477e089822aa31b217c43389071176204445c918d03f14776281911ea3b7457c0ca88bd03f2206e435881aa3b30e9c1aa51d78b4e13bc2ec51d58aca457c0dd91d3916e474647587fca39f241c89e51cd86fe1e1a8e5c5a90eb61e1a8e4c5370ff2241c4505125a24a07e28e3c5c1238b0eb483851c387163f1a8e0c5c1237f0eb486851bd8d9212ca8ddc38d07a946e62df83a5040e16843ce517fa2fe20428dbc75f0eba181a8dac5070eba1bfa8d9c5bf0ec20ec43d151b1822a12d28d7c5030b5614728d6c5030a3946ae1fa8518a353034c0f851a781f246960f891a381a605628d0c5030a31467e45d88b8a33b06ec8cdc1ef233344ac3fd50f983b6065487c81f8a32f41dc0dd5195871a0f0205ac1a9083a1552059c0b3001e02d28c9c5bf07721e728c8c5bf0d960ee43d0518f9022241c42f83c0a31b149c2e45129863a44a28c5c2ef06d54626365879aa30f05ec89cc4fd2271461618e836aa3070c741b751818d7a1b0c30351798b6e45e28bfc907116544f62db913ca2fb17041ce917b8356081a8bcc5c91166241c89ec811120a44f28bbc1e1021208128a1c55f09fa450a8bac3bf22e722e445d8866a2e322cc8b7c907120945b618e8354a2d704a40f651698eb6459e2d786a70f11458e1d485c122c545961628606a2c706ac838513f871e44fa8b0c27106b5457e2b285c8a2bb1e54482890722b7217c1df5159883211528abc8fb11f1455645a906ca2a7227445d89010edd454606d807d1d41453e21e914d912e452e47d8876913323ac44c514986620d528a3c4fd0ab2144c84e906ca28b16dc3a5910d0f2a23e447d8908a287144c0dd9141912e23ec3fd513f8b6e1d2c88688f911f6204c484913d83f214d43ca513b87561e7289cc513113223ac40481eea26f1dbc2e4908da11a23e289ac1a303a144ce2c1876ea2631c043b7481991762062897c38d03f144b684781eea25723ec4035129875e4482893c8b9117623ba892c3bf22472044483885ea243068c3978354a21b1d2c3b750f983de204486ac907100943460cf9070a18316ec86050a383c2081a121c03f04853c262d583f50a353c161b0856b037d)) (q (ReplayFast.packedGroup 6 0x16b45d884fd0b5e2eb40ed85b9032a05ec76a87fb0ffa23ec4758807112e22dc0f6851108f60312950c577014a058c0b080bf01ea0134024844f0aa2073a4b7c5630b72195c26583e90b8e22cc45b890711d6204443c8435081e14cc20881f7175e03e427284b490fb25bc3d8887c9fdb23a44758fec90fb25bc4b88b170b5216ec0e692a1254a088c524887d0bb94a964b789710b524a8454d8b17039a0d7c952489d91762272952c56b0b5216ec3ad921f09f22c642eb80810ada2c7c27e817b036e1fec47d8897239a144a951c5bb24094a8658b85bb039a15d42ed85d7043a292443ec309097a487c27084ed16322c7458d807f23f6036c43e81450fdf21ac3f7488d911a12b294fc90711194a763ad837f230507061849018836f070429381b692e30dfc4b8526d8b52195c5d5925f8f62487a8e6c701239946fe2dd8213237d44162df9104a4b7160c0f7523d83764744431496f86fe25ba8d5c5032355483606d84c3028147f62818f08a3f7195c2b3807f0822131c21d5173809a03ba88fc869078944163d28f00a0e316bc353878292df49fc4b74a578b66295a7f6c86307893b560dd81bf02e605ec0408bb117563b3e28185ad0e36441272cc3a90356078c2e0907116c3477c1064b5f8abe48325aec5030b5a47ea5abc19f0b82083c10281d503a204245ab4b5b9ffe0a6c76a4b57830248c24b7c1cd12de2edc5eb8b2506be16cc90488b91176219c1d6928f078a0c240898a6e92df07342db872512de0d7c1d38b571642158c90488b91176219c47787450cae2c645ad82271f5d2d6e1e2864d039a0c2414c828d149213dc0528457219a3b3a5abc75b24d92d561458fec96a70c241e24b07920e217c47287f907861d1414c81be955713742234a57a2e648224b7c75b162e078c4b7497183c61d6c4b7c3ad230507365a981cd06ee48f20e6c1cd16a51b3e0ca912486a705ec0f741cd94ae2c1c0ed8b5516ba16ec0e6896f12e22d5c5af925f063a0e9c72c85cf223e2d8439787610f464484555924d16b6140c36786d106aa0d4c0d682ef06ea079c94892930a3944962dc9124a23f2d740ed925f223e44fc55587010e162d6c781c50323f539661d38b5d03b6497c2dd8f0316c2447c89f838f15561c043858e5923fa2d6a52bcb5303562d545ae81cd07524a3c5ab8b5f063a295c2e985cf24b62d8439791b305f60d6a92dcb5d039a084c55583610ad625bc4b8872525322d6c281811f02324a4428e8701242344343a0925b11f1295e5ab8b5f07522d545ae85bb039a084c55583611e062d84392929916b6169452b4b5786fe48f252bcb5516ba07341098aab06c2085c90f8a5715562d5c0599210a47b48f45a95265a2ae218291ed23d24c94a6e2dd83ab0f563c0a91ecb5316ba48f41ca928d8f6e0f3a83ac5b720e949862b59260a47b48f45a95277825607c291ecb550e4a2d744b78971063a48f45af927706d649449468aab06c2447c58381ab03c64a3c1b780c90b320bb408f835b0a7e1cc4854929916b64a4438e851ca53315ac27e817b0e16144c94bd2330e8145762db915ca51b1c945ae81cd04262c1c1c791450e021c2c9358b5aa4ef48f45af872516ba0e341d49145160e1c04385911f16b62aac935c18b24ed48f618e87250b6e2d740e685a90eb60e9c1b781e3160e0e3c9358aab0ad60d840ca903924c6174c91e526b863a0d443ad836f03ce07942cd836b16ba16ec4b78971034615d41aa86490e560b14137860700521c640c38344a47b241c91e87f903752d765a98b5d06ee49aa5aecb5316ba49969328b60a5170e7c2df87ad1e052d765a98b5d25162d7c2b18725240e0e342d985c9116a23ec44b896f12e20c741b58351251a2aac16182c504e209bc94a8b5b248f13f40bd9246a52b4a441a292938e2a1c743035291831a0614014528f8b8206ac0f1820ca51b2d742b1926b0e4a4a2c5af9207071a0c741b585b30b9222d447d8807039a25bc4b8821103462c1c1aa81db0e561cc491f834506820b143168606a5172d4c9359289872a49f2943c5510a9e0d52942c5ad0f154a0e06d81eca4fb1ecc1e7527b8e5e490e2df9242a4d749f45b0872f0b7e49ac93d838b24870eac92152818e5e16fc939c755076a49ca93fc5bf07561e94781527d8e4a49ac5ae8b550ac616cc0e69209116a23ec47c927b16be0e2c8869207063a1c04385838d071e2d6c58385030b8206ac0f1820d022608ac0c5857124eb49d41a3527ba4d60dfc5a95279902204040fd526ba4d62d4a93bc5030ae20d2c93ad0cd0a3d49ce3d2879ca4d749ac932c72f0b7e49949215271a4d208a2935cb5316c21c949328b5d16aa158c9358b5f0f72481c721838f160e06ac0f1831d041a49be1b582ed06a149ae3ad926aa4db078c8c1526ba4ca07344b78971063a0dbc0f281e703c608a4113926983460d441aa853f246209bc0e99267830e00a2932c3a716a5481e2d9874b240d498e408890503f2160c3ca526183763b643a0525f8ada15d45ad924d155549761ca85bb0f5e3c0a92dc8fb11cd0d461a8855306a5496640688bb1201495e0bd8195228547c68f8873ca0eb41d40fc47a98e5e1ea20e6c1cd16a549560d192178ae207423d4c5bf0f52485a1e8c39d070a0f420e6c1cd24a70e541bb83cca4a316342c7836ea49f14fc8b6524b89fa) (q (ReplayFast.packedGroup 6 0x149483a52bfa57e298a96bc0db1e4d4b56107819f0b82044c0b082050116025c0ef90a4a40b16ec10b9204a5a71d543d28f00828701fc0a151898eaa16fc39791889233067c1078918a363170420c84df236124662e083b712314b362e092cca5a31d5478052cf8cae01fc1f4843c96bb15c45ae4f018b820edc78052cd8772081a965c77f17354b260a08295027d42062e09080a4f303a401450818246420292bc4fd0a21487690e88e8a47b17042d485750426176a76ac64d0cae1bbc3748bab097a13a434484f709ba2eb45318baf01b6116c24249198226082a43ed23d07891dfe0e68ed5123221f43bf85a903ea1ec4960856d24f20d7c3ad837f0f0e1c0493f8acf24ae2f4a93cc77f10fa07d42d489190f624b040e68ed506be49e2960c5bb0bb6175c953c4f9044549e63bf856d0aae1ec42d4921f123221f476a875b039a0dfc3c391670e021c94583874115862b2456288e709fa0fa447d88970a1d49b60bd914292331dfc3d88918a24716e489150658b720f0c42f8863120e23ac40888e903f22f3629a874494cf44ac43049198efe15d42d485bb10fa076c76a85db043a2464533856720c9299e29385b9039a0e3c0fc8811120e217c5334bbb86be0f0a533c38f243e0d7c2b383c30612299248cc77f0aea16ec2d485db043a175c48c84bd0efe13843bf85a9243e21f476a85bb039a299c5e6830900fe2eec0808143a3f6050c43c88eb0fd141963bf85a9243e2f3693f8bc097772d645e64a67a4fe29ba48cc87d1daa1dfc0e685a90b76175c0ed921f09c213b41c785b906be246418490b70786195c42f8bbb120e49e248cc75b14ce2464532837f0cae1e1c3c4871b0e321b8c2028a6907d2419276ac77f10fa07349538ac103b607d4936856b06c63b543fd87ff100223ec46f88bb100e21ec47792c10f4e1d143928bb6a5832b042b5926d0b524b042b6835317614b0656085bb0bb6175c11184bd09ea138c5d58baf01024ae6208843aa54f073443e877f0f6215d42d485bb0bb6175c10e888d94c612f42dc921f09c213b49538bab175e2eb443a81010822116c483888ca54f487c2708bab23f62eba938c2350685498e027818e936316bc2d68bad07d22ec24b7c343254e0d123bfd27f039a21f43bf896f06be26cc4d881f517ae0e3c5838acb063a0e9c94e81e503ce49c2583c38f0e4a0d7c2dc81950ad62c1c93152b385323c12938d2711f611f2600688b10f914a960ed91db8b72476a897c31d074e4a740f281e724d12d7638d8b5c9d83187430349b9832a06ea4b7d2a510fa1dfc2dc9209117222ec47788b3120e20440e6835f0ac6076c0fa87a512de089c11481a31d820dfc18e8f930e8a1d0432686570e022f041a180a509ee26e27c9c5b9225d3b062dc9209117222ec43381cd06be34961c783be9373433422b496f8f4a21f42dc92091166241c40888b711d61ff40e6835f0ac6076c3ad896f074e0dfc18e925106d608e44dc8acf032a06fc0fb806d00f6020407c8a6f25522f024dcc5b9241222e445d88ef1166241c40881cd06be158c0ed8725071e1d143a08a5703f2195c380830905320a340ca8ac30f1628ec7608f930d42026c12c496f8f4a21f42dc9209117222ec47788b511f6201c0e6835f0ac6076c3ad81a325820dfc6938d25256626ec4dc92b90cae2f042bb909f03a20294049809f02e606040f6802912de4b1e0f3846b0b454ae63a38fb70e021b843c552b386be0e3c1d38fb0a55313dc0b052a590fa1dfc2dc9209117222ec47788b3120e20440e6835f0ac6076c0fa92a9044e4b040d185b90eb60dfc18e87870e021d04897c7210a6a44bc1aa51cd81a60572765c07b037d25be53780db178d1dfe43e81f517664a941138229239a21f42b185b90b9222e445d88ef039a1e945db87250efe4acc32686571756029427b8457219a25bc14b829105363b2a4b7c5630e821c041bf831d06851dfe43e81db039a161c2c585af0b5a1de43bf8bad176225bc5d580a509ee267c0d1831d21420d0c0c390cd04b2197c22b51cd8ac621f42dc81cd25824b145db87250b9222e445d88ef239a193432b8bab014a13dc2bb845508ae150c86692b905220a6c76952b9933e268c95c51cd8eb6473439e52c58b7e2d62960c58f257b0e9c94e52b986fe1d6c3a287410c9a1c0422a87850a9e106c35086970c0e0c9437f52a597664a940e6887d0ac616e495e85c9116e23ac3fe8ed5158222e445d88ef116a23ec44b92b90eb64acc32b837f175615dc960878b0e021c6c0d18bb103a24b0e27e81730a254b0653186e50d4e4afe5d680f301b6133c79352bd8eb64aec1bf9166a577298c9058baca573298c2b1887d03b616e42d78bad01b6133c2e392b7916a4ad647d880703e144161c69104a54b2ecc2b1887d0b72073495485c9116a22e445b88fb117623ac40388ef0ffa4a9476a8ac1256a02942bb887d03b64acc27b864d08aa154491f81cea56b073443e8bb30ac616e495485c9254a22e445d88ef1756195c959c99f0eb61e945db87250e7a1c041bf831d0f160d0c1a286a1254f013c12c52a590fa07342c3858b0b5e16b49528bb1254e2b02958c38d25393b560ca83631da94abe0d1909ea55b1c84955c1a30aa94aa61bf8fc6a54f2eb40ed896f254e2eaa952c56306c64a92953c4f7254146f620c91bca54b) (ReplayFast.packedGroup 6 0x1a2c2f688c910ba209c1238d651efa07ac2c251b38b6605cc0c2818d23aa0644106913d8212043c0144f8f8c8e1c8436591b28d871b0c5cd4f099e122eb2361c451176a204456085b322be22d447d8897217a2ec40e688b9117623bc45b88eb0ffa3b345d5856b06c6191c35e913d23aa06fc0b986c300f613dc53146c38a0607345608ecd17563c245d6856b06c61b0c3a087011f1e147289ec191032a480c58b4f8f839a2b041b185bf0b1646f45d784c11f691b0e326856b039a0d8c29a81bf00da0a641498457219a3e3a35ec7610b66457c45a88fb112e42f45d88503117222ec47788b711d61ff47668bab0ad60d8c2df899f13461d143a387210a6a1c048ea83ab02e61e8c18e851f0d7a1b0c8da83fb0c0d42f62b592469d9b15ac1b180810cae3b3276ac19f240517262d985c89023191c8948b9a8c8f11445da81cd176e16dc392864715820d8c2b59299176220442b6856f17662eac96e915e90232edc3238ed510222e6a47cd19b036d20463928451176a2b040e6836325322ec42d285030ad62044531807b120a2eac47c87410e0214748d58173175a06dc06d87fb100f23ec40381f291f3140c3a588e711de23ec45d88f9100206dc0b9913c920b140c2b583630cae3b643a2853311da23bc46f88bb10f6200421c81b707ce05cc28d4811839a11445da872506c64a645d890bd0b4a140c2b5874b0b6e13e410b8b1703b6065483a838d1db22eac90e87010a3214748d583fb02e606ec3fc8801120e22ec408890511de07dc3c9874501f21ad432683050dd60b14359521d8e961c942b592ea9db315ac1b180810cae06fc76c8744a17b42f486084f909da13cc3738a63175a03cc5d580db0cae3ca276ac647158215ac0e68363176e1c942288bb50e9616dc5d987b922be22cc45a88b9120e23ec45d8905110623bc3c987450d6a3b52323cbb70e4a11445da85b7039a191c2ab85750ae215dc5d98bb117561c2c32b921d0e79191e5db926b1766191c5cd513da2621472446c5a709aa1252323c451176a1d2c18e81a3237e2c5c0ed86470a0616940c592750a36074c92a8047043a298c3b788f71202241c45d913d101a0e340f8835101b609bc5d68f09015d191e0e691bf162e076c0d1831d08a22ed42dd87250e96267c4d18bb109fa157438592f1043a298c979888d0baa4bd45d592f7071a0d5494383510c8e1cac97c865f0db61b8430390a9058a0dd42cf8686a5f3115422681c5219a0d1c315871ea5ef13f43a585b70f2a44f4484890711f6225447b88ab0a1e1db42c283e708ea1a2422c849517594bd639285b70cae1cf447288ed120e237c4548905227a21ec2c28793071a47ec22c86b5250e12cc5d752f394c616ec2c585cf0b9a169c5d680f301b63d4426184cd175e2eac20c86cd09654bc62ae81db03a24bbe0b99138911b16ec2ed85d7042608744468b16a5db1c943a5855d0e164bae3a088e711f623e43b752df91ce1cf285ec5bb1346176c2ef85a50b4e13e42798bb1175a03cc5318bab0e160fa406d8f4b217a3d52935c451176a2edc3a592df071648ac380870b24d62ec2974c18b24a94b7e2b1872508a22ed43a59207071a068c18e83550a8a48ac93ac7010e162ec40c59274a5b316e40ca81f8a597131495c5273917222ec433835f0789497e0b981d096a7159c52bc6570e8921e63ac87570c0d21ae47588788eff474c0db46978d421a5a228d2cb0efe073452b853b0a7e49cc228480f8f4a1d542d792ea88a3155c29e8b530ae615dc2b784508a2321ac407445186be2ea455f8ba517461c9427e817b20da22d445c88b711f622ec475889711de1ff42888745036e0f9c326806d00f6114427b8a6096a72d4c96f835f0aae2ea455f8b9d174a1c9404086570ada1d145d188ef02f622ec40081b696a715d496f8ba494af4b2c3bf81cd14ae4b649408b6116a62e925b0c5a924bd2d4e1af85b30b862ea455f92e90ac6482439288b5117223ec45d880710ce23bc3a0870103560ecc5b08b530b82044c10681d90b3607bc0b9817b0a3a2e8a5b0c3b3035617042c78b6122f52d4e5a98a60a5b307349658a570efe4b6494092e997522afc5838b14a5b34b4c96c52e18b52481296cd2cb0efe073496f92e90efe4b2c52b81cd25be170455f8b9d174a02042d485d7240a13b40598a6101e64b645cf4ecd979a06fa52bd2cb0efe4b849408a568d2f1a5c3034a57839a4bbc3d892ed174a07341af85b30ac6482445c88bb11de2ea458a838f0e4a295c3a283090c9a0a641468a61014a13dc22b90cd1d994bb63d892eca1031b3484052efa5de16a490f52efa5da2e941af85b30ac6482445988b9120e22ec48288ef17522c541c78a5706be0c2453084f717522c541c787250f321d1435a864d0ddd4bb65d2835f0b66482445c88bb10ce0f141848a61041e029427b811302c144163aa9104a5c34a0497052eb8d4e1e0c971c7130e324602970c1cd0efe4b2c9708b9d0efe4b8c974c7b117494b8e0e6877f25962ea45d292e306be195c2b385bb0b52175c1c790b709f20c2453052458b7616a492252e78e8a2394972c9070b6e24143ca52e3974a2c5491ec7b124794b8694092dea5bb195c96e52dfa5be2e72424c8e310914b7e2b085b317520d7c90486570e4a4b768938744a5b747440db52d981b63aa28bcd1790a4e)))) (q (q (ReplayFast.packedGroup 6 0x65499293298ad605ec85e9327a28206e207bd2e101ba267c4d1822703564c9c3dc83b70e5e43ac1aa80f7029a026447153279e1a053490e838b20b94c7e35a931984ca0c1a970cbb51582037497081b32632085c58b81db263e4c965d8856d263a43a2991c26506b143ae13590eaa6434a1c227530fa61e1cf2896c1db22594c7e10b8b1703b64934560531995824b840da8bb5133e268c5d9822724ea06ac45a909b217a2e6c5d8921d07520c74087810906aa4a4439787b91f154b865da8ac101ba4c645d892e10b4a085c2b685d7162e076c0ca931d8f562edc392874b20ea4c6e5cd838d2601480e3fc87fb217e44ac90152e180da089c9708149243a0e2c817514b916a220c459929f0ade19948a591fd08aa115c5d78bad081e0f9c22d84ad239a120a98cc17b217a1c2c84d9143116a065493a8b17042e2eca98bc4f709ca2eac5d784110876193488953158f761fc2340c68105954c4e39793118eaa1e72987c53108694c3645b85c6a61742fc984c8b30b8d4c1e2558baea60b116c255530386660a7c1ab530184ca4bfe18e8350a5fb0e3490352fba34246b40c68408a5f30f9c3268434a5eb12042bf8770a3cf479c06f52f382264872978c40f08222ebc08a92eb88ce12d2970c11302b94b761f481b92282495a967c38d241309941a8520383ee07b48e6c0f9239947ce128824f21f5479e3e087dca3cb106422651e18b56126486291a0a3ab02c48c6c043008e146a8afc1ad00ca155287cc54f089943a62d285d6a18b1c04344876ca14f115422b914b081e0f9c1fa8baf175a116c26084810956425e34490918d6a1baa843c1a70051241e2da915e8287131c0a148fb8356479247ac1ab23cd23ce2d991d491d716e487c48e98b664632471c5c1214d237e27e909691bb16cc84848db8ab6480a46cc5bd23e523462d991e08487186c12148cd8b66482205ac5c101691a46305869087e7184c1f9484b8466212a463c23121d1231611690c4917715c484341fb8b7207ea12ec22f04b90c5e1198316863708cc18d431584660c52158c23105610ade11882b6856708c415943ef87b60fba1f8c3db07e109061168240848f08b412344ad8b6a12b2289c4fd0a25143e27e850e8b9716cc2e547958b6e1e520fbc5b903ed07f62dc81fc8f2f16dc3cb47938b6e1e4a258c5b5096112ae2da84aa895f16d4257423f845a08fa453c8bb114d1fb645d87ec901b22ec40647c191c61f023eac8e30fa922a647a88a8903f23d440f48c191ea2342443c8df110d1fae46f87ea8f9b23ac3e648bf91d623a2451c8fb1145220e47d8882914b241c452485d90ba2372458c85d119921ce42e887288cb22c423247e391621f8a3ebc8b10fad1fd646d87f4915b23cc45647bb91e61eea457c8f311b1215647988548bdb23142f648ad917e17b2455c8c70bd922a646085ec8b0b22b42c248a7915e1612452c8a90b09228e45585848a6f229429b487f914e14da3e6c8a30a6d119643f8464801b1f3400647c58f8a00323e0c7c100194a3e31b8263845e098a0fcc5b903f149d62b285c78b66171a8d5c56f0b5646aa935c19f040d1e662db8798a3af16ec8eb52478f624b82840c4dd2101428e2e090a2a46b088491a50d18b824342900c5bf240147fe2dd91fea21300f488442b584620ad2844c5bd211110161f0840488170f8420546ff8a0e1bfa0b8c50902e1096611a82588bbb16ec2ee45db8b76176a2ecc5bb0bb1175e2dd85d68a43140c290451b8a06146a28fc5030a3d11c61f28470880f0f84203440987c2102225ac5bd0969177e2dd85de884b0f8c21242cb84720b2a25bc5bd096d12ce2de84b2897316f425c44bb8b7a12ea3d1c5bf0f451e6e2df879a8f3f16fc3cf4ed186323b42774c0f71dd1082e2e0820a840b170410242078b82081a104c5c104111e762df879c8f4316fc3d044e78ae6139a90ec3a9251d1ea61cf87a8a18708e4861507f8ae641fa356c5c10d59480e26692cea3db004409251bd835646d61d9820d8b8208328d9c41b0aa945de1f48436a2bf07dc2c084aca297106426f8454a2771594062c5b3037e474c062513788ce126a401c80311793e3e138864a9e13010405547118e2e1c448c041eb8cae07aa6b2c5bd083215525acc8c9162d24163a58bb6919317048bb48b987ce113a44bc3a903560d52444c31d173521ee344849889cf16ec2d384e70bb120060d190a08ffb22ec444476b913a24023a1c5bb23d91b0e208908b086e452c44146bd83b607ba32ac5b3226d191e2df8761227506f68a6843481bb11445da81cd10222b0406e81bd176215b42b78bb3175614762d9915f117222dc45d88eb11de1ff476641bda17a225c47d88b5037a2eac2b98bb30a3316cc8af41bd86c6020432b81bc83d7140c040856b06c6241429a8531037e1ffc40088df117621ec47784390e8e0f9c380851881bb037432385bf0f562d645cd41bd8ad605ec85e81eb112e14d447d87fb037907ae2b5870b217a48cc3a140dd90222ecc361822b044e2e6c0e68811158211445da85b322be22e445d88ef116e23ac3fe8ecd175613dc45a88fb112e42f45d88503110622cc48388a90ad60d8c32385bf133a267c4d089a30d7a0ec40f186510caa3e3c3a087010e0646cc28e851f0b160f9c86691b1175e3c242d9845b0982120c24080dd0ed6) (q (ReplayFast.packedGroup 6 0x1bc42eb86610cba15b443c8bb10f0605ec3809138a62f00cc25e907703b62b040ca93170bae15b48e6cbb1217a4ca484a889500da42fc8e681f6a62f076c5608195263a03728d8c117096d42560bd9095217941de01984bd01ba2ecc83b8bad099613045d58baf014e46c4949c11702c146c60198bb320ee2eb42658bab097a0374053866508ae13045d7822723620454237815d009a03d283bcbb3006612f45609317175613145d7846726564cb40369077176a1a9c2d7849b028e4c9283bc4670aca267c4d190770b9205cc0bd88b3176242fc99884b5096e14f420f86bf252646ba998c0f9022a2c5c997c19503b607da996c56502c203e408a8b17032a480a995c03317664c5c5d584c5175e119c25e8227022a4c9636684b6a62f03745d98033097a2b04053866508ae0f9c1fa8bb10aca41b445a909b262705ec92b528f8e1641b4914d09d0a1d480e2e481db1166478e85f81f6a0ef15948f180f9022a2c5c0ca81db037241dc0fb51e3896e1ad43648bb70e96172445988b722de47443c985350371468e92b8fefa13622d42e44fa187d2495c2408ee9910e226a27fd25721360c4e45a85c680670c4c27c8032837b0fa40de9256806700cc5608bb30aca49d445b91d109fe3e5c0dc806d1dd13e5e0ca8f969dd313fc5608bb324ea22cc85f856500663ba47cb44ff862600cc06e8ac1133e268c7f7806d011a0264053814f1f422ecc2b29275116e21ac5d591d1116616cc0df84ff176a13945d7841108761cdc39c88a10af648aa7f7c31309e23fba823c1a500513fbe5608bb3062649d445b886b0aca037498b83130066037456081b51f7a13dc3738bab1f6e0ab421890dd1f653f563928fb58e961e527d0c191032a2c5c46491e304093e562cf84ba9ef3496c3b74ee983b607dc46e8ec381f2468a3c0c8fd0edd0c4e0198ee921822ec47da812701ba3de41898ec30132029c0c78bab034e05bc3c083570a7e475c823478184ea0a8414e8fa11faa3e54329878104810c4e06e80331dd243045d88fb51ef201b418985a90b4e2ed45d6870b1fae1f0c7e883e91fdd0c4e56080331dd243045d890ad175601e418981091f2f48a458b431381ba00cc77490c117623ed47bc8275176a1c2c7eb833f1f2a08fc40f883d06253ba67748ac1176615940199275116622dc85f91d124522c5c0ca920300da06e2774cac1176615942d98ee9006603740da81b11d86029c5d5927502f222cc7cb883f0627049c13a83131f413e5e6998275218e20b411f8f9505460a747ea8f970e6e4a3c20a88a0a5e30c7c0b852e18c561022914d1631735480e0ed88dd03ee471606980f902b5452e919850ea14f16a43d885dca0bf119c2595047975a101c8f4502b8abe1c2c2899143213614d49144fb582f62b027bfc78120d13df62088f0b88b612b2776c58109593ba60198fb49cef171c84e8512917306940b8487fa29a10da27fc56b02e605ec5d885ad0e3613fc290856f07ce2eac21b841109ca2eba3dfc71b2341097e29090dd069500ce01984f904bd13fe0b991c484bf089c0198151243a2e6a07bc7c9115500ce560856b01ba03dc019825f042e16a458b81db032a4c6c96c881523a206e40b9817b176215b48e2425f806603dc560856b01ba2ecc1139275116622d445b929f213621ac8e884ff0f7e06e4299819304be2ec428185ad2055097e13a85130e0a1ce421d8bab014e3ba412f882f905e0c6a3dfcac1176613fc93a88b710d6089c01980f70ad603744cf89a302e605ec5d885ad0e3646b4290853d0ade0f9c5d58437087a10449788739175e43747858115096a0d1c046809908de1cd618f802889ff2b0493a88b723a221ac01980f70ad6037489d81b70a6605cc0bd8bb10e3616b42908eed07ce029c21b8baa806703dc0198217162e04245d8856d0f6243a2084cac1032a076c2dc806d0ad6037427e817b02122d7c27f8bab26364b64409881b2136495c28984290e6a21fa387c7a726251456397879c89ff13f456081950b7216a42b580dd0ae6175c3d38bb70e4a4c6c96c8813102a426c3e69257081e22e2084c1db240500ce03680f70ed22b042b5812701ba09d44cf89a31766089c2d99275116622d445b929f110621ac0198bb10b5a1efc0d9871b1efa06340848bb70e4a3dfc5d590a70a7a145427f842b0852104482f9063175e1b6c08a84b889ff228482384ff1bb639dc30b870ea14f2eac8d083e7208e4bc486e92fb0cc20ab2823c8a1086a1ce473b4f7f8ade19948534f7d958206cc0da80dd116601b42b5812704ea340c8a58f7f0a423e245d583130e6a01e441f88a1218e4bc411f90dd1ef91efe07b8033176216b42818ac1176649d4459929f044e1efc299902b973617040f1875b243a168c07c811508b212b45d747bf81ba03dc0198bb115822ecc93a88b723a222fc45985b300da15ac0dd817322962eac70690470f4a2edc392874508562282387c70f06261efc4214f818c421022084c1ab076e1cbc87588e302124a42019cac1176649d445b91d1116a426c45985b300da15ac09380dd09fa05ec92b851307ce00cc3828f8103661cd445084291fdf2eac33284569f032b040bd80dd04ea2d7c0c98f8120220c4c41f90c7109208fc18d8fef066640aa5e6d1d1117e15ac5e68b5e81ef03745608bb525c203dc10b8b1703b6) (ReplayFast.packedGroup 6 0xcc531806908362eac03e8f972651106e9aa80690ae613cc2ef87ab08362eda968c7a725a14d8e8e99274a6ab2b045d9935524ea22cc85f8b9b01ba2b040349163063a2c5c0ed92cf25b14d8635384e9092a16743c5535f8ad62b029aec3e70905453e1f4914f24ad4d6e94b8512a6b31c9435a8792a6af01342045355897a00cc53184d1099e13245d58bad175e106423393538d9a12ca9a8c4ab121a1e4a9a7d18d05594d368e888908fa31f4448153478aa6081a2e6c1ab0b994c9e9938512a65b21ac21b45cd8766081a034c069006608ac2e68ac114c64d1c5d5807d097a15a42708baf09da2eb406d86c307ce17441f48bb1234203cc28d833d265a3d1a999c5690e0214841f3843d266610da9a5c59d09394d1e034803309e608aa99ac26d0e62192a996c0690066175411552c3808e02b28e4c0d30939464e39783b70f45462607c820c81ff04fc0a280ff01fa0c34420c7c9108145ce24290eb910e202a7a7c75523253b4602f80ac91131c04961482b8a6a1d02034c03314c62b0499a806916c21ec40d88bb110562eb4079817b01b62222415c033266a01a47a785a90f62175c29f8ac114c62d845d5807d0ed2037413a84730d4e45cc4158ed11e0f011c02084989da300cc06e80ad076643aa415ced11e0e185434a882b11a5203e3aa880f0f3545ce0198222a1d3167424d9097892a01342054f4f8b521ec42eb853d16c22eac53184cd098e2eb45d786a708ce375c24d8495017e45ca7a6c5810905198e33190fa9e9311a43034f198e560c8437f4f0d8afe1e4a753c5830f2932b6161837098ff1e9c8c4488997622eb40198a6315822eac03e84cd07d23a9c78c8f490086101a0d8c56d21d101a60198a63266a2ed41118069175a036c0798889176e06c42d285cf17623d44266841b175506c65da93350066088c0348bad01e622245db8a6301b62b040d88bab00fa13348a98f0d1d4e2ec42e9918d015a017c90e838b1e8906c65d68889176e00cc53185bb01ba267c4d185730cca106c5d88503035606c42618baf08323594226872b0e620fec29bd0970c0d06c65d6803314c6036c2db8ac10ad61c9406e86650a6e06ac3a58ea7195a3d3479f87391e9e1c7438a8c7f03623c6419e8f4498ff140c06e86650b6e00cc5318ac118fe146c2268173081e47240dc4c7f933e268c1f384410aaa1cc43038c7f175e425e23686bf096531fe2db908b1102222c8b788a10fde1e4c254813e8a6f00cc5318ac100da115429b841903662ebc2618f3e8a6f115422b840f08320f9c5d784c3195a422c4438536883703743328ac10e4a1d2c38590bd112a22648b788fd0f26425c3b640698b4e16ec560841b11122edc8a98bb10ada2b045d5803314c601f48a98bb10e4a31fc2638baf08ce4cb40348401031a146a034c4670e96267c4d180691212455c3b68b9b0d12487424d9345823603ba034c7930f2a1ad41c684b3096e01a4943811b0e694cb6392874b0ad61c048d691a102e60f9c9a281b9036e14cc39c8439265a21d29a2c74b0ff24cb68b787930f2a1ad41c68b9b0966478618e928698ff2b045d5803314c601f48a98bb10ad603744cf89a3269631fc0c8853323c210dc1f3851b23424cb41d48b9aa65b0cdc1aa83510e6209ac9a351e18e4a1d2c43a8877215e45bc8ab88ed265931fe560856b0066298c5d5807d22a62ec4392874b18fe146c8d08173031a0cf419b81b90ff21fec8b791570f2a47841c68b9b01de030c1b54c7f8356140c3a585b7158200cc5318bab00fa267c4d183e707fe10049a281b902e646b438a8c7f081e10442aa8baf0e62119c25986bf0c0d31fe560803314c62eac03e843710ea228463f80ad1736017c90e534b8e4a1d2c560803314c601f42b580dd0e0246b48d0817307ce4d140db81b90e7214cc21d887522de4d2698d8794a68b1fe43ff916f215e1e4c21b86b5081e104482f8baea2a71d2c38591532179106e56085a708e6037413a899f1346109c2b98665243e1eac5db9345176247f48d583f5089a107420d93478e3a1c54948860708d61a6424a53458e4a1d2c2b5870b217a225484d889922de239c47e87930e7a1db49a1c635268319ac30586590d26232e46088ca9e1b2eb45d585d71e1a15b45d883e90212418a99fc74b0e4a1e4a99ec1e304194cee02180ac911306ac1db872f11120d5299cc33106a14cde0208496a29b10f48a6850ea5e3069c9784891902a22444835335806608aa999c5330e7206fa998c7250f2946d607c91b4a63b106425a531787d24a3a96ec46b092d429e3929206a0ef10442564b5986320ab2084c047080d00ce01984bd20ee0424853931d175a00cc06e84bd02122b0483b90c117622ed48e68bab097e2ebc85e8895217e4cc40b0815f00da026499480f5032206545ac51cd814e19940b1816108ae013405f80f482134c745d69077006612f45608217162e06548e685a916c21ec45d585d70ad215b45d8817b02124b728e6d077042e2c5c0ed8ac1032a00cc25e8bb5262e16948e65087835a421a98ed077006612f456085a7263a43048eb85dd1762155c3d887ab176a2edc38590bd0e4a1d2c44a909b113245bc47388fd265b1e4c39e876d0d6a4cae32686890dd5478e8f18894a63b41dc2d38033097a0374560899f1346085c58b81db0ad64c5c5da86a70f62))) (q (ReplayFast.packedGroup 6 0x243c8ab88a3117e21ac40c876d0cda1d0421b81fb06ca131c07d846510a54dfe20d818b00654df601988bb815222ea9bbc06f083616940198213162e076c10e8a630aea06c43a1921f097a13845d68bab175e036c9b5c45b0202104425692b5a56a223a321c1f70a6a1e4a20dc03300de2ed41098b1703b62ec406e841b0e0215749b585d50b9e190a9b5c03300de037410e8a630aea1d0c5d680f301b64dac05484f30cca15d497b84570f864dc29b5cbad17622eac1f48f4b0c56101297bc66509e6115220dcbb1176a01bc97b85cf0e16106a9a5c31d23b14bde019806f01ba2ec45da8213162e076c2ae870b08361754321c7ab176e1c9498d92f6883700cc037821d14c615d43a18bad01e6036c7aa406f8c8600cc03785710836062c0e853458d7a4c3e84785c8a60f23bc8cfd19f0b914bae3f7890297671a9c35084088c8701bc019841b0316190a5cdc7610f45190e06e92eb17562ecc2b085c9116e22f43f7886b006601bc2b881d300da028c531822909a217045cd81e3243a03e409f80db175a16ac32183ff0a35190e5d98561006601bc2b88503133e268c2d5851b07ce10dc20784110aaa2ebc26b84670966168c32190a8a5d70374019806f0cca02a49b588baa57f068c0ea52ad883212ca400c0a910013de689591571ef146d62bf8484a1c322fc435930ea0d7116c4524fef809a101a7a0c55303a126c62cf849a933b18ac205480f88224c1227fc55909960fa427f44899fde144a22fc40b0c4e126a037c06f02e64afc5d58bb31762156483688b52136495c28983e9175a12245da89b108bd12265d881730ab2492a1f5c20d01ff046408f802880df4afc5d58bb317621564019806f01fe2eb426583e90b8e22d445b909b10d6143c0eb806d087a195c39c81cd013a101c7d940ff87d601bc95f8bab176600cc35385af01fe12f426884c514c62ebc233907b0936013420586210c5e037405182a90dd60bec0b040ff87d616bc353806f257e2eac5d98bb10ab200cc4d0899d0b8e22cc45a88b7117a4a7c84d886b0fde3d04287851307ce0fb483d8baf0822075c036880f0876298c32b817701fe034c24e8459091212b40808b169e834bac1f5445f8d4e117a5acc4d708ce4c92407d377006501be95f8bab17662ec42ac85b320da22cc45a88b7117a4a7c84d87ef16b2298c26883eb00de0fa44d88bad0d4e117c2898229117e0f9c4d883e9175a1a9c83d8baf082221ac8fd83ed09fa26844cf899d134617040bb8489093a034c07f806d0862438439e853f0e4a203c5db44898066067c22c859f236a12b222fc701255901d69a5878a80df2ec45d98559257e2eac83688b5213622dc4358b5914c613441f588831342267492b850f0e1a1c14244843d086a01d4037840f0822104c5d78f41175a05dc06d906b08bb117c22e80f69e831a9c2d784d708ce41ec11484b5093601349a2448997622ecc2ac92bf175641b445a909b16b2298c26883eb0a1e1c143868769110626844ce8739260e2eb407980db09123d0c79f878d0dbe3d02983cbb11766156483688b521360fac28792eb8e021a9c2d792ad973647c63ad837f0f15203e3d2880ea0f7135c83d43eb97664afc5d58bb120da22dc45f88b522ae15644d0899d176a1c2c98b928f07d62e6c9be873d0c9e48ac3b9874d0e9e43ce45690f2a1c300cc9b881d30322151c95687cca08b19b4452504180fe40ee32b91f096b32ec45d58033041e2c5c06e80a326fe2ed49b88b59097a13142658baf175a119c35385af0936052425a4b59976241b45da80dd03b622dc43588b3217e2eac2ac8b5920762eb41f484350a6610440fb8baf01f240fe36688d8a077076c83688b710d622fc459929f217e156427e85b31342267435384f10b5e40ec21a83e707da0fac24c849501a6116423388dd114a2ebc2868177095612b408181050e7a19c400687270e4643c281dc533082207dc5d7900f81f24baa5acc033176a028c13a88b5213622cc94f8bab1762193432982ad049e09442058b59175a0fa42878739208a40ec80787a509ca1b9436f8bb7175e40fc82086b721c12d66326803301461a9c27885af092a1bac5ac845908ce1ad42159306a6ff00cc051906d116e22fc2ac870b262e4a3c5d68b9b09e24df439e937b885a4dea9bec0330e4a44a45db537b8c9a10c45ac537984ce01aa9bbc0a301b94dd605181d68dff0ca437f53718a7a15440e9536f832207da95fcbb31762156406e866526de4dd40b99371175a4afc25e84f70b8e298c07988b501b63ca484d85130e723c8295fd1cd257d4dd601980a903ad4dbe06e8665006602a45d98bb10ab24dac9b7817326e22eb49ba8a6301b6133c2e38807900e22d29bac66509ee115c156805126e718bc87d53718cca00cc054855909d2115c1f391a2a6df00cc9b6c0a921414dae2bb8551033e115427b8228a6d30d0485c834aa6cf154c0ea5365833e07529afc53309594d56260930495830f9c229441b834600ca034c58103ed00ce560803314c601a49aa841b176a4d7c2d48b610f622eac2ed85dd00fa15b425e84ed09c22ec45d68baf01b60fa4361441ba6aa2b040198a6300d2037420d8bb1218215b42d284bd09e613b427085db17562eb40798baf0dce01f42b480db0d863a841f3918d2342146c056833f1f2f018c153441b9582) (q (ReplayFast.packedGroup 6 0x4bda823c1a9208d4fd603e81b6a7e7044c10453e58b4e4f923d7c55d0ace2bba1d2c7af07494d1e1d091b98226082a1d2c3a50bb614fc2a091b8874b163c2c683a5268e0e943ce53f18742082a9cbc689272d488e2da9222a52f1c2c94b50e38b4e438a9f7c57309ea177a9f6c70b1fb94fae1bc93cca7d3076c96c53e7917e1d129f2c4ef0bb94f8e2b984f30bbd4f863929298a52f4a5c28753df8cca13dc22b53dd8d520ba231fc5630c7d4f6e35482e2a32f06548cb92d8a7b3014487d5171a2e2171a31fc55d0ad62bf231ec63f0c7a15529e0d3c10b8d495e1f49256a7af1dac8865127a24e171a9eac56b117e47443a2853503754f4e0808eaaa7a30fa491953cf89c217729e6c39727970ae41b853b385720b82871c4ed0bb93d5e871883c81af035c3e44eab9e1e3aac09a8f56a727106426e845491bb158c46e512da25a23326e5c35114c70ccc1524873806621cc53187b71b952f3e9c9844c94c7298c5e78b1ea12b1c643c24bcfa7562e8a531cac914c607d41128bcf1b974e3c5d14bcf832a076c5e785b307921eb43d985c917a62f4445988b70e4a1d2c85f916f117e2e8c0fb8793063a03e435a8351250e23641328bc9039a128c2538363227622943a282991b9521ce0198873212a4eca874cb610b5213b435390e922cd4f261f48f4aa7731a9c83d53b38f6e4ee29d2c39506ee0c749285095806621cc10c822123c642529cbc6b50dd149768e88b5ea3c70e149cb509da33606e284ac033212a42748a98b22a13b157c9d980330f6e1c2c9c78ba6a12b49743db81db23c642549d28bd890e700cc439909d27714f0697288b2a13b427443993c100654f1e1b1807b036d4f061c293c0a78b0e741e753c1a7820f3c1ca8ba4a7830e149e05155a25645529e1c5af0d4e12529e0d3c124fb0e7493e53c1870a0f3c1ca93a916294efe1bd8bb6a77b133c06d88dca77705ec479509d90e600cc84e93b9a71e2afa98fc70b0e81427684e8bd527524ca498f509da13a4e3c5d253b383b6461a439c0330f6600cc9d9887315962b349dbd06d275b1d2c45a915726031c2c3b74873a7660f24980931f10e64ca69d58ba690e74eb445a906d10e54c7e590909d16454c060ca932906c6073498f9301174d4c7e0ca81db0e4a42f43a58895217e45bc0fb879301f24c7a9dac4f102b94ece9d987ad17b242745eb53b38f5a2b3a84ed06d213a42f2994c17b205623cc5ea532786c607328b5c19503b6157c0bd93270a26225444f90bf0a2245ac0fb525d964a497458a51e3a49a29b27d0c55b1f4142560ca81db212a42f4994812923c521ce9d58ba4801b036c06a83ef10e600329d8c0c900514ebe09184baa75b426c85e53ab873a0ddc90e831d24dd22a6454885707214ea60bd912d0a314e9e27086cd0ddd4e961cf93a38e5e4e229d0c7b7271d4e7e2c585d6a73b0e749cdc38524f94e6626b86eca72f0e6c93e4ecb86c63b2a9cac4d7096d4e4e02390faa7230f942d1538f872a0ddc1e7538d8e1648aa9c5c62d0e3d4e2636587a0a70f034c1f38496a70b1b24259538385864e061378028a6ff150429f839522d94df613281cca4c70c7494e8345068605b493153498e4a1d0295dc265054d47be13382a4a34f189433ac6750c0d42c603d836322752ede1ca83ce976b22ac43883ee80d3040403484ae9763040409f4baf820207da5d6c33506a92eae1cd83ce962f0a2c80c4a6394c62b242b28bce94c7157c2ac8aca934721cc41346638c4e1022037c57b0f2500ce019806f0316198a4d0c4ed218124160ed81f8902310d420dd0b10e790376212855480df01bc20d80330aea03742ef84f900de106c01985750bb6169c95d40dd80de1ec406e466380de106c8f7803281bb26845d6841b0066198c58b819f120a0374019819f176201bc2ba881103aa23240f0806d0152298c1028bab01b6133408d855b07d21b0c5d749058066469c0374663976226845da89a301ba05cc0378033030e4df45d786631756156c5d683e924ae22548b781db176a01bc482857f0f562edc39293488cc715d426d80a90832113c3318454a6fb076c5d6845b0aba24162dc84fd00de4df45d583e924ae225445287ab12094df620d803326ef02a4957536b820241da919d08b1dd2143a4d1c9a10836268a8f6c50f1e4b48cc39e49a3975a2ec401980dd03ae028c054809d14c603cc5d5840701b60fa479249a1883600cc037899f8aea214e2d384ed0bb12046019806f0aea267c4d18181030e00a406e809103a9106e0378033043a084c5318b1703b6204442981b1097a26845d680db08362eac270936b175d106e0378033043a298c4d08bad01b6204442981b1097a106c2d48213162e076c2ba84db175e040422d91ed02e607b498dc805217e4a7c8fcd35f03ed47b628d83e70906222c28881f093432044037885309da06c2429c41b0f6201ba408c06f083616a40198213162e0874531857517622d843d88bab0e86175c5d680f309c2036c1f48baf1e9604042038f17001e47b2232c37f23f1106e019806f0aea106c2d2881103464df49bf851b235a074c315918d081211cc019806f26ee20441098b1703b62ed43d58bb70aea068c9bf81d300da106c2d291ad0e02146c1f3937d1756159c3a582750e4a16e410e8a63035e268498d90750f2a14b429989091216) (ReplayFast.packedGroup 6 0x16ec62f84fa8f872e0c652837305c61f0c40e90d71919398e33982b69a0f051ca334c8d9b620ace33982b28f8708fc3e1824098bf049c18748b18c1e18d445882408f871864307861b0c1200ac018803b1c56124c2048c5f0f863a14a1b8c8c98bf317c2248d068a2f08b441f883b218e435c121823f0482000c018803b0c12178c30786190c2a32ac16b82b71b6e33b46e284930a2e4f62655ce631cfd315e11f82410c3232dc3078cb10c3632ac018803b18ae51a4649547ba8f6379417c82fd1b020984663547b8ce60ad415b8cc7000e0bdca3ccd6d1b0151de02e8d6c83bb018c014416b8dee05ac0ee9074a8eb1fdc12e863900ba379417a8cc6a8e72d8c5849471871e2dc2731cc871a163a4c73194698a2e50faa32cd6d1b15515602e8262a8a3207487a825c97070dcc64b947117065144a348d74a8a35194a2a86b50b7a17041828301017e019ca288124a8ab35346a7947505ee330c05e85bb0b8251cca2a54759a9e16ec2e08d490c721fdc87a883b061e51ce09394729adb18e41314b839ada0dcc64b8b831a3135b61b985bb0b8235b4a3994658706356a6b6c373192e51c40d78d4d1a9e51d4093866f061e20fc41d87d521ae0adc0018007017a020ca328cc2970716ec2e08b83044a054c1564b839ada16f42a485bb0b8214ec68c822501d605540a98d6908aa319c2198b87170613045c0547586e6325c6b882df1ab551ce1148d18a8e30dcc64b82d31ab551a636d8d7ca8cb051c6335451829234621b9c373059a0b3c6524caf8c7251421b9c373195e3292659c1db03d932bea34837328ca092412a8253046a16542c885bb0a9a17042c3853b07060b6c196833b0672089c1148cb302e246b4052808b029a055c20580d1195e126c655802908f2261aa34d4650b7615342e0853b28d20e0c19c9116a8d30dcc652511783a6089a1b9c2d91ba60b64a3282490b7a445c1b9946928d629640aa80eb02922d9c66a84c116d151a616c82490b7616542c9947086e7445c1b99468a8db15642e3437385b209242ca85930b7e51b41b98b70a8db0b6412485950b2616eca36947186e62db2a36c2d905ba092412a82350b2a164c2c8854b0a9a51b41c6837112f20d541ac832104e2181c3608686a8db16f42ca859328da14d40fe90bf116651c41b98b68a8e3149426485c6a8db51ac2de8b690992158ca258583278151ae2ca859306e551a616c82490b2a164c2e08b0906e70c741b95117a8d20b64a3282490b2a164c88b815328d651c49e6946ca8e35194a37c5bb0b8208a2a36c5bd0b822c240808b68a8d70b6416e85bb0b8251b41145117a8ca51a4a3583bb017a0b6416e946d025e321c33782b721ae445aa36c3bb017a3d5c3378e36a8d716ec2e0822905b20b7412482550b7617040aa80eb044e15242a6853b03a6062c9ec844f1c6e31e47178e2b085e11e45c0546985b236c2a33c05f0249366674782f91b313d5e7ab830aa8cb325416c8d2aa8c719cc2de85bb0a9a170429d945d0176049c0958135056e08a465f8c631066017c86381250022518468c8339049207440555461806e08faa2cd11d056d412e2dd85c1024e08a46a04ddf9bbe38546e7828d1aad405e2ba85da9bbf405c6ef82911a9d405e14482971ad93fd67fa904b051a405a864c61528b24324349545f8c6a516aa2ec0bb28a9516e30788b128b300dc8345457a1ba102402382aca8ab19cc1878f579eae0adaa29c05d28a51f6e18787db01bd514e31b9451861e43b413145e18bc2179c349544f81760ada9f9c3a127e551362ba821d23ad512e08084c9261607eaa24c411098a12b2509ca15142600a2a23c575043e07429f9c21527e55116091921ca887086c1e654418082051ca0e50998d8a107c259411b82364262a1fc4490c42011c2054bb189862ec2a1ec51321264a0aa1dc561098a171a063c16d018e00a2a1cc5610b8d1e36305878ca2ff148c29985c722fe07e2a1bc0470c4211242045435859e012c07a543382a6055c24b52258e4a4892a18c6270c561e12a17c01301e150b653080db173d50ae38c83429cef156473b54298fde22f2a13c211040d051606d8144a3ff087c8ff5425a61607da85dc5ad0e2e42ec8d05127a24e1d12a11c5a50ada176a3c1c5ad0d421c5c3c151918a7e46429c9c665272550860798f30a83f0134a0ec0bf01e1506e07c81910409486645a888322564862a0cc2ed0551505e06180f09e8f03cc7a35415809e014c28d54138d4e1bc240bc38d254915e640b8893102a16e408084110f9a15e4256541188221f32a07c56b037550362c6858f06e14d8e134864aa44b1d049128792a3fb1b2c3d0879f0a7e1cb42c6851b235a18ac8db513d801e03c2852c46f005122ae25c84b70aa2167c10645018ade47f2104c049009a146a0d4d401227a5004105820903524292240c10b022200a2046c099011a00a206bd36316bd00be26585650b6644ec0dd802f085601cc21888a10af2140424184810d16035c455540b814e0582458c6591162209a9a3c215268d0c4e4418312a61b104421a886b261950262ce8494a80f078c1045405832a4eea9efc0a727bd459e3d99166a80745fc93a540183be069410349a393460fba45cc1df11714ffe15c82e6801b036400653fd808203c29fdc70124c14fe63548788a7ef0ae41b552f78ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x37a413b8d7c995f010c0574c5b82ae35a23e1c0c91a0d098602c8082816f35b405b826101a61f0c62d82e104920954129823505ce164c2ca93cd0776374c7138db101760f3c65781390dca38ba657c5950b223d5c52c8669195e34d26b6c0b70f8635b41e48d2a9adb02dc7214caf8216034262dcc5b016e1f0c1dd82611c4e0bc417582f31ada0f246908cbf1a363504095805d195d35b66f48e9b19be368ca3b90ed222934f62c3853b06660cd48d64c5b85760af42c98595016e1f0c9e6826101a6316c6b68d3d05d135b63e1838d016e164c2ca93cd18b60af411c854b0a9a25e41aa8359064209c435286069a7b08e412982551a6b0e342a5854d12f20d5418f832104e5316e1c682bb016e1f0c12483cd18b6341e2de85c105da0a940a6946698b7098405b824901a60ba413282a70daa0c1a3e1c0b718b632ac3e180b704c2034c1708d0705e60bc471d8d5b199a362ca30911928ed341e05b8e2699573a146e94c5b99561f0c05b826101a616ec2e082e10576316ca3782270146335613282a498b716f42e08d191a42518440f883d0616049c09a8c8728ce316a655c7c3016e098406982e105722d8a62bc561182d1f0e3e180b728d60ae43e14955829a48c415d80d08f87092416b82490b7e2dc42e08b090b762db405b826101a6164c2a5854d0b0e076c8bc874b16de1aa4173878b066a0d54175835685af16fc2e09472816f152c2a682d7016e0cb41aa85178a96153417b835686e720b43fb42d7816e0e241be838304c2034c2ca8591046a094c12482cd065a0ce4068854d0b2a05c416b854b0b7615344c8837285af15342ca81710a96170416b895506e700a4137835685af15342ca81710a960b5c1c6835485af076c5b192a511d20f0464382d722f21d2c5b742d78b7e153429d8a5f157a265491881d2816f02dc1c483830b7e16ec3dc8d7c816f145c05b826128c2207c41e823d0706034c17287c305ae0dca3e1c06d28c2207442285bb0a9a170429d8c57222e348228bc0b704c2518441287d7103a43d401b83830a2e1f0c6f28c991b0232ac1768cc6995716ec2e080590252020c0d782271a41326602d8d6c8f870bbca3a8d808a2f02dc1309461026a20c205bc26128c2207c41e83830b7a17043e18c990a2e02dc187812728ce321a64cc83118b716ec2e081270452318a28bc26101a608f428b868907060b943e182bb18b5321e2dd85c1190d32362dd85c101be321e093812b045232fa62dd461104a1f7c01b85bd0b76170462d80df024e04ac1149467197d316e11c9461103e20f42c3853b08e611f423f8c5b1cba0f84a1b80471ce2321c2138407081218ac8d69291061e017c0958cd4990f517ca2d8e750c6e0bbc6c94c5b88fe11cc646842708961114730945f28b6399c31b82ef1b1d1f0e1308383006e518441287df0a2e316c40e90f50b7a15242a585bb0a9a14ec6378da7190e1f0c239847d08fe3774654844509f6055c69047c38b7617043e180de990f001c05c8cc705ea0bb4a3c8de498b751845c1c81d21ae198e337944e8a2f145c6f182610a2e19e405d9461104a1f7c01b83830a92152c2dd854d0b8214ec6378b8301be11cc69082270452025c05281571bba11ec3318ca898af0cf41978de7221637225c1c5bb0b821f0e09382291a4119e66f182d51b4d145e1309461103e20f41c185bb0b820b5c1b98831024e08a469e437385aa315a16bc26128c2207c41e823d0706034c2dd85c1055e0b94a31830f024e04e482582290db234d2130cb8305ae0e0c28b837305be0b4c64c881d21ea435c33c8c5b0f86321c6df8e4f18be336c13082b51b31316e6d3947b1ba91f0e16f8c99103e20f441388d7103a435c1698c570cde0adc05e80b70c2a0c3c349812708e603c400780410f86316a62bc5bb0b8232aa33ccc99103e20f42dd85c118ae19e4655c30f024e08a468f46799932207c41e881d21ae19e462f90ef18e919e633c90ef199132661168243047e090401d860f0c3232aa33cc6790bc619bc120881f107a43bc70c4c5798de378c6d38c5f0c2a19bc6638241223a19e21b9cc57103e20f41b98c9e8f8716f42e080b70006049411f8127106119e605e82b68a2f145c64f851717060b5c16f82d31bc6369c018823f103a435c33c4517970600c411f881f107a0b5c1c18373006208fc40f883d103a43d418785bd0b761704093812f045232fc05f812500ae019c12e8d1a86e70c3c2dd85c1024e08a464a42d786e62e0c6e9851705ae00c411f881f107a32643e14cb180b6098a64cc30f025e333417a8e3a8f870b8c71d830f02761b6471742d78a2e374c5c1837305ae0b8c17087c31c75317e2de85c118bd1f0e3e186d51c651f0e63c85bd0b821b643e18c5f817e341a3e1c60f0482207c41e93d9061d0b5e28b8b830f860b5c65a86d51962183c120881d21ea317c1778c9898bf18dc131805d05ea32423e1c5171ba62e0c62f881f107a1f0a62fc2410c2a38da3e1c30d1d0a38ec1798e268a2f374c5c185bd0b82329428b87c3018639fc62f9465024a017c63c54659706374c65285170f860b5c18694651d0a362e6c582eb1c4d32ae30a8caaa8cb38dc666861528ee446412053d9999a04cc7174e85877a381273fc0c30a2e317c018823f103a43d42de85c1061e04bc666812505da015ca324c8d8b7a) (q (ReplayFast.packedGroup 6 0x362c0e6945304ca346a509c289039925562df85bb0f710ad664a8d2b1a4204ac00285bf0b7617045248a6f14d6076c1c7917914c21d2c1bf8a6c84e70aec01440b79baa381c14a8c7a800b0ad400280b704ea16442a5854d0b0e09cc6ef8cb7046e2174031839b06aa0f3c1e6831f0dc20b8c17482bb0082054c01480af07c2112c24a80f090bb21744aa8d4f051e31ba4aac2950512319a42ecdcf1aae0a2c63a45959c4a0a5c745427384aa094c00282b5016e152c2a6839b1b3e0d541e7826f06420c7c69e8333066a374c139859505ce381414b82951c6631e436d8c5f0609165600282b504a609541cd8d9f04de152c2a6835506420c7c69e8333066a0f3c1398dd304e20f3411a80b7108e0f8413a85490a761b9437086d719061134182814d015d09ce11a82bd05760b3c168827307c2161c2c8849d19f6329471f8e37142638aa15ac0051a5635b405b82b506be1652424c14d28dd16560028e04856b02dc002885d12aa325c64e80b70a9615342ca823b063e0ad4703835905120a541378d5f18f634f419a8333109250fc4fc8e5719fa143472345958a96153429d8357046e09bc2ca81d30302327a2cac54d0a960d5c13782370b2a07149788c9f9386212215ac0b70a9a14ec11d834d063e32d469e8335066636640e98ce9287e0ad4705827d1b1d32760028dd2856b14344fc82b4992f374c70282971c650ad615a946e992708a40a981d2992336c46904955800a0ae4a35485d800a16542c9838d27960014655838d1386255442e4c8d85764e02643c6070d3a0af41714c5b8d521e2a4aac0050b26152c2a6858706b20d5411b827106421a743c583350e323b74171485d800a16fc2dd87b91c8521262ca85910b7615342e0853b044e08a415a81d3030e00a415d810b01c2034215ac5950b22054c4aa4005816e152c2a685870a760e0c1be8389000a0e3415a884906aa0cc419791ad03a22f84568817b19c121261c685910a9616ec2a685c10b0e14ec113822906aa0cb4198832f1bbe46b40e9943f02ae054ca1985e517ba1bd637a88490512377423d8c9e9093328c23d8e108deb325c23d8d688bcb15242a5854d0a76358c65482891c150ad61c685bd0b22152c2dd854d0b82161c29d82b5044e0d541968331065e377c8d681d3287e02f41148157014a50cc1c78b31165a2cbc5948b2b098a0fa472e40bd8a7615342dd85c1044e074c2c391ad0b2216fc05e815702a650cc37a83bd1946388467b8e0b0bca384237ac5870a7646b42df8de719e237646ee8c9f0bcb143423d8c48856b16fc2dd87b91a8902f62df85bb0b8208a4690830914fd00161c18e3b071202dc64880bd0bca353c64f82df05a6378c6d38615056a324c17b82f9069a331c6f280051b910ad605e8c9f05a6369c16f8de31922353c05b8c9d1bce0bdc17c833d198e379467888490569179671d80bd016e179414486f5193a0bdc17582f91b5a38846518cc91c3a0cf416f82b519ee3864424c833218e231237ac0b7051232441c183891926186417b82eb05f20d346d68ded19923874002c6f3056a20cc8638849048e001418d45e59c7602f46488383071202dc64b82df05a635c46a6866f0bca184464982f705f2330c6ba8ddf1aae0ad414a883918ce235c34984731afa50dc3738d6308f235a233cc34d068d179671d8c91017a325c16f8d7105a6353433780b7193a35e417b82f9069a0cf46618d751aa6339415a8169106620e442488d710ba0c6c2f285e90dea41cc8a286ba817b32442e08383016e16ec6508c87193a0bdc17582f9069a377c33c8ced1aae35e46618d4d1aea0a5419e80bd056a319c6728837006a1f7c6468473286e34646b1822908f6316a676c0b7006e0a246f68e21199238746d6833d056a33b467b46799a9e37246f38679198e379401b833d056a33c4676c83302d2336e8638849048e179418d4c8799220e0c05b80d31bbe32dc17b82eb05f20d341728cdb190e33b46618d751aa6353405e86f3056a20cc41b88490fc6434c08384a30dc635a2676c0370c320a241238dad1992387440e90d70569336e6a78da7198e379401b8619056a44741234cb7996a373c6a782791b0132d665a8d490512361a65ac27d04ee355a650c0d319220e0c1c480b70d120b941758c92993b152c2a68357066236646f34c938b7e16ec3dc8d0699230e0c2ca85910a9615342c3853b046a094c16682db065a0cec19c82d906ae145c0b891ad05f209bc068802907c212746488de319e2379c64f8a131bb132462c3853b235a324465b8dc51d2639ac30990f69923161c2c8849d0b2a03442a68171192233b46df8c9d1b6e284e286847f1425324666d8d011942324c65a8df31921336e6fd8e8f1a16336c6f9c6f302d20ad487e831a9a0302ec33782b7106620dc42487df1a0200e423f8c8c9a0337cc6808e4b8de605a418d4e3b816e15242a5854d0b0e14ec71d8d5f059a0b6c19d833905b237546d98e4f1c0e395c8d68ca7052e0a543088e4b18f643dca1f8e469c7702dc71d8e069cc319bc15b4e3b85123752717c32d06a933a667b827d19d138560c092f09b63346c13e8d269b3f152c2a683589b33388413e8d9e9b1734e414b8d26990736646c58c829b330a6414a8e149b2719ac3494d8b852e0a6463a4d6d8b7617041134d358b2a164c8c14d079b46) (ReplayFast.packedGroup 6 0x1eba121c1ab259908b6116824287e700e41f94399833e0e623e1c56d0f8534ae2ba91fe874b08641d24d278eb60dfc9094d218346511a68fc74b071e45e268dd18f03f5346625c84b708424292637c31d04a2093c6374d138f5a0f3a396c21f28450e6610883988e531cb439491b723021e7a470c50311c1342e26284110955341e397923a9177068c45d46f986960d0437c871e9a03078c2e0875b0b5e168a67ec20f033e0754464923099f7116ca244cf7a09e0ef48174cf18a7e0d5a676c397079933a62fe85f51986199a672c4f1092d22361f083e5111933862b685a52341337e1f085710316146a66bc74b13cd333607c8cc980da0562663c5a10f11330e27b8ca0997f0f841f1857708a532e629a81f8996f005c01280ef01ea32d62788ca2995715dc1f083e30cca41ba654c5bf0a0a0f8c653c72f255532963ad85a29423135c6514a09942213042658a08942328442628a0699470f841f293c299430f841f180a50aee113a64bc4e5192d327e1f083e50b5e48ba64bc3e507c64e1264ac6a907121e12649d2b728d932460d5835898f709241564c7586c2503a637c35104d609b43de90a906dd318e1be82490685317e086846f0969284e26e91e492ab1ad442ec64d0dd121261be82b905c60cd41b547c38b4a146a37ac0db163519e62af91868bcb193495d459383b645e22c8c58122f109860978260881b0134313840c800b001405b80328b0f1b1c36086068a9b09941ab454b96f21c2c5be45178d0e181a05bc0b70a9615349a540bd84720b2c3008028816f0eec05e8d2b28de02f46958e430a2e161c13280b70292054c18185498db60aaa28bc5170a9a152c2c3826506ae0c7c11d80bd016e00142a480c305e20b2c69586011942054c03582a5009600a22c3c005039a02f469583bb017a02dc0028e430b0e0b5c42e815328dd161e6ef804b04b218a431685928a2f02f400285e51c4d02f605b83bb017a145c19c858710ba1bd46938d19051234822c3c3bb0a9a152c05b80bd0a2e0cbc1ab8265000a073205ec0bd016e0eec2c3853b0b2219e41968331065e46b46b68d2f069a338468c8d1b00761f0c834881d21ea097402d805d18c6317c65f47c38c12186c30c86151cd63a4c026840c8cf31644002854b0a9a4df41ab4591877616ec2e0822706be349a16bc6230096096205ec0b70776152c2dd854d0b820e341ac835504ca0cbc16b8517017a0d741138d268a2f16ec2a685c10a76324c0e840bd8b7e02f417bc38f15bd02f62e08a9c816f02f42c880b7197e3254697851705ee324228bc2f105fa0bdc68f8d411a3619cc31c944f06e70dcc41940b79092164405e83bb016e331c66f851712aa332400285bb0b82089c33c8c751426330a28bccc71992001466b8c9f052e073205bc3bb0b76170405b8dd50452053428b40b7877616ec2e080b7029a08a205bc3bb000a16ec2a685c10a7602dc11381d30672325a28bc0050a2e0d341968cb7054a073205bc3bb0a92152c2dd854d0b8214ec653911718f604d400280b7039a0ce43e182a51b660beca2e8e529093164405e83bb199a21246378e2719460ccc28b4ca39092001464bc85d039a0bdc1524591995600142f283bb0b7e16ec1bf87b90b2117962df85c117520e3c58a45958de60c6a15ac28d039902f615a80050bca16540e68e430b2a02f42a5854d04ca0d5c1978c9699430eeca374c97865a0cc41a68cb91a263a746be8da3006a1864834805d28a1165672180bd0776165413a85bb0b8208a41138679196e2174320834d0dea02941a38c798c3e199a33cc0050a9a14ec19c8c8303a516562ca8de88bcb0ad405e83bb0b7e16ec2e085e50cf208a41138c971bbe1ee43be8c78992f0ad405e85e50cf20eec2dd8c9f071a16fc64b83bb0b7617041138229000a16fc2a6853b07162dc45b68b090efa2334392912d116605cc8b781d30f32055c8484c798a96153429d832d06720d5c0e982f918f131d62dd85c118e9327e2dd85c10452089c64ec0a3222519e615a80f9077616ec2e089550cf231d663a82288cf30eec15a80bd0bca03e44aa86f5000a320c33c85bf0b76325e1bf87b88cf30eec002838b0ef619e465b81cc9907188c64b46f58b76170437a4955a8de1b9c0ae45e5856a02f407c83bb12aa1794314946f000a16ec2e08c83008a31d412c4c83a8de1b940ae4c6f8b7615342e0853b222d179615a8e0501f20eeca3780050b7617046ad8dd30512073411380a30bc925561dd895518de320a64bc2a318cd320e2a5854d0b260cd41ab4c7982ae1baa637d46f000a16ec2a685c10a7631e417c86eb02ae31bc2c94c798dce188c14f815d18cf011412c4955877651bc00285e512aa51bc00285bb0b820d3465b8c75039925561dd946f000a17942dd85c106821bd60e282268bcb057442e86e7055a073205ec0bd1cb616466f483bd1c4902f61dd85910a9616ec2a685c10b0e319c6558c7912aa0dfc3be8229044e2d746cf835504ca0cb419782d710ba377c0ab943f0936179405e86f5071e2caa4aac3bb12a931e6655854b0a9a4522633c3bb0b7e16ec7138c670f7131d6051822698cf51bc0028c670b76170411380a308a131be19f91168b27164c2c3878b12a9319e2dd854d0b8214ec88b854b0a9a0cbc1aa42b59a8a03e415a815f1a42049c00286e71a72))) (q (ReplayFast.packedGroup 6 0x466435e4ec38ac637cc45985c8988f076c0f88ec303ed30ee09783c4951f2a3c61d937d188d52561d38adca9270fd42b79103011e113aa48c361232d523e0b9912c9ad3169c26a8d6920bd497e0ed81f903de064492f548d8aea1762a45c3ff19c14cb699688b6a913181c34c8469058a1a1a0a1c4bd09e2135c53d8c0102024df456d8d8102862db2a43c6cb2701521643188bf0a494df60ca937ca9071eac87141438612050aa40c2c306e920ae293882aa80f501c892547f8da64e02a3ec8a508ee1dc29f3c53527cd51ee92c81f0999307dc0f88cc91e094c6e080845b263607c2560c40f1581501e4318527280d51e63d59422a56b036c95a936aa8ef0e3491d5475874e3f3aa39c4f90f56177aa37c0db11bd45ce06d91732471466e8cd8c74a52f1c941c7874b22b93886710853508f24a5aa35c3bb28cd503615c940ca8d30d7c18483c297770e3c5dd4f0b89823c2aa33d27b0f715196452845b1829444e39783ab2225518e1f4945ea16b0e3c85a531788b64c5a832c65720c9517e2ae850e9b6736cc014545d874e4c629c9c0a9272542d63928dfb0a4e42d28d9c7312365516e8c681d2a8a71ee436f8b9b8e5e0eac5cd54518c4e1012a23c1a303a550d638c87130c0d50ce2b383e90a1e1ce421a54318f6213840d851ed8aba47b2154c26505514dce39783b526e542d685a87408d0b0e3493244718d0a11c2a13c4c32115224e56c8ad707d24dac449850ea81f0e3c7ea540b8a5a228aa03c8bf10554c5e26184ac890f4c5c243536b899a116c9b54cc981f2034c66453e98ada47729ecc5730832136c22753cd84aa0b8a881c3e322054f2e3d893f8885710ac3e653c396f24e8e1328de6a71315b41049148a70b1c947034bcf89b610642b98bcf1c314e0e1f48c08a7031cbc1da87a2a6fb01f40808411269a3c129bcc72f076a4e22753c3610ad61c941c78ea69afb10646be53738f564e229b0c6cd0dd542ce3d586c909c24f3c85985d6a6b709946ec531d8f56487a98bc3e70e023382988c6650dd54b3627c90c0a56f1d2c5f352ab8f163c6434e529384ca3752947c4f702b9499618e93f68df30d2c31286f89c4338841df523b8d961e8a917c725071e1d2c3ca890f245320649f447178e2e1a843c552138eaa1e949fc48939126226a8ffc45b253e22942949304a3e72f8c1c78c0ea3d315749ad51e589761b7c25a51d3956e01fc52051b1888a110c6e4518780a64dca8c1c407080a437402386210559456e1f48ad8a2b350c42024ea78e82239485f916f1d4e4b628a7c249069517c62f885f30ecd452e398872b0d3945262b691dd25c21f0a89fc445231a1022891c67b0595446611a823905c1097e38d825ea22f14fc2a083569f03110c7c051158aba492a889c6d3173543de39281951db143a629f854106a93a3e2a0853f06ae367c74750d3832a1c9493050b780be02aa824cb0107d22bca7f9c5f10bfe1c7a149d0491fe60a4c77850a5832a2eba29dc53b0b45424613282fea113367c918441d883a1152839c7010a2541be0368160a09f045c0af504b8f5a0f5280ac23913264e0a7cbc42109753d862f2873c9e83139436691b09d972fbc32b8b6c9d3b16f420c88e09d370ae41804d8b8cae0fa46c54e938e4a3b62747c26b00513a2e36684b89d0b03241834d7d9afa12e473fc121005139d653e8d5716dd399e73382ac9ce322fc9a44d7589ba35d2689c39f1a2539ae12982e898f731ec1248e679f2e02b2394c7290f5a0e8c9c44e5d87360f32646c307191a0c1272dc6651caf092495d4e53873e1eb49d14d8f89ba363a23ac063015d02268ab909b0aba1c2c28784750111393e26583e92452171a723c2651b95390e15e82710c0d097e12f91ac88eb11d43b6425f8ade097a71fc657087938ee11a83409c6f132c8f440a18142093c1524e338ad606fc3a2806d0c9a0aaa715c2512575389e4dc91d30a3138968c681ce9c4349943b94e1d8e921e8a70cc57309b64562708c38f1bf6149c85b4de39bc63eba705d265078938161c78e051be742fc8b78df29c0f0e3c892858322b938161b0915a9bf71c941c783c32246217c2c192e49be70e3c998858325b137b681285d5203537a685f916f03f6160c9984de7874e4bfa6f2c56b06c21d126f1d02f0baa40da6efc2650492375422592ba8f4f1e9c9884ddd8cba19848db4dd98d960ed41834dd584920a926e9c3e30a0a15526e7c0e101ce00a26e4d1f30559362e2ae8d8a9b3304441378d989b8b3fdc80c82b5209936fe1918db29b6f40447b084a3202917e62f885f90ccd36ce0ce81709b6314fc7a04dad834201aa6d3c41d26f1368e27292929b3f08ec11b835699e3068c67881d49b3310740354ce9814a33a465f474780be0104057473f89e61762044c4fd1145021e386870506361f1c2f64001810e000404445258e7e14943a34d8f8d9a4ab26c5d14b0e8d361e0d180a303a936061da872f03464c8a6bec11d211135e61d6940689bf137c98e4d758d9a111a6b8c7250e1645126b6c1ab0766082a6b4c53d0bb1358e27b940a9abf138c2ec853d0a8212d42cf820491630a344584d5b8f6243a26abc56b1d95354e2b093169a9f16bc9b04d4d8ab6453a0dec55b037935261c183ce9a8315649474d3d83b644fa69cc19f284d046e237811a9a5f030ca1a47af8ad6) (q (ReplayFast.packedGroup 6 0x302489a8f7503ae15dc5f886571f6e1494a1f850d1f65231e8948d8116dd137e0a184df160a4a941c68c11063a14aea3c8bd889bf050c39784df06c214aa26fc72f0286137c295d24315b9137e39788cd116e474445f88b3217e22d40ed8563032a4eec95288f303ee05cc07c9243032a3c1439781430b723024a3b858d0e9216749ad8b6f1cea02045f885010ade137c5fd91ad18061c0422d87410a56228a1efc5a1290d050e1dd83df02861e3c3dc8d43281e2444434890f103224248ab912b0e960e3c2dc81db1a7a07c435e894503f24b640fd88a30e161dc401a80b9033211dc3f9c17f0fe6037a3e5d407077d19b645f87011055050e336814307be0eec97481a30f961ee46298fbd0aba1c2c1af8fdd172e076c89c8fc702e60cc46d8854c8f97050c974866d07be44a43e581730d7a202444c9115180d1f2e3e5835f225236045b647cb83b64ba40d78f751f5e1f2c1c69125077e06640cd885f10c2218c85f912b117e07ec0f8882b017200d4385817f143a286498a47cba2524ba48908331151e301a3d7c84b02d21eba336c5630b9222d4895814307be0eec0d1866d22520c743dc8fad03b644b40f88fc702e6212c6d887c706aa20d41b388c71f3119b60a181a325d20f7c1dd912d02e636c433687b918163ef47e3870b06be3f745b883310a9919b689681731b62076c2b185c9116a44ac0f8803525d2455c336835f1b020ed491d8b6b0e924c02336c5630b9222f443488b522ae22cc2dc8d23077e3ebc1c6912106620cb47dd8f910e12091c413948711ae1d2445287710f9619b43494a8f8e163eea3ddc37d2819050e54783610ad606541ef83bb0b72076c90d937d02e605e40ba8b53151a1ee40a185c9116622d445b88bd217e44ac8ab91d110d207dc0f881bf078a03e406980b9025601b402c8c4714f22474490891b123e521c6ec8caf0f761d241388a75285a20743b8947d236e231412a8d1482870f7c1dd8a8d0f7215ac1b0937d02e6065490d8c071a6e2fe42808bef02862e945f794870b3a16344ef89dd0d562bdc24d8b6d01d6020453d80b306123af269bc3df07762a343dc819503b6521c3a489df13ba2e9457b8b6d1a6e29ec6ab9199247134de0ed83610ad606542dc8d371c42204c3fd8ecb83ee06fc07c906e9c4344ac8ab81f10ee211dc23e8d33114534de5b684e509ee1b9c6008bef1d96116c0408d37114a1fe47824b5387be51ac54643ff8e3a0ffc2904a8f951e2d4c1dd8fc707162b7c49a89391f7a0d7c57b8aac96a70f7c1dd87b916a61c2c56d922b18931d24a434b5387be0eec3dc8b531892076c2b185c9116a44ac0f880d3225a05cc49a8939195e2b626eec4f102bd32be2d585630b9222d48ab872f0d96521c3a4859d0eba1d7c91587710e021a248d78521093614f41ff86e71f1e181a624c1db0ac6172445a912b03e216e456a8abf127224d4a438af70e922ab43e5835f1a452d4e1ef8ada95ef521c6ee8e56951f2a3c9628fc715230df45674a8f87be51aa546c3611f7926860b993d48f9722cc45a915728f90f7e1ef89a10f9521364269114934315d4a0789092256243c40c838f24bd1f2e1ef857503b626843e583df0aea4ba489a81730d7a201494f8a8d18161eac9f185df09c2438c5fb8bff17da4dac53c4a8d8aea51cc60549a18aba1c2c4d04a4186be288e1848f9a8f971f2c385855d07be15d40ed89a1a27221360b991348f970f7c2ba88530f951fc6857880a8f971f2c1ef857503b64a6c5128c4914464afc0d1831d00da07440b9818703021af44028809101642fc45f87eb1f261fc454880db1762379c627826504de13843668d7d195d1fc66c380a51726310c1af8b528f974ba41ef47af8f9621321efc7af245e1ebca07891110d2243c40c890922560e3c54683df134213b43f88a41128b076c0f8924903f51fc60ed81f1293e07ea1efc7af151a503c487881912121d2c1c79157225616e40ed81f10d7a07e40fd8771017200d429681990336228c0bf83df08ee1fc44a287ba951b1c2c69e47af8f5e13b487190c10f562a3456f8361032a486c6054a8d8f5e169c27685d90a82297e29f934a90f744ac8ab81f10ee6034c43d489f882210d23d7c7af113e2bdc1b0819514be430496684bd09c213cc5474a5fa436312244fc7af14be2a3444f4c3f874e51e2546c361032a076c90d912518160e3418e947917a5227e0ed889f09e62b7c5808a8d06be2bee9d18abc951b076c567870b0aba0df43428fc31c42449244fcb010e161574824850f15be227c44c851111fa07c43b980db08fa2b3c522837d09f23f0a52fc7af2182508c96684e10dce13cc57d856b06c243042d2856d03ea4df40b991dd0f8645249c4871d227e43740078011024a2a340f591512576297a546ca8d27a630fa57dca4515f62bcc0ed92b4a8f30df49fb518f841203c2859c3fd231a0824a0a80548f5f076ca3c87af2166493494d8bf6a1671ebc94d8ad49127463c0fc47afa8f2526c1b087ab27c6528c94d87af0d9342cc36484e10b161634259854f0f351ebe3d78ad9147a2b4c3858892a9471eac9f184f928e63f642ee853f0b1a1e6c364929b15ae12fc56954a183e2527e07c949d81a6057a407c4bf101d526e3d58fbca4cb0df49325499a3024e02a4bc2650e5e0ed41ac50eb88b643ac241537d9372) (ReplayFast.packedGroup 6 0x104425f8436a0f330b483c8b76a22b159c4fc89f718662de401487250cae043439e8c2711da12fc844d0af257141e632b872523d934ce2dc8c1713e227bc60e81db09fa157492580290e962254086946490eb33347db85751b0e13e42ec858b28e63e4407085b90e1627e44fb8c3316f24afc89a81db0e9601b404b808b014a060460b80290ace195c0868c2708b612fc95c88751a662292086c10d26493ede6668f9111be038457384f90aba1c2c07088df03b616e47db945f07ce0fa457093ef0ae61eac576874b0e4a022456888e712120c7439e8fd50c9a0e34943844c9f6f22548b78ad125362bb47ea838d24ca00ca7c8d2cd199b33340708f91185e308407088df15d23edc60c8fbb814a4aba7dbc55d0e16038446f8ae907d2143c44a916f17c644a418e8c371f6e3f527c8cf910ac6333407081a31f76307c0ed870b0b9222cc45a88b717ba42fc84d88bf063a48dc9258f93182605cc39e93750cae2dd27ddc1a30ac6038491b81db0b9222dc83c88bf1f7541e62b185c9116a426c83c8d5324962dcc0b99374a0f3158c2e488b3253e305c5bc84cb26ea028c0b988dd1a47034c6914fbb8ac603840d192370b9222cc85f81db1f7641e48449129063a1ee47c9873d052e3e92844cbe11aa62f6a83ccfbd0a4a1ee432b912917b53eee070870b00662f84894837d0f723f1a7c8cccd11be03842dc8ae315ce076c6a98ae11f222b427d8c6270c4a46827ccc1730d79333646f80e125d22ba42b185c9116645bc568831d1bb23e620adc8b5225622cc85f81db014a056c0e780f926dd237e0708fbb199a30d446f8fb10f564f927d8cfbb01c230e43928fbb01c2333461a88df09ce306c0ca8ed91f622f92837c049031d2aee053929291bf3eec0708ccd186a308c0ed856b032a13e48608c3102f6412c5af81b906c601b45be8abb02c6306c06988dea097076c3fc87fb217e44ac0fb949f03d941262a0924ea02b092415c837d05c53eee0ed80e1202a13e4860904925363eec1b193a3249a2de27ddc1db032a486c619831d1f75412627c81db249a43045f0501581c233345f181db032a0c7493d8c371f771d2c39290751f6f0e347ccd4790065377692c8770999b33340708be5199a076c0ca8519116642fc0fb80f901c23ecc28c88b723a2170c2b58f98999b076c28c88b5225633348d48195116642fc0fb80f91bb93e3e0fb80f902c133362e18ccd1f1e076c0ca8519116642fc0fb80f9116e47442e1856b01c23e641b193a316e93ece1b18fb1a7462df2666cf8f1f62076c2b185c9116642fc0ca81f701f24a941c688b5225622dc8e880e109ee33340ad836300da029c04d808f037225ec4be87bd02e60c74a3392f1250e3f6401484c118be2dda7d8cf8f03b6158c2e488b3217e06540fb80f9116e47447cc83630ac6172445b80e10b72519c6a192c51f62132c7ec84e527462dfc5bb872528213ec69d18b729f333ef40df945320dd3e3e07081db0ac6172445990bf032a07dc9528f8f06c603e41c685630b9222cc8b78b6304ca4d6c18392b726b22f9a7c8c4f724f6158c2e488b322de1ee45768d431fb21c943a587930982229435a8ae508b24ab20adc4f72352056a7c7c5630b9222dc8e888b5225622cc85f8ccc9eeb1c0428f4ccd83b646a46664e3388b64d72710cae1280a305a666c1db032a06fc66681f69bb30e341d592a51faa2bb26e4c0f900da46926dfcb630a3a2b4269bc39f2095348e0b1815909ca03e467d8c269a2b068c0eb8db1211132be2788162988f1ad499f4b53832a41e40fb4af789d60fd424b4abb814e19946e493de94cf1c5478c4a1980be00a24cfc55d263d137e1e08a6703e1050e12482b9054e1b8417140e181c2050c50c92e926ee137c2ba91351b0e05cc4cf93a31575237e1f488de957729f45f88c09143a2fec2b381db28dd137e07093a309be1e3c1dd87b91f4a137c3c783bb0f7203841328a1926ee4ba40a18fc715760e3c3928c0d14fa2fc4604856309a241b49e088b3116a160c6f4912b24ed2aee9ba80a306720a92547d49d03e1286650c836101c2050c9d18adc943328641dd84df0f1e03847de87b902864ba42ba88c726ee214c2038fb3274628765f8938317f5286607093a309be03840a1826515ba1c940ca8df311ca1fe4719431583ca36fa070c4df071e050c070831506be0d8455d8a8f0aea44d40b981db14310c567cd80e189be0e3c3928143151e03841af8361157615d489a8173030e06040ed81ef100a45bc6f4879901f22dbc35a83a71bce405418240e189be0c54547838f1f62050c50e84df0aea44d40c0838f1f624afc0a18309074e279c4f18ba714fa48c427c810b01c2057a18aca8f09be050c18a81950ad63a9c5838df30e021fe44dc817316be4fa45c8431595762b7418a831d28f22b32547c4df0f1e050c1dd87b9151e0d7c7e38b6f06fa0732547c4df0f1e0eec18bc7b91f790c56583949482d70c540b58316943b0e9c5b7445f88be125a50cc1ef14ce0f02463c09d030e075a26fc4df06c20d7c0a188c718224e8c5cc48c78286231c56e93a3157514ae2478fee89bf137c0a1949b18220c741d3852a928b13bc86044df8286137c62a927b1819137e0a183bb09be25143dc8fbd06be2e64608831d259e51d24a2c8cd116e22fc89481431b022dbc1af948f25d2)))) (q (q (ReplayFast.packedGroup 6 0x56c3fc8adb15d31e9c22847f986be021c32b857b03b6026c2b3815b119a22cc45b90bf117e1d1429a8c4103f21a161bf86848af7021c0ed842b0136056c5748b07172d10ae1b081950ace16e43928df3071e41d447287f925b215ec3a28f0508562052583c15b010e026c5748361032a076c2b38b070102303c0df87f9217e317c0fc4ae986c206544668ec3277614745c98b71183e2ba2765c6a723e1332646688b723a222d489588b3217e076c0ca8cc894bf456c56a4087810e0ebc0ad48e983020c52043c8e91f76021a433c56310cd260615c82fe92ff48fc8d648e982b623a40438a5f012e022c051837f1f5e0d7c4bf89811c7f1ef495e4867a33e219a52fc087034623a452f92be9bb314fc8ec4d63847608dc1ad4cf190c244ac92d48e9810e3eec04388e906be2d94531c0a326ea09945318cf091d3056c9408d4117de076c47483be9a830e3c5f943af8b521ec49514087810e056c6a085a9215a358c1bf83af15e60e3c6994d638b5242b45694d41810e358c6a04c3f8e364fa23d3c31d187d0ebe1d787a69ac7056c1bf87b11f8d1e9e900853f0f4d35061b0856b010e056c2d490ad1a82358c0ed919717e605cc0bd8ea717da366638093e89ac7056c63f80869a830e3c63f8bf2869305f407b4087810e0d240ad837f24fe317c699c3a71f7d317e1c6838f063a51e45eb4349810e2b6c0ca836101364e14607409ba502056a043cc5f0692026c0434941a17e07960ed81fa8137056c46688bd10d222cc4a090bf06fe0794697809a83cb0dfc34283be813713dc1bf831d074e4a741b5947903b207940f3823903f603e4954815f011e026c65b80288d0b0e3c3428ace9a5f0ef47ce4c5f8692317c0434c6381f2358a62fc15b119a22cc45e88692502310417b853518be0d7c8b78adf155a37a43cc80a704ca03e435a815902c20a9418184eb1a5d317e17b83be988345bc85f8adf071e4cc42c181f8986b023c0d68d9895e308ec11c836a86930d240434ae98ac60d8445988b7217e47445c381d925792ac60b988f2928349fc0ad493f8d52473246fd47f17fd21ee38d9284869313dc1b0856303b6233445988b7217e47445c3408795d2056c1a4808715e20d840ca81db16be05ec3fc91971be60e347718c44810f056c43d8ad3010e4e8c46f408790f6250449f906d116e22fc459916f217e076c18e927f15e61c941c793310f321d043a281f90ea618d40cc8087074e3ea243dd06d116e47440ca836116bd0d260ad834915e231040ca836117de349c3d2938518890d260ad834915622bba1a4c15b069221ec60fc5ad0e3647c43728d268693056c38d8ae90692233445988b7217e474460f83611869310e3d2875520e130d6569831d18c62b0a60fc1db170e4e8c5694b87832a3b2a574c5630ad62bc21a4c15b06922bbc6208ab19d86310c93f8bec8693237c0ad834915e22e1c5838c450f4a349c5f748df86be0d84558434982b616b438d83490d4e47c443dcad31d864a948828bf28693056c46688b3116e42fc8e8948f0b5a1c6c29090dd06922b4c0ca81bf00da21ea1a4c31d06fe0d2243dc1db1f1d10e608b903e82b7056c070887b11be2bac21c85751b0e2df4618944d184627fc50084f90bb2162c6998c1b0cae4afc89a806d012e022c0b981810052353408684bf185510e6070815b11be2bac43d8c31186a41b445b886b116a426c0d1923718362ba461188bf225622cc85f81db0aba280427884390a2605cc9ba913503ae2df429e806d0cae1cf42988f9308760c7c2628d1518be30aa21cc4f1034648dc60d81db0aba1af40b9843926ea195c5be443982e6143489a81d70a7a01b421e8439098a14cc615900f03ed2ba62ae84ff09960fa40b9937503ae2df40368e3e90f7056c07088df25d22baa43ac8e50e79056e070887502b621ec60f8d4115d251342ae870b1bb2239c4848f9122520c7461b87251faa1cf41c6865706a209945bd4f9195d221d4a2680e102b621ec5f14dd9a89a1c2c8ab8be32252443461b487b89e2076c385887b20d9350643a8ae9289a056c2ae870b01c230642e488b517b6455c894910d1839307e7dd8ae982b621d446f80e10b7213c40ed8ae90b4e475ca418aed0e962b4460f89091faa0e348244c1f8aba1c2c27e912b2136228c287845907ce46a424b4ae983b613c42ae870b15d2172443dcd41116a0f9c43d415b983e068c97480e110ea513461785630b92076c0ad8c1709e222cc8b790bf17c244a418e8dd90f7230cc7c9854f1fb21d2c3c984c50d6a417c6134dd9834644a418e8c3306aa3e4c97e415b916a44ac2bb8f9902b5333635582e8983f21d446f80e115ce251443a80e111be2ba460f8ae10ace172445a912b116e22fc6668dd915a2159c46f80e11f22195c9d18aae9f23237c070873d0e4a49ec5764dd98e023e648d74ccd81c2237c5748c1f15c2159c2e488b322de14fc2a08ad11bb245b260fc8750b56237c0708501215a05cc8968ae890eb237c0708ccd1f2221d45718c1f1f6e304c2ba9473184a1c942ae870b1b0e44d45ba81730cae3c949254fb78aea34ce05292be90eb33347db857509f217642c594731f22038443a8d87257e44d40368097011602940b981811a66159c88a924b07d2226c85791a520f204348ee865712fa25ec01451dd8ace47b42988438a34b) (q (ReplayFast.packedGroup 6 0x25c045871713ea27cc71f8bdc8e2f00140ad8b5d084e1c4404b84070146022c0368567010e132c2e388b710d6076c3ce83e90e2d1e762b3843d234a3f4432b84e516ed1c5e2b385c7116e21ac4fc89f716f2195c5f0843b0f7a4ac48bf4711800a021c38881a304be4d2c5ee47118ace132c2e388b5225622cc94f800502b62d74043871109fe05cc0eb471183ae05cc6918cb284bf14fc9b341cf9b4630a20cec0051f7600140ad808713e227bc5ed819d012e022c71f419d97b60c740d18dd9257d03d63de8cad0051032e0ce8181039d023e1d39160800b03d40ad83af0136065404380050e2e032c5834005810e023c0ca809b186e2f8c3928711185e05ec60c856b02b600142d781db0d4e47c4380878324c222541b190bf16f6318c0fb408f8a32023c12f478382f6144a047c15b06fe4a941c6831d06d608e494e81e70b3e076c0ca8519116642fc0fb80f9116a426c388856b000a16bc04384f10d4e328c24d91f1092a03a4380871907ce1ef4843840b0a1e023c6d38cf106c62de212fc8b723a21c442b58195000a021c5f08bdb02f613ac0dc806d04bd1c46002808702b61c445f1871783b6065428c88b3217e07dc07c88b5225637cc00247118e36260a367c38d0f05097e0bd819503b622cc45a90bf225607dc8e281ec800b056c1d7800501eb021c56880998f4e00ca002c0870d9e001406593a30131032e9d18be28133146445a912b010e1af40bd8be0800b15ac043815b000a109c12f8be30eb616b40ca871b1a4e0dfc8f887170dca1aa4065806d01322ecc2908173209606e2065d2fb02c2058c065935701ea0634290425f82b6146445a912b0b5a021c35e817304be03061c48032800b021c0ad800518322f8c2d6871b1a4e47c4372893e800b076c0ca8519116642fc0fb80f902b616b4281871b0e221d6c69391f1000a1b94354816102be026406080f48e23146445a912b010e056c3888bda8f3746b429f87838f4a1e72388c1db247e3b3a367c195010e1c443c184270d9e1e6c583851d151e298a583cb7b1d2630da547c519116e474445990bf0ad6076c043815b171a2c1a3cdcdbf17c51e0e0ad80870e222a3c2b58b870f061e6c5bd8c19185e13dc1b1817b19911e6e1c6856b010e056c28c879b116a426c678836306fe2de4931817b20e533c60ed81950a3222cc85f81f701f222dc8e881bf00da4aa25c3c15b010e1c44547856b171a2e1c60c84f7199205cc7674cc9832a412c4dc4b8d8b5a1d6c1b1831d06fe1c6c4bd87170f161aa44b74b878a3222dc8e888b3217e056c2b581db160f307c5c34a8f8ad61a145ed8a8f02e605ec7678be0951f06540ed88f323e6465a531cb7902f613fa388c15b0eaa021c3d287110a2a0e343c1479b9c420d8c5b94783832a076c96c92a5102a2dec61791d106c62d7a388c7a50eaa1e0c397879d0f360e3495289fd13f61c4478c9180931746b4290856f21b926268e889b89283189c87d46cf984a304c5ba90f715c51a161b18b6285ef13047ec416ba2ba33c41df408782d6298c0ad83af02d61a141b0898b010e05ac04d868506c20bdc9d186ce8f8b185412046cf919a22cc4a08361126e24cc0ed88cd116642fc0fc8199033614cc07c88b710d622d484d912b225a07c45478035017213c43e28ad50fea37240bf42f7a7460bda342c09b02d6056c34289890d9e262e9d18ada8d9f076c3674989a74647ca342c8cd117a21a434283be930b1e347dc4685871e33243428ade930716bc76547f984ca1a3e1559303054917b618790ed04b905ae0ed87f902d6021c2b3815b075e34943ad85ed132202dc5ae831d06fe2e3c34785af0d4e1e2c38088e91a5244e40b992c71a291a3e1d78b8f084e2e2c1f48fc121ba50ac20245ed82b6021c0b587f903b6349446688b3116a426c93f912b0ace17b427886a719461a3c1c794a11bd11a3e2d78b5d11d247c45c987010a1e144c1f38173092a11ac68a45ed83b6233445990bf02b6021c2b3816b0ff234947c788b5213622dc435927f171a0e3c0fc81990a6645e43a887530e4a1da45ae831d06fe2c1c329864f0e7226244c28983171222b42f69147119e1f1c0b9868f06360d147d587771f59262626594331312262c2f687c706363e9a5c6cb8d16ba0c741bf8b9309fe483c7274f8f82b634941bf8fae9dc7146c97091ac9a4b056c1d787f916da026c0ad80870ff2349446688b710d622d484d912b116642fc0ed816b16e22d741c78de916d607e407c85331b922d9c6f9c4f1151d372626594329a4b233445e8869250234945b843ed87da03da62fc411287222cc94f935498830e9c84247f982b61fe41af845107023eba3fcc1db06be021c32b85670ff20e3c55c47f983b61fe41af80870cae159c6208ab909e2056c1d781db0ff20d7c04386570ace47cc46688b3116a22dc85f912b117e1d1429a94a103ed31060ed80870ace310455ccab9077d31060ad83af03b6021c2b391f317fa233426588b3116a22dc85f912b117e21ac3a285350a6207dc6e4843a957344949f3886292631c949838744925f1c9497347f982b61e942bdc35f1f7905ae0ad83af0af6076c04d808702b61fe455c8931157a24bc392838f22f22ab43a9875106fe0c7458386530c9e17b43e3816b1f4d2c1e46688b7117e021c2b3873d0e02523c1a247f98af6) (ReplayFast.packedGroup 6 0x492678f81291d79329e2df8ca6a48708dc11c8302a47f0e2c81b522f8aea08746c3486790ce0f027c7c4cd07d23e3a84ac6a121291afe35f92aca42b159c263886b23a24ae439b90eaa40f4a7c8b793050a621e4a900c565240d36fe04e8187049e36fa8fcc7b727c547de1c18e5ca3e31edc871508383c6420a853c563214d477e380910ca3bb0f7c12151d984520382215c1db0855474e1c49212a1070eb48414cfd85ce0ce41724a79842615d48e98cfc94d329e43d38a68a3af0fdc85451d3818e081a8e7cdad0dd5356e392836122b920de2a385090b2e083424a849b009a03fa315c4ed0d4e1ec42d487890f0a356c2ce862a8f931f2441b46a38d46181a045c5610822022a771d18d1dc547362d2918d2291471612a86af05ca469607280ed0051467e0d58aee976b13042e3852911652bbe10391df04192a2e1ed8bb4905f3efc6978fae8bd7178c2f5882f048d145e28285070b2e166428b4a5d95de2974040807b15152bbe8e98aee88171884205516d888610128b3c5750bbd336e66d8832a2c31aac24c515b872e51e2224c44921ed45361688c82a263006400880aaa24f004415d8258a22b09e48345105a83e510422750fb8b42083287bc6210ccd43b610e9016a1d715a490a50e18aee440c0148093089d42ce0b98d20a15b048c1158d6c8f4b4a7c85f81db0f49138e9f48ce102e60f9c87581f2822b138c08a509f83ae44fc86042d785b20b5a7ddc3971f7542360d1821b246d42162b19126996732cc89588b50b9532c60ed8563284917a62b19202863744c49f441d5a1ea211465885e90635031e0ea81d100be010c0635079892e1b9424e5073833e08449f84e258ae206247125071833e4d1a835c4c90b95412e94893e89e07149c299843a9d0b3a1416541b38ad214cc0d9843a98df15c478148938ade42ca164c39511260c741b5835106820d0c136826b25221c7438a82c90c0d224e1ca8c6e8f331d2c1c781db11260f0429a8798a08344a411144afa53e45bc2574ff18ad60d843a04d9982e636621e9c39d07a502c6031829d01613f967f28ff105023f8281fc64901b9403e2c386e89f770de41e64fb9a53e42fc12f4f0d899e172a294c5b520d5129629484a51145145639787a2895f12c425785311e19045608a8515042e162c2c784b50aa208127dbc6cd186d3eb63db93e480d3132403488b30b9533f60cf821304152d5e5ab81df19f93eae0bd91969a2b34541a248f58422068c84f809f11e923ae0bd88ea9f530e3c6f44e93a36e52626afcbdf071e3012034d29f217e01a228ac2171abd0dee1bd8e9287470e8c28a4fa78ab2143a37fc72b0dfd156e2ad92568e8f051c3a34c6f846a31ba7c9c567208115e626385789f23159c8704f8f8ab64532361c4bf0d853d961c791ce83fb13240fe4f618992172c0fe88b29e4b1b9c3708498970b13a424d4799a5ca217a3cbd0bf22de1e5c3cc85831971297652e807d17093bb61f283e109393b3e3a587709d973c5409a8f649d271d6c8b34e7f8da630da71fc06d1be538ee16180d08a2b1eb428a4e218aca389a6f9c48102b918ae315849483fb4a7c85f810103fa07ec2998eec8da31d549c092e30da24aaa559c36106be2aca6ecc1030d7203da6d6c65f1b5937262a0835a9087210c1874dbfa6d20ab26d6c65b0c0d369e1b083c49b470d7c5564d4d8d62266a694c5052721349e355849a9a4b1c841ac4d238e16302a68ad38b068133c65f9880116e1305654084c91829332626884c5150915360d1854c995f0244a234cad84de379a651c23b1c75318e04990a0986f045c26c8467096d30a6358878a984342343b8426784ce36b260cc30903992ece27486ea971b19942264b8788ce4e52547c265151e0d425bdc4c902024a7c85f85830afe47e2200c4010a352c1e2338d8e913716f423384d7213241ec351869911352a3e38083351ec10316268807d0189298e28091ab02e64fea08ec11d1cfd27ee138830680d304040348533096127ce46188589307095417444d388ce134c956493f8992171c45990bf253e1e9244dc607215247da3d2c45b04bf04048fc41c98b3a12ea0cec40f09ae417a0adc41f11b1026e20c843881171314996943a810f056c002809b033a109ca26808704be1e944fe89fb03462d742d784f10d4e226c04580e30a7e0724918831f25e20d5c1aa859f092a0be4a1f86ea8f4b001412f815b033a159c21387a50135226e04b845f07ca167c235889a8f4b025c5ae85af09e21a9c65187a508be12642cf846b081617dc44dc08b2462072497847a58b9222d489581db2351097e00281d7030e06040d1825f1b3e4afc29e815b013613c46518caf01c600a408887108f3b4c3c65947178eaa4e02388c26f1b59073e792851281174afc89a809701160604014846b01c6117a086c41f0aa9026e0ad83af010e067404d87111842073c043800501462dec32b806d02b62d7461789fb13fa1c5c0b981811a9a48c425e84bf185211bc0864717800a021c0ad8b5d185e0fa461b872501462dec32b91ed0e0211945f141cf810e026c3888c370e4a0674610800502b62d7461783e90ace109c0d181d704be05cc0c39257080e226c84d90af11ce073c38b87f916f51c5e2b386570e8a10d421e8411052a30a42729026839f12fc0e74711833a00140ad80870e22))) (q (ReplayFast.packedGroup 6 0x10f41f38f930e023b560c5851e963b497c92a45db963a00cc2ed9253174d29260c38db08bb7086c58e80328483176c10e82408bb709041098b2303b629245e28a6d01b6176c01981f12256218476a838b20822eee9d18bd9039a30645dd4ed594922f141208213164629b42ed803324c62f2c27080db01e615d479d8f4506be13340e69393177d29262ed8a651daa2efc83f8a490f562f62524cb2314da00cc1c78f1d1bd229245d34ed594ca2c8c2ed80330b4e15d427685d70f563b5432b8a8d951a073278ec0f902022d645e54ed597b229b454681cd18320d7c7084a4990be2922532c5750426214a2edc21f04833b540198b1d0aea214c5e283c114da133453285db0dce1b9436f80db01e63cac7948f2d0d22182c32b88d3218e3c8412087391e3a3cbc79145db8aea176a76ac57510a62f141e084270f6e4a742ef8bd127a613e407983e914da036c7a54bc180a23e025ded18b25fd2ee61cb83bb063a0ddc929836b06a221cc16282c304de09c494a4b1d974e0eec58e8bd5043a4dac92d8b229763067c10791c6963b2c741078b23174e2ec41c7927b17b12ec61d385c3077644a49d187b9039a0d7c81c4b1d8776021c9878b22963707341af83be951b4e8c5d345db94da176c2d3920b1789299653685d90b4e2f1407992d6949351a49d181cc878329948fc83c08e7f130c5d843c194ca2a3439f83c100662d8407043c189ce2ee4079857516c213cc86085d90b16163c524803316362c741e0937718312c76430912b10be45bc7ea9331178a160c91c4b1b94d235c45364a49871a363c9358a4916362c7406d84c31e4d1cfe5328a8d0e7e2ee627a84e725411cfe5468575248a299454693e30e7e1eac537473f89ce1cfc5dc80f30f562c9406d8f2323820e2a5dccbc716363b541c587ab1f8d1cfe019873f0b52038239fc5750e7d2c666b88a689587044c1024a65951a15d44298bb915862f043d5947314c92b0e5618033151a15d49228bbf01c22c645de838d21a22e725dec7251ae245145de870126492b0e54685750f6e459c27c9452951b50ac94c87ab15864f445468032a53350ac5e08ac327a200cc1b0872528ce13b487190c10f622ef494c8bbea8cf50ac5dc93d100662e74a3383af0f6229969058a64a8cf03848b18b18a8cb0d84815542ba7a200cc9f18b6109e61eac860942b28ca0d84a338bd916462f441c78faaa8cf0d84070902b163d51960708a9aa85750ac8b18abea85750ac8b18ba6a8570d84815916317454f46a1583bb0f6e4f42a29ca6510a61edc9058bb8a857494c5ce487f8ad221fc989457d8af21f342be8baea4c3076c9309282a84b088c1dd8872a3d715a48f5534d8202131c2088195269a43aaa08c0db24ed4f4e9e9810903ad3c3e06d8f0ea81f0d847d5540d83b619e2847d08f24710db61b68374a77316bc9dc540787360f528ccd199037145968b28304a80b0b141ba53fb817e419a9fcd19916bd4fc605182288e530e7c39453e7a0060a347fd53d380a2101a9e8d3e3243e16944394fab83b6157c7d541e9804a009c0f48d28a55b137495653bb8c3e1c7c2fdc5fb0ccd123610c848ca72b08748b352a7a8464a9c0d8539189e606c29c5c48f1f014e162b891a0a1cf00f487341d582d207529c1c50d21fe0fca57ac47f0a1a2bd27edcfdd1fb61ce47de4f2f86763cba9b7c0d305d14dae10e8086a07f09bc81f5367842e4c3a9aecf0321d5238e07f88e2a05705ec815535986c20c2403d83c510c622fc8e88d57036e3664415534ba19a147a99ec30924c94cce107930ea65b085c8b1532583164fa298fcbfd0f4e2f1a98dc38f0f2d4c569438f9506dd136e2b984db273e4ab2972d2e50ab50e1e3d9838727f1464e12185a123254c3e0898d6ca61308ac114819f26794c1e39783588963104426384b0a60b158c262930528924a7c98453058ac61c942bf93c08eaf1d5c78c530385724ffc0a48304800b089c00252e78e161222972c895253e203a971c19503b60e3c83a480b822606a4104918d02b1121e4058511110e240c3b887730afe121a63ac361105631d23c0c8990b061e0295ac18d25692ec606d87a50fca2ec2970c18d11254b3e1c183cca58f076c91c4019808202b400c80f0a58b05cc0f952bf82f607b295ec06d0ade113a95ac18501fd4ac606d942683674ccc0b981b703721ce40d94d1f83b6347a957c19f075a4cf2955c18703a54aa60ed838f03e2201485f916f120a14d47da52a3a8f6443294ec21f250b15d40c591cd03ad49de2b3870b27a149ce04e81d2a4cb49cc466519581f204ac8ca820ca4c7076c06d84c3263549863d28804a4bf22d48958f9894af0d7c52b51b58146074a2c8c485236a164292dc1131af105b605986571d8903a6074859f0b1e13ac2808af702da038ca49929081d3167c2c784eb07f203a424b40758b5e1ac403a5259891e507a53cc19f14f133b611d823706a11d860f1876107620dc2590c35f0cae1c9484247a98b560fd424a47878772048c3d1859d0b4212ec2a8820c8eff1dfc2e4448d870a12346768b14891b1ea459283bb10e62a6c2b5848d16421724459916f0f660e1438d85ad0f0e1d249989257871a0f3a246c3850e3616b43da8c3f036233843c2818d0c4e123490f8408a2eb45d428c524f82e64fa28e5c37f2395492e11d823906e9) (q (ReplayFast.packedGroup 6 0x28024c6c98d0b8625c42d8498da4f6078c4d483e50a0a11cc68092cb007a28944fc8a01131a27c2512c915141a131459093a3132526369d6943a922b1d2c915918b0e16131459093a3131900f630185f50e3e170c3dc8a05122a289451a91b925ae067c7ee803d041e24b2965c4e92596458a96bca05144a28d4a328952a5970f8c1f0844f089a170c97983ad0c0617d41f285051a021c7c11581c50f760c746418346a58f1e9c4db518ba316282a4d3c9af2082269a950c70b0ee548460a8814d089d255e4ab895ea3f31c9490849578f4e255a5c6c57307c2005c1f1801f23f22e34279844f0442087c0554ed5a5423b542638a06a543130c25f8926a53b27241f489d0994b16ec1f285050b52329294cc7a7136549c606d89d0a4d702948505267a8724c6c459519587024ffa73bc8bd0fde04fa6bcd3091af1324e1bc93fe807b156426485cb117a21a445a9157213622cc94f850f1cee1dbc3b9803d0b0615fc3a7874d0c26324c8ca9449095a105c5454f8b82f63e2a92fc3772885496e1109422a42f0e741e6520b8e16287a659c3e107ca44ac8ab81f119661dc2672c3e107ca33921ebc3e107ca0f8c28091ab0ade1ea419e844d0dc20f5a672c5ab19c947261c18d128f7f15bc2d683e10f7d34de10d8d369f0b0f8425f83e902f63e12830c3e1128e250c4a7894b097e1c2c1f49060a383252c385894ea37328943858a34a3171c2c50651898f6e405a674c5771b0e33a28b4c70b1e5545862d2931c9e970f8400b83e3003e15cc5c684f31e95440e2bb80a5288d43b610791b8a1a30f8438d8ce0a15f1da41e840ef87c2005c1f2802501dd423e10792e8a0f313c40759160a08316ac66f4f818a0a0f8c2b88ca69e9702ac2274f3b89d21aac3d44f2f89f2085c8604f2d8b86089a795c76f22ae4b7a794c1ab292d03be2d384ed092a03bc24b4b8d87c20f8c2b984f3171903be35580ee9c9f15647274f21929e01f45064f0f82023c3a76ac9f5044224a2759c07d1d651f6606f87d91cc134a665b8c9e9a0f1d6c5ec4cc78e164432650c22701c1274e10992e8935326a44e94bd98b82078c69449a98f4e26a25eac377063a34525e8c56302e64b9a5e5c56325cd2f162d28cde977f1c045ddc5711da92ee610a930e974f17040d58dd2941312f46508a08964744ac9634acd8ac24b2a563c70b28192b162c78cc6951b07c409f81d9231129b62d385d692df055407948478d4a211a477c5a90bad20a60c585008f6b04ac75047578316485a215d27112dd08be117863921e10f561bf916887a309041e883d487f3115422b83f922050f561ea83bb08a231fc9d18ba887a309041e883d580661ed41c28baa87a30f545b083d1077611449d18b1508562e721eac3d107664d9c1ea875712e229821eac36100661ed410c83d48eaf1d5c01987b504323ef23abd36716c20f443d889710e4a2e743ab84c7099a2e845cf87ff82462d623abcb9d00fa15ac536864d274e2e8420888291fe21c0447781b70ffe42bc21b83e719c21d5c276941291df05cc0bd93e9174520a647688ef215e20a421b81b707ce05cc0bd87c3174529b603e8de511da23bc857882926b912363d892a687a312341e8845127462afa1e8c48d0b521ed491a8a3b14da0f4454d4a6d83ea1ed424685a9024e29b427684e1158a498c5634a6d8bba06c4a1248fb8f621d0a468c279202512366958451091a2d749d18d2b08a2049c2ba8b610f621d0c8c1875781e62e745cf942d27922e8a389c7130ead226e1d98a78891b34ac2d487b121da11449d18a6087a312341e8424184822e9a1e9c2190f6e0f4a120c24111f600ca120c8d117b21c941208acd06c2226c59189b5832a381a44dcba72746226c5ea8ba722c6085c5368241159a0d840e68c1900f64d641e28bd110c605ec96d489b974e226c47dc241136e26d45dc489b84822b3444d8b2300663b0c5ec88d1a4f62e9a44dc2410b862e9c1d481e32652467a1efc3b703560f7c57746c987ce4ac22edc7ab0d9109065468b2304820ea45d342418482176c536889b00662a34591819f174e341c97f87b904ca073460c835f2031226e5468b23033e09045ea889b0bb629b44db89b5042223d41ce917d041645ec5df859f018e234429f88b706b221ac03388fb030e231c0eb81cd0e8e011c46d8bc520f20f52546c24117aa226c2ed8a6d20da22cc0d18a8d179607f41c68ba717763c76395832906a92eee1208bd51136176c5368ba7151a2f2c034906d116607f435a8bbb00660e3428589b7136a23a497f831d06ee09bc1b58d150586499a659c68923912eee1c78f29174d2a365d38a8d072a4bfc18e837706d64a1c17782ed0976167498a4a8d913609045ea85db14da41b445e88690066444c5dd489b84822f542ed8a6d11362f1478688b5225648e478e81db1645226e5d38f1d16462f445468bbf04822f542808183031205cc2d583f5136e26d444d8f2119653ca65cd8bd89137176c536824117aa26dc4da84bd099243845e581e711353c765e88a8d177e26dc4da88f51e393c9e8478f0c9e43034c27492dd21c1201e06d88071e193c765e8803304822f542ed8a6d033e2a345df818b0a0242849b68bc500da30642678f0d28520512546c5db14da09045ea88d1151a09045ea85db14da22dc43588bf09a215842b8807f0cae) (ReplayFast.packedGroup 6 0x22cc85f92d9071a35244cd40d7832a158c1f093df09ee25e41b180d70982274465a89e71c4e486c0b9850113b5035e1f083e301ae44ec95e89da85ef0e944ef802f13520e8c4e48cc309ee24e40ca83af05ee27421d7ccc312720f849ef897906c613dc65a83d713ce486c4ed43a3874a277c2b1802f135213140fa85b507c2171c6a18fd91a8a3f4c45984f113a2116c1f489db03b622943a483a303d227b42d68cd6874b26a400b8603004e17d45c689c9074a088492d93e5075e13e44ed89d10e3e459c830818f1f090e965c6802f03ea26a430180250bea007c09283a50e5a34ac10f89db13ce1c7c9f643a5939224840808017003e24e40568eb2807b00bc0fa89a9004a007c092892102023d6a017c3d3007a180449c802f13be0e9486889db02f6005c013818f12ae0f847bd8f87042e03bc5b0929c87a7180401789df0f620e96300803d005e277c49c80170c06009c2fa89e7074a276c38f818f0e1605eca328f8d0f6e270a1d2c60112ae00f401789df074a27b449c856b07c2338438091f907c200bc30089df0f86338419e803d1272255c1b083d313850e9649c83e1074a270c1b092d113ce40ac4ed87c319c20cf43d590368c03255c979895722c6180401e93ab045518064ab81e3007a0f8465291630752487410b86010f86338419e833724dd18064d480ef1e96193c00b801f015a009c0c786030bea1c7c30085d520c2194c5348a151416130c8fa46538e1651940bd8ed51f11193e4a7892b1442285c5068f21098610441f4887e8c03005c00f80ad004e063c30185f50e3e180448b894b20c2251c4a184bd2821180600b802501e218045348a151416036c03e8ea88c031c2c0bd8f8c8913005c00f80ad004a03c449e89f5124a45444f8403d92ae00f48df802f253200f64ab819f005e17044ef85751ba61cbc2ba8213135227b4922885313ce2f144e889db007a176425e84f909e624844e4927124ed00f68bd838d1ae100be4ab89a907c20f942b1802f007a0e640cf8211091227242bb917d0b1e076467481d1124205cc26493bd11ba274406984e9092d122601e83990ac626a483983a101f234e42c781d90b9222cc45a929f225633eca2489d10afe07c465980d313ce3534776403d935200f49d589c9127214744bc89391392131493a88b710d6005c00f8bb904ca248405682ab08a701f43268acc80e7468419f851a807b4eac2b18939007a114c244807313b512264f3856f0a3222d48ab8ba70e5e44344f64453927201e43df89da80f3158c039c17b091100f601e89db0e164e744f3403d8e020f842b791ab0a3e46844e881730b1e45f410a8807124100be4ab856313520f841f1803d1386180449c8361005e01cc03685c9116e01e4380864f13b615bc229851f0c9a2682327c03d138624e42b183610b9222dc8e888b522562d7c0c889390b860ecc57781d906a501e62b183610b9222dc45f85c107c63fc441587210356238493689da80e70d842b183e1119a1dfc45b817302f622fc8e889db1e0a15bc7ba882a805f27244e18939136e19341b084c5287222dc8e888bf1d9a25e41f089a700da10c40178ff10e421c944f681ab076e0ab45d69042805f131449c9439116a426c2b189a708624c4c4ed88b723a222fc766897900da0f84380802f2342148429f85410ff100be39984c5287222d484d856308624c4c4ed807300f2194c32788b723a2455c44188b3253e0d8448983d90b5a16ac4f389d10e064bd422d8cfb090600bc34580b9032603da4dbc361098a50e445b91d1117e3b344bc85630e8a1c9479489ec934f1314a1c88b723a222fc766897910d62b343268e57133518063008956933f067c8764601807a26a44e1860113da267c1af89a6933f00f44d489c30c0227b446688b7117e067c2b185c1133e1d0429287211ba615dc4e48657134f36044bc499f807a26a44e1860113da233445b88bf033e158c2e0899f0e8a1c846e9857113b61c2c4d3499f8e021ccc46688b7117e0f845dd89db133e269e96989e68c03233445e87ef116e22fc45a91570ac61c9449389db198e279c40087010c021d14326899b0712269c72b8978934f19341f083e30cae27246a78577197e113466189d100da12f44908309028918064008701119a22d48ab892713b6331c4f388b3253e1804012835f12f20ecc13289a7059632ac69482ff1392274407c8cfa934f0e24124882f12530d2c0e292929003233445a91570ac622dc45f892713b6331c4f3909b0e4a3e9c8a387410e7a05cc1af864d12f220044e483e913a2327c72b8cb6924f269c5ae89e6807b026493d803d122b1e9c4dd403d807a249c2b189a9122a15bc494904122c6487410780f90b9232ac45a88bd22ae1fbc4d3892b142e264c184920c934f0f845df910c92530f841f1892922c6484490e49298b86263248ac5c324f600f449387b913524bcc48a8929131b08ac8b149299352132428585c3002e009482080f109f63d4406d87a7134d249e2d68d06922b078c2e18927119a22cc94f83ad1af203e467d89292082467a01ec03d17b21d2468392c7271a1e9c4d745b1a37248aa01ec98d24f6078c2e189a912e216c4239803d144a15040f185c3136e288448a83ad0aee2bba4dbc8cd116a455c66383ad0f7626da512c9a903c649ec4b885c30b6211cc01e89f9276e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c4d1822c850b16ac200428385060a145ad8297052a3b6a142c2831dae3fec14c900285070a0c142827f05023bba142c2831dbe0a1c809428384fa0a141418ee484f70a4413d8fe504fa0a147f442918bfa4f9c14482911ffd17f67f08fdf052e3f8a13dc27704f623422d8c53f1b91091633d8244886b20b412e43ab8da61e1a1d1c6d3033e0ee40918787041a153c7ca40d781d61aac27890790dd650fc0ae403d81b205f40f6402f935200bc01e80d703b60e8c1d585c30ac6233445990bf086a16c4500927b0f7228d41c78fa92636512c07c86b512561e9c00b85fd0bea5174661899304b2199c32945b18b6214b44d4802f01ae076c1d183ab119a22cc85f84350b8600f40fa80170bfa17d493d87b90c9e347c070822919864e8c3d38667132a0964329c35f1b89193e93d88cd116a455c2b18a050e962ed44fa9041198e27e22d8c3ab005e26a401e80d70746194c89681730b8607d40ed88cd116642fc5d7864f045210d488188b5225607c40698d1f0bd203e494f927b141e131433886b518be342c98f857f19ca16c2338cc411375194e2e181f503b6233445990bf175e193c11485e901f210d445b916f116a158c2da85fd0bea44a43dc8a050e4a1d2c99f86b5094a330ca2e87cd13e2199c4be86571d0d193e04380e1124910d60fa8f2d010e038449e90a512490eae01780d70746076c01e84350c9e0eac500894f032a0d84329919d1441194e4a7856b07c21f0c6708173067a1c0419b94911d4e0e343298a34875700bc06b83a3086a193c1f083ab127a19c43e18ce102e60cf419f83a3005e076c01e93a312fa0d8c8068b5511f119c649e8ac713f10eae01780d7074610d4327803d07564a6c96b92971a7a0d848e043ab805e035c1d184350c9e076c01e83e10f8633840b9833d0e020cdc0f78d3d101222fc8e88c7512a60eac329cbbd1735193e0fa8ca113f910d601780d7074600f41f0864f13fa289c8948a2f1a7a1c045dd84348c9f26a401780d7074600f40fa8603004a17d400f8bc50e3e4dac092864f140227e4492870b02023d647b985d51ede130c07789f48c9f4dac5e2864f14d224ac3858d3d225224b2327d36b178a15d432792630ca628543858ca91a7a4c7a329d36b01dd193e0778101002e0094078864f142e130c06d8f170baa3c52327c017004a03c44958f0f142d0e8e01e80d7074618061bb80170c0617d49d2831d19be1c7c1a185c7a7461e9c12c43d78e021c2c5dd8a68874700bc01e80d707ae18042e383e1074625344a789530e964dfc9d291a10e0248aa1d1c5c707c24dfc9d2851b02e6468438093a30f4e193c51783a321a5193e0ca932711e51806945803c8b8f005c013818f0c062f5221ad20b144d0fb6124936887b305d43e043a3874625321ebd3a100790f4e1109252875f0e5c92f43a386c64e8c4c840d7807a035c1d18098874b4d7c65843a38f664efa06bc03d0ed2035c1a4c3d105ef16a43ad8381279507f62d485dd11de071e2ba822281af00bc01e80d7122a0e3c1bf83bb03ea071c1148d32838f00f401780d7253224542b181c703fa0c741bf83bb03ea021c1138b5d198628242e388b521360bdc50393a31642261a17bc9a5135e156c907946283fb1e9c01e41c78f4e34a206bd27f007b00f40e387b313ce00f40e3802f05ee0d241e489a913da07d43db89df0ac61724459916f267e1ad41d18939044a065406b85e9139203e428e81fd060d0e8e4f382f713da00f40e387b713be158c01785c9116645bc99f86b5116e21ac1a489a9079207d430180250bea007c10d812512420c1c08084c90f4a09944e88979208247ec4ed871f13921c2c2748f6e8693071c01e87b3007a071c17b89ed13ce1edc4ef90a7071a4b3c4cd42f7807a1eb40e341fd84ca25e20e3c03d005e07d44d489c303fa021c0e385bb26d6173c49c81e90e920bdc3d589ec85ef1c9497141c7810e270c48981f507b2277c79681db119a22cc45a90bf22ae071c4f687b9071e3d947d488012636249c65a8cc303f219c43a8810502061ae44ed89d113920664386834909fd071e46688b7117e0f8428283e30bfa17d46538f810aee071c4ed89c91b0225e4333835f0cae40f47c1850d0a4907f64e1803d005e07d44d4892103fa277c7b08069071e1ad44f693810eaa47620fec921138607f449c8361269a3d2c4e441fd8a0a0f8c2ba81db03fa329c4f641fd82020e3c0fd881b0f6224447ea89e6807b0bdc4ef81fd138600bc01e83a326d612f449c81b106c2276ca328fab13ce0e341c7870f13d90e8e17b89df03fa00bc1d1803d805e07f417b89df03ea26a4012801f024a248401e8223020215d43a18921002e009407892711e2d0e8e0fa8017004e4dac49c84f9254e276c0c78f8a85ef07f44e1802f03ea26a417b80871e5a233445990bf116e21ac45a915703b6158c48983d91986272420884c50746028c9bc826513da0aac1c79267124e3d947d487510ea6200435c864d120a276c08281030e1a10d40cc83ec874727242fe85f512f2199c1af865720990bde0fe802f0b8607d4114803c83fb00bc0fa89a9004a007c1d289df05ee049449081010992158c0ed8069127e171c35a89d1116622dc0fe886b071a3dc42748307139209948fd897885ef0e944ef802f13520bdc10d893903b6035c4e484c524ea) (ReplayFast.packedGroup 6 0x23cc644863906e6398a0eac29f04ea002405d81d50672343462e88cb19cd075614f8275001202ec71c86731cc620e40ea8c5d18d20ccc11786f318e1075605d88cb1b1105fe6398e1b119636120a5c23500160024042814b03aa380c0428235001600240a581d5046205fc0e64231852a31da0eac33905b633d462e82950399052e01c83db0176140c2a3853902e614340e9814b065a0b6c56481cd03aa0a541ae887318c107561188c731bd6386c03881690f92398a0a5c1730a72151c0e985031c0631dc47c8295156d021600482350296021400581d504b602ec884886d21ae398c71c425b88f61b8c71641d5810a320c0a5800902ff02ec0bf418f825632f20bfc2350016185c1ed82310a0e141467c8e39066619cc6f782b70de620cc4618633108d02160a580090a8a151c0bf8cf9066602120bfce350a1a02ec1f9886d02ab435c730414b99060cb416d85450a8e02161ab8623046a15142a386410a2e0be41aa405da1fe4422004c5030012352c6d7805d010a320ca1f82d905b60cec19c832d1b6a326c6de8dc319d64e0c6d440858012352c6d7833b1b8636ec39c8daa80cf461c5c290da80bb36ac02e8dbb0012352c6d7833b04b9017663580091a9636bc19c8ceb036a14e42a381d31b4a0a5411a85970a0e141428185890c46017464d8067053e190455b86070676370c2868db5230e436c86684430d3e126a033cd7f00b600b46d28135052a06d404187d31b4a0a546d780091a960cb40ea8da880bb00246a58daf0a8a151c16b829f00a30cb41ab404d82f62b72024c14d216d002e31d800a807f143423f8bc2801300246d54031826a0c3a004c0091b5d002e28385050c3a19d2004cd1d1b4a0024018818f19d600ec0a9805d1afe08dc489804100c60a24281823f103e20f400580491b760a84a1f81cd015e36d416f844b007e36f423c8db88093331414488b11b8201246dc8133061d012636f8dc68017063c675803b051208fc41388d70a0a142402e8d7f046e018c020802902a6244c2cd8547084e02bc1508dbb0c1e371c48683cb1b6a10b46dc800b0baa09e46de822908e6039410686950ed20e2c1d887b8806300246d2850318d601246dd8031084e10c42198db50a5636e2018c031051208fc41287d700ba35fc45880511b820bec662404998d600c4144805d1afe08dc2828509047e209443887d7009a01446628067017e00a40248ceb010a06d412d40858a0a142411b8067017e00a40248ceb0c82002c6de861502960bec6da851707e2187c2868dc280a301640978084809b31ac0188289047e209c46b88250fae01746bf8503084e0134675833d11fe01246e181af081636d42178db9001636f40288dc105f60984662405182aa1864335869308e6371c07880bf04f101366358031051208fc41287d7036a01346da842f1b721b9c6e3400b85be12444b740099b4a0a2402e8d7f0a06326c01b823f103a209442287df0fae0ad417e8c6b026a103421380091b6a1884205840500a211cc67580df036a001c0414009806e08fc41287d710e21f7c41187f5103a211400581b50106001c00480df07d205fa005c42f1b7233ac19e832f1b8636a400583f30dc636f2005c3e901be002c2ca440d826a000404281b5001233ac19e832f1b8616546d442fd8c8208dc11e85070a0a0a840e6884705c90ad664d80371b4a0a2411f88250fae21c43ef823d0b3616642cb85891b7610346e383cb056a063c67582fd1b6a245448b9109007e370c21683310ef636e40ab85d504521b94172849d071609e41018374922f11ec23f8db90dca36f248acdbb0a8614e4213844d11621b7c6e042fd80ba35fc03182370b36165c2828509008e00a406882fd121b011c281899d04b90ad66dd8da5193600dc11e850318d60ab409a82b5010600041728007084e10c406f8db508e65142206cda5193600dc144823f103e20f41b0830c85fb109c45882fb1b8109e62cb85430baa479427d425d8e72370a026c503009a102c9c5842704b736e409d800080bb103440e90f504b609e43fb825d0c7201746e082fd1989221e0218886831f140c2848043031d103648682790a06103212dc25b0a8a151c1ac440d8c3618546da8dbd081a518464d490da22a00ac018803b18d633ac4868d1c922701042828509017e2862486c5030a12063e0e2818e91ff140c284906e91f333e40da8c7691e731a40da8ce691c333bc0da8c6c8a7714e429d48dd8b1612ca468c8bf23a23b32465c6731932439415b488d8e56441a443c16f031d1a462b19171267d196638594628a5f182c31a869111961962252c52f094908b62b18930818b15a4062403f807e08b2133c09104cd21fe0d19306905b157c989481b8ada47320a5c14b24b11e0e2af87828d7f11b435f44718c2e439a058c045016103863b480e0819f033c2384801992e00ba3fcc88d005d1f36508802e8f7f1adc6ec4787a4863232368c3890da100361ed800c839f15740e745b58b6a47fa399d1b123051c3e0758ccc8dff15944dc408f8e62023a34ec5ab15ed1a2e2d493ca8ce316949c4457f8f2624342584485890a16042bf8ddd2471121606d848522e6221c2c188ff0ee1194e06d912b22ae48e40f9858302e60c6a327c26f1b9d17f634e914b080309c41ac42d38ec61bfa148c33b26950a1e16980f2845b)) (q (ReplayFast.packedGroup 6 0x114031802905860aec89390cd0c5200dc24e8b9e80a308e428385050a060ab4671828d0516341462e82ed0c8250fc65d8cff017204ac30d8247104a1f7c06f8037007319ec76040379a1211fc67f400b800200242a2854705de0bcc1ac4001800208ec01c82610c8a00dc00580510696096c6ac825d1c69014601c800b006e01440aa800084c3002c01b8051000200e41308155866a1b740aa426181a6002c0288039055e0b8413c400b806e0144000803901a60cb419882ad0016098413cc6dd054e09ec0e64261865a0abc36c82e483ab15142a3838d06b102ee1be8032801708ec13083bd001604ac05d81d50512437a05dc2fb1981002e1de80bb062220fc41d90c721ae07547308d6f001635ac14b827884c30d346ae826103aa0a24758426185f60d34667425d970607520aace3d0e7238c201bc001006e380c1968d54806f00dc02880390db21b7c74a4037806e02ec30a8155048d0146000803900a20cb4198825d055a098415b82a10db6388a15bc6db1af50a860ea881d21ae198c36d8e9484c3098473e8d6b1c2639bc337847d05124322130c2af01a60b9411d80bb0a0e1414150829704c2073431882a70c8a0d343038669056e51643e742b7852e02ec6b38d5d027209e2156c037006a338a150c14b1c2e3554337828d2191098611d82af01a6166c2cb85050a120a5c0e682a7055a018c023802905f6034212ec00100a20cc4196823b0072002c130803504ba39bc70787391cf1097611d800b0176140c2a1853902720a846b58e1303aa20943ef80df08e611ec12e8e5e85430a8414682b1852e3552150c1390542355441887ce854304e405d82790e7235dc72a87cf069a20746ce90f521b109e61de8f570bc63dfc39c8d7684c31b5c688405180a233e212ec94128a2011c22a4051807202ec01a80511c5a38d472081390cde11f406f87e10db6235c718860b0d25052e70b847d1c1d014601c86d71c81000601c814b19e637bc01a82af017600046a88261104a1f7c28185430a72014412e8df50272037c239847d1bf22504a288015008e002c22a426183aa37aa0aac1551039014615780bb0002354401a8df10c36091c41287df00a2037c09c8df504bb1b7c700405188f611fc6fc86d91be9000619d8deb1bfe00046f880510541000601a8503230e436c239842704ba037c3ee87d504c231c414a81b500010986281943f0541097609c81351bea11146384039829602ec130825d00720cb46fe8d8304f237aa01cc14b1bde0974130833501760abc2818d891c7238f4701827d0562232c7188c77007250fc71442b59c3e1434704425d84c202ec12e8d731aaa351c13cce6304fa18e41b9425d806e09e440e81d504ba08fa13cc0bb21ea435c7318e1b1b360a24a2785e70fed09860a580bb04c233e46798d0d19ea0cb473182b719c509860a582790176098415a82d906623a5c70f82d71aed0b6605d8e391c06356416bce63056f44740ea42b5866a0cb471e4261829609e411b82af0a0e141428182b504c20cb47188641053e188c01c85170c0e38a48c3869f219909860a582b50e0200d413c80bb06960adc7318833218e0b5c1308d5485af0d3415780d303aa345c6b58d5d077a0b6416b82e485b300cc1e58d7a85af1b846bd42b7846e02ec28385051c3635cc74081d50c82207486b82b70cd219bc303861d1d190ad601a827901760ac419682b50e72386a15ac60d1cc620cc86382470e723552158c7391c0509e605d82af1bfa37bc7318833218e37ac0ea8d51067637fc13c82a18e7237da13cc33b1bfe08dc320829f0c4600e428b8df105b64332130c619048d097613b8d8484b7141c28291a6846309f488d422f8baa1ee20b4c5450a8e0d5a0a5c0bb029605a46aa8cf51c060cec1188e1e82d3052c05d8037045e05a467a422f8bd6336c15b414b8176052c117884a829702ec12d881d03aa33e4671833b045e052a12dd0d7056108c6725822f8f8e20d415841d5806e0a2411f417f9b12367419d8d468297442c68740858a0e140c30f877b0e3d014601c8085053e15142a380511ba1021601c80850c46052c0bf8259009e14e42a381d30a06373467788e1219505fe16d8dd08297021401c80d30b120f9c2cb849d0a06151c29c814b03a633bc6e68de111c22bd20a5c0850072052c0698cfc8297188c2a3853904b2013c0e9805b19de0176069858907ce165c24e85030a1a2b245e181b508fe385a02dc0d30b120f9c2cb849d0a06321401f8c5c807302141f380d30c46165c28185890296127402d8039190a11fc02e82591786013c2868c5c80bb321423f80d305ce33f41968c5d00ba31c201cc0d30012140c2a38539026a05fc1738cfd065a074c11782950072342428681b5156d00e601c80bb03a908be70b8cf5270637aa0bfc0d30b120f9c2cb849d0a0609640e6804f052a33d401f8e1680b7052c0048085007202ec124817f026a016c70b81d588fe1f6202dc085029609240bf85030a8e14e402d81730a1a06d40e98ac880b70024311829f049205fc13a861707b608d4283850503aa18ec303866900b6339c19c8d8880b7016ca278435106505fe069858907ce165c24e8503190a11fc5e1850d18ba0ce463b414b8012021430b83db017608d428185470a72002c0a58275053e09240bf81d502e614340e98ac9036a) (q (ReplayFast.packedGroup 6 0xbb40c7830a81bf140c70b8e1b0c2a19ac01f90c91c1211cc399814a80cf00dc0e6800b00a2001c1568011047e209c46b85031c9a3944033866b219211cc23e87331c9102162a2854706a9019e7268e511c8a185401f4051806200dc00382ad002208fc40f883d103a43d400580010012014417686e5061e04e4739911b1b210146000800900720b540338369000e00dc0188051039a19ec00582390a0e141418382690c0e18941a34067801600040048037006200e402882d5039a19ec1328e8480a30b543be8367078e0e2a01cc03904e2014202ec34b0eee1be2028c00700a20004004867b0472141c28286070c4a0d2a01ccd89007200dc00382ad002208fc40e90f50016446c3fb86371d0100e60008009000e014401c86410c6600dc1568011047e207487a87f71b11016e28385030e3d014601b80110016014471a805d00b611fc714405d8a06016c239847d00ba38b202dd0c90cd638e2028ce35006e001c06982e9055a004411f881f107a209c46b800b0002002402d8615039a140c71c8e31199619ac01f88b1219238a4213847302125062018ce41000e0004004806700624aec32e80388063002c01b8007055a004411f881f107a209c46b8e9500a218542818e891d3222c4335803f084e43247368473021200c46474067806e001c1568011047e209c46b800b000200240e682d500a21ba202ec62122d901462818e991d2a1854335803f0d2639b4239847d0c4245b473d4011800e35ec003800b002235ac1568037000200240288d591ae618d416a8383071235bc305805d00ce3302041c4450211019e68b8d730106019c18740838b32151409c8d67045e0bc43d140678cd620ec41e88af11821aec349878f08fa08bc6b3405d8cd618d405c812b061e1f6c41d847d1a2e22bc6b386bb0f1e08ba028c037000e0044028405b82560c3a028d2bb039900460038011001635cc6b78d59006e35ec04286e71aee359c308813908fa016c6c94011800e00dc00080091ab200e416a865d0399001e0038011006e000400481cd05a238d401b8007039a0954008805100ce140c283805c80cf004470185890b3200440008009006e001c0e682d10f160cd43b4800b00a2034c2cb85031c7238c46f787370a5e1cec119842721b6127471483db08fe10b43c686f70d160e1c9098b8b16ea4c7c1de93c0800f00440418249006e002c2cc85450a8e162403382410f160cd41ab829d000d019e008825100a2141c281876900bb1c7c02e400781a6165c281858900ce001a041c2510022141c28180830e3e1ddc72040838022014402ece311c061ce471e401180a2002c000800901a6150c2a2833b00ba020c12393630021020e0418e7c80230b34866833b0b36165c2a185450a8e162429c867b0c52091c12c864b00220114176912303a60bac1bf8377041a1acc9da849704461b947ed40839d221ce470b405d81a6165c28185890d12019c34480510676000400482cd006e002c06985970b12127402e808308fe397c73487391c11020e0e6823d0a062f0c15a80831d2e3a0c734866b0c6a182c9a086930862233c64590f5053a08c40bf40838e72055202ecd051a1e1ce467a4051806e00040048051059a0cb40e6829f02d10146069858900a2165c12d849d006e002c281805d054638d467c8e391c52184c01f803508fe233c4698b8921ea21bc28683ef1c7a109c7018c790c8208c46c4405d81a6014412d80370016001a02dc8d71085001e71a8c7719f238e47148135005a184c23f803f11a6235443787d50fbe0fcc06f800702f6020a028c623006e0004004823901a6165c28385050b1219ec12382d1229a19746d686e3219a096424b80110d66448c1bf8c771c5238b4217847b170100de01b827704fa355401b828104fe09f4000800918e6380c1668c831c2500de028803701a6165c281858900b601748c390db04b6126c6ca8445053231a202ec03700b6365c028823d19ce002c6cd8d8d0c2611fc01f88d310de44240bf405b80a200dc00580010012150c2a282470c961b846d04051806e351c1448d84807f19ac23f8692806f002c00080090a0600dc01a803f00a20bb4320803900b60a241458c73287e385c462805d104a337473287df017204ac23f80de80bb140ca1f8615118a19ac41388d70d2611fc704405b8c8200e417685031ae6330402d88d51ade19ac02e8d61287e319414a8d5480bb01743098692807308e428385050071016e09580b9006a1f7c02d8d6101be017623d847f1ace1b8c6b7405b8fc61f7c09580b90a0650fc3108c6500b2041c25180df1ace11cc8b64051807e01441588d6a80a30a241468e12807f00dc13a8001001208e406985970a061624028824700b6077417582bb224e4334316849d00ba38d471e803f1c5101762a285471c5d016e000800900a2091c13a825d00ba31dc64582cd219a016c63e405d84ba00040048051048e00dc13a85470a720a5470182cd219a387c0e9805d1c11097619d8c77052a380a0eec5050a1201140ee425b8b2e140c2c4918721b6110c24d42478472141c282867b0c52181a028c64100a20a5414c8e1282ab143472f40518c820144640829718e501462f782750002002411c85050a120114031827304b100de000800900a209d401b8c5d052a33d201bc23901a6165c28285090b12) (ReplayFast.packedGroup 6 0x4045d786b90d6e3ee4842873d259206640cd84630e121c0c06c80f6833b47ec03f865717fe067421d447f8736086c23f4509a1022ffa24fc4f125a90286015849f01420f6c2839445005e48740f183a70346170c93d88e927460c744b892ff0f7233b444b90e9011e0bec17681dd0e5612d437686e906ea061c27490f70b1a16740e980410939141e3d38b1e8977042c0f3c3a711d20c74934410b81c611ac0f3810b1c750a9612782a4896b1a6435144a781da39aa152c09d0549028624f802b0b860e9c04c93a30f4e44a405087b9094e0d7c81c838f17a5129e5c88d1f1725127e01583db072a33b40d1837b063a0ddc4749185049a180424bc35505861cac248c029030e2f5223ed1a905cd114e25d802e881b13a49884405a1b61c3a07ec6070d5e4f32015c5c307b610142b2802b01fa2f844ea89d906c2233445988b5116e45bc8ab88bf06d6103460483df181647e4767933f0e4a1c0c3358de50c6a091a206c36b17c2233445b88bf06c215942e183b3233e168496985af18164d2438086a70f160e245d1436b97c2233445990bf0b86089c5978ec3032a076c0708087181630245348755175e237a07ec02b080a170c07e8e590b86089c93d851901aa22f443485c30f720e9c7e78da7077a3ef207ec02b0141035628c88b723a22cf40ca808714d2355c9e140a1a7462ba2015c40507b6478c1b5840d0056394c605402b98121464459916f073a07d41dd933f214e1ad41c88bb910b229a40158bb914d2146445b886b073a27644ea89db13ae03e40918bff099203545b5826524120c7c07f80a1049e2fb422992ba8057146445b91d1035627644ea89db13ae1ab41068b59060e4c640f08bff04de2dac01484c91aae03540158193032e03f43e0440da3c60dac60483bb080a15942e183db165e065428c92a5240622d41c6912b08fa302c1c98859092227644ea83db1cfe10345ff447d8a322cbc952838d116606542b2920303b6170c2d9847d0923089423fd2cf174511f68b7933f0d6a1d2c07c8c3726322ffc5b584a709460d8c45284f11c190dae9d5836a81ab146445e87ef116e47442b2807b1aae0d8c09f81970efe03541ec44558d561ba21b5d1e3080a170c1ed8519116642fc22a836b25162d2a1b5c395063a0d441bb836b265e03e4929928b27460bbc1128b93170e13c41b18c4f205e128c81a4455872a0c741a8837706d61464459916f0b8611545a4933f0d6a494c9d182ed044a2c3c5c384f106c62d14817847b89463d9a22ac395063a0d441bb836b0a3222dc8e888bf116a455c89588b3217e15942e18195265e03e492993a305de08945ac84f108aa1af4907910c88ab2e44626872506c606fc3a282991b6d103608281030d7a0f660bc83d8880b170c56c8405081a2bfc72c8ae70b86089c0708aa6881b170c72c8ae70b86089c553844b16022e6c35a86d3010e1034534444b874e0e3c1bf8fbe880b0f6c56c840515fe4eac553831d25160ddc580874b0b8618fc2e4922b116a1c048958f990689111607593fe8887038c93c443586fa0ae43b0440d954e01a457c440586f62b621f9c217240a13e42c785df0a822b0a1f8c38317550fbe08081950b7215a403e84c70822224490a857c86931da41a443db97ee1e9c5e143c7a67e0d8488f891086274c5c1e3852306250f1e98b8ac121150ec62d29234870f43740394373a11223b21b4d415269d0d9e11c823b093d056e362815a868f0114172430b8be617ea17ec21b26e90a761f2829c85bf162c2c780d085b71a5c3c4428f855a0c02144c2891fee3fac14a8ed285130a3c77982891dcd0a3e1478b1685b30f8c1f284b3005d0b5e1919110859b0f8c1f2802f09ca4d4a15bcad515b2518c56942b5855e50d2158c23905590abe376863b0de10a761f1829d005d0ab6366802f0b0d0a9e0ed819527f24afa150c15d05ea1bb214ec4e509690a460d181d30a7e0d52145c63d0ccd09fe0798f4284fb1b349cc4279827604bc7654273873e21fa136c06d02890986010942e84bb16bc614425b9a72163c01f41a18342318a126c31d04de0d42123c61121e508fe2b88345068e0e0c148423d8e9e41143b842339cee51b2118c0db101a1ff47a6923883bb06ac1d983ea83ab4a44280418fa126156a0bfc71d235905a611b8239060105562bc8bae829709b41ac41098c920d6a083c299036d037e7d886e900cf188430f91a080a3004c057403f8426405a01cc3bb07bd00de184900c8063093417082e30d5e03c2008c5a10485002e26a8467212e44da004ccb91f69001e1d683ea8003037c01c803100ce0f1c0288037000e0ab4008823f103e20f441388d70016140c00085d500120c3c09a812b18b2336466e86150cd600fc8648cd108e6020a004c20302a208a2000c00b006e001c1568011047e207c41e80010012209c46b8051061e08e42828509026a063c6308d3b1a7e032402f8615005200fc0238d3081bf0004004806705e200dc00382ad002208fc40f883d061e04e40958cd280cf014401c8031006e004400585990a8a1e8c03383830712037c7268e510cd6432423e8e49045e34b206fc00b00a200dc00382ad002208fc40f883d21de385c70d866b221e4322033c00b00a200e40188037000e0ab4008823f103e20f441388d7000200240e6806701be0ef401983cb03aa)))) (q (q (ReplayFast.packedGroup 6 0x99472b92090cba19841908607057a0a3a06cc0d501b21da4092908307a1049606a80d90f621da44eb89db024a0f4206cc0d902da1e9c564416d8132035406c816d069b1e9c1e8416da65a29a4a22921d01f205b416dc7a717a505b63d3816c857f1bac2ea86e882db0d842b591f90e121c0c4d58bc9135a4e8c60c83c5078e218443286b90d6e455c3f588ad1d9e48344678d9281b32b64604809901aa302c2b5936714d21c943a58ba301b20f6c15f84bd09e613842428bed17fe104403e845b02da1a249a886b50dd219341b98de482db13cc5f686e70baa395c0b68b6a857f036c5d189db13ae1c941b083b303560afc3268de511ce23c4895886903e207cc1e281d902e60c2410692f116d6048c0ee92931cb601041e98f3e857f0d8472b82bf16d61a241848e0b1d9d03669b38a6913aa27645d183610ad647e4381874b0e4a11cc27687ff0d562ffc15f864d1bca2394473916f22ae1e4c06c8ece857f1bac72b86b516d60c241e341a98eb61c4c18e837f011e0b6a092c6a9076606ac2dd871307121a2c56290950b32081c43c900f055e174431e410f80e22f8204cc07101322f8206ac0d500e2043c72c8ad8821f03540388e59024a0d8406a810f0352233445b88bf116a455c459916f0c7e01c41d9919f0b1e16846058ba30e4a4d246f287010c9a0afc35483890f150afe60587b91812091e99f93971d9d06a60388e59180d049606a807103560ecc57781e317c1043e06a807107bd03560388227021e03540d4850700e203840438a69024a2bfc2258b00824b0654123802b099e42c47618124848f381462941a980e22b641b58c0681ab2b9c61780d517c1043e0d4810f0d962e6c9408b2f00e2021460441a9821e29a40388ae7185e2cf401583f10b89043e0388227010e49ec597406b841e361c29e93750146068c46488c7030206a47478029069a043c0354125a7462e4a042c1f504460382038d1e300e204941cc824712d2259c1bd81a3072a0ebc1bb8d3526fe461497f831d0af22c7c160808506aa061c15f86490e5603c430388471305091e1bd83db00e204941e581db075e091a2bcc395063a2f542a1c72b06a90fc659188b480bb017417143cba3c601c41e5821f0f6e46248b3858d0b1e13e4534837b07b6036c09293eb28410f2e03883cb0249096ea0b82e2837742a4a028606824b01c4092825b180e08448be81d90375096e3db825a83770dec1ed8071024a41c41234125a3c6150c038837b07b62cbc0dd8c07043e1edc8b384f909c229a45ff80db02023cc40928f5a837730241bd83db00e20fc4605874b22f20e345d188cd116a44ac1c1944303750fc61bd83db048e34dc038425b8742096a1e9c4c3099a30f2038c0710f6e0fc41e9854786f22eda092c0bf227a04921e9c37b07b60f4c53480db00e21edc7a3837707e10f4e1f883d300e11516266882080ef0e0c03b43f180e21edc1f88ba28a87076c597452f8f6e0884a03452b8f6e2eaa28bc11721860c12284c225079911ee2ce859f06dd01c603883c987761e9c439925280e301c48f18c08848f3c9c53441bba47229a203bc215242d01c66038ad90a3211ec3d68c0b17460e0c853838d116645bc99f88b7117e1da431f83cd00e20854534807707922daa03bc6b5071a276c123407195b21464459916f267e1ad4853838d0e4a22dc8e888bf217e27644ea8b2f044a065499780f926322dac1b1851d0e8a06fc0dd934917da183403b807102ea1c0c04d87bf17fd11ee6038ad917460e0c9e283cf102e2cba1bdc37b0f6e11ec276937f14d9125e2ce859f27d511ee1bd850906f647c410c8b2f15b206543db907f17da13b453685410a7e394c1cd8c0b06b21c941328ed916d50f2694992091cae221c1f6437b88e600ac60383c906f60f2e4748377143e286c1cb81a3063a46141268496879311cc0158c0724a611cc0158c07275611cc0158c0715fa0894278938f07960f249d1918525fe3edc5c782ef05da312c1b1902f08f640d2284c575043e214a269c3bb070621ca24fc39b288511fe18f80fe8417500407f820a880703b412993dc8543028c949419d83460994692819c84fb13c43559079287e1bc2123c56506c601ec3bf934902e61c04676834b068a094c18f80ff0f0d036635c866b048d035e15082e481434824949831f013a0244471402b8142276c4eb802b07b6068c06c872f1b02394ca4383b50d962dac5f085a11c2a49941ac8ba3061209c453491b701ae1204201907881b300ac05083db13b227544ed89d70b86302c06c83bb08fe2cbc24f8a6909a6172c45a915717461aac392850916d6145c60487b9221a3b3c348827d0e0619ac5ff85238d72091a28bc5cb0ac62e8c45b88bf07660e240ce882e8a130d7c1848b21202213a45f644d389a213242848bec88ff03640ed838f22f22334459931b1f521ad407c8b5917fe2dec53480d7174503664ec89d513b6275c5f0872523c630243a580d9165e2ee483988f514d203e40918bed17fe48ac2bf93050d721adc3848703115103668f18c090e4a158c1cd88cd116622dc8b788bf267e1ad423f8a6917464b3c1c1819d16d6036426884c917da134c5ff419d951e092449440d9919a076c5d186ab116645bc99f86b5117a1fbc45b886b117e42fc392856313b227540ce8bed09d2134c3758bff0c9a) (q (ReplayFast.packedGroup 6 0x2e7a3bec8610ca61df23c4c3610ad647e438093e9031a1d2c6ad838d08e613b439b91ab0efa0f1418487892646391c676872b1da20ab498c478996d22d94059807d098e20823bec3610ad647e438093e902e6217c430886322de455c8e88761267e3b3c9e381b70c6a01f49a046bb8c9a1ad43c4436d86c20db41e283bf071a1bdc01786af93d629fc184847f975204945b8436d86c2218443188bf23a229fc329931f06da1c049f491ab02e64fd45f9436d86c23de4415817321d614045f942d380ce08141698adf0de62a72169c067042e0b4c49c8935147a0ecc23f8ad50ca6218455f836d024a368a23fc3b3035624d449c856d0e3e1cdc23f93e9030a077407f88e30b4209bc78c82ad060d11fe39b856d0e3e0ecc49a89390e021c5488682ad120621a41b6835f155a4c6423f920886db24d449c83c5157e0c240928aac85a7081456f8067840a16942b683bb0efa0d842b586bb254e088c2ea836d0e9647e46ad8701071a33849f483e102e606140c682d319da120430180671f620afc35a933f1212242c36891d101a638fc0db4603855a27ec357436d8efa0eec11192a70baa0e9c676836d0bea180c15686b286db1e9c59281db032a466c0b993e9032a076c8cd81730f861f1c1d38ced0f4e4e8c2b583610b4a15b4380871d0e2a161c3d083c506da4d5c771815d01f24cbc5a988150ec20a640e6436d8f860e9c676831d0b4a16ec2818c3507fa1ef4978836d090227ea3e3c3a719da0c742b6871f0e6e1f0608587a3a10e023c8548a670c3b42a42c39488864751e41be82b90646187418247a190c2218c8ab87610ee61e7e32687898d120afa3c1c0d30da11e060f185a50ada16ec281831d03560ea467681090eff1d8c533477d8d76186c37987a715351b660ed83bf224a218443185270a6a44ac45f86d90e811aee1d686f719da00bc35d477b8ad6076c753838f0e02493c8cb453785ea0afa1f8c54f0e5614da084c36d0e620422102d1610ada0fc42d2820503163b8ca2342058f560eec95387ab0bb600bc10286cb077205a23bbc12b03c91d8645f93d51b321492102c3b90d9647f495a82048e770cbc19893e88e6f1c74a4542ff82260bfc4054733843a4b3238fc18d05090eae39783aa8df316942b6871b187e4bec0c681850bee42ec2d081dc8d77487408f811903c60ecc0d585a50a0616ec18e904b0e2a1c7435d46f782461b3427088aa8de7076c1c78d3d0e961c049f4817321a91b7655d8ee325251b66380924f03dd1b468959157258a0c6a362c17f0c0d12ee27484bb0f511a8e27890ce821b16f4398810c868f51041a346978412505417244bb88d614041fa84e90306438216fc45b0d2d079e0c5857111d2068c97484bb03ce074c351926b1dc60b0c0a982de8d030ecc08993190d024242291c5f50c06148a33cc6a50cf1114e1f183e508a5154e29f85530c8a2bba35dc08f06d91ade1d38ced0d6d0db6854836d0c0d1ade16983a71bce093413887bd037508de173833b05c906ee18e8de7074e08dc0dd46b3805e139416c46af855a4592351c14d090206240e9469f84e2211a34bc4bf20ed1a560c482848cf70ed49c08ced035119e612a82e48ceb44ac8ab9133247119ce7868669100e22d41f3817322ae477c28f43eb83c60eb41f5466f9e1a201c7938669116a05cc2c183e722ae3dd43b7466981b6486478643eba4960faa333c183031203fa331c3fd0a3d19162c781d912fd18f61fd851e85ff08dc11c82fe8b9b13e49ca4405a0f2139c20240c78aea067c10983b30b9a35b46768123005e031a1bac4b51e0e1ef427685a7096a3c1c01480af058611ac1ba91d7092918ee2d380d4884b00bc240400b8d56169c27681a30aea16ec72b92931cb6198432e943f0122002c21284950b2e11a4446855489ab1b3426a4639863a0e9ca4081e68c670ecc0d587130bfa18dc319820d1c2a0fac09182530806033c1714633876606ac38985fd0c6e3854319463787661c4c2c781ff0f160c1c18287191c8518ce2d183eb0ef217ea318c58f0b42316a2f1c5e3068518b61bf8d328c4b1aa48ca4621a7e2511a30ec1110902373c12993b2888b1aac222461b8f4e2b3a0c7c0db031d148e15683e5275e00ba258c2bd05c91186263841120ee12c498b84610a451866286808a831f063c0f946178d6e1ae4878461587d24152307c19f0c1b0ecc1aa8359063e09bc47145fb830e17ae1c482530695179e1dd898c8017169c00545e391120d0226ac4d520bd174607280ed208e0faa2e5c6790f021e0a2e2c123255d15f61d9919e86bb076c9d18b9906ba07ba2bcd3d70a250d76404835d1311112e9968b5087e31eac3a143d38eaa1c4c0d1872f1b3e36049c08451035217d436843cb87121c4c3aa872f1b3e0ed49c081a90bfa260a1dbc53f0aa646d21ccc451048106f620884bf03790dee0c3927286e73e941de8fce86d72d7c8a0882c85ef1cbc1db8c90840b1e843cf855321f506a6369802f230105b62c782048023004478040d989de29b206ac4ed1a4d026606a937301b2026406a8071035205b4553808515fe2b6417b8ac88353036404c80d509f205b44a4894b154e2c041b58aff0b521ec4477854103522b621b5d29706be2adc9d18ad882db05b416dc2db181505b604c80d906c21c940b689b50a0d05b64da8b2e824b) (ReplayFast.packedGroup 6 0x2142ae81db0e1644e40b98315034615d4077944727460c746768cad011e0d543958374832f1c2c1af84870aba1c2c89c817d09fa0f140cb885f10c21c9c391909b22ae143c950823d0c262a2a243c35f0cae52141e2419382f60d840c9413da6e604f20dbd3231559064e8a1853523d104f609e819316a228d4519889a832704f416d8193166a1574385819303460c741d393a30f4e0d545898c190e420d7c0cbcfed0e81064e8df89eb13da226a09ec2db0db20b6c09e814114622c1400683b3090d0506a328ade827b06ac16d83a903c6487407c813d14622c14243800d86c205ec2ae887d078a14d40c9819710c2218c8f4912b213647445e6870d03e620b40db8431001904f62ae870b28ca0c7436e886111ce1f9c0a0813d06122bea09ec3c506be4a1c1aa8abd0e4204f439e414181a6036c567931f06fa11ec31d413d828204f4219806d25ee2bca36ed1570ede1d24548836e8db32aa4a328b5085b74dcc03382da82db361c589403f82da00fa084d29b152d019e0338b5d02111afe71286a3833e0ecc105448d9c661f0a0ddc56d11f5042603390d10ada16941dd87b1243e1d0c37c848c81ab01f403f8aac80cf06ec03390c10212035427c8a7c8377019c9748067218213e40dd806701c2042406a8a4a83773cbc03394232182042406a856d0b4a214c37384f303751a5e26192608d2b0b6468c46878a464b52071c0e30d45182e3058d928ca7130c3d2452387c6148a16ac21f2311016e30f805a848b0b5412245f784423eb20fdc5710d29059e26e86be806b1d2c1c78fd51212455c3b892a90b72076c39290750a5a228c23b8799121e20640fd812b225607bc01a80b925c6059c6b887f28367159c0d94589820a1efa2c3c589106d03d657880f486db17dc8e2414386fa050a118c2d91af908163d68728837728f453981eb14b20e1c95d410980ce4ba4033916301aa4304084836109f2290c0708a368213019c86084f900ce458c084806722c6035486080e1146e16942b684f3149e07ac9d18a46821303540339423218213e43d58a5314861dec54b41079d56492409787b481ab019c860856d10a613cc9428067024e03542b688532846430437285a509e60e1c1e880c306fa041c1b08adc820f041c033812701aa15b4429942321821b942d284f3070e0f44061837d0f562b7436e8c10820f019c09380d50ada214ca1190c10dca1694279838707a2030c270802f0dbe06ac2d2856d076635b40b4820b2146047c34b904b05da4ce2061c5a50ada0ba417180c3231d035606a806725d1035606a8067020e0384a1190c10b4a15b442984f30dce0e1c95d8a9d165207ac584410781aa019ca1190c1097a15b442984e10dbe1eac01781070e4a06ac1d98d6d214605a4105811f031a412c3e1870107ce443448088fd046222fc7f88ad4820f049c1b68ade81ab019c2b6885301c2049c8b187a727461bd40798c191e3d019e0338733021203540dd8a7c81ab019c0c587c30b4a31bc38e8701021203542b68205071e06ec083835f288e46345b788bb0812090472b864d0e4a2fc42c385671bd221d22c3c0f902022d646014107840a041c06a42d38e620fc2102c0670212084c0dd8b3282130354392806704261ccc5e285a50de604245258c6f0e024514886838d11fa240c45f8869040a0d7c58488bb151e159c594420592b60f1458a8309024a2c22084c0d50e4a019c5e285a518de1c048a2838d0b4a31bc38a871d031615b42dd850303460c74676944725fe04248c680630f79035610280d50376304206ac20500ce2f1439982130376062c2d28c6f0e021c7438a82d306be15b44f58b710b0e068c45d837b195e45245d48e5704921aac32e860708d20af406a868705c603942d083311b650b4e59a86d913d60e342c382d30d5e0f12169c86110c6455c45f87730f3e1492126c6ab057d06ee0338bc50b4a15b40d18c6f03161c7438a9447231a051618e83a7049a023c0dd8ced0f79019e03382d30ca6051456e83610dbb1dec59941458ca60b4c03385a50ada16ec281821715ba0d844f389e314fa06ac1d986f718061aec1e8812516de07ac03d8bf123661b743f4876117f6130c0a247618e6e46ac79d87151e911b762b588bf23a24d246cc93c68d77278c4f38309048204945b7466d87660492329c2d300ce08146084487946a28cc1848241024a2e621e3c501067a46aa169c0670699041e1c787251c0e05ac1df817310c619b49f44067840a0eec03382d306c215ac24382230ca61d2c37991f91ab6257c4ad8701071a4fa40b98185031a120458a81250f0e2c2435a933f078e242c8e881070ec1194e1b085a50ada27ac59a81db032a1b648cd81730f864fa40bf8715055a194c35d94710dba2ea235dc361233605cc9f487010e2a27ac2d2856d02fe0ab43d083c513da07ac5f98ba90d76239c3fd92b30a491aee380912b22ae07c43b980d30d1208dc15f82bd1b59194e1c689ed13d616942b6871f07ea2fcc0f594712632482418f8480890f15ac1b0856d042e0db43a591f91ab61c041c68ce127d20f840c2818d0dee06ac243891d03ba03fc471864504de20148b7933f0d6a0c1a243c3610ad647e438093e902e633841f0874b1ab60e3439287890efa0f1418487c70ca6036c473890903e61d1499f86bb090d1f1e4e68b67024a))) (q (ReplayFast.packedGroup 6 0x2c1dd857d0b1e1684029930f022603bc35483890e261e2c31b8719055903be1dd800b0afa166c0ec858f076606ac2e088cd116a455c89588b322de1e3c3dc8add03de443499f8ecf02e61c0438586b50d12026498c83070dd2154c290806784e23ad2029c3bb00161e9c01e800d0afa167c0ec858f076606ac46688b511664a7c49a8939045628f48568d6d04162b5c07c84c9095e019c35480ef0f22129498b8ad501da1274029838927b903be26488cd117a21a40069469260a3f2c5568ddf15a5019e01e88cd116600343d3800b077642b456b822b1ada03e451e84c9095e15f40ec83b3116e22fc45a915722564a7c49989370ac61c943c787b915ba3e941b99239221a3b3c184874526861c0c230403d8f4e002c56d400d801a00e401e928115bd00f6006803d119a22d489580390702076c35482b908f900f60068039001649fc581403980160eec0fa822701c22c1493d8adc801b1e9c0068a9d001600e2006c7a715bd002e005876907a2019c1dd80ef001600349b58099007a157439287b109f21aa437686f10d6a193498d88e50e7a1c0464a403d81f600f41dd80ef001600349b583890b521ec427c91d30d161aa464a895312a21d6415a40fb80ce0eec077800d26d6490404c400d80161da41e88067021229a4077800d071e07d400583bb0e260e242ae87250f6203ec34590950d52325401787490e024cc4484890b213622fc289873d02e61934651900e821303bc0fa800b07761ec40fe84bd001a0e3c0ed876907a20e243458fc70e9237b49988909121e44ac40c877703e103ee3d884e103f900360058c7f01f6003453f40fb801631fc00680ef03ea002c1dd87b103fa1384276931f24c63012077c00d01de002c5b08b2901de003407d8575001623ec3d885cd11de13840338b2f097a04241af803d00162d843d880ef00ce0e24345915907124254017861512ca2c3443c865d1cad04262b38a4b16562cb406d83e924661c0464a827e81f703bc005810901f62d8459440fb8212019c04c80ef00161ec45b080fb1541042609e800b01de1ec403380990ed2042454e413d884e019c04c800b0f6204f40a083e906fe456482a414180ce0264077800b154603ee07d91ca827b002c3d883d481f71c040c940ef801648f4077800b0f62019c04c876901f604260c98701192a0f4207dc00b16c2003456940ef80161ec49238067013203bc07d836103261c0464a91cb01e650b47a140fb80162d843d88067013215740068a3d15aa297c06d84cd01f6138456b841108b61b0c8458881110a222c94f886b113221a483b9433187503ee8318fef1ea103be00580670c560e2401e408581524a4a01ed0af001500361a4800b80ce0eec042800d006a0e3c005936b0132503c07d8adc801702140068035001603ec53e400b810a00341c780ef281e157401a81db00ce0f4407d803d06122b744f189e716de395c949800b1cb619340368bfb143a04f45f8403d81f60214006838f01de00d41e8940f0f1e019c1dd8add13c627944f089e7007a0d7c5b78e57252650fc054800b17e22fec50e84cd1f3e40a4117902681f702140068035069903be0338085001a00d41a68c08807b0e3c0ed8dfb216a38441e1819903361c14386885f10c245bc3cb8de922564cc431a80fb007a1d4c07b400d821200340a08b32818f0934429400d818e042400680ef166500369b383b300ce0264084814115ba278453e86bb001905060778109821202143a58725018e05041af816d036e15743858f2b0c9a2c2472b8b14836f019c597416d810a0424063814106be4e8c3d381cc8283019c9768507165d0426042806701324bb4a32814126ce04220a0c35f15324e8c54e4109810a019c04c870b221a23dc8b7933f0d6a240444e87ed0e4a1d2c2ae8f2b0c9a4bb46b883bd071a51940d58ced06be05042d384ed021217648e3853f036d050637b81ab00ce02642ae850f07ce0d7c0a082b7036e15cc27990f882830d7c90e93a301f228e455a920d1565042629181ab028206dc39587310211050629181ab063a023c44b872b021312d415f4085810a05049b98c10810b0eec084816d26d60212084d29b02da050416d855d160a05ec1ae408582820214084416d8282021494d844b152d050604283bb02da08f40a0936b26e629fa0a0c23d05b64dcc0a0423d82da02141dd823d26d64a6c13ec7a714dd08f616d929b28ca186a06bc6ab04fa03ac06b416da6e60b6c385808508f205b40d18a7f289a0874917823d263e0c54589447985b651940428a4526ce1b6211ec575022a00bc11e437592022274426423d93d62d5a0b6c2db28ca1c2c042823d0aea46fc0d18a55289a08740b6931f062b0d7c6c59237168508f604282db148a4cb436c41978f4e304209ec4cd24721fc421e4085a6e604f40428c10827b0214077c7a7048102169b982db027a15740ed870b227205cc1dd8127010a15d403380ef13d627b4a23806d032e0c245b88cf11752395c005864d1f1e4c7a0cbc3bb024e04f404282db01de15d40ed81a313d216e411e931f032e2dc44f689eb00ce002c5d440ef81de09b69d187a7183103be16d813d03b60eec09380850aea068c11e931f09da03ba11ec55d0e1644e40b9867524721f9c40485111132240c28792a103a611e413640ef85b604f41d383bb024e) (q (ReplayFast.packedGroup 6 0xdc46688bd10d22c6a07ac35f039902e60ed88cd116642fc1c781f9033606646f488b5225644b40f8886702fa04ac05c8841061d033e01b800d291e36c2029c5710c42495201bc00b01ea2e9400680cf0542033c01b8053001e002c1dd822901ea03ec0b581b780162e920b5c7130712092472b8fc70dce197436d866127b60b6411c8edc81f700d40058c0c81eb4e8c06740ef9b9e37ca067c00b019e0d7c5b6800f006e014c00680ef019e0d7c00580f5131e264489740f5871e002c1dd82290c5a2db2067c00d006e014c077838f03b61c94007800b07760efc703816b0f96218c0c8852702e61c0445f80f5045249ac23280ce81eb44d47d7857706fe033a077c38f006a1e3c00583bb172a1ee41af9039074e3032029c00f00162cc49d1800b001e25b44b58037001a2c441af8053168e4bb45a680ef225e2cc2077c35f00160eec52882291445014e005800f12da25ac00683bb25d208a40f38b30806f014c94080ef00a600dc006800b152a03d4051800b25262f5a07ac00b152a002c5cb835f145a28a40ed8769077603d45eb86a916ba314c2ae87a7071247cc81690330f962ae438282810f1a400417c903481eb0eec0058b9706be28bc51581db03460f14430912b16ba314c2ae81ef02e644bc93591f320ca3112029c00d0016014c62a91291819014e005800f006e03bc02981db0b7200340d180fb22520ed439794872242358c1ac875d063e09bc13880390b3a1d244ef8c07236e13f49808ba511ee373c33c8f41114a0aec1768c0108b648c49da8bf881df0034007800b169e44a459840cf97de295c5b64053877608a40708a92806f033c94080cf0e26002c5158a2f006e0c245cb8bd71cae09241c4865d0cc2321a01bc0cf001600dc1dd805323e6003c093822903b6002c68d84df02022f5c06d812d18a20e2498f84d71f85033e007800b0776049c114805301c200dc6064053801e002c1dd8127045200345a78d8114822c4201bc00f00160eec0938229001a23a40d1831d22520e9c01b8cad06aa28bc3ad837f149203d201bd27b169e038462a400f801a003c01b80ef00a606dc067805301de233445b88bf0ac60ecc999816d19da248452c835f269208f453040cf80a603bc06781b7a666248409e40cf80161e3c1dd87b900a603bc46688b7117e22d48ab88b322de158c392933314fa296499f8ecf06be1ad4344885d0e89014e117933d119a014c07788b7117e22cc00581cd0e2605b41d9897512f2049c94f85630e4a067c1c481b70bfa03e409180ff16d2094c2fd84c90e021c64257873d0d6a1934807840327b61bac41793dd0ef21dd45b380cf09f618dc06994410a760c4a11ec701036e17ec07f405380a608be1d9813d19da148a029d33d119a03bc45a915712f22dbc4ba80530e964434980870116d615c48d7867316cd03be4b880ef119a22d48ab87a7048223a42e2802f1762067c3a5910d07ae4c043808a690ae2062c637858d07d6011ca2341fd8c9a091a0e0c78d1de100de0078037001904f60cf83b3264614fc1bd8ced02da04f2050c7b9247d00de1d9819f001605b4676803706be070499180a10a7e26cc1bd813d80a604f20e0c00b039a1e9c5b640378f1e002c0fe8037174a02861d98ced0a46028201bc00b0f1e07f499983bb038211441c48a7b006e2db20e0c00b0f1e07f499983bb0f7229ec0e08b6c83fb4ccc1dd897127461e9c3dc8a6b183240620b6c18102830c7c45c413d995e238a029c3b3033e061c0c0860f0d4603fc471854f038a1c42003c1e3000d003e006800f00a64b4c09e933314fe04f40b68140836f067c1d98ced0e2617f41c485c11ada08342cd85a10c622b1438c82ad0c6505b61d98ced02d9050699e813d16e1014e09e93330766233445a9157033e014c1d18d810e5e521c0178d630e9216843ae820d1c2a077408f82f704e20bb401c91b702824cf4534930114f905060c381cd0d4a0db41a390a116ca2dbc5b58d530f8d014e09e800b07761ee40db814100a506de1d98ced027a05b629183b319da02845d44141a67a2dc209ed27b266609f4077c7a7274609b493281cc8033348c608400f801a03bc00583bb01f6246400c800f14f500661dc819f0e5e358c1d1802f0c1a061c6c083d308a23d3c3bc85ea801f360417b82710772067c3978d63074600bc306800f22420c8418f8919290e1d242d08039236e083407c82ed001600bc5d28c0d16da301c1b6830926024bac00c41098d562eca07dc0ef0016303a050c3b3033e0282077c00b24f61e9c5eb406b8e9200e49808ba280a729fc029820f0af5014e4f589ed14fe01ac5b8403d8b5631ba01cc75f0b1a3e042b8818b0d89006653d8c01241a2fe2008d1af21b900361dd800b0032089c008800d010e2a6a00cc01125e6003455f4011801a2afc008801900722334459800d07762a6c01a931b1f52090435a80f928ba114201cc00d157e002c2f3401980160034565401180220034567928100722a6a008c00b077608ac0068acb119a22d4895801123ba2912008c00b077608ac8b1800d159e464c121801125a61b7c0ec838b1f8607c409c8f9c801b1e9c006800b077600f446688b3117a21a40298227153a00d4043838f1bd22b7451e946901f204045568ad7071209249498e5b16b200649ee40538f4e00f400689351272) (ReplayFast.packedGroup 6 0x89c00c800f0ee20384a4b868912be2c2428e83091652292c27b91ce806f00d400080370f4e019c6088ec31665019e01b87a700160eec3dc8035119a22dc45f80010ad60d841d9806b2692279c4f18701024a2dbc1dd800b000206bc2be81d90b1e0ecc46688b522560d841a980990aa6019a035c197006f002c1dd87b9006a01ac000836122ea0e340d794650132233445e8869078a002c1dd87a713da27ac357812516e214745f98c35006e089c0708b34806f06ac2be80370b1e4b84471406b8002233445b88bf116a455c459916f0e4a091c3268de4806b00040d7800b07761e9c01a83df044e30340708b30806b002c1dd87b90f4e00042b58361035e30344ee89df181e519439280350e9647e404c915d16621c041c6857d024a163c5b680670a7e154c8d68805101214440b9916f27aa240c0fe4067a06e06ac1aa860d065e0cb42908047051100de0d281df15dd006638087150e3a1d0491581a90e423872007c00106c215040c88ab12359003638081930131000600c800d1b0200dc4668001001a068c00c83b50e5e0d6413891210642367c06788b522ae0eec228824100d6521a000c00f03b600640678037119a22d48ab912b001a068c39783b522420d646cf832104e207c400080d312f20f2c5b794870e9200e49808b6a8003006400683b522420c840d1800f03b600dc46688b5225607c406980010eaa0f2c2fa867a800300dc007912d02e6233445a912b03b607c4932800106be003400c83bb00ce021c06780b7116e21ac45985630b66521c0d183b50e5e0d641388d9f22420c8401c859d0e9249ac069826f063e4de440088471e8246dc81f82550cf2072c17482bb05da0cc4014815d276a015425e86e707ce3fd4149808509fa1c2c452847717f502165f68bff0cae227a007c0670032033c01b88cd116a455c007800d12b6257c58a81a30e5e0ed48908359063e0c8413782711b9e0f2c59994870e9200e49808b2e80cf00640068d81010a003c00583bb0452019c070839880cf033c0078a4b00ce2c22042c019001a3604007800b077608a404280e10032033c1da80cd16de29f435d835f1f3503361da8389105d02160078019019e003452580671b022c22033d33d006d00660068019006e019c0ed88cd116642fc068838f03f2064406680cf010a37a407c931b0d6a490c13283031eca1d2439288b7117e158c64e864d0e7a1c0478c80a319aa094413282a5193a0a7432e8607058e03d40c0868f017a153c13340f584ca0a9405183b726e215341338734819b0214067803700ce233445980d126361ad41c78de901f20064132800f00160eec11483032186490c07a800d118e076c7b28749116a44ac89681f102e650b489a8db103ae1f342d7854d012214ec18f80cd005103d604280cf00160eec3dc91c281a302140678ba8810b019c0ed800d0032033c01b88cd116e21ac45990bf001e002c1dd80d1006a0e3c6f481f92526395c042806d01461934114816b0f7229f45f88fa502663c0a068c037119a019c005800d001e22dc45f886b019e00640ed856307764a4c72b808500da028c3268bf3045229fc26880e108763044298917f071234bc3a24067819e003c0338b1481730cb490440678032033c01b88cd116e21ac45f8563001e003400583bb01a21c949498e57010a01b4051864d165208a45258acd0e7a13449748b2d087a2cbca1f83e90e162cac9dc8b32803300dc07a80cf01f60d7c006801916ba019c4b9897701722daa033c0cf00ce03ee00c83bb08a200641c4803701ea158c0ed800d16ba1da406788cd117a21a445b88bf116a220c45986a901f651c45b8897312ee2dac1e18f6526364d24116870d0e921d4c3a886b50e02193431a825d11861e343758b67107e12f4887859081f7003c01b88cd116622f443480cf01ea006435481db0ed2002c1dd80fb071e3d9498d822d28d20f0c3a886b50c9a195c14c86eb03ce021c27b8157138a271c0e041e78452247c48d898481f700340078037119a22cc06780f5217e158c00c81db116e22fc45a912b001627ac4f681e701f6480c48280f9071a46a438986a907124f741738255057a0ac44fd860681f727b44f583890a6a20ac3a287010cae18c42fd8bf31c2a03ea0f3c3bb0452288c53f40f58032033c00783bb161211441c4835f019e00dc46688b7117e158c007800d0016034439293490e8a256c4af87010cae18c42fd8b291c2a03d407dcc3509ee029407740f5877608a45118a4a8033033c07a801906be03ec01a8b6e81f7033c00c806786be2dc200cc00f00160eec01b87b9001a03d42b18fbd0452388c0d180cf016e233445e8869116e22fc89683bf02e60e341c7947124d62fcc32b87450a4a4134390870100320d640338bba81eb033c0078b0906be003c067800b07761ee401b88cd116e22fc45a9157116645bc2b180d10e4a1d140fe8b3281a3003c59a80cfa74603d40ed800d034603ec1c6831d06aa33b465688e9006e233445a912b001e002c1dd912d03e2033c0b980d304520a440a68097053a1ef401486390586167406840f58f4e03d400681a301f60e3418e83550e4249ec3d38037119a22dc45f85630e8a1d04326870103ce0dfc928907d0d4210aa0f3c1e7006e233445a9157116645bc00583bb0f72091c12041e7801e2c9207dd3a30f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x121475e8eb71d8a3a84763868d051a0a1c0018eba8633304c94981eb16e90c565ee8f2f0e9629c406d86d112123f541c683150dee2f7a18ac74b01b61b444848fd5071a239c2b587250986138c4108a8f00f62d8a189c7b7061b0004184c0bb15a1065e3a58099032e0b1c98084f302f624045718ae1113a1962140c7b105c906a63d887b700020b920a0c0a100021eac3db87b114ca0c3c0d48c3915da0a6c04c87370f0215b457685a7078e30740f58b7f0e3e280c1c580e5028106a618780a10f621eac3db8a6509da000417281970e6e1e041e3856d0e3e169c1c58ad117b607ac07289bf16c605066ea826b00524a440a040e588d6039431d41978e9602642ae870b058e4c040db89010c9a227428783e708ae0a040bd8ae126f62aba050c0010f561edc3d88197014206a461c8b41184a076c9b58a8924c648e461688090a22226448183091866062c18d803306fa4ada184c70b28be518c1f393d9183906a605081a90aea0c5a0d4c3130aea27fc59f8c2303b64dac5439263247230ac40484e10d9a511c44c81730316061c0c08c310462156c60d40a18142064e01980ef86fa2f9a050c2e5032606a405d856d0b4a2a7c2b5896312c20e2c9498b0b06c607ac59b84f325c243040508223030a30d407741a985ca064c05d85a507162b444e189bf0ad60c2427992e12182088c9498c35035202840c280ee83271d2c04c84fd03de4c0454f8ae311ee076c294819309c22b920cbc0010f561edc3d881970aea0c5461c8b41061a0c5c619430d83b61574385830d22710c563d887b70f5600040cb8575062a0c5e0c59446862b065c17283138aea02ec5f082c7061b05cca2342e581762f920cbc19705ca30e414d809917ce15b42d383c7183a07ac9d18b7e85cb065c27681ef013243041118313061a15b427685a7078e2cdc0f58b0b07161aac075824902ba0b941768dd48627065c0f7809909da430411183c7061a0c22187c4ed0ff21b5c16c430d9f6e042c01783a70ada1c7c39b8ced063a1e8a184c1950e4a0e2c5ed8ed925262d8a0f7d153167e076c0bd819517ca07bc4048fb324b9065e276893b127a064c2b690c10e6e1c7c1118ad1063a1f020c9caed15d61d2c04c819315a215740db93010c9a240444e93a30a1e2abc1f38457050103360438197166e2cf459c874b01990be6075863a85b73f5c7d1813b1d9103360669300858f15743858578827304cc09c8e9e826f04dc78842b794b628fc0f58a80856b2c6454342a5842615d49b242a18bb2154446e4293852612e2140c65705020d8c570429b8e16172a149c4b70a7a162c2ec4281982e30749768c1a84ff15740db427d86fa29c2136c1950aca480a12ec25d20ae3be42189050825709b4095827c84db09b4789427d9ec604b480d426d9e6a04cc7a2412b827204ac7b44135826a3b8479a81372035000e186883f1076431c86b8002845f08bc80e900d05363b8211ec12f1dc208f480d42678b1a440212fc58f1361097612e905308663bda12ec42d085e3bea11ec1311ec504d609a823c84a3357c59d4135827604d47a2424d86b6091e39582ac825f04bc77c81331d5d090e8438356807f084c01f423d9d4a04e418c422f845e3bec14a9030845f0a6414b8eea845b109c204412f827604bc7b4414f80be053a001ce63000641a20a7c14f015d082e313935683fb010485b403f833e00fa0f3cf41022e1b3446c858b0a7a4b020f0ca3f15c201fc55740d588b605aa040c08116520354525408183c251c46a0838f01022b7a0f0c06715a1072e5fe838f17b9070619d8339131506de392874b22d106a60008684834b021c5934197810e2cfa0c9c70b15cd063e5f0870b17c905ae2dc88a31026223c12f416980022f9a0a5c7c30ada169484f40fb80022c9a07ac4f9036103463988400819f4f4c9e440cd8ed6196205bc1fb097502863a593e906361c0473888fc810b086c7dd406b8f6e1d0a033c06714b60204540406780fa01ec5b9403782f6063a01ac7b7243d003e3958329112d003626e83f11d39002e1d9819f22f61afa000c001035e003c1b08035006e45d49d4912d071a02640b985ad00161d5438d879a801700040078195006e233445b91d11e0a0d8445e8869078a076c45a912b03e204d41dd800b035e07d411380871d8600345374037806e1cbc01a87550002003c0ca81db06c21b3c892403780160004007819503b600341b09125071e2f5a01ac00f001600040d783bb03ea3282007c0352502002c00081af0776003c1138361001a00d493d838b1f5d00d601a800f001a0eec22893a3162900d60058001035e0eec007822706c20c5a007c001035e002c1dd83df001e233445b88bf0776002c000800d006a11441dd81af0afa07841d981ab1cb21a049918ced04561c84291820b1bca093c2f240358776002c00081af1cb200341b080a0801f0eec0058001035e396400740198e62052a007c1b7001b003c1c4800b000206bc1dd800d044e0d847d7400d801e00040d7800b07761aa42be85a1071218c443d800c801f002c00081af077600dc1ef8227076a1b2c0b4927b001e00d446688b723a2279c5998125010e065473a400f806e00d446688bd10d222dc45f88b522ae00042b58361035e002c1dd9465078a45d404c838d0d96521c1ef927b02d216343a4875d0ebe) (q (ReplayFast.packedGroup 6 0x63c91541979ca600cc0c988cd116e474445990bf06fa2b445938a71032a4cbc6ab80f926b62d8a0c9ce530006052e019837d17c5051603e861923d502ee0c580ba800b07d4002403d8e021c2c01e40fb82e6062c35e915500e100f601e807081b301f406c40f5831a037e2b7866281b313440d940cf98422332066c56f0c7902ee2d583fe8157306c543824515d502360d18187013e074a01fc3e9097e3f42001d373000500ee0d88070800702ac001803b06ee0e0c5d4403b800600040c940038076000c01f8221076201c405d80fb007f00ec0468003007e03342e6800301ea0262066c74b0002142c2ae82c70e164c040db817b245a2404326889d0a1e0f9c067821d032e4fbc06640cf871a0004571865915c215cc27a8ad123c2113201fc03b0002000c01f80f5186100fe01d80030002173457583f303dd00ee01f80cf070629bc04680cf070603cc1bb803f01b229a4a16803a81b300fc067838301b20b1c0b9817b1a4228ea06cc0fb019f000401f808d00062a245418a87019e29a400181b1097a16942b6874b0e4a023454184e109e62a14189845b0822159c9a886b501b20adc52d8c6f0cae1c0479540d9800606c427985a50ada023406f92fb0e020cf479587c30c9a515a067c001150e1d2c492892309fa142c16393010e160ad40bd88f712020e3451f916f113a29e499f946306321ad454081db09b614a4542403f807e033c093808d06ee0e0c0798b9f01b600ee39d85a5011a0704001856d0362142c79c8f431e6603647aa833d0e3a1f0c78d913f00761ebc0da8ea881b306c4380873919c24fa45e08f52819f0234093800301b200fc1c180f300e2051410f814b01b60f0421380ce82972f1c10f814a81b300fc1bb838301b22ea20a2c03f01f70e0c1e840d9807e01c406c803f07760e0c1e8874b0e161dbc480889d0cb221cc1e040d9807e0e1404683db007e02341bb8bfb05362b5205dc70b237648b201fc001007e064a05cc1c51dc500fe06c80bb000603ec04680bb000202e45ee80db0716049c5f292b7007e0d34593403f8006023401f8213054a510479840fb811a06c42ba84f30316206ca2340bb80020c2405d80d98712035e00080328177049c00180bb0446508c04c80d904f902ee05c838b0002000c05d8be501b216942b689bf13862f6c0f5866d16c502ee5f2939101b102e600080ba811b000c04685750e850236001808d01724f94110830c8173035c001808d09de06c404c800106fe000c9f28221042e03ec0a281a900da0d8c05c40d781ae023427780030362036614d809881af000c04693e50442085c06c84ef0362026413e853f20fe0a0406b430f800230aa17cc001167d035e1c5907921b6035a140c0030c8d09f600081ef1871091661583ef167d02860d580a0828b076c0ca8346811b02348f8806b0ada134a046c08d01570e24857408d811a000ca4187432322088a046c08d000213b45f2800303620be2046c00321c6088c3a183a920910196961933680c301946eb40038002000a00ec77f0289000e3db82810f6e02ec3d587b717ce000c3db808d0f5609143b4838b05f23cbc00e80610e7616942b6918d0a064adc2dd872503562f7413e87931faa1ad41c680aa84fb1edc48486d101b609f2055c2d906a20d5467680630c921cac05580ad108e4c42030c5a5038215b4001918d09e61b9c1ae401d8f561edc95b84ed061e1aac5f380030b4a15b48c683c7015a018403290ab0e42018c00e87370e761cac39883510c0e0e34234879509361e0c48442f9a56e02649808901113a42f456842458f561edc4e991bf256e065c4fb89f91135065e109857506ea4c02046c7ab0f6e02ec04687b7164d02361ab856b035e1edc1a4800300da076c0ca8087249a42742e985cf029a02640b9829d048a023477180a700662dfc1be8363256e06fc3e8831a811b000c3db8a03231a1cec239819703d62dfc01982f901ca167c8438171011909161ab800300da06bc0ed924d013215ac0ca909d02e64fa4380871506921edc04385d30b9e05fc3b4814d053a13e4392874b20ea4434795838d11ee19348b7933f0d6a1bac1b6824506090db6355838b19da180a1abc3490ed21edc0018357153e2d04052944d043a1ccc066435786921edc9b5830886931edc3b48003069206bc1118357168207bc04c856d0b4a4634860885309e61b9c0e0835d9cce02ca1abc56b035e01b40ed8195249a427404c81730ada169486087c302fe214c89f43498f6e0d5c1a480fa86af1edc05d87b70ed20e2c95b8be703b61edc001834d0ada169439d918d15a226fc4e18a7118de1c0491692a3071a036c1a8812517ba0f1c23a434d83b60d5c1a692a314e2036c5ee435783b616e41a6876f25462f8448080d309fa18ec22c88a6869b1da40c743498f6e02ea1a3c55f06a605ec8cc432f800229c218cc00114990c560008b3686270004540414b829601c485982c6829715d42d2818b02fe052a05cc8eb071a02e45b14197832e4c7a05cc0b919a90aa60ed8b26851b103c2554287a6ce2cfa0d4c19503b646720cbc3c718390506197920881430ecc991400d87f60032001c0010f561edc0c980a1054a00043db80bb06261ec43db87ab000205040d4819701423cbc1c58315097a13cc2ea86df0dce16940e0856d06320aa415b806701b6) (ReplayFast.packedGroup 6 0xc366648c14852f13dc343425b875640fa05ac5c11ba603fc471820d0b3602d2127c25b05d107b681782972035078e06782110619033e0f180cf049e0004568833b0b8607b406086310af90cee00087010e3601e45f0424f83da033c0fa85c30002093c2b28519116622dc8b788bf137a27044e189bf17ca0f7c1d98be7214e4cfc1c8885b024a2d8c28e836317b64d24840821517bd093e067800115a1078e0f180cf0b8615f20bbc4ff07d2132c7278413082a05dc24187050e1a11720f6c0010066033e06783a1049e0a94676866c819f030493e824f019e0cec3d381ec86774eac19e41ed874206ac28c88b3116a22dc94f912b23a20d040f681d90b02083407c8123180613242568b6f0a66355a0f6c2a5074233b40d580d10672211c18680c10676095417480d303da4afc0b980710e3a0b2219dc2a5108e181c15682bd06750d065dc8a7c867b033c56e433b81820b8c173830504a6034c0ff80ff03da05cc97843398642150a127c0cf273a090210ac7090e06185a067d3ab019d074e06086d7279a0ab2067ce5307420a9406788cd116a22dc441909b217a01c40e9821514fe27ac23f91d1117e0d8c4688d57278e2fcc4158173210215bc2808701180a147c3648bfc842b0a9446688b5213642f403881d3074233b446688b7117e22cc8b78565054a1c9499f86b5042a48245479319063e047c08c80ff2522093c164421583ea00048538391119a22cc8b7933f0e4a1d2c0d5885910de233445e87ef116e22fc45a91572256159432a87710e121c0c33582150672133c06d8669100e2a3403e847086731c2442b88c10d25085652c891b123e0d8c46186350e89033e56f83a1214e07d40008bb903560e4451e88590e4a1d2c46688b322de1e4c4998937019e48ac308866b0e06230c35c8ad70ffe048c56a820d03b23c9a0e9c21507424d1c0e993f286631c740c682c8865b1c040b982c8817315c405c431b8006378a18cc0c108550c4e060914e8327000c0c9430d8182485a0fec14703f90c26060918485ff000c31542fd80061a2a172c0c106890b26060834a856f03041a142b581820d02105c49304150a96302852285370304651429181824a52140cd9f0c1908fe06083ec840f14142c341f188a61e1a0eec0c10bc5011e0238d148383011c6df41a981820b220d2c04726d1064e4a28404829703042014145831608fa07fc123005e03fa07bc64d0c95030600080c0811b15dc04640c1808e0e1406040ef89fa05ec41688a1085206e2023c001008e03bc1be824081df011c5f2804707060902023c04702960e0c1bb804700062e9206cc00113f9011e0008193008e03bc0198193008e0ddc5d440d780022d02023c04706fa0ddc06b4047800203643a580470326000c07b81db22f20e340a289bf13860e2c0928b630f7206dc14080cf245629c43448701031e021c2b8818b1776055c8d78290828b076c3a5838303462334915870b116a00f4038912b0eae07c410d942c81ef2c541c18b2681b300040d480d9008e064c07b8b2715a229c40ca85652406076c95280f902023c9c0e58b5917bd03de1c18a61162a2afc0ed81950aca3c9c9018b9f01f204045ac8ba081b306a4023800301b2089c0d240d98e960e0c58a8abf1332265c85388cd019e48ac3818709032a0e3445988b50bd207748b7912b17424cfc35e810502061ae4335817502f203da023c0010352011c000819301de2ea2023c001035205143a5804701b2423c15240d9808e1c940a2874b15a20704900838d119a48ac45a88b7225621ac8e8870115a229c4001822b22f606ac10386450ade03645ed41c1808e270c4df819300061ee43a5838b0a32429c06788b3071a1a248b7933f0d6a1bb427b8bdb0a3a04945b14047828a011c10881c0808f0e0c0a2874b03ea0e7467685230536159428c8655116622d445b916f2256455c45f8ecf0c2226644cb8725214e1c0c99f8047072219ac0e6885906c6230c328874485370e0c55f4145828a06a61be8377006505160d4874b05360514152c1b714e10a6e9db8070835306a45d8874b0006026431f828883531d2c5dc81a8828b000c1158ad1138226f45f0838b14e201e40bd85190e0e201c45988b5116e2f7494f912b2136455c8e886ab06a607cc4168ecf03b2034c1f3849909ae13a45ef8bdb028a506c2304291a86e1bc2144c70b0ca90a061448339065a0a420eec6cd0a2e3d020a5c0030002052a0a0c0011871011e0d5839d264648240a08a8f0a7e0c7c19686450a3e335402381dc84fb086c97440ef870603ba122c2fd16e106de2b186550e0206dc0c7422197622a220f7c55918ad074e2c7854105fd07060cf8756836f062c2b88bbb235e0f9c3348bdc832f13dc70641938002065c0c98e5305c9065e0008196836b140c2b8818b01be40fa0cbce53032e000c019843517c5065e7298033086a2f940cb83a3005e0ee44cf85631ca600cc21a85c9116a44ac4419157065e2f7c0da8be118924c020dace53137e06cc380833b0e3a1dcc3b786890b061d240f8923b01a612c491041b3831615c45dd91af07ce4ac45ee41979ca6000c1ef41938002065c0c98e5300660df439781a3290e0ed41aa858d0e920cc463781a8832f394c0198003032e00141be8b26832f394c00182290326065c729803306fa521c97487490353))) (q (ReplayFast.packedGroup 6 0x233445b88bf0ac616ac63787010a021c540fd8b9d17e61aac39290a70e7a0e34156864d024a1bac23a814f060d022e079818b0b5615c428d83e70a0231bc38a87010176001c0608b29119a134445b8f910c9a195c5848b1504921aac17482e3091e0ac4375406f807a00ae2e18007024e0894015403d80de00f407d8a7c807b158c0bb85c9116e22fc45a9157116645bc079806f208206cc2b885ab017600f40c585010a3629cc1f3891d0ac6511c102806d14fe022c392874b267e29dc39e876d0d6a135c99541b381e6086c2b18b1d0b9105de079806f000e09f4525416d83460e7c82080bb02d903ee10d92e901e501be0798007119a22cc45b90bf23a206cc0bb8a7d16664a94997838d01f206548b785631ca6304407d872517e214747db8b6f18064c6491186b500dd05de0d98007036e4a941c685c301821424952838d19da030446688b3217e4cbc07c8195116e47442b180f30b560a7407d8e53079e06e428e81d502ee2dc20eac4f1119a22cc8b7933f0d6a0c1c98c8271039a03ac355907902ba112437541b989e242fc99780f9032a45bc2b185b317e61c9499f8fb70d6a2fac98c84a909462d9445083631c1906de0038a4b000e25644ae88cd116645bc0008e53166a1d2c853933f1f6e0e44596885b042a48aa0d9cadd147a13c40038a9d03b624d449c88cd116e21ac45a88b322de158c0798e5315be1d2c99f8fb70d6a2b5c252818715a6131455f86ab20f24be437541878a0230d40c281d5088611ac34e4177824a4c6484886d70d82038c16540fb8ade14041fa91ab09d605cc07d416d867203f60688e9281f706e419b806d264103ce8f1800880a30ba417382551db9006e00d8050813f1b3426e90a1013e08c2004c0f3001201e60608367072e23a40d18601195a0c2419c82c30921017606080fc809b061c129816c801303cc07d800913ce01c42ac85c9116a426c03c80c1116e22fc0d18e530736034419c8c11079e1c9412088470366279c0928b6f03460ce40688047063e05f40d282c900ba09ec38082ef05da1cf40f88657011a2fc2004c071001215642e480f3116a426c03c80c1116e21ac45f81a31ca60e6c06883cf079a0ce40bb8bcb0e1606740b98047063e0134423817d00ba069415d93b716e209ec13782ef00521bac04684bd1f262fca026c5590b9222d402689ec836705cc0c0879d26de05f642380c104aa094c156860703e20af414782e704de489a0bbc5590b9222d40268ba882db030416490c505c503ee0038b33018201c400393b71a262cd2079c0c10012170c0038127044a3972004c009251605dc004816d01e603041ca81a306720f3c3d980fb17a905de038800902da03040038a55276e4a24529416d80120ebc1e4405d8182017209ec0c105ad010e0228043059103ce00385c3019f08949294079847608d40ee40099ca601c403c906d116a002453f804d23c629f2026d157198d002683680c123c60024608849f0e4a22dc8e888b5213644ac45990bf03b615642d98add009a065499792bf0372033c07c80d300da4a3c5f84009a0da22dc45f88b322de42fc06081db0ab203cc10d83cd071a07e40048535211a1c2c5e58bf30e7a05cc32b824481e741b445a909b271a1d2c85e8ade80f3001c525800700f2394c59a4079800e478c599855901821c2c3928079153a086c97e83cc81df03047e340cf832a03ba015c0c11cb9001e01580cf16ba001c894800103c600ac0678b5d000e03cc1d18bde81e7078c000802b019e2d7400380f3119a22dc43588bf116a220c26481b30e0205b2079c0f304b500ae09e92d3027a00040f1802b12e22f9a09ec13d019e44a4003c02b03c600045018006827b00ac0f180cf00022f9c1d181e3000204f453888cd116e21ac45f818f00562f9c0678bdf099205b64e189bf02da36045ed8f9316c504f60f1800100562f9c48c80ce81e726fc14b8a708057078c00080f30056420c01940f380561e3c00383ad01822bc2015c1e3000200ac4df89c302da033a015c1e3000226fc3c781b7019e2d7401581e300022f6c26888cd116e21ac45a909b1106049c4e089bd17c204f43ff8bdd11b6036c72784ff07d22d8c380817302fa0c4c0bb82c901e650cc8c38f3c827b078c00080cf005623344e188b710d62f6c5ef91fb027a2d8a015c1e3000226fc3c782f712e2001e0f781e3000200ac5f38221024e170c3dc800683df078c000802b18722f9c0678c33179605cc0cf83a9063a070619c8046805708842e181e30f7200ac0db8127000f033c2e2802f03c6067c474800703f605b406085c300020c3427d905c836f08840f180cf00022f9495b81b680570884067833d0b8a00bc0b680cf0b8a00bc0f1819f000207bc2e488b710d600ac60d8c2b23f62df447481c1000d00ae0f180cf0b8a4abc07c812700020c340f785c911664a7c015874b051100ae0008c2700563df460b433d83c600045f2818f256e48aa110c0cf044215c40f1819f00020bdc95783ad0b8a2ec407c802f150a233433388b3253e23a4003871f15060b7c54080330f76224a110c1e3019e000411081e3019e000417b8bb1150e4edc53442f783c6033c999832e844308845f341bda5ca25540de416d811a05b40cf83b30c1e03fc471854f01261c4212dc5710a06067c2e0872f04b60bda19dc0c1094d) (q (ReplayFast.packedGroup 6 0x2db41b193e100e20d8c392800f073633b403b815b13be2cc40ca8ed917de13dc04d8c35030e30045fc816f0e0203d40428185252205146e782bb03e219e4045408581ea0e6c676800f05ca033418f808482df076c2b59349244a239485f8529265e128c706416d82b601348e480cf181d0216045814503e10136007807723c600ac0ad80850099033e1cd8ced001e0de42a38fbb092e4fdc7a08327065200bc0b682ad0dae033c9ff864f130105b69fb83291d361a7c981415b8a5e003a0a7c17326f90216042800e8027004c013816f0485051608b842482873f544879229166104660dd82fe801f478c00740fd8dfa4822079c70b039d00f6a31832d09fd003e007803d000603cc2b685a50492046439681b100d603f406186e306d104663db803c81e7003c01e824900060e6c9048e5d2576335410f80f281fb06c42d2856d0492000c035921f01861b8c63d4095a1b6125416e845e80df025420e403d807a003c06080150056277c03740fb84920e346a492bb024a1b9c36d82d881e7221c11f403d872e03040078d4915e200f2044c09123dd01be1cd8124807b4fdc0a19015064a09a437286d705b2211a011c2c902de0ada007c39b0046003c3d3802b16d9008e001928c801f0304295802303c600f40078c0c807b008c1d082a5002a078c8fb82110356003c0688339108e014401e8363205601c453d807b1dd602cc89881fd27fa03cc106403d83c62b6a011c03d0f4e303401e91c90f4e29ec8fb822503460e6c19c8ced01a2303c59889df0b6e1c943a581db108e01440118571031601bc07d9447050a1c7405b82ad08ea1d1c1834023873633b40d180d113be0ce4423805100e21c2c011826f01fa05f48d28bf9049e0224046887711b62fba07ec181063e011a011cced06a20c7c0be827b0c9a06940b981ce801f487408f8119054a0e6c0d580d119da003c9fb83270572211c0148c9300960b8a00ac023002a08d411c911901e21aac17140f38b3e3cea06fc8131212190a067c1110902373c12b93b2813f062c14d8571063a4e943009447056a05fc0d48c66807b00f4079802b03160a6c2b880c1072e2edc15c915b0f760ebc1928c6f0a36074c4248335060a1aaca0f82e0809b03041cb8367176e3eec24b82b922b608947a08325005e074c19140438aca0654401851880230ccc008851e807b00ac00385c3019e03cc1ca831d06a2030401cc30915e20c7465682c3058a09c41668290805703cc01c802b007a279c07d82408073001c0158b3315ba065407988cd254a17a445b80f9117e47441c680c11ca60f3c608872500724824848931906421b6c71582b0807306542b189e313ce2dbc1b1851d0dfe1d043a281bf17e205cc380864d00da037c06682e505920a0c12c8321063e09c40be402b8056001c01e8b1512be03cc07d80c1000e2c547298b35214e0e341e685c300022a7411290a7071a2334459916f267e1c9445b88bf0ac6257c4ad895912ba04941c88b0910b60d8c28e87411652085404d8b2c805700ac01e804d01e600e4974821b031615c4a2381a3053603041cd8563119a22dc45f8043033a03ec00f8027002e00bc04f80ae8087233445e87ef116e21ac45f88b322de01b4530942d1752133c39f813f267e2e8407c86b515560c1c98c8b9d08ea07347c98701008503ee0d1839b06720344974821b03160a6c060806f108e1c741568607057a0b8c11b830504a65072026c0f300724ba410d81a303160a6c4e88bfd119a2e7c3a590a7116622d41c6916f22ae0ce4068933f108e1ad4037871d0c0e0af411b8305009a5072037c1a301a2062c14d812506720514164831f02f900e6974821b073e09cc0d1833903160a6c2b885bf0a06192401c8515288e1cbc8af8f8101fa3604369871d019a06d4057402b9ca600ac1cd8ced119a22cc06081db01e6001c2e18001079a089403786b301f63d0421c811702b6162c2ce846f08da14f42108a6725221b1207dc8cd116a22cc94f90bf029e1c7407d8abf15ae0954260845b074a0adc19880f9063e07c207dc71d0d6633b40ed932f01f24c64182830701f60aec137825525220b220a7c6b319da233445a88b3253e42fc0b68abf15ae130422d83a501f20c1418382bd057609c4137814e82db1acc67681db265e03e498c8305060e09c413780fb057a0aec0a7c60706420a4207dc5b317422ea40e684c108b61d2c28e83631146065c5ce406f8d6a1b34045860900de476c3cb8ade81171b3401786c10d8e03041e786d719da0ab438a8339064206b40d382e5056e482418c82911b9e449c67e406fa2de01bc99f8c0480df4a7c26093550b6a0f7420b874b0e9a1d3c4f489f3072500ae01e8bfd139e272c56a90a70aca065428c8725071a480c45988b701f245bc45f933f0d6a00ac53a931916ce14741b18be90e82388404d87090e0605e40ba858917e900f6079803d0b5601bc2b88c6f0316146c380850107ce022c5f888cd09a222dc7c888bf0cae2dbc2b1818b053616ac637816d18221c941cd8a8e811700f403780f3119a22dc43588bf116a455c459916f0116076c2b185710b5631bc380818b0a360f9c0d784730002511c03680fb09a23e4c21b8f910a6245fc3a08365109e214442a88c107261d2c99f860b0ed903ee03780f3031615c4a2380bb007a049c820829b040a) (ReplayFast.packedGroup 6 0x71c2ee401783c606da009c0010d9a138400b84b70b3e46f427086cd002e090c3db801300f22c9a009c6cd002e138412187b10f6e004c03c8be480271b3400b8b8709c212dc14982430f621edc00984b9084214f46ba804f0d9a005c27082430f6e176c03c8be6809f076c2dc84590b161d2c015838d0e4a01e498c8b63009e13f45f080b923a9013e5ed86570ace22942c288e511a21cf456880b9031d00ae392874b0b723f5483a940b1211004e366801709c20a4c12187b700260874000802b00f22b42015c5db0d9a005c5c384e1097214f425b858b0526090c3d887b70026085c10e815d1aea013c00084a106c600ac11f80d705f207ac9f08098809f00040f7807e8057034c2b582a70132053c338401389c21b3400b82430f6e1ec414984b708de167c2c584b908422e1c6ba85db0472004c02780650002296c5b98b7500b6159c410807d155e084c9b8802b161605cc2a58b7903b650f2032c35f047246f4111807726e200ac0b9906700ca2a245438a690e4a195c079404f80261384366801704861edc3d884b70b3e2e1c6ba85db000600048de8077009e01fe03c8b6280ef01e45ed404f80ee4c7c59c8c230e96195c2b3892f071a013c0e5407780ee01e4538407780fe1512027c31d08f500ae2a89371005608ea009c4e10d9a005c25b846f097210842a7853d047201dc132944700263354027802880cb0194410812d02723ab203bc4e10d9a005c12187b7052612dc2cf91bd04450196094813680b72dcc2668b74802f08e400b82f10249005e03c80fb002e048c17682f1022e0484366823900b6019411184e1036a062403b816d064216c4150835a80ef138420f90990c96162c37093ce80cb13840da818900c9016e27080030b7608e437686eb036e1ec40408575034601dc02d80c880cb068c1ac405b8c3e016c03281891ac901de0d193fb00ee417a064d3e90349020607d8223000606dc78484e10dda1ec437580fb0192176c8608d6920ce507c9ec93bb048a09240408a5d1f923ddc2868fcc84933ae475e82771d6d091652c82db0002152a00bc4e10d9a032406782ed05e2048411c818903ba005c06c831f06b5033e31480ce848712e425b853d273d04e613c813880cb187c145406180c20194056406180be0182098c6fd0ecd04b6099812d1d4504a60988128826f3b2c09d813684830bec126423f9676026c59b423b830600a20dec45b1f421a240de417182e200a2094c2791d9604a479b423780022f8a118c0c10f15033e31186ea812b0cfc19a88b8802308d406780111171002604a800884574fdc0044015802a00220d3c1a70011089619d800880bb017400440e581ca0022110c631001104260848008843f115400440c381860022063c0c7001105f60be8008843717ec00441938326002210ac4450011084631d8008824b0494004414b82960022018c031001105b60b68008840b41e4004407580ea00220fec70f001107e680a800883e30bf400441efa52600220f4c1f10011078e125800883bb094c00441d7859e0022076c0ed00110756168800883a70af400441cf858200220e6c2bb001106fe124800883771a6c00441b98d5600220dbc2e9001106d635280088367095400441ad85c20022073c0e7001106a6358800881d703ac004400f801e0022028c7a70011003e0078050823b003c08e41a7801e469202ec00f00b90036007800c833b003c12140b7801e02da005c00f0015065e00786b68313003c1694187801e1e0200ec00f003905fe007861c82fb003c2e84179801e0a020bbc00f11350496007812482eb003c25a416f801e22320b6c00f108d03a600780e882b7003ca1a4145801e411a0a1c00f209503d60078dac81b3003c84340cf801e4a4205ec00f0c0d00a60078028810b0f6441f407985720022017c6a90011009e88c8008804b0b8c004401f8b1a502200bc00f04724ec2007c3e3005e10e40608017004a01e406c802f07ca009c1f1801f010a003c05e8c1f26a5003e0428017004a01e43e680f1005e0364a1885ad0b7a0f940078d8f0c4a1b34152845303d208a417880cf0eea3f1a067c0d900f216b41f09385105e1222042c017004a01e43e680f100121aa40664079800201e407d89c280f300bc88980fb00f200bc3dc80f50b8a01e407d82cd019e005c012808501e208a4798800101b627d207ac07901f60b34042802f07ca08ac6c780010911036603c80f5005e0f9407d80d9010a000450089f913ea1c2c7278d8f13e1036606c80fb801e002207ac00100f2005c2fa91e301b227e44668563116a270c84d831d0b8e077203cc02f09c201e2067c001124903361738008810b00bc26b80798d9a0b62019c4690cee1252004c08500f200040198009174901e60008033072a0c2406092ff063a0bbc5789253195a0b14161827105da114c1488873273601e204fc30905de4bfa045c0c11f850216000803300e3000c2954039800225ea004d1e30012003c120402b8ae201c2004c02b0ed20022015c0390ed200aa01cc0c1010a0e5401c92fe810b078c3b485c3005603040078395013e1422008c335002101de2a7835880e30624a2d404d97a2075a007c04d23c6056c00780cf1819003e0078077009a03040ad80cf073633b4a21816d15b6050c07d800f02b6013406780c10736510c0b68adb0e96)))) (q (q (ReplayFast.packedGroup 6 0x4dcc2d38119152e48d40a0401d800200440d7800926e6169c00180fb1512064c10281fd042e035c0ca81bf16fe0d8c90d80990ada0fd40f58c1c802300740008010803b00249b985a709da046400187b70bee0b5401d8a4514861c2c92b922c80230024008944d002f014419740118012000c51f821515a100262768011218204649b98009003a2994000801715ce2bac3858aed0e4a1d2c2738ae110a6155c29f8f2b0cae028455740178002004427384ed218204649b98009003a299404c801700fe454c60e4017a18202642738127000601f47e18ebf098e00d4187915318590046004801d14ca005c0188127000613b4008823d015a015c031804704ea012409581d7037211cc02e80611ebe3d7402d8f6a80c304cc82c8ff9200a1f1440e882721ea235c2f0945480bb015c03181b908e6000c7f3901f1ffa016e3e2881d104e43d446b85e104c5011e0938046809306e400b801100120074532812709da000c01281bf008f02cc023812f1dc100c60dc8224802f00240dc822520fe004400b86db0766007e35681e8802f00240dc822501ca049c0018015028a004427682bf002e097c06682f30419005e0dc82bf0012299400b822501ca049c0018015028a15cc00884ed0b7646f41d9859b03be016c05a83f7048d005e07281b9002215cc004812709da000c332806f002a005c01483b30d590046004812709da000c1008203037203940088015002e007c2b9866500de103401482fb05ea00c4147832b0481007e0048127000606e40088015040607fc10084ed040e007c2e986ed05ea06fc012401f8012299409380030372005c7688743003e0bec2a4401f8012047c3ff8a65024e000c0dc80171da213b42dd86eb003e197406e401781da005a00fc1b909da1bac33081270006005400f802503a605ba00fc29f0602075c09a4011801206e40ff81270b4e13b400185bb002a00442eb907f0dda0abc37885390cfe0bd4185805c8023049c0048003002a13b400e8a650372012403280ed01ca080c0ff82010b76174c00f80470ffe047c07f8207104201c40308737028600441458715004a0ac415f40718012007403884c700022dca038c01d00022dda030c009023200745328061098e0004038809880c3002408c801d14ca01fc000809900c22b82038c30f15ca01861b1902a803f174c0938009000600542768a650372012403280ed040607fc100801f0012169c27685bb040e05e42d1854f0916113a00fc127001207fc1018003002a01940be81b909da16743d4801f0232049c00481ff04064dcc00e8a650092000c00a80610be2166410085bb02ca01e42ff86830cfa3fcc084843f051e0d3c0388eeb1dc23bd477e83bd031d01c60018071011e402c80490212046165487e82b2811f04ec14a905b19ee152a038c00300e101e60dc84ed003e0464093800903fe080c9b98a650092000c00a80610be2166410085bb0ece04c437d843f04820afa038d00d02760c6a030c1b909da01843b1801f0eca03d41fb82ad057d0186072800306e20dbc09e81cf00c10126783804880c30c94030406580e206e4276800900ca077411a821108d2099c00180cd05ea03fc08480951e3203d2038c00900ca06cc1088597037213b424c8201000616ec86d856d051614dc06640658372000c0db406189da15cc07a83f8808f049c0008064803b08648f84009803a049c0098b07000603ec0dc8061004a005402385a708ce084407684ed0012140c0dc907b0c5e15d42dd84d516b21b342a8811d018e060c14582a326e1018627681270b4e013a023c7b70d9a088c6b4403588ce169c030401d81f600d40008079024e4dcc038808f003a02048b58aec803b04649b981db00020074619855d034605a41d3831d1e3a4bbc023401da6e6068c0fd8001017600745f3408f80024dcc380870b18664c940404071806a01c408081db00f2000409385a709da04643a58725011e1c043858081013e06e405584c70ace05542bf852d0d6a05ac37584590422125407693250815027e38091ab031e0c7404683a7032e0adc04f80ce811f00d403c807102021d2c0ed85b90002049c2d384ed000606e400a808f0156139c11180b701921ad499f80df121e426c40c81e503ee0e340c885270a5a228c22c849507ce0fdc28782ad1e3a2f82064c003002a06e42738223016e1c9427685a7009e0004084864d0cbe196c06483e723da2f841d3817f065208aa064c1db1e4a034c951408f8e4a040426384110ace05542bf852d0d6a05ac37584590c9a12541f3808e81570004044c05117b500d600093730b4e00d42ba82d51676035c4b0872501122cf441480bb264a062c18a87010e2a1f0c2638411055a0f9c047864d018d023e2b3881081134dcc2d3803505aa035c03c85750e964c0413f88f70c9a45bc62380c6806b000403c81270b4e13b4001808101122a7c55287b7006a41742638aa081130004815836301f606e458581f9164d020627680990076088c860407180e200040288bde80f301e40388127023201fc2738223000227fc5f283a711d202346f3830904de0b0c014407f8002306a03cc001023201e42d382d500a22f9203cc119084e049c0388001015501de0df808880771edc01d406781b2023a032c06703c1016e22b844d1e12153c8af401b888e006c34a404f8bae) (q (ReplayFast.packedGroup 6 0x17e093805e802f058c00b411182be005a086c161002d02e605c80168193032400b40a7814e005a052c0a5002d03ae0758016821713c400b410989b2005a083c4e5002d03fe0a8801681fb052400b40fb89f2005a07bc157002d03d608b801681e7044c00b40f1842e005a076c111002d039e073801681d3054c00b40e5841e005a04bc097002d038e0a6801681bf15648d140af884e02ba06ec427080d0226226808881af0ff404440d189ba022205cc4eb011102ce2208088814f029c044409381260222051c001008100ee000803a811b0004010401b8002006a022c001008900e60008038809700040254057897e06f2007c057001d01de3b48bcb214e05cc1c681c0809313cc04440358146005a017c7490e9607c400a40238e021c2c62180148033009c38981a3119a22d489581db00a2008c01c838d01a246a400c4023919a22d489581db005e008c8d480b08047233445a909b00a222cc85f81e50f2e012401c80f90d6a008c2c98725116e22fc17581d3039a00d470a831f01660674398815a80932d74087814b03ba023405c8040806b2d740878039005e158c0148077014200d4380815b0e7a108c39880f6806b00e401487490462035c2c58041009203345bd8035002e30d404440238e26068c18280d103a600640ad81d70436008c0f440d982ba005a00ac00100a2005202dc0db00b6509a062c41b2571019610e8016804b074c0124005832a07d40d78005002e03141f7836306c2028413692a501f24d6c9d18064810f15dc044402583760092030c08701020a6403040d78b5e08c206ac26505560282069c159020e005a067c181226a0c7c88b40c989ee022205cc03d011102b620c8088802707bc05040118ae60222006c0130022003401240ab81f60aa204dc0fb046d001607d800480cb03ec128406381f6063a029c0fb00a5017e07d8228809f03ec113404b81f62702022c0fb1379010607d8bdc807703ec568403981f626fa013c0fb0f71008607d8b26803703ec5f3401581f62f92008c01109c200349b04011801a138400486cd002602c40088aab083215cc04d91048023004c366823500220c0c14f80c880230024006801301621b342708235009600ec010811701e10036008800d0dc2005436a84e109b6022400481b128a2018a00ac00d0daa13842c584b3084216a4370801509b6090c0d8814d004e006c0e2933a80370a8c00d82c8804f138400686e10daa090c0049441002a05342c584b30842136c05780450155006e15190b90569004607d84e1001a1b842eb853d002210e402740158bbe177429e88dc801b13840068e190112002400d80150155006e86e8064802b13840068e190112082c032400d89c200240068041274e1b5c00d944104c2005434a401b828e054c149400da74e02ac0ea80450dae06d401c84e10012006c0068bcf015a3b4421084b8801b00242d2856d070e03ec01384e12182088c08d8045028a003200dc0ab008a009c36b84e10012006c86085a50386071405c93e903424ab419a859f08de05c200dc0ab008a009c36b81b5007213840048bcf037e02bc02f801a807302ac06786d709c2075404d904f022e087401c40ab802602aa067c0fb022a17340f3401781f6005a052c0a50111033607d800117bd02a60548088819317e418586410c4602f2063d4970141022600080fb0111030e07d92a6818306542649403175d02ee0bd880503e5028607d800100a22d8a04cc3e90131018e0508079085e018a02bc0c100ad0066060801880eb030403a401581820052013c0c1004d003e060800e816f03040f640b5818208ba059c0c1044102c606080cc815703040d640a18182415204fc0c11f8102660609050812b03043c2408f81823c8a043c0c11f3902060608ebe80ff0304803407981823bfa038c0c11ed901be060903680d7030481240678d4e0096060802480cb030412e406381824172030c0c11f89017635a828c808f130c023405b9dd220b202bc23504720092024c11d1f2e00a2005c2130015011e06d86970ca605cc440848c8077047434a403981620c0a006c1670a0615bc74e810d0e56003407a8a12806b130432b83e90ac64c32019c4c301a900c60d58178802313840918010803b07648de401982da003a001c56d0b4a002400184f90dca13cc1c380c280231b341214009801200642768011003a00c48a98a6900761cdc0d78081030e0cba018c0190002002408c8a8700d64dfc53e4019800200440d785a709da0464001923500660064018809917ca0c740ca8fb3074e0a9c1b5847b270d00c62d392350232000400c89ff0ada2f940858737063a1dfc38f80308033007400881af0032454c04c4019803a00cc00881950e4a169c91a80870e96076c83a838d09da06c42b680010e3e1cdc023803519da00642a880d901c61a6436b86e1266a02f407e8a66803333b439b85a709da0ce400c80bd02ea11a4071849b01a6054c951870127d2050c1358dca806b00e401a8b62808f1c7c1b181eb14c627bc01a8bda8067007439285a7246a000400881af09da16ec02380990a0615b479789610e6e0124585836303d60c5453183f5235603a40c880330e2a46cc05e40498b4e48d4797800127462c9a023c5a7246a000408c8287003a454c0084035863a1dfc085803180ce05fa00ec01d0012) (ReplayFast.packedGroup 5 0x26c00593730035002e00b809b00020024006802f01460334005802d09fa006401d800f011a02ac0194021805a1574392801500c63caa005c03b002e026c01c800f008e002c01040198076005c04d803902ed005e01d80010b86003c003808d00be005c00d801901dd005e011800f002e0eac066906b116e21ac6c080a10e5e067c8fd8031010e4aaa00bc00f0b86017c01380150046005c026802c804f003c969808d0eaa1c5ca3f86b500d20332011c0070ac601b4007808d004e008c0518029005a3c3445b886b1166133c32980db019a08cca3f86d301be03e40e440298046028c013800f0ae24a043378014804702342b1802302e64d12011c0270e5e16fc2e1800f00be068c014802d20da22dc45f886b004644d404384d11f26031a014c1a30a0615c402985ab03f600d428d4027801e170c046805f0ac6068c01c92e9005a009c0508029010e024c0e8817303022f2c00a803d0146000405593bc807b069c03a40298b8600b483688b710d622fc00d800f09a23e4c46d8b210e02028c00c806303520252013c5c3011a003c02f801b25d200b40d18039012202a404e826509a2033c014803d002a009c070870b0d2201dc7ee80410d6a42e410f403da0da22d484d81bf039a00f403380a280b33c9c0514035a2be155405780b2805b000408740178ae20c5a007c035002e039400780fd01fe03d406680f9011a026c00088cd0bd222cc299929f1e16028c0dc82670162521c17a801b00321bb2007c00f03460164016806101b21cbc1da86cb01ce0d5418f81e880b301e4037806b00e2016414a85ed0142099403f4061803600d400b80e50002023400c809a807f02b4745402d8dce02d40164017802e02340798d6c802f003c01a809b002e00fc25e84c1021a03d4066403f81de022c3738061005b03540504017801e00d404d80810096011405180eb01a6042400b808f01f2033425e80b9005a50e42b0841111664c2c94f8907289206640cd846323cd00d607d80650aea003c01c8017021a02fc07380ed019600a2007c0350142029404b806d000200fc03280e301ee03a404d85610b9222dc45f886b0106028c2658099013e08b42f785f30c4e003a04fcbbb0e0240ea04cc4cb021e037404c408381062d640664083898a02dc566403f80020294974810f007e042c051808307d2027a01fc0a5007e000404d92e9012e0454089810e822b00fc04d80a50116131406680f516b1044e05180dd1c6d00fe00080a5012e03eca4690c10b4e043c05180dd007e00340664041821e01040318e4e81bf103c8bb80ac80eb451c06f870107ce01d2084c10901ea0362057c127015d))) (q (ReplayFast.packedGroup 4 0x5400893730036000c007800d019a00240518047011a036c2b685a5098600bc410918d002e0f9c9588881111645bc90387ef26621ad409f838d01f2007a00bc0110ada169400680cd0012028c00784c3002a000c410918d008e023401c91a100e61c5438e8025017a1cc40184015801600440d880490ad2003c03e81af0186003406680090146130c06d86c307ce1f0c0b980150fca201409f928301f2007200ac0110ada1694005800f0362012403e85690012028c00680cd01b61b0c1f391a10e024dcc00d802f253e45bc16f880f01f21ad400a8657266202841c69318802b01f42b4872509860312008c00d019a0024051800f0986116c9b9801b005e002c0168001002e00dc02d80db002201241f388ef01764a7c00a864d00410056377805d0111003e00680cd0012028c9b9801b005e002c00080fb001e00b427e817b002e015c00885df11de03c400a80ab0a52225485e4017801600b40bd937300361ec41638014801f4dcc00d80010012028c07d800d019a116c01785b70072012c022800b0b4a15b40d890c10f6203c400a808d015600ac1c68125014207ac1b1800f002e20544858585265e4cfc07c8103020a1ad425181e91bb6061418880851a05005e2b588bf23a24d246cc89b8801f08240c6918d282a035c02a400b802e) (q (ReplayFast.packedGroup 2 0x1c0d7804f00121344045400980160014001809b000e023413680f90a3222d489580ab035e013c8d48110800b000c005809b000e0234004800d020e0012006c00b0006026c003808d04da040406680ab09ae0162004c0030136002c003808d04da032406881010199000e005800f000601b403d80128007) (ReplayFast.packedGroup 1 0x14400080030136002c0d78007011a013c055826d01f20014004803f019a0304086806d014e010c1b180a08013002c00280030136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40375 : (runProg 6 (evenMask 217) (s40375,get4 s40375 0) p40375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h29 h30 h46 h60 h64 h78 h87 h88 h90 h91 h92 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s40375 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R (R Z7522 u30 30) u92 92),(R u1 Z3 1)⟩,⟨Z755,Z4584,Z755,Z755⟩,⟨Z1775,(R Z5733 u29 29),Z1775,Z1775⟩,⟨(R u113 Z2516 113),(R Z6530 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z161,Z3671,Z161,Z161⟩,⟨Z996,Z4859,Z996,Z996⟩,⟨(R Z1964 u46 46),Z6010,(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u113 Z2720 113),Z6678,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,Z3878,Z309,Z309⟩,⟨(R (R u87 Z1196 87) u88 88),Z5046,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6208,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2946,Z6857,Z2946,Z2946⟩⟩,⟨⟨(R u90 Z488 90),Z4280,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1554,Z5382,Z1554,Z1554⟩,⟨(R u45 Z2310 45),(R Z6356 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3202,(R Z7251 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R (R Z7657 u30 30) u88 88),(R u65 Z28 65)⟩,⟨Z823,Z4688,Z823,Z823⟩,⟨(R u107 Z1828 107),Z5763,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6564 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z183,Z3716,Z183,Z183⟩,⟨Z1025,Z4928,Z1025,Z1025⟩,⟨Z1996,Z6060,Z1996,Z1996⟩,⟨(R u120 Z2771 120),(R Z6715 u16 16),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4008 u29 29),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 (R u90 Z1284 90) 91),(R Z5217 u22 22),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨Z2206,(R (R Z6248 u16 16) u88 88),Z2206,Z2206⟩,⟨Z2999,(R (R Z6922 u16 16) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z547 107),(R Z4331 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1606 87),(R (R Z5457 u22 22) u29 29),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2327 109),(R Z6398 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3262,(R (R Z7337 u16 16) u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R Z7751 u92 92),(R u65 Z62 65)⟩,⟨(R (R Z905 u22 22) u26 26),Z4745,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1867,Z5802,Z1867,Z1867⟩,⟨(R u113 Z2605 113),(R (R Z6598 u30 30) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1077,(R Z4956 u22 22),Z1077,Z1077⟩,⟨Z2051,Z6110,Z2051,Z2051⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z6771 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4087,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u90 Z1354 90) u92 92),Z5276,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2230 107),(R Z6284 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z6998 u92 92),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4515 u29 29),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5480 u22 22),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6438,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3321,(R (R Z7363 u16 16) u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z7821,(R u65 Z116 65)⟩,⟨(R Z959 u23 23),(R (R Z4802 u22 22) u29 29),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1904 45),(R Z5966 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2667 120),Z6636,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z276,Z3849,Z276,Z276⟩,⟨(R Z1142 u88 88),Z5012,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2083 120),(R Z6172 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2877 120),(R (R Z6820 u30 30) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z404 u88 88),Z4214,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u60 Z1432 60),(R Z5326 u22 22),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2247 43),Z6322,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),(R (R Z7108 u88 88) u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4545 u29 29),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5711 u29 29),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),(R Z6478 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3380,(R Z7401 u92 92),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,(R (R Z7569 u30 30) u88 88),(R u1 Z9 1)⟩,⟨Z774,Z4596,Z774,Z774⟩,⟨Z1780,(R Z5741 u29 29),Z1780,Z1780⟩,⟨Z2522,(R Z6542 u92 92),Z2522,Z2522⟩⟩,⟨⟨Z167,Z3677,Z167,Z167⟩,⟨Z1000,Z4867,Z1000,Z1000⟩,⟨(R Z1969 u46 46),Z6018,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2734,(R Z6686 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z328,Z3882,Z328,Z328⟩,⟨Z1218,(R Z5197 u29 29),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6218,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2957 60),Z6871,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z500,Z4289,Z500,Z500⟩,⟨(R u90 Z1563 90),Z5391,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u109 Z2314 109),(R Z6366 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3208,Z7281,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z7672 u64 64) u88 88),(R u65 Z34 65)⟩,⟨(R Z827 u78 78),Z4705,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1841,Z5769,Z1841,Z1841⟩,⟨(R u113 Z2555 113),(R Z6574 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,Z3733,Z187,Z187⟩,⟨(R Z1038 u88 88),Z4936,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2015,Z6072,Z2015,Z2015⟩,⟨(R u120 Z2775 120),(R Z6730 u64 64),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z354,Z4020,Z354,Z354⟩,⟨(R u91 Z1293 91),(R Z5259 u29 29),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u43 Z2216 43),(R (R Z6258 u16 16) u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3037 107),(R Z6927 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4344 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1610 91),(R (R Z5463 u22 22) u29 29),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2358 109),Z6406,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3294,(R Z7345 u16 16),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3557,(R Z7759 u92 92),(R u65 Z66 65)⟩,⟨(R u90 Z920 90),(R Z4769 u22 22),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1879,Z5827,Z1879,Z1879⟩,⟨(R u113 Z2617 113),Z6606,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1088,(R Z4960 u22 22),Z1088,Z1088⟩,⟨Z2058,(R Z6132 u92 92),Z2058,Z2058⟩,⟨(R u120 Z2821 120),(R Z6777 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z381,Z4098,Z381,Z381⟩,⟨(R u90 Z1358 90),Z5301,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2235 107),Z6296,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3105,Z7016,Z3105,Z3105⟩⟩,⟨⟨Z606,(R Z4520 u29 29),Z606,Z606⟩,⟨Z1661,(R Z5488 u22 22),Z1661,Z1661⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6452 u88 88),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3325,(R Z7370 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z969 87),(R Z4807 u22 22),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1924 109),Z5974,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,Z6646,Z2681,Z2681⟩⟩,⟨⟨Z286,Z3860,Z286,Z286⟩,⟨(R Z1147 u88 88),Z5016,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2087 120),Z6180,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6833,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4232,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1497,(R Z5366 u29 29),Z1497,Z1497⟩,⟨(R u43 Z2251 43),Z6328,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3158,(R Z7139 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R Z665 u78 78),(R Z4549 u29 29),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1742,(R Z5717 u29 29),Z1742,Z1742⟩,⟨(R u49 Z2496 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3394,(R Z7429 u88 88),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R (R Z7646 u88 88) u92 92),(R u65 Z20 65)⟩,⟨Z809,Z4624,Z809,Z809⟩,⟨(R u43 Z1789 43),(R Z5752 u29 29),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2527 49),(R Z6548 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z175,Z3683,Z175,Z175⟩,⟨Z1004,Z4893,Z1004,Z1004⟩,⟨Z1985,Z6032,Z1985,Z1985⟩,⟨(R (R Z2756 u22 22) u56 56),Z6694,(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨(R u87 Z332 87),Z3886,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),Z5203,(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨(R Z2177 u46 46),(R Z6230 u64 64),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨Z2978,(R Z6889 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z512,Z4296,Z512,Z512⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),Z5406,(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R u109 Z2319 109),Z6378,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3226,(R (R Z7297 u16 16) u92 92),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R (R Z7736 u30 30) u92 92),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4729,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,Z5777,Z1853,Z1853⟩,⟨Z2574,(R Z6582 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z191,Z3756,Z191,Z191⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4943,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2021,Z6084,Z2021,Z2021⟩,⟨Z2780,Z6742,Z2780,Z2780⟩⟩,⟨⟨Z360,Z4059,Z360,Z360⟩,⟨(R u90 Z1340 90),(R Z5263 u29 29),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2222 43),(R Z6266 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z6931 u16 16) u64 64),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z568,(R Z4350 u22 22),Z568,Z568⟩,⟨Z1614,(R Z5467 u22 22),Z1614,Z1614⟩,⟨(R Z2381 u78 78),(R Z6416 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u120 Z3304 120),(R (R Z7354 u16 16) u92 92),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3582,(R Z7776 u30 30),(R u65 Z70 65)⟩,⟨(R u90 Z924 90),Z4779,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1886,Z5846,Z1886,Z1886⟩,⟨(R u60 Z2637 60),Z6618,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z244,Z3811,Z244,Z244⟩,⟨Z1128,(R Z5002 u29 29),Z1128,Z1128⟩,⟨Z2067,Z6142,Z2067,Z2067⟩,⟨(R u87 Z2831 87),Z6787,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z388,Z4118,Z388,Z388⟩,⟨(R (R u91 Z1407 91) u92 92),Z5312,(R (R u91 Z1407 91) u92 92),(R (R u91 Z1407 91) u92 92)⟩,⟨(R u107 Z2239 107),Z6306,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3117 45),(R Z7026 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4524 u29 29),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1674 u92 92),(R Z5497 u22 22),(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨Z2479,(R (R Z6458 u30 30) u88 88),Z2479,Z2479⟩,⟨Z3339,(R Z7377 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z149,Z3639,Z149,Z149⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4849 u29 29),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1939,Z5986,Z1939,Z1939⟩,⟨(R u49 Z2692 49),Z6656,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3864,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1188 87),Z5024,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u120 Z2091 120),(R Z6188 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z6844 u92 92),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z455,(R Z4256 u22 22),Z455,Z455⟩,⟨Z1516,(R Z5372 u29 29),Z1516,Z1516⟩,⟨(R u107 Z2272 107),Z6336,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7162 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),Z4556,(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,⟨Z1755,(R Z5723 u29 29),Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6506,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3412,(R Z7448 u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R (R (R Z7651 u64 64) u88 88) u92 92),(R u65 Z24 65)⟩,⟨Z813,Z4673,Z813,Z813⟩,⟨(R u107 Z1815 107),Z5756,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),(R Z6556 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3710,Z179,Z179⟩,⟨Z1008,Z4921,Z1008,Z1008⟩,⟨Z1992,Z6048,Z1992,Z1992⟩,⟨(R u120 Z2763 120),(R Z6706 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u87 Z340 87),(R Z3992 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5213 u22 22),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2202,(R Z6236 u16 16),Z2202,Z2202⟩,⟨(R u90 Z2990 90),Z6911,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4327 u22 22) u29 29),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1601,Z5417,Z1601,Z1601⟩,⟨(R u109 Z2323 109),Z6388,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3236 u64 64),(R (R Z7331 u16 16) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R (R Z7747 u64 64) u92 92),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4735,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1861,Z5788,Z1861,Z1861⟩,⟨(R u49 Z2588 49),(R Z6590 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1070 87),Z4947,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2047,(R Z6100 u64 64),Z2047,Z2047⟩,⟨Z2804,(R Z6765 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z369,(R Z4080 u29 29),Z369,Z369⟩,⟨(R u90 Z1350 90),Z5269,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2226 107),(R Z6276 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u60 Z3067 60),(R Z6991 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4366 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5473 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6426,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3313 u124 124),(R (R Z7358 u16 16) u92 92),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3609,(R Z7783 u30 30),(R u1 Z89 1)⟩,⟨Z932,(R Z4788 u29 29),Z932,Z932⟩,⟨Z1890,Z5958,Z1890,Z1890⟩,⟨(R Z2651 u56 56),(R Z6626 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u14 Z258 14),Z3818,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1138,(R Z5006 u29 29),Z1138,Z1138⟩,⟨Z2079,Z6154,Z2079,Z2079⟩,⟨(R u120 Z2869 120),Z6800,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4209 u29 29),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u91 Z1411 91) u92 92),(R Z5319 u22 22),(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨(R u43 Z2243 43),(R Z6314 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3139 109),(R Z7066 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z618,(R Z4531 u29 29),Z618,Z618⟩,⟨Z1678,(R Z5508 u22 22),Z1678,Z1678⟩,⟨Z2483,(R Z6468 u88 88),Z2483,Z2483⟩,⟨Z3372,(R (R Z7387 u16 16) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z156,Z3654,Z156,Z156⟩,⟨Z991,(R Z4853 u29 29),Z991,Z991⟩,⟨Z1955,(R Z5996 u30 30),Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z6666,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨(R u87 Z1192 87),Z5036,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u120 Z2095 120),(R Z6198 u30 30),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u113 Z2928 113),(R Z6850 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u14 Z470 14),(R Z4272 u29 29),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1547,Z5376,Z1547,Z1547⟩,⟨(R u45 Z2306 45),Z6344,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3196,(R Z7182 u16 16),Z3196,Z3196⟩⟩,⟨⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1770,(R Z5727 u29 29),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6518,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3432,(R Z7455 u30 30),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3439,(R Z7526 u92 92),(R u1 Z4 1)⟩,⟨Z758,Z4586,Z758,Z758⟩,⟨Z1776,(R Z5736 u29 29),Z1776,Z1776⟩,⟨(R u113 Z2518 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z162,Z3672,Z162,Z162⟩,⟨Z997,Z4860,Z997,Z997⟩,⟨(R Z1965 u46 46),Z6012,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u113 Z2725 113),Z6682,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z315,Z3879,Z315,Z315⟩,⟨(R (R u87 Z1197 87) u88 88),Z5050,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6209,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2947 60),Z6863,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z489,Z4281,Z489,Z489⟩,⟨(R u90 Z1556 90),Z5383,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u45 Z2311 45),Z6358,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3205,(R Z7252 u92 92),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3493,(R (R Z7658 u30 30) u88 88),(R u65 Z29 65)⟩,⟨(R Z824 u78 78),Z4690,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1830 107),Z5766,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R (R Z6566 u64 64) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,Z3719,Z184,Z184⟩,⟨Z1031,Z4929,Z1031,Z1031⟩,⟨Z2006,(R Z6064 u92 92),Z2006,Z2006⟩,⟨(R u120 Z2772 120),(R Z6719 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4010,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1286 90),(R Z5220 u22 22),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2212 43),(R (R Z6253 u16 16) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z6923 u16 16) u30 30),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4332 u22 22),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u87 Z1607 87),(R (R Z5458 u22 22) u29 29),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2328 109),(R Z6400 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,(R (R Z7341 u16 16) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,(R Z7752 u92 92),(R u65 Z63 65)⟩,⟨(R Z906 u22 22),Z4749,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1875,Z5806,Z1875,Z1875⟩,⟨(R u113 Z2612 113),(R (R Z6600 u30 30) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1082 87),(R Z4957 u22 22),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2053,Z6112,Z2053,Z2053⟩,⟨(R u120 Z2818 120),(R Z6773 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4088,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u90 Z1355 90) u92 92),Z5284,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2232 107),(R (R Z6289 u16 16) u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3076 60),(R (R Z7000 u64 64) u92 92),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z596,(R Z4516 u29 29),Z596,Z596⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5482 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2435,Z6442,Z2435,Z2435⟩,⟨Z3322,(R (R Z7364 u16 16) u30 30),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R Z7822 u64 64),(R u65 Z117 65)⟩,⟨(R Z960 u27 27),(R Z4803 u22 22),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u45 Z1905 45),(R Z5968 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2670,Z6640,Z2670,Z2670⟩⟩,⟨⟨Z277,Z3854,Z277,Z277⟩,⟨(R Z1143 u88 88),Z5013,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2084,Z6174,Z2084,Z2084⟩,⟨(R u120 Z2878 120),(R Z6823 u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z405 u88 88),Z4216,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u60 Z1433 60),(R Z5363 u29 29),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6324,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3150 109),(R (R Z7109 u30 30) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4546 u29 29),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5712 u29 29),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),(R Z6480 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3388,Z7406,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,(R (R Z7634 u30 30) u88 88),(R u1 Z12 1)⟩,⟨Z775,Z4600,Z775,Z775⟩,⟨Z1781,(R Z5742 u29 29),Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z6544 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z172,Z3679,Z172,Z172⟩,⟨Z1001,Z4870,Z1001,Z1001⟩,⟨Z1976,Z6022,Z1976,Z1976⟩,⟨Z2742,(R Z6688 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u87 Z329 87),Z3883,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1222 u22 22) u23 23),Z5198,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2155,Z6220,Z2155,Z2155⟩,⟨(R u60 Z2958 60),Z6872,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u90 Z501 90),Z4291,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1569 u78 78),Z5392,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2315 109),(R Z6368 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,(R Z7282 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7691 u92 92),Z35⟩,⟨(R Z829 u78 78),Z4706,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1847,Z5772,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R Z6576 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,Z3735,Z188,Z188⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4937 u22 22),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2017,Z6076,Z2017,Z2017⟩,⟨(R u120 Z2776 120),(R Z6732 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z356,Z4044,Z356,Z356⟩,⟨(R u91 Z1296 91),(R Z5260 u29 29),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 Z2217 43),(R (R Z6260 u16 16) u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z6928 u16 16),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4345 u22 22),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1611 91),(R Z5464 u22 22),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2360 109),(R Z6410 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3298 120),(R Z7349 u16 16),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3559,(R Z7761 u92 92),(R u65 Z67 65)⟩,⟨Z921,(R Z4773 u29 29),Z921,Z921⟩,⟨Z1882,Z5838,Z1882,Z1882⟩,⟨Z2626,Z6612,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1093,(R Z4961 u22 22),Z1093,Z1093⟩,⟨Z2060,(R Z6134 u30 30),Z2060,Z2060⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z6781 u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z383,Z4100,Z383,Z383⟩,⟨(R (R u90 Z1359 90) u92 92),Z5302,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u107 Z2236 107),Z6298,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3108 45),(R Z7021 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z609,(R Z4521 u29 29),Z609,Z609⟩,⟨Z1667,(R Z5492 u22 22),Z1667,Z1667⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z6453 u88 88) u92 92),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3326,(R Z7371 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨(R u91 Z970 91),(R Z4808 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u109 Z1925 109),Z5978,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),Z6648,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨(R u87 Z1185 87),Z5019,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2088,Z6182,Z2088,Z2088⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6839 u30 30) u92 92),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4234,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1513,(R Z5367 u29 29),Z1513,Z1513⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6330,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3163,(R Z7141 u30 30),Z3163,Z3163⟩⟩,⟨⟨(R u14 Z676 14),(R Z4550 u29 29),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1745,(R Z5718 u29 29),Z1745,Z1745⟩,⟨(R u49 Z2499 49),(R Z6494 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3395,(R (R Z7433 u64 64) u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R (R Z7647 u88 88) u92 92),(R u65 Z21 65)⟩,⟨Z810,Z4626,Z810,Z810⟩,⟨(R u43 Z1792 43),Z5753,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),(R Z6550 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3684,Z176,Z176⟩,⟨Z1005,Z4896,Z1005,Z1005⟩,⟨Z1988,Z6036,Z1988,Z1988⟩,⟨(R (R Z2757 u22 22) u56 56),Z6696,(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R u87 Z334 87),(R Z3930 u29 29),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1227 u22 22) u56 56),Z5207,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R Z2178 u46 46),(R Z6232 u64 64),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u90 Z2979 90),(R Z6892 u30 30),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u43 Z516 43),Z4308,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),Z5407,(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R u109 Z2320 109),Z6380,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),(R Z7299 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R (R Z7737 u30 30) u92 92),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4730,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1856,Z5778,Z1856,Z1856⟩,⟨Z2575,(R Z6584 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z192,Z3758,Z192,Z192⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4944,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2043,Z6088,Z2043,Z2043⟩,⟨Z2785,(R Z6747 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z363,(R Z4077 u29 29),Z363,Z363⟩,⟨(R u90 Z1341 90),(R Z5266 u29 29),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2223 43),(R Z6269 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u60 Z3054 60),(R Z6945 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z573,(R Z4352 u22 22),Z573,Z573⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5468 u22 22),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6420,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u120 Z3305 120),(R (R Z7355 u16 16) u92 92),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3586,(R Z7777 u30 30),(R u65 Z71 65)⟩,⟨(R u90 Z926 90),Z4782,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1887,Z5856,Z1887,Z1887⟩,⟨(R u60 Z2642 60),Z6620,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,⟨Z1129,(R Z5003 u29 29),Z1129,Z1129⟩,⟨Z2076,Z6146,Z2076,Z2076⟩,⟨(R u87 Z2833 87),(R Z6792 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z390,Z4120,Z390,Z390⟩,⟨(R (R u91 Z1408 91) u92 92),(R (R Z5316 u22 22) u29 29),(R (R u91 Z1408 91) u92 92),(R (R u91 Z1408 91) u92 92)⟩,⟨(R u107 Z2240 107),Z6308,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3119 45),(R Z7030 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4528 u29 29),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1675 u88 88),(R Z5498 u22 22),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨Z2480,(R (R Z6460 u30 30) u88 88),Z2480,Z2480⟩,⟨Z3351,(R (R Z7382 u16 16) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z150,Z3641,Z150,Z150⟩,⟨(R u91 Z982 91),(R Z4850 u29 29),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1943,(R Z5990 u92 92),Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6662,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3866,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1189 87),Z5028,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u120 Z2092 120),Z6190,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u49 Z2902 49),(R (R Z6847 u64 64) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z459,(R Z4269 u29 29),Z459,Z459⟩,⟨Z1517,Z5373,Z1517,Z1517⟩,⟨(R u107 Z2273 107),Z6338,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7172 u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),Z4558,(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,⟨Z1756,(R Z5724 u29 29),Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6508,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3415,(R Z7449 u92 92),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R (R Z7654 u30 30) u88 88),(R u65 Z25 65)⟩,⟨Z820,Z4674,Z820,Z820⟩,⟨(R u107 Z1818 107),Z5759,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),(R Z6558 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z3712,Z180,Z180⟩,⟨Z1009,(R Z4922 u22 22),Z1009,Z1009⟩,⟨Z1993,Z6050,Z1993,Z1993⟩,⟨(R u120 Z2764 120),(R Z6708 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z341,(R Z4005 u29 29),Z341,Z341⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5214 u22 22),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2203,(R Z6240 u16 16),Z2203,Z2203⟩,⟨(R u90 Z2991 90),(R Z6916 u64 64),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4328 u22 22) u29 29),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z5454 u22 22) u29 29),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2324 109),Z6390,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3258,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R Z7748 u92 92),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4736 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,Z5795,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R Z6592 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1071 87),Z4950,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2048,Z6102,Z2048,Z2048⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6766 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z372,Z4082,Z372,Z372⟩,⟨(R u90 Z1351 90),Z5270,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2227 107),(R Z6278 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u60 Z3072 60),(R (R Z6992 u30 30) u92 92),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4368 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1625,(R Z5474 u22 22),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6430,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3317,(R (R Z7360 u16 16) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3612,(R Z7785 u30 30),(R u1 Z91 1)⟩,⟨Z936,Z4789,Z936,Z936⟩,⟨(R u45 Z1892 45),Z5960,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2660 120),(R Z6628 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u14 Z262 14),Z3823,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1139,(R Z5007 u29 29),Z1139,Z1139⟩,⟨Z2080,Z6156,Z2080,Z2080⟩,⟨(R u120 Z2871 120),Z6801,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z401,(R Z4210 u29 29),Z401,Z401⟩,⟨(R u91 Z1412 91),(R Z5321 u22 22),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2244 43),(R Z6316 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3141 109),(R (R Z7067 u16 16) u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4532 u29 29),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5708 u29 29),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2484,(R Z6469 u88 88),Z2484,Z2484⟩,⟨Z3373,(R (R Z7391 u16 16) u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z158,Z3656,Z158,Z158⟩,⟨Z993,(R Z4854 u29 29),Z993,Z993⟩,⟨Z1956,Z6000,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z6670 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z302,Z3875,Z302,Z302⟩,⟨(R u87 Z1193 87),Z5041,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2097,(R Z6200 u30 30),Z2097,Z2097⟩,⟨(R u113 Z2930 113),(R Z6851 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u14 Z472 14),Z4274,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1549,Z5377,Z1549,Z1549⟩,⟨(R u45 Z2307 45),(R Z6346 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3197,(R (R Z7187 u16 16) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R Z748 u16 16),Z4570,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1771,(R Z5730 u29 29),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6520,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3433,(R (R Z7502 u88 88) u92 92),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,(R Z7533 u30 30),(R u1 Z5 1)⟩,⟨Z772,Z4588,Z772,Z772⟩,⟨Z1778,(R Z5737 u29 29),Z1778,Z1778⟩,⟨(R u113 Z2520 113),(R (R Z6536 u30 30) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z164,Z3674,Z164,Z164⟩,⟨Z998,Z4861,Z998,Z998⟩,⟨(R Z1967 u46 46),Z6014,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u113 Z2726 113),Z6684,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z318,Z3880,Z318,Z318⟩,⟨(R (R u87 Z1198 87) u88 88),Z5056,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6214,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2949 60),Z6869,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u90 Z495 90),Z4283,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1558 90),Z5384,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6362 u92 92),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3206,Z7272,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3495,(R (R (R Z7659 u30 30) u64 64) u88 88),(R u65 Z30 65)⟩,⟨(R Z825 u78 78),Z4692,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1833,Z5767,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R Z6568 u64 64) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z3721,Z185,Z185⟩,⟨(R (R Z1036 u88 88) u92 92),Z4930,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2008,(R Z6068 u30 30),Z2008,Z2008⟩,⟨(R u120 Z2773 120),(R Z6722 u30 30),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z348,Z4012,Z348,Z348⟩,⟨(R u90 Z1287 90),(R Z5221 u22 22),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2213 43),(R (R Z6254 u16 16) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z6925 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4336 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1608,(R (R Z5459 u22 22) u29 29),Z1608,Z1608⟩,⟨(R u109 Z2356 109),(R Z6402 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3292 120),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R (R Z7753 u64 64) u92 92),(R u65 Z64 65)⟩,⟨(R Z907 u26 26),Z4750,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1876,Z5810,Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z6602,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1083 87),(R Z4958 u22 22),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2054,Z6118,Z2054,Z2054⟩,⟨(R u120 Z2819 120),(R Z6774 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4089,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R u90 Z1356 90) u92 92),Z5292,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2233 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7003 u30 30),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z602,(R Z4517 u29 29),Z602,Z602⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5486 u22 22),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6444,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3323,(R (R Z7365 u16 16) u30 30),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R Z7826 u64 64),(R u65 Z118 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R Z4804 u22 22),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1913,Z5970,Z1913,Z1913⟩,⟨(R u120 Z2673 120),Z6642,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z283,Z3858,Z283,Z283⟩,⟨(R Z1144 u88 88),Z5014,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2085 120),Z6176,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2880 120),(R Z6824 u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z406,Z4222,Z406,Z406⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5364 u29 29),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u43 Z2249 43),Z6325,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),(R Z7112 u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4547 u29 29),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5715 u29 29),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6484 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3392,(R (R Z7424 u88 88) u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R (R (R Z7643 u30 30) u88 88) u92 92),(R u1 Z18 1)⟩,⟨Z776,Z4616,Z776,Z776⟩,⟨Z1782,(R Z5745 u29 29),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R Z6545 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z173,Z3680,Z173,Z173⟩,⟨Z1002,Z4875,Z1002,Z1002⟩,⟨Z1981,Z6024,Z1981,Z1981⟩,⟨Z2751,Z6690,Z2751,Z2751⟩⟩,⟨⟨Z330,Z3884,Z330,Z330⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),Z5200,(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2175,Z6222,Z2175,Z2175⟩,⟨(R u60 Z2960 60),(R Z6873 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u90 Z505 90),Z4292,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1572,Z5396,Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z6374,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3210,(R Z7292 u64 64),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R (R Z7733 u30 30) u92 92),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4707,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,Z5773,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z6578 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,Z3737,Z189,Z189⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4941 u29 29),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2018,Z6077,Z2018,Z2018⟩,⟨Z2778,(R Z6736 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z357,Z4048,Z357,Z357⟩,⟨(R u90 Z1338 90),(R Z5261 u29 29),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2218 43),(R Z6262 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3042 107),(R Z6929 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4347 u22 22),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u87 Z1612 87),(R Z5465 u22 22),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2361 109),(R Z6412 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3299 120),(R (R Z7352 u16 16) u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3560,(R (R Z7762 u64 64) u92 92),(R u65 Z68 65)⟩,⟨Z922,Z4774,Z922,Z922⟩,⟨Z1884,Z5841,Z1884,Z1884⟩,⟨Z2628,Z6614,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1126,(R Z4964 u22 22),Z1126,Z1126⟩,⟨Z2062,(R Z6136 u30 30),Z2062,Z2062⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z6783 u92 92),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z384,Z4104,Z384,Z384⟩,⟨(R u91 Z1397 91),Z5305,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2237 107),Z6300,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3111 45),Z7022,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4522 u29 29),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1672 u88 88) u92 92),(R Z5493 u22 22),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨Z2476,(R (R Z6454 u88 88) u92 92),Z2476,Z2476⟩,⟨Z3327,(R Z7375 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨(R u91 Z971 91),(R Z4811 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u109 Z1930 109),(R Z5982 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2687 49),(R Z6650 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z292,Z3862,Z292,Z292⟩,⟨(R u87 Z1186 87),Z5020,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u120 Z2089 120),Z6184,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6842 u92 92),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4236,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1514,(R Z5368 u29 29),Z1514,Z1514⟩,⟨(R u107 Z2269 107),Z6332,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7144 u30 30) u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R Z4552 u29 29),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1746,(R Z5719 u29 29),Z1746,Z1746⟩,⟨(R u49 Z2505 49),(R Z6496 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3397,(R (R Z7444 u30 30) u92 92),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R (R Z7649 u88 88) u92 92),(R u65 Z22 65)⟩,⟨Z811,Z4628,Z811,Z811⟩,⟨(R u43 Z1793 43),Z5754,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2529 49),(R Z6552 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3707,Z177,Z177⟩,⟨Z1006,Z4897,Z1006,Z1006⟩,⟨Z1990,(R Z6040 u16 16),Z1990,Z1990⟩,⟨(R (R Z2760 u22 22) u56 56),(R Z6698 u64 64),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z335,Z3970,Z335,Z335⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z5211 u22 22) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨Z2196,(R Z6233 u16 16),Z2196,Z2196⟩,⟨(R u90 Z2982 90),Z6895,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u43 Z519 43),Z4312,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u91 Z1599 91),Z5410,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2321 109),Z6382,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),(R Z7301 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R (R Z7738 u30 30) u92 92),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4732,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,Z5781,Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R Z6586 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z193,Z3759,Z193,Z193⟩,⟨(R (R Z1065 u22 22) u23 23),Z4945,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2044,Z6092,Z2044,Z2044⟩,⟨Z2787,Z6758,Z2787,Z2787⟩⟩,⟨⟨Z365,(R Z4078 u29 29),Z365,Z365⟩,⟨(R u90 Z1342 90),(R Z5267 u29 29),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2224 43),(R Z6272 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 Z3056 60),(R (R Z6973 u30 30) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z579,(R Z4362 u22 22),Z579,Z579⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5471 u22 22),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6422,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3306,(R (R Z7356 u16 16) u92 92),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z87,Z3606,(R (R Z7781 u30 30) u64 64),Z87⟩,⟨(R u90 Z927 90),Z4783,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1888,Z5868,Z1888,Z1888⟩,⟨(R u60 Z2643 60),Z6622,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u14 Z249 14),Z3816,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1130,(R Z5004 u29 29),Z1130,Z1130⟩,⟨Z2077,Z6148,Z2077,Z2077⟩,⟨(R u120 Z2867 120),(R Z6794 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z394,Z4192,Z394,Z394⟩,⟨(R (R u91 Z1409 91) u92 92),(R Z5317 u22 22),(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨(R u107 Z2241 107),(R Z6310 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3134 109),(R Z7036 u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4529 u29 29),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z5501 u22 22),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨Z2481,(R Z6464 u88 88),Z2481,Z2481⟩,⟨Z3353,(R Z7383 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z154,Z3652,Z154,Z154⟩,⟨Z989,(R Z4851 u29 29),Z989,Z989⟩,⟨Z1949,(R Z5992 u92 92),Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z6664,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3868,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1190 87),Z5030,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2093,(R Z6194 u92 92),Z2093,Z2093⟩,⟨(R u49 Z2908 49),(R Z6848 u30 30),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4270 u29 29),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1518,Z5374,Z1518,Z1518⟩,⟨(R u107 Z2275 107),Z6340,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3185,(R (R Z7178 u16 16) u92 92),Z3185,Z3185⟩⟩,⟨⟨Z724,Z4560,Z724,Z724⟩,⟨Z1768,(R Z5725 u29 29),Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z6510,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3417,(R Z7451 u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R (R Z7655 u30 30) u88 88),(R u65 Z26 65)⟩,⟨Z821,Z4675,Z821,Z821⟩,⟨(R u107 Z1819 107),Z5760,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z6560 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z181,Z3713,Z181,Z181⟩,⟨Z1018,(R Z4926 u29 29),Z1018,Z1018⟩,⟨Z1994,Z6052,Z1994,Z1994⟩,⟨Z2769,(R Z6712 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z342 87),(R Z4006 u29 29),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u91 (R u90 Z1281 90) 91),(R Z5215 u22 22),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨Z2204,(R Z6242 u16 16),Z2204,Z2204⟩,⟨(R u90 Z2992 90),(R Z6917 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4329 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u91 Z1604 91),(R (R Z5455 u22 22) u29 29),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2325 109),Z6394,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3260,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R Z7749 u92 92),(R u1 Z44 1)⟩,⟨Z883,(R Z4740 u29 29),Z883,Z883⟩,⟨Z1863,Z5796,Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z6594 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3764,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1072 87),Z4951,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2049,(R Z6106 u16 16),Z2049,Z2049⟩,⟨(R u120 Z2815 120),(R (R Z6767 u16 16) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4084,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1352 90),Z5271,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2228 107),(R Z6280 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6994 u92 92),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z589,(R Z4513 u29 29),Z589,Z589⟩,⟨Z1630,(R Z5475 u22 22),Z1630,Z1630⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6434,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3318,(R (R (R Z7361 u16 16) u64 64) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R (R Z7786 u30 30) u64 64),(R u1 Z100 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4793,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u45 Z1898 45),Z5962,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u120 Z2661 120),Z6632,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u14 Z265 14),Z3825,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1140,(R Z5010 u29 29),Z1140,Z1140⟩,⟨(R u120 Z2081 120),Z6158,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2872 120),Z6812,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4211 u29 29),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1430,(R Z5322 u22 22),Z1430,Z1430⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6318,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3143 109),(R Z7073 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4534 u29 29),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5709 u29 29),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2485,(R Z6472 u88 88),Z2485,Z2485⟩,⟨Z3375,(R (R Z7397 u16 16) u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3660,Z159,Z159⟩,⟨Z994,(R Z4857 u29 29),Z994,Z994⟩,⟨Z1959,Z6002,Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z6674,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z304,Z3876,Z304,Z304⟩,⟨(R u87 Z1194 87),Z5042,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6204,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2937 113),(R Z6854 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u14 Z477 14),Z4276,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u90 Z1550 90),Z5380,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u45 Z2308 45),(R Z6348 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3199,Z7196,Z3199,Z3199⟩⟩,⟨⟨(R Z749 u16 16),Z4572,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1772,(R Z5731 u29 29),Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z6522,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3434,(R (R Z7503 u30 30) u88 88),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,(R (R Z7538 u30 30) u64 64),(R u1 Z8 1)⟩,⟨Z773,Z4592,Z773,Z773⟩,⟨Z1779,(R Z5738 u29 29),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R Z6540 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z166,Z3675,Z166,Z166⟩,⟨Z999,Z4866,Z999,Z999⟩,⟨(R Z1968 u46 46),Z6016,(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨Z2731,(R Z6685 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R Z323 u23 23),Z3881,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5193 u22 22),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6216,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2952,Z6870,Z2952,Z2952⟩⟩,⟨⟨(R u90 Z499 90),Z4284,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1560,Z5385,Z1560,Z1560⟩,⟨(R u109 Z2313 109),(R Z6364 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3207,(R Z7277 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7667 u88 88),(R u65 Z32 65)⟩,⟨(R Z826 u78 78),Z4704,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1837,Z5768,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R Z6572 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z186,Z3724,Z186,Z186⟩,⟨(R (R Z1037 u88 88) u92 92),Z4931,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2012,Z6070,Z2012,Z2012⟩,⟨(R u120 Z2774 120),Z6725,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z353,Z4016,Z353,Z353⟩,⟨(R u91 Z1292 91),(R Z5258 u29 29),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 Z2214 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z6926 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4340 u22 22),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z5462 u22 22) u29 29),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2357 109),(R Z6404 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3293,(R (R Z7344 u16 16) u30 30),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3555,(R (R Z7758 u64 64) u92 92),(R u65 Z65 65)⟩,⟨(R (R Z908 u22 22) u26 26),Z4768,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1877,Z5822,Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z6604,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3773,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1084 87),(R Z4959 u22 22),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2056,(R Z6124 u88 88),Z2056,Z2056⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z6776 u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z380,Z4092,Z380,Z380⟩,⟨(R (R u90 Z1357 90) u92 92),Z5298,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2234 107),Z6294,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7008 u30 30) u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z604,(R Z4519 u29 29),Z604,Z604⟩,⟨Z1655,(R Z5487 u22 22),Z1655,Z1655⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6446 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3324,(R (R (R Z7369 u16 16) u30 30) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z968 87),(R Z4805 u22 22),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 Z1918 109),Z5972,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u124 124),Z6644,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,⟨(R Z1145 u88 88),Z5015,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2086,Z6178,Z2086,Z2086⟩,⟨(R u120 Z2883 120),(R (R Z6828 u64 64) u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4230,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1494,(R Z5365 u29 29),Z1494,Z1494⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6326,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3153,(R (R Z7128 u30 30) u92 92),Z3153,Z3153⟩⟩,⟨⟨(R u109 Z664 109),(R Z4548 u29 29),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1731,(R Z5716 u29 29),Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R Z6488 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3393,(R (R Z7425 u30 30) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R (R Z7645 u88 88) u92 92),(R u65 Z19 65)⟩,⟨Z808,Z4620,Z808,Z808⟩,⟨Z1784,(R Z5746 u29 29),Z1784,Z1784⟩,⟨(R u49 Z2526 49),(R Z6546 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z174,Z3682,Z174,Z174⟩,⟨Z1003,Z4882,Z1003,Z1003⟩,⟨Z1982,(R Z6026 u64 64),Z1982,Z1982⟩,⟨(R Z2755 u56 56),Z6692,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z331,Z3885,Z331,Z331⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),Z5202,(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨(R Z2176 u46 46),Z6226,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z2971 u26 26),(R Z6885 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z507 u78 78),Z4294,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1582,Z5403,Z1582,Z1582⟩,⟨(R u109 Z2317 109),Z6376,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,(R (R Z7295 u16 16) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R (R Z7735 u30 30) u92 92),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4708,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,Z5774,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z6580 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z3739,Z190,Z190⟩,⟨Z1042,Z4942,Z1042,Z1042⟩,⟨Z2020,Z6080,Z2020,Z2020⟩,⟨Z2779,(R Z6739 u30 30),Z2779,Z2779⟩⟩,⟨⟨Z359,Z4057,Z359,Z359⟩,⟨(R u90 Z1339 90),(R Z5262 u29 29),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2219 43),(R Z6264 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z6930 u16 16),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z565,(R Z4348 u22 22),Z565,Z565⟩,⟨(R u87 Z1613 87),(R Z5466 u22 22),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2363 109),(R Z6414 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3300,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3581,(R Z7770 u30 30),(R u65 Z69 65)⟩,⟨(R u90 Z923 90),Z4775,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1885,Z5842,Z1885,Z1885⟩,⟨(R u60 Z2636 60),Z6616,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,(R Z4965 u22 22),Z1127,Z1127⟩,⟨Z2064,Z6138,Z2064,Z2064⟩,⟨(R u87 Z2828 87),(R Z6784 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,⟨(R u91 Z1401 91),Z5306,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u107 Z2238 107),(R Z6304 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3113 45),Z7025,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z613,(R Z4523 u29 29),Z613,Z613⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5494 u22 22),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨Z2477,(R (R Z6456 u88 88) u92 92),Z2477,Z2477⟩,⟨Z3328,(R (R Z7376 u16 16) u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z148,Z3635,Z148,Z148⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z4812 u22 22),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u109 Z1931 109),(R Z5984 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z6654,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3863,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1187 87),Z5023,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2090,(R Z6186 u88 88),Z2090,Z2090⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z6843 u92 92),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4254 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1515,(R Z5371 u29 29),Z1515,Z1515⟩,⟨(R u107 Z2270 107),Z6334,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7161,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),Z4554,(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,⟨Z1754,(R Z5720 u29 29),Z1754,Z1754⟩,⟨(R u113 Z2506 113),(R Z6498 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3399,(R Z7447 u92 92),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R (R Z7650 u88 88) u92 92),(R u65 Z23 65)⟩,⟨Z812,Z4644,Z812,Z812⟩,⟨(R u43 Z1801 43),Z5755,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2530 49),(R Z6554 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3708,Z178,Z178⟩,⟨Z1007,Z4903,Z1007,Z1007⟩,⟨Z1991,Z6044,Z1991,Z1991⟩,⟨(R u120 Z2762 120),Z6702,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u87 Z336 87),Z3976,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5212 u22 22),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨Z2201,(R Z6234 u16 16),Z2201,Z2201⟩,⟨Z2989,(R Z6900 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4325 u22 22) u29 29),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u87 Z1600 87),Z5411,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2322 109),Z6386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),(R Z7314 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R (R (R Z7740 u30 30) u64 64) u92 92),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4734,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,Z5782,Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R Z6588 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z194,Z3760,Z194,Z194⟩,⟨(R (R Z1067 u22 22) u29 29),Z4946,(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z2046,Z6096,Z2046,Z2046⟩,⟨Z2801,(R Z6764 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z366,(R Z4079 u29 29),Z366,Z366⟩,⟨(R u90 Z1343 90),Z5268,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2225 43),(R Z6273 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 Z3061 60),(R Z6976 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4364 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1617 91),(R Z5472 u22 22),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6424,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u120 Z3310 120),(R (R Z7357 u16 16) u92 92),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z88,Z3608,(R Z7782 u30 30),Z88⟩,⟨Z928,(R Z4784 u22 22),Z928,Z928⟩,⟨Z1889,Z5956,Z1889,Z1889⟩,⟨(R u60 Z2648 60),Z6624,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u14 Z256 14),Z3817,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1131,(R Z5005 u29 29),Z1131,Z1131⟩,⟨(R u120 Z2078 120),Z6152,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2868 120),(R Z6796 u92 92),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z397,(R Z4196 u22 22),Z397,Z397⟩,⟨(R (R u91 Z1410 91) u92 92),(R Z5318 u22 22),(R (R u91 Z1410 91) u92 92),(R (R u91 Z1410 91) u92 92)⟩,⟨Z2242,(R Z6312 u92 92),Z2242,Z2242⟩,⟨(R u109 Z3137 109),(R (R Z7056 u16 16) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4530 u29 29),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1677 u88 88) u92 92),(R Z5502 u22 22),(R (R Z1677 u88 88) u92 92),(R (R Z1677 u88 88) u92 92)⟩,⟨Z2482,(R Z6466 u88 88),Z2482,Z2482⟩,⟨Z3357,(R Z7386 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z155,Z3653,Z155,Z155⟩,⟨Z990,(R Z4852 u29 29),Z990,Z990⟩,⟨Z1953,(R Z5994 u30 30),Z1953,Z1953⟩,⟨(R u113 Z2712 113),Z6665,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3873,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1191 87),Z5035,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2094 120),(R Z6196 u92 92),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u49 Z2911 49),(R Z6849 u30 30),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4271 u29 29),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u90 Z1546 90),Z5375,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u107 Z2277 107),Z6342,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3195,(R Z7180 u16 16),Z3195,Z3195⟩⟩,⟨⟨(R Z746 u16 16),Z4566,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1769,(R Z5726 u29 29),Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z6514,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3418,(R (R Z7452 u64 64) u92 92),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R (R Z7656 u30 30) u88 88),(R u65 Z27 65)⟩,⟨Z822,Z4676,Z822,Z822⟩,⟨(R u107 Z1827 107),Z5762,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6562 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,Z3715,Z182,Z182⟩,⟨Z1019,Z4927,Z1019,Z1019⟩,⟨Z1995,(R Z6056 u88 88),Z1995,Z1995⟩,⟨Z2770,Z6713,Z2770,Z2770⟩⟩,⟨⟨(R u87 Z343 87),(R Z4007 u29 29),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 (R u90 Z1283 90) 91),(R Z5216 u22 22),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨Z2205,(R Z6244 u16 16),Z2205,Z2205⟩,⟨(R Z2993 u124 124),(R (R Z6920 u16 16) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4330 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1605 91),(R (R Z5456 u22 22) u29 29),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2326 109),Z6396,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3261,(R (R Z7336 u16 16) u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R Z7750 u92 92),(R u1 Z45 1)⟩,⟨(R (R Z904 u22 22) u26 26),Z4741,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1866,Z5801,Z1866,Z1866⟩,⟨(R u113 Z2604 113),(R Z6596 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1076,(R (R Z4955 u22 22) u29 29),Z1076,Z1076⟩,⟨Z2050,(R Z6108 u16 16),Z2050,Z2050⟩,⟨(R u120 Z2816 120),(R (R Z6770 u16 16) u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4085,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1353 90),Z5275,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2229 107),(R Z6282 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6995 u92 92),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4514 u29 29),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5479 u22 22),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6436,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3320,(R (R Z7362 u16 16) u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,Z7818,(R u65 Z115 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4798,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u45 Z1899 45),Z5964,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u120 Z2666 120),Z6634,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z270 u22 22),Z3830,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1141,(R Z5011 u29 29),Z1141,Z1141⟩,⟨Z2082,(R Z6168 u64 64),Z2082,Z2082⟩,⟨(R u120 Z2874 120),(R (R Z6819 u88 88) u92 92),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4212 u29 29),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u60 Z1431 60),(R Z5325 u22 22),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2246 43),Z6320,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),(R Z7086 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4536 u29 29),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5710 u29 29),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2486,(R Z6476 u88 88),Z2486,Z2486⟩,⟨Z3378,(R Z7399 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z160,Z3668,Z160,Z160⟩,⟨Z995,(R Z4858 u29 29),Z995,Z995⟩,⟨Z1962,Z6005,Z1962,Z1962⟩,⟨(R u113 Z2719 113),Z6676,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z307,Z3877,Z307,Z307⟩,⟨(R (R u87 Z1195 87) u88 88),Z5045,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6206,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2942,(R (R Z6855 u30 30) u64 64),Z2942,Z2942⟩⟩,⟨⟨(R Z483 u26 26),Z4278,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1552 90),Z5381,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u45 Z2309 45),Z6350,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3200,(R Z7232 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z752,Z4582,Z752,Z752⟩,⟨Z1774,(R Z5732 u29 29),Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z6526,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3436,(R Z7507 u88 88),Z3436,Z3436⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40375 ok40375)
