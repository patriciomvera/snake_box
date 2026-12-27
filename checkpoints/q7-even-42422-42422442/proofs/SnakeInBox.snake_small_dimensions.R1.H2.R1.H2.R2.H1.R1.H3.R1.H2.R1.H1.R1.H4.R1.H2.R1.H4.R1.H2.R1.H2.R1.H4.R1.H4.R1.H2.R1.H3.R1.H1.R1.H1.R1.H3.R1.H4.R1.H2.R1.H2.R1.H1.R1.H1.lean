import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s36834 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 1044936279962452104) (lf 9298023796645367906344) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7315431437) (lf 8707691956389057855526) (lf 7315431437) (lf 7315431437)) (lf 1135039063399366828)) (node (node (lf 110512261111943) (lf 11274616867) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325524299813) (lf 8560136001704948105224) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544308438262711230532) (lf 130855037943876) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 139104933028083)) (node (node (lf 9731956877) (lf 954873085252239432) (lf 9731956877) (lf 9731956877)) (node (lf 12684976283) (lf 101164599672846) (lf 12684976283) (lf 12684976283)) (node (lf 16980386013) (lf 129757942218856) (lf 16980386013) (lf 16980386013)) (lf 2072827)) (node (node (lf 123158188507280) (lf 136350985551916) (lf 123158188507280) (lf 123158188507280)) (node (lf 1663171) (lf 130851816718356) (lf 1663171) (lf 1663171)) (lf 66528037642313) (lf 3490073))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 7822320306140008218676) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858300559) (lf 107763548586026) (lf 114912858300559) (lf 114912858300559)) (lf 140203773485263)) (node (node (lf 13624254603) (lf 13422362691) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 81373255860236) (lf 134702591025317) (lf 134702591025317)) (node (lf 188024407916614) (lf 6936804531906789441586) (lf 188024407916614) (lf 188024407916614)) (lf 9298276040563618513108)) (node (node (lf 801725406134829203) (lf 109960827043856) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 68723570810925) (lf 8707800029585975410702) (lf 68723570810925) (lf 68723570810925)) (lf 1990885) (lf 139105067180221)) (node (node (lf 99517413531813) (lf 131954281152576) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302198343) (lf 103365099356196) (lf 5302198343) (lf 5302198343)) (lf 132506789388457) (lf 3162419))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 4228210727) (lf 6051162634893771505672) (lf 4228210727) (lf 4228210727)) (node (lf 53331750412361) (lf 129753781469226) (lf 53331750412361) (lf 53331750412361)) (lf 1657386792662138960)) (node (node (lf 94567664820362) (lf 16107044931) (lf 94567664820362) (lf 94567664820362)) (node (lf 1515577) (lf 97865930522636) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 107764488110136) (lf 8120901705) (lf 8120901705)) (lf 17114783975)) (node (node (lf 86871553228934) (lf 8855337954478412857360) (lf 86871553228934) (lf 86871553228934)) (node (lf 532543) (lf 6567806583544469602324) (lf 532543) (lf 532543)) (lf 7852630117) (lf 14093884496544902529086)) (node (node (lf 127004935774343) (lf 139651802185806) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729796874249) (lf 9002839860469435924516) (lf 57729796874249) (lf 57729796874249)) (lf 7449960491) (lf 3522881))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 31339638579237) (lf 7231889363602151653384) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573321) (lf 1507384) (lf 123709085573321) (lf 123709085573321)) (lf 16443662515)) (node (node (lf 711647915559436422) (lf 1080971123556745246) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8120705081) (lf 101164465455116) (lf 8120705081) (lf 8120705081)) (node (lf 1558312547454107674) (lf 8560172060188781084734) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 136905641107641)) (node (node (lf 157234323775514) (lf 105564391079976) (lf 157234323775514) (lf 157234323775514)) (node (lf 1441187619047702584) (lf 97866467393556) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449944167) (lf 3211529)) (node (node (lf 57728185999369) (lf 7600815249972386922526) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906121) (lf 130852890460196) (lf 128107668906121) (lf 128107668906121)) (lf 68727060930605) (lf 3391821)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 1053936882281627786) (lf 9150395803058917769260) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249124504285802479628) (lf 103365233573926) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 7584211047)) (node (node (lf 110512261177481) (lf 11543085091) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716973740197) (lf 8560145008904202862600) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 130855843250256) (lf 134704738771093) (lf 134704738771093)) (lf 139104664576181)) (node (node (lf 9731940489) (lf 1008922875703066708) (lf 9731940489) (lf 9731940489)) (node (lf 12819194011) (lf 114358739402766) (lf 12819194011) (lf 12819194011)) (lf 1585320401323098192) (lf 2056435)) (node (node (lf 352291) (lf 109963242962996) (lf 352291) (lf 352291)) (node (lf 6778691653) (lf 6789149506826970382372) (lf 6778691653) (lf 6778691653)) (lf 108807751488355205487820840) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3342697) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884139) (lf 9372080995515052818484) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717199) (lf 134151828045866) (lf 131405532717199) (lf 131405532717199)) (lf 1080995317913796814)) (node (node (lf 13624500363) (lf 13825065027) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 6789140486433576091660) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023623) (lf 9002857882564526833714) (lf 2023623) (lf 2023623)) (lf 9298262528114529304756)) (node (node (lf 5704687637) (lf 131951059927056) (lf 5704687637) (lf 5704687637)) (node (lf 12953559221) (lf 129751902421006) (lf 12953559221) (lf 12953559221)) (lf 1990887) (lf 139104127525053)) (node (node (lf 125906229469349) (lf 113263120072776) (lf 125906229469349) (lf 125906229469349)) (node (lf 13490512007) (lf 129753378816036) (lf 13490512007) (lf 13490512007)) (lf 136905372803273) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 7449436175) (lf 78074452492296) (lf 7449436175) (lf 7449436175)) (node (lf 53331750412305) (lf 104465550524466) (lf 53331750412305) (lf 53331750412305)) (lf 132507192074449)) (node (node (lf 17043571204103) (lf 16643981379) (lf 17043571204103) (lf 17043571204103)) (node (lf 8120639541) (lf 107761535320076) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 127555697705016) (lf 14564368585) (lf 14564368585)) (lf 66528306077753)) (node (node (lf 153937533927444) (lf 98966650126366) (lf 153937533927444) (lf 153937533927444)) (node (lf 8523358271) (lf 93468420816916) (lf 8523358271) (lf 8523358271)) (lf 15906709733) (lf 140204243271870)) (node (node (lf 1035920284480454790) (lf 138552693194836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485861384) (lf 8560136017098110894116) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726091) (lf 3260741))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 33538661834773) (lf 103363220307976) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709085573265) (lf 127555966140476) (lf 123709085573265) (lf 123709085573265)) (lf 2007157)) (node (node (lf 927828394321764486) (lf 810740302842593320) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 136901614280873) (lf 107761535320076) (lf 136901614280873) (lf 136901614280873)) (node (lf 2056395) (lf 134153170223166) (lf 2056395) (lf 2056395)) (lf 1121531563521802424)) (node (node (lf 12819095707) (lf 123156577386536) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028280) (lf 9002839851673342902292) (lf 175926223028280) (lf 175926223028280)) (lf 6912794663) (lf 3375377)) (node (node (lf 101716168335497) (lf 7600833264370896437278) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262138234951729288) (lf 103365233573926) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091627) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 8265042159511796252716) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523106831) (lf 8560172046994641551398) (lf 44535523106831) (lf 44535523106831)) (lf 8523735147)) (node (node (lf 900812293645844612) (lf 12080021539) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460787) (lf 114358336749576) (lf 134702859460787) (lf 134702859460787)) (node (lf 1098999269854716100) (lf 130857453863016) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 139104933028021)) (node (node (lf 936828446616682632) (lf 1135039060579942512) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1126004373065187482) (lf 7010591488410552565774) (lf 1126004373065187482) (lf 1126004373065187482)) (lf 15101305049) (lf 14020088513050675347548)) (node (node (lf 1400995) (lf 131953475846196) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 91270471270436) (lf 125907571875973) (lf 125907571875973)) (lf 136905372803303) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 9298276011418640646208) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071971074416656526) (lf 97867943788586) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1974385)) (node (node (lf 3020038157) (lf 14227767363) (lf 3020038157) (lf 3020038157)) (node (lf 9002857884217955877012) (lf 9002749775282748817420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 129754318340146) (lf 1777753) (lf 1777753)) (lf 991351)) (node (node (lf 98966046916740) (lf 9150296708473952649232) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091061) (lf 6789140490831622602772) (lf 16980091061) (lf 16980091061)) (lf 1925283) (lf 1139548160517701820)) (node (node (lf 8412526040113757855906) (lf 136352864600136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 6789203550022498926628) (lf 1646665) (lf 1646665)) (lf 9150666052579048063176) (lf 3244349))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 8559955857719852957704) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 1458226) (lf 5436416017) (lf 5436416017)) (lf 1085498367919587536)) (node (node (lf 2080497671) (lf 16912449603) (lf 2080497671) (lf 2080497671)) (node (lf 466985) (lf 130851279847436) (lf 466985) (lf 466985)) (node (lf 16711885001) (lf 7674728343549600366652) (lf 16711885001) (lf 16711885001)) (lf 113643491687329514818043960)) (node (node (lf 2080595979) (lf 116558836432926) (lf 2080595979) (lf 2080595979)) (node (lf 8523341855) (lf 104463537258516) (lf 8523341855) (lf 8523341855)) (lf 16443613413) (lf 3227907)) (node (node (lf 22542605918217) (lf 138553498501216) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 104464611000356) (lf 114912455614601) (lf 114912455614601)) (lf 16040943787) (lf 3293511))) (node (node (node (lf 1140924421) (lf 878294295977984016) (lf 1140924421) (lf 1140924421)) (node (lf 64324987412501) (lf 127552476479496) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178546321) (lf 1540156) (lf 132505178546321) (lf 132505178546321)) (lf 68727597867109)) (node (node (lf 44531361898509) (lf 954870335466537012) (lf 44531361898509) (lf 44531361898509)) (node (lf 136351858458792) (lf 134149814779916) (lf 136351858458792) (lf 136351858458792)) (node (lf 1810525) (lf 129755526299716) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 855771350710796430) (lf 139649252048936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575609) (lf 8560136008302017871892) (lf 12953575609) (lf 12953575609)) (lf 15638257831) (lf 3522833)) (node (node (lf 128105521160357) (lf 9150666011339979096094) (lf 128105521160357) (lf 128105521160357)) (node (lf 647243) (lf 127554489745446) (lf 647243) (lf 647243)) (lf 132507057823917) (lf 3490127)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 8265006135112823734324) (lf 33538124849165) (lf 33538124849165)) (node (lf 12322920481182758551566) (lf 97867943788586) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 132507192090831)) (node (node (lf 2885787659) (lf 12886237248) (lf 2885787659) (lf 2885787659)) (node (lf 103916265447589) (lf 134149546344456) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653250196) (lf 1933420) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 139104664461525)) (node (node (lf 10403094675) (lf 92368640737296) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 8781505941087655018510) (lf 1548349) (lf 1548349)) (lf 843877) (lf 114852565098911132447113276)) (node (node (lf 88255274414894044227608610) (lf 109964048269376) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026930679425286276) (lf 8707628904894762926116) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 136904835915945) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 8265096221399022469198) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465225) (lf 8707709972986590625834) (lf 5436465225) (lf 5436465225)) (lf 62129722695761)) (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (node (lf 1396149973103820838) (lf 93467883945996) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 729173) (lf 103366441533496) (lf 729173) (lf 729173)) (lf 16712130803)) (node (node (lf 954862087049461892) (lf 9150395787665754980368) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139101174472877) (lf 8560027921910960783380) (lf 139101174472877) (lf 139101174472877)) (lf 1876069) (lf 1720444884832141422)) (node (node (lf 1368103) (lf 123159127523406) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 97867541135396) (lf 57729259986953) (lf 57729259986953)) (lf 9150666052579047833768) (lf 3408193))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 16308920467) (lf 91268592222216) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192777) (lf 114361557975096) (lf 62128917192777) (lf 62128917192777)) (lf 1990771)) (node (node (lf 113809185431687) (lf 17046683715) (lf 113809185431687) (lf 113809185431687)) (node (lf 66524816023605) (lf 9002812825677532119052) (lf 66524816023605) (lf 66524816023605)) (node (lf 761883) (lf 127555966140476) (lf 761883) (lf 761883)) (lf 136905775554745)) (node (node (lf 1269907) (lf 138549069316126) (lf 1269907) (lf 1269907)) (node (lf 140200686117023) (lf 1212436) (lf 140200686117023) (lf 140200686117023)) (lf 16443547813) (lf 3318163)) (node (node (lf 57727112241161) (lf 139654083887216) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 8781587017975575740452) (lf 114912455598217) (lf 114912455598217)) (lf 68727060930667) (lf 3424585))) (node (node (node (lf 4899282953) (lf 1135014318145765392) (lf 4899282953) (lf 4899282953)) (node (lf 31339638464533) (lf 1114120) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898670224) (lf 1556542) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 66528305913909)) (node (node (lf 1225023080250851340) (lf 1144013272338382900) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819341483) (lf 81373390077966) (lf 12819341483) (lf 12819341483)) (node (lf 761941) (lf 127557308317776) (lf 761941) (lf 761941)) (lf 8523833451)) (node (node (lf 15101075601) (lf 113261241024556) (lf 15101075601) (lf 15101075601)) (node (lf 581699) (lf 7674728321559367811092) (lf 581699) (lf 581699)) (lf 16577781927) (lf 3375385)) (node (node (lf 1044936279962468516) (lf 8264952085320225423400) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1053955576127045770) (lf 1359910) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 9298240007368016167084) (lf 3424597))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 9371810772940340330536) (lf 1400875) (lf 1400875)) (node (lf 12249124504285802479684) (lf 101166210285606) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 1957999)) (node (node (lf 92918464454789) (lf 11275624488) (lf 92918464454789) (lf 92918464454789)) (node (lf 64325524299797) (lf 103363220307976) (lf 64325524299797) (lf 64325524299797)) (node (lf 12544200349672429617172) (lf 1605700) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 136905641320661)) (node (node (lf 9731956873) (lf 1008916278633300040) (lf 9731956873) (lf 9731956873)) (node (lf 16845873323) (lf 103363622961166) (lf 16845873323) (lf 16845873323)) (node (lf 16980353237) (lf 130857453863016) (lf 16980353237) (lf 16980353237)) (lf 17114816755)) (node (node (lf 15033958544) (lf 138550008840236) (lf 15033958544) (lf 15033958544)) (node (lf 1613893) (lf 134150351650836) (lf 1613893) (lf 1613893)) (lf 66528037642281) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3178857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 9150485879449511854132) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405666967751) (lf 114360618450986) (lf 131405666967751) (lf 131405666967751)) (lf 140203773452495)) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025301) (lf 6272631652368769122316) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777863) (lf 9002839868166017318962) (lf 1777863) (lf 1777863)) (lf 9298276040563618513076)) (node (node (lf 1220629) (lf 113259361976336) (lf 1220629) (lf 1220629)) (node (lf 1423172670715232300) (lf 8781587005880947834894) (lf 1423172670715232300) (lf 1423172670715232300)) (lf 1876163) (lf 139104664527069)) (node (node (lf 95119098552453) (lf 136352327729216) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 104464611000356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136904835899593) (lf 3195187))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 2886000655) (lf 76974940848136) (lf 2886000655) (lf 2886000655)) (node (lf 62127843434569) (lf 134151828045866) (lf 62127843434569) (lf 62127843434569)) (lf 1657386792527921232)) (node (node (lf 94567463469188) (lf 16107724912) (lf 94567463469188) (lf 94567463469188)) (node (lf 4362543157) (lf 101164465455116) (lf 4362543157) (lf 4362543157)) (node (lf 729161) (lf 8707800052675719594040) (lf 729161) (lf 729161)) (lf 1144050661371822310)) (node (node (lf 3825377289) (lf 8855364976076177129488) (lf 3825377289) (lf 3825377289)) (node (lf 4362592287) (lf 6789167512429386874900) (lf 4362592287) (lf 4362592287)) (lf 7852564549) (lf 140204511772910)) (node (node (lf 92370185240710) (lf 123159530176596) (lf 92370185240710) (lf 92370185240710)) (node (lf 99135754527527676485877828) (lf 101166076067876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 109412288176133265261412394) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579221) (lf 93467615510536) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178595529) (lf 104466221613116) (lf 132505178595529) (lf 132505178595529)) (lf 16577880243)) (node (node (lf 7600770206283894702214) (lf 1134996726899245086) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639529) (lf 8707709956493916209164) (lf 8120639529) (lf 8120639529)) (node (lf 1810635) (lf 8560226103384309628990) (lf 1810635) (lf 1810635)) (lf 136904835801273)) (node (node (lf 157234323775502) (lf 109962437656616) (lf 157234323775502) (lf 157234323775502)) (node (lf 1441187619047702584) (lf 6936804515414115024916) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274567) (lf 3293449)) (node (node (lf 10920940896786378424328) (lf 8264898036627138740254) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8560262142083443769540) (lf 134151425392676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584194605) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 9297969755648862617644) (lf 1417261) (lf 1417261)) (node (lf 12249124504285399777292) (lf 7231979452087373643814) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 69826572574799)) (node (node (lf 756683911430455428) (lf 11544059948) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 101716973740181) (lf 7674728314962298044424) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 134154378182736) (lf 134705007206597) (lf 134705007206597)) (lf 134706483601589)) (node (node (lf 114908697043081) (lf 1135023667417153620) (lf 114908697043081) (lf 114908697043081)) (node (lf 16845889707) (lf 127552879132686) (lf 16845889707) (lf 16845889707)) (lf 1585320401323098192) (lf 2056427)) (node (node (lf 417827) (lf 113261777895476) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 8560036937906308562980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 108807456308923179341512744) (lf 3473695))) (node (node (node (lf 2483101701) (lf 3359083) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 8265042170506912530496) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532684431) (lf 1392682) (lf 131405532684431) (lf 131405532684431)) (lf 1144046262788374734)) (node (node (lf 7453250302387237781643) (lf 13826023502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 6936714439023520940044) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1630359) (lf 103366038880306) (lf 1630359) (lf 1630359)) (lf 9298276040562678857908)) (node (node (lf 10182981059645083369476) (lf 136349106503696) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953559213) (lf 130851414065166) (lf 12953559213) (lf 12953559213)) (lf 1892547) (lf 1139548161054703836)) (node (node (lf 99517413499013) (lf 116561655005256) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503843527) (lf 130852890460196) (lf 15503843527) (lf 15503843527)) (lf 136905372803241) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 7449403407) (lf 78074452492296) (lf 7449403407) (lf 7449403407)) (node (lf 62127843434513) (lf 114361155321906) (lf 62127843434513) (lf 62127843434513)) (lf 132507057856721)) (node (node (lf 2080514063) (lf 16644595832) (lf 2080514063) (lf 2080514063)) (node (lf 4362543145) (lf 114358605185036) (lf 4362543145) (lf 4362543145)) (node (lf 16711885013) (lf 129754720993336) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164312)) (node (node (lf 153937533927432) (lf 105563719991326) (lf 153937533927432) (lf 153937533927432)) (node (lf 69823350956063) (lf 97866467393556) (lf 69823350956063) (lf 69823350956063)) (lf 16443580645) (lf 1148555360443678910)) (node (node (lf 126455045701766) (lf 139652204838996) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455614661) (lf 8707709969688055742500) (lf 114912455614661) (lf 114912455614661)) (lf 15906726059) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299827) (lf 104462731952136) (lf 64325524299827) (lf 64325524299827)) (node (lf 132505178595473) (lf 129754989428796) (lf 132505178595473) (lf 132505178595473)) (lf 68727597867123)) (node (node (lf 927828394254614662) (lf 900827139132686376) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136902151184553) (lf 114358605185036) (lf 136902151184553) (lf 136902151184553)) (node (lf 1663131) (lf 8781587035567761784900) (lf 1663131) (lf 1663131)) (lf 9187586568371679461560)) (node (node (lf 10671546511) (lf 131952670539816) (lf 10671546511) (lf 10671546511)) (node (lf 175926223011896) (lf 101165002326036) (lf 175926223011896) (lf 175926223011896)) (lf 16040927463) (lf 3440913)) (node (node (lf 128105521160359) (lf 8855211861385427648542) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443769480) (lf 104464745218086) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057873069) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 33538124898317) (lf 8265069181109560524844) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197523471) (lf 114360350015526) (lf 61028197523471) (lf 61028197523471)) (lf 8523735143)) (node (node (lf 900812294115631238) (lf 12080930868) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 99517816152213) (lf 8781695088973470040072) (lf 99517816152213) (lf 99517816152213)) (node (lf 990910679573102740) (lf 1900648) (lf 990910679573102740) (lf 990910679573102740)) (lf 136905641205973)) (node (node (lf 1812111379) (lf 1144046259834699888) (lf 1812111379) (lf 1812111379)) (node (lf 1126004373065121946) (lf 7674674275065304383502) (lf 1126004373065121946) (lf 1126004373065121946)) (lf 15101305041) (lf 14020088513050675347516)) (node (node (lf 1466531) (lf 136351522422836) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 93469494558756) (lf 125908377182341) (lf 125908377182341)) (lf 132506789404873) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884109) (lf 8265069196502723313736) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071971074416623758) (lf 8707691958588081111082) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 62129856946281)) (node (node (lf 3020005381) (lf 14228676692) (lf 3020005381) (lf 3020005381)) (node (lf 9002857885867424645268) (lf 91268860657676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288981) (lf 130853829984306) (lf 6510288981) (lf 6510288981)) (lf 8523800691)) (node (node (lf 116558232961156) (lf 7084306408210998558736) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980091053) (lf 6936714443421567451156) (lf 16980091053) (lf 16980091053)) (lf 1990851) (lf 9335178535360133824700)) (node (node (lf 8412490009117514285188) (lf 138551887888456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 6936777502612443775012) (lf 57729259987013) (lf 57729259987013)) (lf 9150666052579048063144) (lf 3277117))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 11289920812058490978322) (lf 81372987424776) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 7584096337) (lf 103366441533496) (lf 7584096337) (lf 7584096337)) (lf 132507124990160)) (node (node (lf 5301854223) (lf 16913031292) (lf 5301854223) (lf 5301854223)) (node (lf 8120639529) (lf 134149814779916) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867454554312) (lf 8560172059089269456956) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 13872496543862660726840)) (node (node (lf 10671579283) (lf 123155906297886) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 114359142055956) (lf 8523341855) (lf 8523341855)) (lf 15906676933) (lf 3260675)) (node (node (lf 57727112241189) (lf 139653010145376) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 8560172045895129923620) (lf 128106595147913) (lf 128106595147913)) (lf 16846250155) (lf 3342663))) (node (node (node (lf 4899020805) (lf 878300893047848976) (lf 4899020805) (lf 4899020805)) (node (lf 33538930286629) (lf 129751499767816) (lf 33538930286629) (lf 33538930286629)) (node (lf 132506252353681) (lf 127556100358206) (lf 132506252353681) (lf 132506252353681)) (lf 68727597867093)) (node (node (lf 44531361898505) (lf 1008905283517022260) (lf 44531361898505) (lf 44531361898505)) (node (lf 136352328261800) (lf 6051198666989325418510) (lf 136352328261800) (lf 136352328261800)) (node (lf 6510321749) (lf 130855037943876) (lf 6510321749) (lf 6510321749)) (lf 8523849851)) (node (node (lf 12953313425) (lf 98967589650476) (lf 12953313425) (lf 12953313425)) (node (lf 12953559225) (lf 9002857866071852417044) (lf 12953559225) (lf 12953559225)) (lf 16577847527) (lf 3178773)) (node (node (lf 128104447385737) (lf 9372062969021915398174) (lf 128104447385737) (lf 128104447385737)) (node (lf 876619) (lf 129753513033766) (lf 876619) (lf 876619)) (lf 139104396091565) (lf 3539279)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 59927477723173) (lf 9150449850652492824628) (lf 59927477723173) (lf 59927477723173)) (node (lf 12322920481182758518798) (lf 101166478721066) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 140203907735783)) (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447573) (lf 78074720927756) (lf 103916265447573) (lf 103916265447573)) (node (lf 729159) (lf 134156391448686) (lf 729159) (lf 729159)) (lf 139104664461493)) (node (node (lf 12013707411) (lf 94567664025616) (lf 12013707411) (lf 12013707411)) (node (lf 35738221977645) (lf 9002866869972572291086) (lf 35738221977645) (lf 35738221977645)) (lf 106994141370981130044981282) (lf 14020088509751603462204)) (node (node (lf 88255274378863047984037892) (lf 113262583201856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 93469494558756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 128108608430249) (lf 3424553))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 8855446074954330406990) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223439) (lf 103365502009386) (lf 6510223439) (lf 6510223439)) (lf 13577312605488510992464)) (node (node (lf 774698310208405636) (lf 15033983072) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396180759832100914) (lf 6789167508031340363788) (lf 1396180759832100914) (lf 1396180759832100914)) (node (lf 6510288969) (lf 7231979461982978293816) (lf 6510288969) (lf 6510288969)) (lf 17114800375)) (node (node (lf 116560313360516) (lf 9371756716550672252944) (lf 116560313360516) (lf 116560313360516)) (node (lf 139100905971885) (lf 9002749779680795328532) (lf 139100905971885) (lf 139100905971885)) (lf 7852597349) (lf 1720444884832141374)) (node (node (lf 335911) (lf 131955220676686) (lf 335911) (lf 335911)) (node (lf 57729796874309) (lf 6936804524210208047140) (lf 57729796874309) (lf 57729796874309)) (lf 9150666052578913616040) (lf 3440961))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 1089970077883973778) (lf 6789149491433807593480) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750363153) (lf 127555697705016) (lf 53331750363153) (lf 53331750363153)) (lf 7852679219)) (node (node (lf 113810124972175) (lf 17047249022) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 97865930522636) (lf 8120639541) (lf 8120639541)) (node (lf 1007691) (lf 129754989428796) (lf 1007691) (lf 1007691)) (lf 136905775456441)) (node (node (lf 1269899) (lf 139648580960286) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 6789203541226405904404) (lf 17114325151) (lf 17114325151)) (lf 15369543845) (lf 3326211)) (node (node (lf 31338833158153) (lf 138555109113976) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 114360215797796) (lf 128107668906181) (lf 128107668906181)) (lf 8389501035) (lf 3457353))) (node (node (node (lf 79791760605864921497911300) (lf 10603487262) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325255864357) (lf 101164197019656) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898621072) (lf 114362363281476) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 68727329300533)) (node (node (lf 1225023080250851336) (lf 1080971125838446656) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12819341467) (lf 90169483231246) (lf 12819341467) (lf 12819341467)) (node (lf 8389369941) (lf 129756331606096) (lf 8389369941) (lf 8389369941)) (lf 17114833147)) (node (node (lf 12886196368) (lf 116559775957036) (lf 12886196368) (lf 12886196368)) (node (lf 614467) (lf 107762072190996) (lf 614467) (lf 614467)) (lf 15503777959) (lf 3408153)) (node (node (lf 1044928033423917192) (lf 7379562412976084877352) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7315529797) (lf 97867675353126) (lf 7315529797) (lf 7315529797)) (lf 1080994218402152620) (lf 3473749))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 7600869300864496861228) (lf 11611234443) (lf 11611234443)) (node (lf 12249052440094292082700) (lf 7231970444888118886438) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 69826572574827)) (node (node (lf 110510650499205) (lf 11274838056) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987297813) (lf 7231979435594699227144) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262711230484) (lf 127557308317776) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 136905641320629)) (node (node (lf 114908697059465) (lf 1135017070347386952) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819259563) (lf 104463134605326) (lf 12819259563) (lf 12819259563)) (node (lf 138553499295956) (lf 134156391448686) (lf 138553499295956) (lf 138553499295956)) (lf 17114816747)) (node (node (lf 303139) (lf 139649520484396) (lf 303139) (lf 303139)) (node (lf 5704851525) (lf 6272640672762163413028) (lf 5704851525) (lf 5704851525)) (lf 62129453998121) (lf 3359007))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 9371873829932193398836) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 127554758180906) (lf 131405666967695) (lf 131405666967695)) (lf 9372026984762366017742)) (node (node (lf 13624270987) (lf 13825064995) (lf 13624270987) (lf 13624270987)) (node (lf 103915996881045) (lf 90169349013516) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023641) (lf 101167015591986) (lf 2023641) (lf 2023641)) (lf 9298276040563618382004)) (node (node (lf 5704425491) (lf 116557896908816) (lf 5704425491) (lf 5704425491)) (node (lf 11658900736126696718380) (lf 9002947934765865107470) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 1876131) (lf 139104664527037)) (node (node (lf 125905692598437) (lf 138551351017536) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181639) (lf 114360215797796) (lf 13893181639) (lf 13893181639)) (lf 136904835899561) (lf 3277107))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 7449436199) (lf 7674476113383164837896) (lf 7449436199) (lf 7449436199)) (node (lf 44535523123217) (lf 101167015591986) (lf 44535523123217) (lf 44535523123217)) (lf 132507192107241)) (node (node (lf 94567664820356) (lf 16643981347) (lf 94567664820356) (lf 94567664820356)) (node (lf 3825639465) (lf 103363488743436) (lf 3825639465) (lf 3825639465)) (node (lf 991321) (lf 8781587028970692018232) (lf 991321) (lf 991321)) (lf 2039929)) (node (node (lf 153935386148872) (lf 92369580261406) (lf 153935386148872) (lf 153935386148872)) (node (lf 8523358271) (lf 8707628896098669903892) (lf 8523358271) (lf 8523358271)) (lf 7852564517) (lf 140204511772862)) (node (node (lf 126455112851618) (lf 131955623329876) (lf 126455112851618) (lf 126455112851618)) (node (lf 99135164195684672269221896) (lf 7231970443788607258660) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040960235) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864371) (lf 97865662087176) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912858284177) (lf 107764756545596) (lf 114912858284177) (lf 114912858284177)) (lf 16846315699)) (node (node (lf 927820697673220230) (lf 1135014319085289502) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 106115288703145) (lf 103363488743436) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056413) (lf 114361960628286) (lf 2056413) (lf 2056413)) (lf 1121531563521933528)) (node (node (lf 1288063580369010702) (lf 113260972589096) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1441187619047702584) (lf 7674674278363839266836) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274535) (lf 3244301)) (node (node (lf 101716168335525) (lf 9150341752166807830558) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 93469628776486) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8389500973) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 33538124898341) (lf 9371756731943835041836) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124504285802430476) (lf 9002866883166711824422) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 8523751535)) (node (node (lf 900799099506311300) (lf 11543273516) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702591025331) (lf 8707745983091911983112) (lf 134702591025331) (lf 134702591025331)) (node (lf 134705007206549) (lf 1704016) (lf 134705007206549) (lf 134705007206549)) (lf 139104933028069)) (node (node (lf 14026940557) (lf 1144030866671910996) (lf 14026940557) (lf 14026940557)) (node (lf 855787295240175770) (lf 1163278) (lf 855787295240175770) (lf 855787295240175770)) (lf 193520556802136) (lf 2072701)) (node (node (lf 1351843) (lf 116560312827956) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 8781397866791225835556) (lf 125908377215173) (lf 125908377215173)) (lf 108807751488355205487591464) (lf 3490079))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 9150539929242110165056) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071971074416656582) (lf 6789203553321033809962) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1144046262788341966)) (node (node (lf 1155085) (lf 14227767331) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 8560027917512914272268) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023575) (lf 107764085456946) (lf 2023575) (lf 2023575)) (lf 2023543)) (node (node (lf 117110136283283) (lf 138548129792016) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980123837) (lf 90169885884436) (lf 16980123837) (lf 16980123837)) (lf 1990891) (lf 1139548161054703804)) (node (node (lf 125906229502117) (lf 123158724870216) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893165191) (lf 134151425392676) (lf 13893165191) (lf 13893165191)) (lf 132506789159081) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 1360147564766511118) (lf 6051198663690790535176) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 6510223433) (lf 129754318340146) (lf 6510223433) (lf 6510223433)) (lf 1085498367919587536)) (node (node (lf 43432789811215) (lf 16912449571) (lf 43432789811215) (lf 43432789811215)) (node (lf 532537) (lf 127552744914956) (lf 532537) (lf 532537)) (node (lf 15101272265) (lf 134152767569976) (lf 15101272265) (lf 15101272265)) (lf 13872496543863466164280)) (node (node (lf 1269787) (lf 109961766567966) (lf 1269787) (lf 1269787)) (node (lf 516127) (lf 101165002326036) (lf 516127) (lf 516127)) (lf 15638241477) (lf 3162371)) (node (node (lf 1384489) (lf 131956428636256) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 9002857874867945439268) (lf 128106595147973) (lf 128106595147973)) (lf 16846282987) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 10939924496) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 29140480991253) (lf 107761266884616) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 130854501072956) (lf 132506252353737) (lf 132506252353737)) (lf 66528306159701)) (node (node (lf 1187857) (lf 1008913530189774888) (lf 1187857) (lf 1187857)) (node (lf 105565532881064) (lf 129751768203276) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056347) (lf 114362363281476) (lf 2056347) (lf 2056347)) (lf 1121531562716496056)) (node (node (lf 12819095703) (lf 136350717116456) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 7010609506107596963860) (lf 106115691421881) (lf 106115691421881)) (lf 16577798375) (lf 3457297)) (node (node (lf 128104447402121) (lf 7600869293167915466782) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 107763280150566) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127639725) (lf 3440975)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 59927477723179) (lf 8265096202707324796972) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322920481182758551622) (lf 8781695105466144456742) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 8523735119)) (node (node (lf 900812294115631236) (lf 12080144436) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 134702322573477) (lf 129751499767816) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269854716052) (lf 130857722298476) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 136905641205941)) (node (node (lf 3422724115) (lf 1144052856904466556) (lf 3422724115) (lf 3422724115)) (node (lf 1126003272882405530) (lf 101164599672846) (lf 1126003272882405530) (lf 1126003272882405530)) (lf 15101272273) (lf 14020088513050675216444)) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (node (lf 1026937276696404162) (lf 6789167521225479897124) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132506789404841) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 8855365006862502707272) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071970524325265550) (lf 9002839863767970807850) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 62129856946257)) (node (node (lf 9887652990688889487364) (lf 15033172003) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825623079) (lf 6789149493632830849036) (lf 3825623079) (lf 3825623079)) (node (lf 5973385289) (lf 134152364916786) (lf 5973385289) (lf 5973385289)) (lf 8523800679)) (node (node (lf 116560313360530) (lf 9150359758868735950864) (lf 116560313360530) (lf 116560313360530)) (node (lf 106115557138605) (lf 7231862348601457147924) (lf 106115557138605) (lf 106115557138605)) (lf 1990819) (lf 1139544861982818492)) (node (node (lf 8412526037914533249156) (lf 139651399532616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 40136939708425) (lf 7674647265562168016932) (lf 40136939708425) (lf 40136939708425)) (lf 8855486620552901755048) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 12148170899) (lf 90169080578056) (lf 12148170899) (lf 12148170899)) (node (lf 6510223377) (lf 104465953177656) (lf 6510223377) (lf 6510223377)) (lf 132507124957392)) (node (node (lf 87420906365067) (lf 17046683683) (lf 87420906365067) (lf 87420906365067)) (node (lf 991289) (lf 1146892) (lf 991289) (lf 991289)) (node (lf 761931) (lf 8560226102284798001212) (lf 761931) (lf 761931)) (lf 13872496542763149099064)) (node (node (lf 10671579275) (lf 131951999451166) (lf 10671579275) (lf 10671579275)) (node (lf 12953575583) (lf 129752305074196) (lf 12953575583) (lf 12953575583)) (lf 15906676901) (lf 3285391)) (node (node (lf 31338833174537) (lf 136355548954736) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013061) (lf 107763145932836) (lf 119311039013061) (lf 119311039013061)) (lf 15772246187) (lf 3375433))) (node (node (node (lf 2751602697) (lf 900827137522073616) (lf 2751602697) (lf 2751602697)) (node (lf 33538930286613) (lf 130851011411976) (lf 33538930286613) (lf 33538930286613)) (node (lf 1008921229322158224) (lf 130854635290686) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 68727597867061)) (node (node (lf 44531361882121) (lf 1116991674574110772) (lf 44531361882121) (lf 44531361882121)) (node (lf 1116998273120764072) (lf 81373390077966) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 794717) (lf 8707908152260916215888) (lf 794717) (lf 794717)) (lf 8389615723)) (node (node (lf 15100797073) (lf 105564659515436) (lf 15100797073) (lf 15100797073)) (node (lf 106115624304824) (lf 103364025614356) (lf 106115624304824) (lf 106115624304824)) (lf 16040911047) (lf 3277077)) (node (node (lf 128105521160329) (lf 7084360464600666636328) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278987) (lf 130853024677926) (lf 15772278987) (lf 15772278987)) (lf 139104127590573) (lf 3375445)))) (node (node (node (node (lf 1597579) (lf 3195235) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 9298023803242437673012) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920480632667160590) (lf 103365502009386) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132507192058063)) (node (node (lf 10403029131) (lf 13422362659) (lf 10403029131) (lf 10403029131)) (node (lf 134702859493557) (lf 6789041407241773760524) (lf 134702859493557) (lf 134702859493557)) (node (lf 974937) (lf 1949806) (lf 974937) (lf 974937)) (lf 139104664330421)) (node (node (lf 12013723795) (lf 98965710602256) (lf 12013723795) (lf 12013723795)) (node (lf 68723839311925) (lf 104463134605326) (lf 68723839311925) (lf 68723839311925)) (lf 1892581) (lf 139105067245805)) (node (node (lf 88255274414891845003001860) (lf 116561118134336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276495052932) (lf 97867541135396) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136905372803301) (lf 3457327))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 9371954909019137376334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965263) (lf 107763548586026) (lf 7583965263) (lf 7583965263)) (lf 1657386792662171752)) (node (node (lf 79174300680324) (lf 16107044899) (lf 79174300680324) (lf 79174300680324)) (node (lf 1396180759429398566) (lf 6936741460621285212172) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 8120967257) (lf 104465953177656) (lf 8120967257) (lf 8120967257)) (lf 16712130791)) (node (node (lf 10671546515) (lf 7379562399781945344016) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898681516) (lf 90169885884436) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7047258181) (lf 1720444884832075838)) (node (node (lf 319495) (lf 136353267253326) (lf 319495) (lf 319495)) (node (lf 44535120437257) (lf 7010591500505180471332) (lf 44535120437257) (lf 44535120437257)) (lf 1925227) (lf 3473729))) (node (node (node (lf 10134560903) (lf 3506557) (lf 10134560903) (lf 10134560903)) (node (lf 1482805) (lf 8781397851398063046664) (lf 1482805) (lf 1482805)) (node (lf 62127843385361) (lf 129754720993336) (lf 62127843385361) (lf 62127843385361)) (lf 16577896691)) (node (node (lf 113810124955787) (lf 900827138461597726) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362543145) (lf 8707691942095406694412) (lf 4362543145) (lf 4362543145)) (node (lf 614427) (lf 134153036005436) (lf 614427) (lf 614427)) (lf 136905641238745)) (node (node (lf 1302559) (lf 94569274638376) (lf 1302559) (lf 1302559)) (node (lf 139650863194270) (lf 6936777493816350752788) (lf 139650863194270) (lf 139650863194270)) (lf 9003074085041038983332) (lf 3514795)) (node (node (lf 57728185999397) (lf 139654620758136) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 8781695104366632828964) (lf 128106595131529) (lf 128106595131529)) (lf 7584194661) (lf 3539273))) (node (node (node (lf 92918464454791) (lf 10940039198) (lf 92918464454791) (lf 92918464454791)) (node (lf 64325255864341) (lf 7231970428395444469768) (lf 64325255864341) (lf 64325255864341)) (node (lf 1744981) (lf 127556503011396) (lf 1744981) (lf 1744981)) (lf 68727329169461)) (node (node (lf 1225023080250834952) (lf 1144021520621748288) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12685041835) (lf 6936714440123032567822) (lf 12685041835) (lf 12685041835)) (node (lf 1024093) (lf 9003083079038570184784) (lf 1024093) (lf 1024093)) (lf 16980599027)) (node (node (lf 15033680016) (lf 123156845821996) (lf 15033680016) (lf 15033680016)) (node (lf 1614019) (lf 114359142055956) (lf 1614019) (lf 1614019)) (lf 9076870068535266164902) (lf 3424537)) (node (node (lf 8560118005452542083208) (lf 8265006128515753967656) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436383245) (lf 7231952430489609371686) (lf 5436383245) (lf 5436383245)) (lf 1135039063399415980) (lf 3490133))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 8264952087519248678956) (lf 15772000427) (lf 15772000427)) (node (lf 12249124497688330010636) (lf 8560136018197622521894) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 7584211051)) (node (node (lf 110512261111941) (lf 13087604776) (lf 110512261111941) (lf 110512261111941)) (node (lf 103916265447603) (lf 7674701293364533772296) (lf 103916265447603) (lf 103916265447603)) (node (lf 134704738771141) (lf 129756331606096) (lf 134704738771141) (lf 134704738771141)) (lf 139104664576213)) (node (node (lf 14026940559) (lf 1144024269602144328) (lf 14026940559) (lf 14026940559)) (node (lf 12819259547) (lf 107761669537806) (lf 12819259547) (lf 12819259547)) (lf 1843297) (lf 2089211)) (node (node (lf 319523) (lf 105565196386356) (lf 319523) (lf 319523)) (node (lf 6778593349) (lf 91270471270436) (lf 6778593349) (lf 6778593349)) (lf 66527500509225) (lf 3408159))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 9372026952319524274228) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 129753781469226) (lf 113813078204559) (lf 113813078204559)) (lf 1144046262788374758)) (node (node (lf 11476885643) (lf 13825761358) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460773) (lf 6567779557548658819084) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777815) (lf 8560136024794692288562) (lf 1777815) (lf 1777815)) (lf 9150688575524852891828)) (node (node (lf 5704425477) (lf 123154966773776) (lf 5704425477) (lf 5704425477)) (node (lf 1423205656064065580) (lf 114358739402766) (lf 1423205656064065580) (lf 1423205656064065580)) (lf 1925351) (lf 139104664395965)) (node (node (lf 99517145063557) (lf 139650862661696) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503794375) (lf 127554355527716) (lf 15503794375) (lf 15503794375)) (lf 128108474212521) (lf 3326259))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 4228210703) (lf 76974940848136) (lf 4228210703) (lf 4228210703)) (node (lf 62128917192783) (lf 103366038880306) (lf 62128917192783) (lf 62128917192783)) (lf 132507192107217)) (node (node (lf 1171471) (lf 16644333688) (lf 1171471) (lf 1171471)) (node (lf 466997) (lf 104463000387596) (lf 466997) (lf 466997)) (node (lf 15101272277) (lf 114361557975096) (lf 15101272277) (lf 15101272277)) (lf 66528440295481)) (node (node (lf 153937533632520) (lf 94568603549726) (lf 153937533632520) (lf 153937533632520)) (node (lf 4362592287) (lf 9002776801278559600660) (lf 4362592287) (lf 4362592287)) (lf 6778560549) (lf 140204511707326)) (node (node (lf 1035920284480454790) (lf 136353669906516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527527676485877768) (lf 7674692301558441803812) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846266603) (lf 3227973))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 33538661834789) (lf 101164197019656) (lf 33538661834789) (lf 33538661834789)) (node (lf 132506252353743) (lf 114361826410556) (lf 132506252353743) (lf 132506252353743)) (lf 1126035163149394098)) (node (node (lf 927828394321764490) (lf 1144021518340046878) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 136902151184565) (lf 7674728317161321299980) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810587) (lf 130854635290686) (lf 1810587) (lf 1810587)) (lf 1121531563521933496)) (node (node (lf 10671579279) (lf 116559507521576) (lf 10671579279) (lf 10671579279)) (node (lf 175926223028284) (lf 8560117993903508357140) (lf 175926223028284) (lf 175926223028284)) (lf 7449927751) (lf 3293453)) (node (node (lf 128104447402149) (lf 9371702681051725103134) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 101166210285606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 110016824881924623630630956) (lf 3539277)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 7600959372857044434988) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 104464745218086) (lf 1695823) (lf 1695823)) (lf 7584211023)) (node (node (lf 7379454313395251101828) (lf 13087637548) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915996995749) (lf 107761266884616) (lf 103915996995749) (lf 103915996995749)) (node (lf 134704470204565) (lf 129757942218856) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028053)) (node (node (lf 14026940553) (lf 1080987068958376032) (lf 14026940553) (lf 14026940553)) (node (lf 1126004373065187498) (lf 6936777490517815869454) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 193520556769360) (lf 68727329366077)) (node (node (lf 1368227) (lf 123157382692916) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 9002758795676143108132) (lf 117111478853765) (lf 117111478853765)) (lf 108807751488355205353373736) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 9298113881832055013440) (lf 130304812884133) (lf 130304812884133)) (node (lf 936862535504150670) (lf 9002812842170206535722) (lf 936862535504150670) (lf 936862535504150670)) (lf 1144045712696983758)) (node (node (lf 3020005387) (lf 14228414548) (lf 3020005387) (lf 3020005387)) (node (lf 9002857885867424759956) (lf 8707601870102859120652) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135254427353238) (lf 114361155321906) (lf 135254427353238) (lf 135254427353238)) (lf 8523817079)) (node (node (lf 117110136283269) (lf 139647641436176) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 6567779561946705330196) (lf 12685058221) (lf 12685058221)) (lf 1925315) (lf 1139548161054572732)) (node (node (lf 6641602578041397330052) (lf 131954818023496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 1343524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835670185) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1360147564766478350) (lf 81372987424776) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 7583965257) (lf 134152364916786) (lf 7583965257) (lf 7583965257)) (lf 132507124990184)) (node (node (lf 5301739535) (lf 16912769148) (lf 5301739535) (lf 5301739535)) (node (lf 8120705081) (lf 129751768203276) (lf 8120705081) (lf 8120705081)) (node (lf 16711950553) (lf 104466221613116) (lf 16711950553) (lf 16711950553)) (lf 13872496543863466033208)) (node (node (lf 2080595987) (lf 113260301500446) (lf 2080595987) (lf 2080595987)) (node (lf 1040447) (lf 103364025614356) (lf 1040447) (lf 1040447)) (lf 15638241445) (lf 3195139)) (node (node (lf 31338833174565) (lf 136354475212896) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 103365099356196) (lf 110514274869385) (lf 110514274869385)) (lf 16040943819) (lf 3211591))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (node (lf 64324987412517) (lf 114358336749576) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085524113) (lf 134153036005436) (lf 123709085524113) (lf 123709085524113)) (lf 68727329415221)) (node (node (lf 9346855575561) (lf 810742501865848876) (lf 9346855575561) (lf 9346855575561)) (node (lf 136352328261812) (lf 130851279847436) (lf 136352328261812) (lf 136352328261812)) (node (lf 137453719077018) (lf 127556503011396) (lf 137453719077018) (lf 137453719077018)) (lf 1121530463204868280)) (node (node (lf 12819095695) (lf 138549740404776) (lf 12819095695) (lf 12819095695)) (node (lf 12953575613) (lf 7231970434992514236436) (lf 12953575613) (lf 12953575613)) (lf 15638257863) (lf 3490065)) (node (node (lf 101716168319113) (lf 9150395795362336374814) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 114360350015526) (lf 1663051) (lf 1663051)) (lf 139104396091621) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 59926403964941) (lf 7822284277342989189172) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322785372643846045710) (lf 134151559610406) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 140203907735787)) (node (node (lf 1006739467) (lf 13087703092) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573461) (lf 130851011411976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098997070629994644) (lf 134156257230956) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 136905641074869)) (node (node (lf 10134659219) (lf 86871082516496) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372394033306) (lf 8707718964792682594318) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 123709823844560) (lf 14020088513050138345532)) (node (node (lf 29140078370853) (lf 139650057355316) (lf 29140078370853) (lf 29140078370853)) (node (lf 954873085387358340) (lf 6936741473815424745508) (lf 954873085387358340) (lf 954873085387358340)) (lf 136904835915977) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674276) (lf 8855446071655795523656) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 101166478721066) (lf 1712209) (lf 1712209)) (lf 62129856913489)) (node (node (lf 95117487743115) (lf 15033720928) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228276263) (lf 7231871351402665394188) (lf 4228276263) (lf 4228276263)) (node (lf 8120901717) (lf 9002857885863061717048) (lf 8120901717) (lf 8120901717)) (lf 1040503)) (node (node (lf 954862087049461892) (lf 9371720687753653223440) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 139101174472885) (lf 7674584206371291693076) (lf 139101174472885) (lf 139101174472885)) (lf 8929278100447367282850) (lf 2089087)) (node (node (lf 8412526040113556504708) (lf 116562057658446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 9002812838871671652388) (lf 44535120453641) (lf 44535120453641)) (lf 9150634525732254580904) (lf 3375425))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 16308936883) (lf 8781388844198808289288) (lf 16308936883) (lf 16308936883)) (node (lf 7583965201) (lf 107764488110136) (lf 7583965201) (lf 7583965201)) (lf 132506990739664)) (node (node (lf 113809185431691) (lf 17046986878) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362543157) (lf 6789203536828359393292) (lf 4362543157) (lf 4362543157)) (node (lf 1007709) (lf 114361826410556) (lf 1007709) (lf 1007709)) (lf 136905775554793)) (node (node (lf 1302683) (lf 136350046027806) (lf 1302683) (lf 1302683)) (node (lf 17114341567) (lf 134150351650836) (lf 17114341567) (lf 17114341567)) (lf 16443547845) (lf 3293443)) (node (node (lf 57728185999399) (lf 138554572243056) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 8560226089090658467876) (lf 128107132035269) (lf 128107132035269)) (lf 1941613) (lf 3408201))) (node (node (node (lf 4899086345) (lf 1008913528579162128) (lf 4899086345) (lf 4899086345)) (node (lf 64325524332597) (lf 134149546344456) (lf 64325524332597) (lf 64325524332597)) (node (lf 1080978823360086160) (lf 134153170223166) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 66528306045013)) (node (node (lf 10035389073414974177288) (lf 1135014320561684532) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819341491) (lf 6936642382528994508814) (lf 12819341491) (lf 12819341491)) (node (lf 8389402717) (lf 9003056057440805912656) (lf 8389402717) (lf 8389402717)) (lf 8523833459)) (node (node (lf 15101075615) (lf 109962706092076) (lf 15101075615) (lf 15101075615)) (node (lf 565315) (lf 104463537258516) (lf 565315) (lf 565315)) (lf 16040911015) (lf 3293461)) (node (node (lf 828755251310133384) (lf 7379508369780556333096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893197963) (lf 134151559610406) (lf 13893197963) (lf 13893197963)) (lf 1135039063399416036) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3260771) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 9371810779537410097204) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858300615) (lf 104465013653546) (lf 114912858300615) (lf 114912858300615)) (lf 140203907735759)) (node (node (lf 11476770955) (lf 13423108168) (lf 11476770955) (lf 11476770955)) (node (lf 101716973625493) (lf 81373255860236) (lf 101716973625493) (lf 101716973625493)) (node (lf 974919) (lf 1998964) (lf 974919) (lf 974919)) (lf 134705544077493)) (node (node (lf 12013756563) (lf 105562780467216) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311917) (lf 7674728318260832927758) (lf 68723839311917) (lf 68723839311917)) (lf 1925349) (lf 139105067245757)) (node (node (lf 88255274414894044026257412) (lf 123158187999296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 101166076067876) (lf 1630279) (lf 1630279)) (lf 132506789388489) (lf 3522863))) (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763625100) (lf 9150593983432754987092) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436465169) (lf 114360618450986) (lf 5436465169) (lf 5436465169)) (lf 1657386792662171728)) (node (node (lf 774698310208405636) (lf 16107462768) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1396180759832100902) (lf 8707628891700623392780) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 794713) (lf 7674728341350577111096) (lf 794713) (lf 794713)) (lf 17114783987)) (node (node (lf 10671546503) (lf 7600959357463881646096) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 93468420816916) (lf 1564735) (lf 1564735)) (lf 7047258149) (lf 1720444884563640382)) (node (node (lf 843815) (lf 138552290541646) (lf 843815) (lf 843815)) (node (lf 57729259970569) (lf 8707691955289546227748) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939) (lf 3506497))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 33538930286643) (lf 93467615510536) (lf 33538930286643) (lf 33538930286643)) (node (lf 62128917192721) (lf 134152767569976) (lf 62128917192721) (lf 62128917192721)) (lf 16846332147)) (node (node (lf 113810124955783) (lf 954870333990141982) (lf 113810124955783) (lf 113810124955783)) (node (lf 66524816023593) (lf 9002839847275296391180) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007643) (lf 7674728344649111994430) (lf 1007643) (lf 1007643)) (lf 136905641238713)) (node (node (lf 157232243359758) (lf 98967321215016) (lf 157232243359758) (lf 157232243359758)) (node (lf 1581121) (lf 9002812830075578630164) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 3547567)) (node (node (lf 57727112224777) (lf 139654889193596) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 129753378816036) (lf 128107132035209) (lf 128107132035209)) (lf 8389533805) (lf 3375437))) (node (node (node (lf 110510650499207) (lf 13087522846) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538661720085) (lf 7674692286165279014920) (lf 33538661720085) (lf 33538661720085)) (node (lf 64327135043605) (lf 129755526299716) (lf 64327135043605) (lf 64327135043605)) (lf 112434676543674628493180980)) (node (node (lf 79724190736521) (lf 927851487487967304) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685041819) (lf 97866064740366) (lf 12685041819) (lf 12685041819)) (node (lf 15101305045) (lf 130855843250256) (lf 15101305045) (lf 15101305045)) (lf 16980599019)) (node (node (lf 15033958558) (lf 131952938975276) (lf 15033958558) (lf 15033958558)) (node (lf 1630403) (lf 129752305074196) (lf 1630403) (lf 1630403)) (lf 1908841) (lf 3473689)) (node (node (lf 1044936279962468488) (lf 9150449844055423057960) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315529741) (lf 7674674288259443916838) (lf 7315529741) (lf 7315529741)) (lf 1135037413930598572) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p36834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a162368e83899a145a3e0c7c30f813a0643387ef90721fba73fc6691cb939f637d87449cf701dc0a54e79866e39de34e85030e5d39d61a083649ce7140472e4e5786a2395a738c34d02c139be33a86ce9cdb1cec6fd850c9cd71304734c5810da537661a98dd89ccf09f40a34509897611642844e65870a100a731c46b0865398624f83c69cbf1bcc6f44e5d865a38ea727c6b71c9d396e2f486ff0e5539662a781b09caf1bcc720ce4102c1395625d845b0a15394e28184949ca318343204e099c1237823c7c7c30f1d393e1a7873a9c9b13b43974e4b85022ee2724c78905761eae42487aa9c8f2044722c8490ef9390e35e86b90a6d39066918de89b6336c40b04e3f90b2215c38b4e3d8a0238ee380872e9c7312843bc8861100138de3db87bf10c2205c3c288151c6b0584719c4d90a1938c613588610f520aea717c3451bba37ba6d6cdad10bd38b630f842c9c17382c3c247058e0a1c0c29b4e2b808604c4714c0190185389e38186669c031134285478d8f1a38041b34e258e0e0d6c3a54e2381b610ba710c817102935d62e286451ae9349e69381489c3f09fc5ac4095827e0ea425740938126001c04a4e1d8a021cba6dec59d1b79386e3db8e19859a0da269ec56b0a9234f270bc0cb02c538562bf82c10dd9384e34286950a6d384635d86810d1a1bec707c7431c1b185c30d85369c1721844064e09901a21843c281609bff0b5c6ff4dc9897237223d7c7c30f5d381e68b8e0586ca380e40a8e01902e1efa6ffc4b9025205243bc877b10c221643c287f702c213642424ded89e637b26fec4d10b521bb26fdc80d1bf3218442f4df78b52195a6fac6f31a2e20346f9c86110be37a26f8c6f31bdf1adc1a2873a9bdb04a46e74deb901a345a6f4c6b706a21cea6f3c35302c1379626c87149bc716a432a4de1897e14326efc73b1bbb217c4308ddb8f6e0d926ecc60d0e79375e1d283ea9bab216442b4dd38ffa205c42e87149ba31fdc3ebc8590fad1fe642487f89b9f12cc242858f1a2d37363798da90e76372e42b885910c5372624281491b8f1fdc42c877a9b8b1e14430880d0a19370e38386bb1b830d5c3a24dbf8ad61d0a69bcd3710ad36f635d85910a6e1c1430b87429b771a0434685369b73205c3c64db7895a1ba26dac6cf1b67205440b884c9b630d946d7c7851b5b21843db4dab8d761d126d4c6f30e29369e34b8da589961ba20cdc0390335368e17084c50295368604f86009b3f15ec2bc84ae9b3b17443134d9b9b0a198401085368393063c2bd81c89b33010c0614d97909a1e0640b87809b2b1e0c3c84d9385360bd26c8c5490b65363e2a585b29aeb15242fd482d846620b241fc5711ae9031639285510bfd0306060800901891e4e41f87929ab315dc2e88d590395018e0708063095d1f6e25184a50fb51ece41787b29b1b15ac3134d8b89fe12526c4c0a3041120b602180c3105a0cf26c3cd0f018536160c9828d0cc2096a3e5c80b0f95360e1d383ea9b031c9419e4d7f86ee11fc1c54d7d8c6217da6bdc4c9095d35e62a585b4879b0f342da4d3d8c8a16d20e4c06b03911bbe0258d3c8dcf1b9c25286ee9aef056c0ac80229aeb01940e54d738a5a189a3a6c74d000935c60ac83108e9f1d3c002483f90821ec2416c7290e42343a3d0c18d00920a940db478390a21e823afc14b0eb31d7c3c1467f8cfe04ac3ac883e8bcf179c28d882d10a2206a396c72d09ca1cd21cec37d073935be03584ae9adb15ac2da4d6b8ad616ca6b4c18d009a156c0da4d6786fe019c2158575075d35962fb8d638b8e17242774d61831a156433081b70016096a6afc6610d451e962e582088eab1d543d24d5d86fa01342ad839887370df4026855b07351dde26584968eb31d643bb4d5b8b9617ea3d1c8530f45356600882088ecf202c3b347c78eca21043e34d57831a01342ad81b29aab21043c946018ba208222fec5fd0a3e18026a9c7691aa321843c24cf58a9a16c25b8c5530e5503a625087891092200a073c0e7002203a24a1c661052a1a9a4a0c28d05dd24fe49f8451089e10e44a1493f96e2250421e893e96e3115c21f8a349447113c2c08cf4927324e403b8a2296732dc459c828317912dc6140828516e129ae52f8a59048229aa6a7c1ff03ee153c2d84d4d815213ba6a5c6610a961a826a4c5370c3a17ea6a3c5c50c5d35161b48b85908e21243dd47db8a2a1d0c274842c8b7720e43ed45b98b7614742dc43db898e12ba0c4c187030a06245c243cd87b60f342574d438ba218a22e9c5d30411350618a8d3f8e161c2429b41559a4205c40aa802287db0e9c1d481ca87cf0fb425183e69a7b0df42478557073934ee2e785cd09dd163e407858d90b21fda28cc58f0a32163269cc155015534de42c880e880b0fc420247f187ee10d23aec75d0fe134d626684611a5a34ce27185169a631184697c3a5086534b61d28461085d34ae38387468c5b296453381d714e118ae31685270c5534a626282e102c6052c693c78510c21de2692c73b1a471e3440b8868861f1754277430d861e13b41864d21827a054c0b84d1f8a9616c268ec5ed0bea14da68dc4c505aa1b3a68cc34302c1345e25984f30a19345616682c71435344e27a84551a2312fc2844d0f813a02842774d0d8a62147c02481b69a17046c12d4d09830a066a683c0430179) (ReplayFast.packedGroup 6 0x1634407850a9f57105431d8fa98eba20ea7d3c4bf102239147d2c2d502913abe1d08eae9f4704f40114fa18d5e3e7e379873a9f3b177c31f4f9b8aae0e62355c60f08351a9635585210d493e663398f9789f637221dac6b1097219cc27d8d1b10862114400858d076a12027cac53f1a113e4e27986731f23142c2c784849f1f04f40904f8d8aee072a7c5c4991aba0aca7c4c6fb0e8d1d5e3ab88049f0f05846dc88691f0b183439f4f83877220027c0c54d07313dfe26484949ee73dcc3654f7d89fe131c28b4f7b8bbe18ea7b5c3f1082d1dce3f08f6b1ee20e0c33484988e9b1d343b94f798ce6346a7bbc04d0ab606da7bacdb30a1d3dce24f83c29ee3160436a4f6f9aa23db6406850e9ed71f643f085810786127c3694f698df61d0a79bcf370e853d9e1f884149ecb12a43754f6389961b9c24884950b4a3d727b0c491092a04bc1cc4f5f89521bb27aec04b07313d6e34786e69eb318341a7873e9eaf371c24147ff8ffe1d640a34f319a22204472281469dbb182c20a4ea18b5e0f9a6ecc6f31bb1373e2a68394835306a40d3839c9b3720bc32a4d598742034c7a447618052049403d874f8e9e1d826a4c3a507c5211e265884694bb0b447a14861808221662a9839890a700f4020849290a3018425748498c1e18fa423c4ff0a2d210621e85df1073100c20a87e90fbd20be2e28d48905713dc75048298d6e3b72410c4f31b9d207e0c98d9a903b0a0c798481b88c629720cdc5470335205e11980c2901706446ac42538316094a1c5c377071506660c28198833f06140cf419d830a06723e8c8170fa11dbe40b876e8ea321043a8480390a6200a3a7c8530e9d1f8e41c87e28edb20e43b644a1909212823cdc8490f351f8642488468fa721643e947b590b21f822e1c8610b85138643084e08eb71ed43ad48098f6a20a23e6c7b50f990e8e40583a28ec7202c3b14775905e1dd2403c851100d1d36428874c8b8720ac2e1451b903e146a403c81b0a352016410851a9007207428d44e1900e13823e9c80909c1128640184a08fa3201425043a38fa20e8a3e7c7cf07451d6e3e983a2800b1d6c00247538ea600123a8c75100093d561468661023a096a68dc6b11a3520fe0c7883e9b1306446c44da1832236824a1c5591285358614a8d6087db063c1f64f538aee350a2e9c1910ba506de0c681b6836b06340da439586fa0e520d8c18d036106ce0c681b2835f06340d741cb831e072a0e3c18f038d07160c781c48387063c0e143f987020fe21cbc37d072d0e661be8398875f0dfc1d742098322082212dc19304b5342e0c98d0a9ea31bec6d54e278d7e389a7a7c3a7095d3d362298f4b8bbe33ea7a4c15f09ba105a7a3c3a508ca0faa7a2c3f108053d0e25f814b1c8e34427a0c4bf1a2e1d7c40c4f3f89a23cf62d486e49e773a2c3674a5b8376296a79cc10f012536fe3608dbe9e6f1a643438e0c9e6b17a474447358bde1a6c39a4f33874a12ba798c27d050a2eea797c38307c93cb642e87e5902e1f92795c7c310b91f5e1d08405078a1f5c3f047f7896a143440788590fee3a42794c6e90dda1a146de4f278b063b823c2c785108520562868815102e21347924ea1897a3a82792c6b10d9d3c8e2ef87109d433a8438a4f21869e39b278fc4411ddd39660c68e589e3b0f440494f1b9b5a0da278cc12309293c5e37f86fd0a6d1f6642487d89e2b14dc6dd86b90dc93c4e1b08ed102953c3e2f78f0e8efb1df442487bb06c93c4618c872e9e1f17a429b4f0d86820da2785c5011d093c26369884310bf218442f873a9e0f0b2c1b54f059b661b4a711c3a508ca388a781c6b10da53c0605684089dff187c06d87430952398a3eac7e90fa93bf6248838d0bf53bee769836a9df3145c77bc47302f53bd63018d2e9de717147444ef18b06324a777c3a1078d3bb63218847109220d2729c4cb1ca535d66ba872c9dd706341564ee39dc61b92774c6bb0dd137161c283c29a33371468c4ee38c8a0bdc3964ec3855a3b8c15742df86961abc16f8ea79d863a9a3abc00510161d5a773c2cb06d118060c886009dcb01d40a54ee3809206ca770c6b105a61b4a3c2c8610f0a39c252ec3a51c591ff62dd877e8f87205c3fe47718f861dc23b5ce450ed5295e5498a5703a629723f4c8610fd13b7e38083310d221cba76dc6af1db51e960c887a49dbb0d3c75f4edb8c1a190439f8ed99bf220c276bc6e51c4e36f276ace8d0f6d3b4e0a48ed19c8a1eea767c49d057d3b3640c8ecb8f820daa41bc839106d36de2538db69d931af42c886e49d8f07445334e538d1e394a762ce8d10191ea676187a88c5b092c58641e197e20784316479f8f861e7a761c8611d831edc1b44ebf83760afa75ec4631a5d1e7641c879c9d771abc37983491bbd3a8636788579d42215a75ccdd50f713ade02381109d4713147514eb59d261b3a759c6690e5d3ac6097812d00453abe2c083c69d5b1a1c29b4eab8d9e3aa614181489b6b12f468b86791b6939b627b86f31cd93a9e3c2885f1d4b058426f873a9d4705246cb86ce9d4321644224e619cc21b2a74fcd2502c13a7627284e706213a6e0b08e999b5e0da274bc42501cd3a566d683669d2716344224dcd8d5e3732748c38509013a3e01d80be9d1b21843d44e8b9bf2210a400c86110021282744c6bf0d8214da743c4df1bd1)) (q (ReplayFast.packedGroup 6 0x42b40be895d21ae2614727c6f31c9d436e2568170a1af1aec77483590dda1d1434a85990e0942fe6e190bea04301dc81050c3869a385a82dc2eb215a25726faca1512ea37d425290d712fa430c86d898512f613cc286880d1bf235446f58e8720b6251a86dc3571cf9430e1b88e7d218543662ea80a90411435e4be8df509a225ec4c1898121ab345c40887e11ef137d66fa897ca1a3346c7f3884309be4342869c129058e05246e4877909b243466a88de6a18f1eb43d58db9205321947434df592ea37d48639029142a25ec68b880d217e03b40be905b88be345c409883710221f84407858d09e626141aa870102ae0cb4188825121a21214865812920b61a444b950d1901a0cb435b8813106e3a34334905b13020b54867c34f0575433602281b68eb7166c2d38536800b1d6c00250cb9a36260282dc6e720b61cb26f5c97b217e37aa863d029142a25f4863897b09e6345c40788110b1a1f842428d1b025226044b986911dd1432639885511cfa3bcc3a350c78cd23ba44bd89811a2e19e416a86b1101a20444b98f4110021f84722833700de0e7c78181490afe160c09183e912ba06a41595029942a40a4861897ca18b154435350c392f6345c40684f3058242fc22f90ad12ba0b944b98d1710223914860c129029142fe6fc8d51216a3a1c4c25029942a40a44be50bd8aa241d62e28536a0530dc473e86bf0d821ab425486fb0e8e3d441b982c1205219a483a897aa15f36cc68d50758582345c40887e10d9e2602814c72d0b8a222c4bd888f0a6e15242a990291e8137d66fa897aa0b301d44ae4df5930628546fa897d215e345a82bc707062103263da8dd5019137666fc8dd8a003033482c84189beb37d44be4f238b5e1bb23acc759029537d66fa84fb12ea285483a8d1708be203c40888130b1a1f8472288371ef2260482b84811e460e0c4c290010d760b4437685af12b9415e1949056a003052c856806f2002257282bc6690dce16bc82b895d0e1e01d466b83df150503262ef871b0e22137c26d815f08120c8c04b80c9205942ee0ae817c81ef033407b50b9902239144068e8d0292052c091806f055e07fc12881b9057937d64ba8a1520ea25f468b88110fc2318485c8df512e93c8e3798dd509f63c8a6fad0b505a237d44ae85af20e6261285ccf79130140062d79000a16f0d3465e50b5923642ce0b98946942b12e425f8a14a0eb25ec858897d1a2e20443f090b320ea19cc33c8a0aa1670b94793895ca16325ec4c1897d1302345c17390af901e25cc2c6902ea15b01d452e47cd8f9a1e62855cc8308fe2d62854c9730cfa260a853c6230c4214da852c3af095d428e06688249f6312047d8840c9d27120474986caa0331f444264e5f9cbe1adc80c50a18a023b7a84fc54b1a3e427629486a2a137155c1ca509981962c3284bc78f109d425642690939c42143232fc65f0d4542463f086cea11f12a41f5508d874a10b2845c2c91e49422626d8408a10f1f843ec8f72a10b38846884f358bde3cd2270c3f109c1420e35c8666a103011c1cb507f87423d9a7d6c4f3096611341c28faca0fb0364011507b80ca072a770c5871dc141e60678416a0ef1c041988732a0eb0b0479250738d761bb2794c6bb1e5141c6080842ea0df382c285506d8df641ae35d874289070e1424150698d6e3e7a833c5a50a6d39863ec87e11cc11aae1d086aaa0cb156c1ce50638d6236d2830c2ab1a960aca82fc7ef1025417621d8f66a0b7175c82b505989ba057a82bc57f0c8541562a490538b8a17ea828c05f03f1413e1c186690921413603b8fcaa09716ac373504985b61b3a823c7ef10ce1cfa822ceb50909410e0238398a0833cac388503f8d6e1f444348738a07b03340a3903b9c8a3d2281cc4631fa140de2d582e90dcd40d61d080cd1e920f1e3ec83c68fff04a43ff902e87930f2423f8146a067102426d8710a06319a4240502f89f604a433e8484a05b1ecc3a9502b878a1f647a4502980de0fa2813c5af0b4a0e62812c7010e55408e02d808ca04316047f2501f86b6405a80ec08d2037004c09850198942219280bc7070e8940560678b0ca0271d143a1833f0c06058c808c419201f1fbc3c5500d8de63f5a805c1291b91402638084eea00f1cc439784ef0aa217242fd50058de61ce2801c2db029140067af83e89fff140428b4ffd9b8e05127fdc7e91bf210547fcc4db0e713fde1c783e49feb35446fc8e879d0e379a7f9c2db0cf204a47514ff18a6e3fbe1fa861908593fb67e38cec9fd71bcc7f4c6af0e71349606583531a4a058a7f3cde91d16346a7f2cfcb1b2e3c0a7f1c03d01193f8600c81308eb31d644354fdf8a521a826e8cdd109013f7605186009fb712847a4c7890fda3d227eccfcb1b2e346a797c4b90d62346c4218845100216341cf8f2f09013f5e1a88fbf1bd102fe01d80bf002202327eac6af0e753f4e30a873e9e3319a478c44299a7610a41fc4f0385aa3c0a7e8c3a5085d3f3e7648f170e5d3f36163814a9f970b540a54fc98d5e39b2412c3a1082d200e2c4880310493f1e02083969cc319cc2c08e609f8b12ac2174fc38136030a7e0c73f1f7f21a47decdb902c53eee26785169f73128c28b4fb782ae05c22c7c58f09013ed639084ee9e8f022426885af1e8d3ece74084149f631f8c3fd4faf88363a0439e4fad8906) (q (ReplayFast.packedGroup 6 0x1c3433a86a522b23e5c4e5515986a233a28abd14512a139ce8ab86690cf239ca8abc4c522ae140472e91170a02131435889cb0e021cc42a886a70cc20c440a68de721221e228abc9df21a627228a7d15505820b94175913706e60dc45b68177229e1a948ab91451391455e33a915712a23e5e0948f96a2af19d41a68ce8a2ab0b0417282eb226e0dcc1b88b6d02ee25244c69153132e453c35289950ce6327a8a9c35118f14546305873ea29f14048624e6182b2096a5b6c99302ee45347308501218a271c4ee895709721adc1a8814921a62db4718ce310ef1431673e86fb0d7e1cbc86287309cc345344e38e6113b5453609489c68ccb199412d4fa3827e3e8a76ec44f07e20e8476e4e739ce6272289fc6fb227d406680c86d2a297133423783eaa2930d643a251478582451633c91178252445a8a1c6731d6945062f9872ca27f1cbc1b68e7ca09b13148264eb59d6a120289ec1291cc144ee1fc84eea27336e43d64fb189f20e147d8513785ca04d281ec3a12079374e6e984848ecb35543b251358bca1c5a899c5ad08e20f9a898d1312266307410c8ab8a26708341078ac4a2632e845528213172544be106821118d544b608b8140a25731bc5698213185144a602491278ab206da673c60d19cd3b6e2c08edaa1d743ac0a451258be608da693cd2702c140f603b903ca247135c2864dfb8d6e1cfc6fd850aa24313e4242511f8ade15b42574a3f897e28fa2b0c54b0ac144161068c2a9c97441488f8e4b1955447e135826f179d44165f1910519b94476306863ea2371adc42fc85f0a1544662aa8231036d445e27c8dc8a22b0524723850c9e573cac6d4511390ae36a27f3c6f30cea3f9a888c675221f1bcc79d873aa21b1b3c6d9850a9bd713146f550fd898a43f2885c0090411398627d8e60a21308ac3d2510789b2135c74f510584ce32d2881c2070a6d1ebe3d7886aa203117c68850ff868638dc1b250fd89ee19d487dd0af0a1943e62d482e71bfa1b9c254869507d643de82d83e2a1eb1a6c39650f3869a032c58e485f90be2032878c5910dcd382e7058e5482770fc40699012826b04ec0058134a1df0d541ba50ed80ea115452e50eb9c8a204468b50e98ce61b3a873c4d10b520f8a730c67d1cc143962b881ca9f0f1abc1a98f86a1931bec196835721923972871c0090119049628084cf024942d66ea8714a153011405d50598146008a6f5ce4502912c4634886e68ac3152439644118ac2201a038c97500e210440bc81771236251c4bf897b09722c44785897700ee37ac4c08f0b12ee01dc7e58779205735448614deb9e1625dc2808fbb086e119c4bc8385019a0e848154b11928e246c4c18deb130219cc27d84b9128e0b546e4812912e62c444c286f31fcd2c464a3891b0e0e0d5c3a3861f01ce0d3406590c316221e2472290589bd7260c27d84b91bd642a44b99007825239861638dc89bd7133c447888b05ce3ca44c286f306a21adc86187891b721284434839f0e82180c30a897908ce34cc216441180e225d4803841112fd285619b8374882325f44bd8a15082226043588deb216a251c4c08355065a345c4088ff31c8a25cc82c83749bd728544bd897d0822260416a84f302ba05f40768deb0df6223c445832d06ae39f43a386bf1e6a3834396869b0cd2402c4b94411882242d4447888b21c625cc09482c708aa05247238e548823223c4458dc3130a1adc730835109c6438c4b98129058e05243bc8e451aa220044088163073e39540638411086e10bc4bc50e3865a1a44173872d0dce17bc2f485ab0b223b0c12b85369dcb0b8c772505985820b9482c814aa1c319a43f08d1aa17f027c10450b19fea203283ace8d0ef1416e020839ca0930e04277500792ea260c4be897b142a43544c08dc321613f0633a90489e5f36cc68b4edf8b9617fa70bc3531c2d3956279850a879335444068e5480e325d41e48179123625ec25c80710a023b7c4c08f2f12ee01dc2c082d50d623f2c3c0884d1cfe1b42797cedf130214040bb894702f2246c2668517086e11844bc80cd05aa1ac4797898506a2182c7e04f2f87e213e431886fb1cba19a46e4812912e60cdc803814d02be1e2c3f7860f08313b7e2808177128e223c44584cf024a26142808e6189723b7c72e89730cd2434a092c6fb0d763d443a1837106de3ba437687310d1a1a042b5907480e325d41e4897b02ee05e403840c98de61abc6924071930613ec25c8947111a222448d89751cc2260433982d50d62435c68d8f991fe601bc03b80711086211409289771aa213347978437019139864c189471236370c4c28df58de61adc69243c992fa25d47308df5142a0f244bd8977130213cc2c0850d1b663c0a1e4c97b12ee13cc68b8459101a204485f87d91c8a01dc856905b028e3f344ae812312e60cdc34886e7056615fc0f983c91531437e2d286e69cc339844be50d78ce63f627c9c0cb01f539866fa8e6109a6129c2528a1512ea25ec4c189771a2e20643b8880d08b242fc076817d1f2642c64c28f218d6e3c827c9c07706b21d142768171018e03ea7b8c57f0c8139866fa8a1512f6260c4bb8d1708b220443f090b10ce63e4c73081431ee142c64c1897b142a37d44bb89752162435c4c050dd8ad61c1286bcd17101e16348178973101a37e422c84f3111e222c4ba90bf01da) (ReplayFast.packedGroup 6 0x31cc44381d317450c9673e86bf0d820cb437d91cb0e6243148e791d11ea217cc6c8872f239a17d434e87470b8a46a41ce820b04ba1c341af8b911822301c5c580390a8e35541924b918df60cb48e5872f218a1cc48e38375054639f436086bf0456473c8e891cd04160974386835f1722474c3ca87b3064a30228e9c53f033e00d40188a9ea3a3063c0e380171a39473e17283749aab1ec46aa819ea39b0a841ba51cb865a094474e4f9189663e42862c251065a3a7486251c9865a3a1c1ba4e0b8966382a8d3c2d31e09431619686fb0e8e3d4486287310b8a471c0c891a71cf9471e128832d061947162ac81b0a38715842d94b97843a2e5a8e0c6f505e13bce1968e7d094a1bec3a38f51218a1cc45b88ef2a37f044c17851a7894a1bec2818b71234d46ce6288c6104ca098c1308c9f16b244a45d74b718a061a645b88490a34f46cc00e91a6a37b09bc5c151bb8376300a8d9c5030df63a2434c91b30e5546e60ec8b869e0b12f42c18f050a1946de60c8c4d04222e728d3c4a5235246bc7448017234d46d68da91b7176e09f459751b784f609e45af51b599462d6c1428bb0a36712948ba84910aa646ba8d8cac1041e2e728d7c01f00423a228d6c555036146ae0218138a35300340078e88a0f715dc83d51a78262008c1be8492a34b12f428651a38a0617bc34c872aa343106426a850a9f6713d4229850a9c0313d4700482381be03740114785808e176e04d80bc82270bac17281131325061e04f80bc82270dc41b987851f6612fc37a847d05ca0b040e686b1030e209c44a8891233a2624406880f1022132474687e11c8a39a468d8149029613c42818e9d08aa19a4091899504a2125c33582bd07063c0c3da853b0aca044c02b858b0806208c2ed8806904f12fc22d80770a1e391c7e5418785ca061c48e43a386f2158c1d188270b15467e32b84250c9d467625f919b89ea14328ccc18f031a07ea0c3c18705ca05cc4a45197809212628cac049009a124a8c9c52b0a5e18a27bac51f0c510fce0e586c10aee1d2a0c3c6f508fa1e147d983f3097a1ac41608f7509ee061a8c8c0d302c5061e0c3850c9eeb0b944ca8f7505ca1e147d983f3132e463e35884bd06a24636883913fa16214320c3c80d102235447468e45030e1d368c3814b069a00a40b0816302a2053c02984a102560de43a64f7587e61e147d984bd0dea3dd43c488110a1a13647384f758a060b043f08e691a361294334913e902b1cc440a872e9e3332340868ad49cd31f847228f18831712f422c8f751cd1061e0c3818b0579282e2ef85e314154626186831102b608228a9c4f70a150fce17283f29ce71dd4095478585d60b944c9817705ca252437a84ff098e39cc091849306fa0dc41b982eb05ca1e140a6918b2312454c4cb47858dea13fc2638e7302461e1424a518b8326064418647858cd21e1468d4e738dea0bac17281771ce625228c4c4ff231139ce1b884ff06e639cc0a68893112e454c4cb9189a1921c1c8bc83109ce70b042628e72a30f13140a45021898a408278cc4c51e32346a8c2c4db08293c6678c8148a2f3131c27f91770cc2342c8bc51838cc246062a886a2a2ff131c27f9175892245d424a517d9a3a1cc28bdc15702f945e63518557092545de24a8491023645d60258130a2e713942738312a2e311c42d683ea9d171bcc3678e8b0e71197e78b865ea2df367c0e5516d8fbe1fa48aa41559a4245ac0b8815509d60eb4217516b895604fc217916987ee008a8b3c433086212ac8b2c4eb02e145362e483f8a26713241f55119841217442e586529f670b944c74f798086011c2494f378c2a0e841f88fb30e812db678b8730902b1bec79a8f36900b15240fd47c9810601f401147c5808a446237ac81516da0b944c7881505ca3de41f9c2eb1325044e01487b509ee177c229805708060e2c3e287c9100e1dd437a812b02261f4a02bc3f107e62004402805707453e3e27b8de09ef33de41728f8e9ef3345c40887e11ef23a1c40a82e5132937063838dc0a19f20243cc50918b5a1952743c81516da0b94743898ea0c70d540ab83109d0f205417582e513260b947438f8f902a2632743ceb30cd220541728f8f1d0d3cbe1d680d9085d3a1e4cb82c10d62345c4068d511d1a37e474389490e020cb40ab83550622094479782ba9f1f13cc1ab889711261bec25f8e7d0e8e180c196872d0bae3cd44c884530a16204c41b863e9e5f0d3c4cb4eb39e5e346a40acf8f102a453416090629d570224899481586e2453440a86b1098a3e3c16090911d56272c380832d02ae0c4412890cf0f5a3a3471088430a1a1b3c2788eb29d5720547c7914d115e22cc35884c505820cb486484f11d5631c2848cf8f229a205445788b30d62131416089510e020cb484889cb219213c4755834d199d42461a890c705760944188814d1bce349c3c48271212120568a684c51f1e0b044e4867509ee2052755c50d10221f847228eaaa29b0bac8a689c6a2c71adc736514d9f1e0bac8a684f309660b0488a51618d6e0aea8a3c26b05753e3e5b682eb228e273a0a9c1531f1d457e36788570e35451e5b69147138545762c5807b22b71d8c4135159807602f28abc43b22ab0fc420c514f84b60c4289bc5f30e6139ce1a68d2696db455416082e505d644dc1b9837116da05dc8a791571ce6)))) (q (q (ReplayFast.packedGroup 6 0x160422783f107423eaa945c4fd070a450a241c4f90905474616991d0a5131ac48d34e8b8d5e3a2a7cbc67d1f2d1ffe25c87fe9dcb13147724fd9898a3f627f2c4c51fc910a62718428a4e31314938526785d6499a92ac2e524a947de0ee91f69eb31adc7ac4f9189e63e4251ac453146947e613e91f8947f131451f4a1585ce2852781c4c51e053f2e2628fca8f9f0de43e75287866e23da639c56b18e5478e03491e291db027c4765285899e3ba2817c4b9205d066e0c2819aa0cf131c8335129855244a2941c5011f754a06380927f866239da93ec2571c4d49ee30591850e7945a62198431075a45a2284c50908b249e640988370c8549de36086bf0e0a38343a3527589de10a6052842890730fc441c484187e213f4420527385660aac33086a0a4e31ac416a86d0a3cf01dc07d4b8d87e2479a485c37d06fe14ac29184c9171923de348872c91e3242c478867311ed242e33c86751215374e33e8dd2a4df218c6ea8710a4db131c27f8490a4d70e04297837f0a5611a49354fb186fa0dfc2958523099a11bc5c6c3e307ca02242d94a9390de22cc45180b11f61295e5498a5703b2077c5c6526b8c4e10b2934d1b516d2098459d4c158c4e10d2276c4ed0e612f76307861512252a4e5498c1503a22f72862c4f52189499e2d581fea4cb0654555821b155d498e18484eea4c3084462e525f8e021cc247fc43b089a23fa3f1c7e310254976235838106fe38b292dc5f306761cb252cca5914e22e9c0e88bf0a1cf0df41bf90e6a4b3132c2495257825222ca705ce0b02c149560d08200a4a7241c1c2890ca4a30b848c3524f81ae0fdc217524da3be17dc2e38742a08313ec82084849f3b115c7ce4d4988c63522833c4ff09251c6e2cc90668b9b15ac2e685368e271c4c26b871aa16342c46884f6f897e03342248f6f02c5492e3c7886b1fa5382626b84df1c1149263c7886b0e79491e02392458aa60e72921c06f01f94906003800901d548fe1498310a47b082418a523b8326064418a5109813e442291cc6670a6d48de2938208a46b0da46d6873ea46738dc1b44b8b808a2e2a918c54f245f01140d94ecd9d9a345a90ec299243948b632d8252a44300c4910522b8a9e07cc908c03f036507b60f69210a45301ec913c7630f2d489629385fa924f245c495892f231e249a911c031012e48863b2819ea43f15dc0e2521d85120c4290dc2570ccd48662b881c4a42f01940e1521580be071a909c05f0385484602f8571038d483e0878654a41b463c4a249e7869e0d344f349e1819e032c4f0520b81da05f23b2c765016948262bb81c69ff71abc7fd520781da039a902c35f06b9480e07680bca40318c48ef51fb8ba247ea8ffc4f507e2142c24d8416a3fb1bb437485911c2539562598e54a3f715dc31751f984ea09e45e651f783be299a8fac4d1012147ce156848f055547c60358065085d47be0188d08a3db35741cc8041040147ae1ec8d5c96b747ac5ad827f176147ae1348267166147a630a873ca3cf0e842208416a3cb183c2238418a3c712b47c687428bb7198412d40ff807603fc2ed51e184f2098c5ce4a358876113451a51df8b8a17da5edcb7d17b609e466351dd8996140c3478490a3b718741d5842c81ef10fc07b4fb1896a3ec28ecc5490aa21b928ebc4bb22a5475625d850e9ff712ec1d084410c2a143c7fd880ca3a701941f951d18d62161c36850878982160484351c99e0a1ce424e849f0a16105682f84149e0b219c43487ef1c42105424d850a9d0f182c76e86b7208d3816702850c97972b145d0821d18d50f76020854d07ba0e62487c5cb0aaa08942fd48ed84460114061481f9186160445146a7844a46b2192c6fb1cfa1b041968bcb0d4e0c94398872d06ea148c297881f1d390c96192850317961a9c007852f003a148c196835f11da030c03891c9041206cc89848ed864a140c5e586a70a0213c400b832d1cfa1b0435686fb0e8e3d442f9837505823a1c0e38c7311963c1448788ed0b0606ec5f84f0591863c144434325865a2f2c3538e7d0df61cbc19286c106ea14bc291881f18a1473e41b8812a397140c1ce51c7801a006c06151b9876216c25e5c191065a064c1864b918aa6155c3964ae3935e160c4b14abd92d616044b14a59a372077c0e98a588d4f1bec1968abd0a3e3d443a38e7d0d7e1b041ba8ae30dea1a9c25484ad17221cbc39684e309ce140468e8f350c5230245e591c71b4230e661c8c70a37346e452a4ef38432074c5594c39975e086456a4bcb82fa472c0b880dd04112e4619683750dea3d4434d82f08d4f1b0435f86a70e5a171468e8b908d4f156415086a6973331a45d3820d18492e5e6348acd04322e9a571c32d0df6140c73b8ef2957f187c23a8656957b0cb473e86fb0e8e473c7444aab957e2b8c55e821115552b8e10b8b96957f2b8c5e5820f18712abe557821304322e62557cabf041a2aba8e7c5c50ba245cc39851cd8aaa1cb28e5c0c12261471e898810d20e146a600480190265462600380130265431625e8453221935560e98ba098e719146c84c11803a003c0614c0986be01c2192c251065a1bec1928c079d3a1cc2192c6fb0e8e17141968251064a46225c8c555235206ca5c5c55503650c96862832d1cfa1b0435f86fb1ea2472c398872f0be647348e78d91238e064468e8325056e) (q (ReplayFast.packedGroup 6 0x2e360698b8ca78b13f438b84db08054f0e2388656a7830d1c955c2d925551b562c084c10fc21b5424f8e6a8ebb1d743df53bf887a26fa9dec4bd09ea143440c87c127770b3c9db47fb889e1fea9dcc5df13994ede1a18368a76310ec7b5535da6ba4ec29dac38527611fee27c83850b021fea9d9c31d25614ec625b84f9090135366a684eea75f2b5453c80ef16193dce06683f11ee54eb62a983948ff713043fd53ab8d62457a9d4c3a508ca4a4a89ac4fd063e44d29d3c6691a891a6e34d86890a6d4e962338f7c9d2712dc74940f988ae02c407c9386a74713349cdc4610a2d3c0611b82350bae3c027b9c163201e4e6a3fdc4810ff616342dd88451ee535166a286ce9a9b1c1c6a683130bab17541fc53a186963e829cfc6030e914e76339930ea73710fc20b50a388a20fc485153998b023c0a6c5c4c71b154e5e24f8f66a72b13341d2846107c94e4e17092baa5bb0684179440b8e22136c2055033863e4b723f3c7b51baa40ca07cc0f90ee21f9a9c8c45725914e3e2638f7926714e361a98e48a6c33c5c9b0538b8d5e4ada87bc461074a133487b92bca09f032c3b691e68dab1f843ec86d5209e0f0a9c4c7bb06d13a9617084c50d5e0d2c75252cfa59e21129c3c4570162178c20453858c0634c23edc61f08ce1f6c28b47d387e203340af87d30f0d4e0e2348f2ea7030e0c334926ca6ff131403b85810296365c3664dd38252374a9bec6b126f70b3c36753798a9216c29bbc2cf1b614dd60919250a6e70acc2a89272a6e319cc38a4e3f86ca36c43dc84df1c7d4dbe1ae8312a6db1b043a552d186a63e82955c4fd25a139266a88df92555349e693816104d239229b5c6b1098a1edc3dd8e8d0fc2391415d8d1b04e20522697c4651a5d4da62c0844f0c814d9e21e80d325854d961d6806ca6c710f40698165201e4b0a9b0c7310e5e1a1c68e535f81120faa9aec7ef0ff54d6e29285350d454d6602292fca13b147484e5357996e09fc5e04b5b96b62eec650826d16c54d5629185330d454d4e2bb81fea637147498d46c38a5614cc36192a0a6a307dc41f8200982b14ac1bf852f07023052822c4b720894d3e02d80e0a69b37e439f5065809a41929a5cb910729470e6df91c28ed71dac07d53498a3e149c2d95347853e4d1602481b49d4b1b3c4218d511bf23a921efc3df0b714d0e04481fea6830124981533f81360382040d0510102080299ec6630d854cee0e181c500d2367a99cc4c71b163e6c83353378bc64cd60588acea667210c998cdf91eb11d6e0c6819104691036100875b2655101e20384d508193e2e34e8f8aa65f314c996c26918894cae10081f70ae2347a994c1a1047d4c9e991855309de1c2c2fb4f8187ae3e02992c11b0516096a991c5530b9217da990c55503691f2e01c854707161f2c3cb819b0642067298fc5cb0bed4c762a485b12637149c2fb53198a3e14b43515317a616460298ac05b01154c3e379930ea62708c42fe53118a3e14b435052db83f24b6c100451ba616146a987d26f1f414c3633092e0a617148429685f69e0b0fc421d86151e0a1cfa984c0cf22a94c1e21d850ea60b467416a8e47230d4c0e2aa81b69be70d446f9507d85aa3a8a06bc0d720f94c061028312a5ff10fc80952fd8ab206d2888c6af22212c761a68b1c8a371544350425385760afc12985690a3540a63c49028a5f70b5435887e10f56346c15d866904a20aba97cc34d18f14bde37d8730a5eb0d5c6955051a0a20802979c6a516d13cee3348f3aa5e30e0c75552ef8bd614da976d25503424146828808c957f153455f864e8ea739cc3a952eb819603e2974c5e501621022973c35706e9400e25e850d1022391480152e5874a493a971c38519d9163e1c2858f0a154b862ac86a2a5bf10c421a83a508f535363838d4d06254b762f28712a28b0b6c8a24f8b892a13247c552db80be072a96cc2c91b694b5e08981fea5ab13140a586d300de15fc0ff4efd89923bf2969c8370f794b4618e83651b621ee426f92cf9baa0c7433a8714a59b0d2478d8fa0a5970d8c75c8712a593183c9618fa90c7d4b1e357860d246b0d2491a52c588ae183c9618fa91f394b0e3079154a5833ae41b352bf800e002407052bd899a11846eb52bb81960d1c74cce9902c54ae61f880cd02be403c20b4eed9dda1b4a959c3691daa0aea956c6af06964acc6a88df925594ade1a592b59b62137c6ef4df38292349c3bc84df1be5422626b9088a5670b843db836505c2131442187790d9e0a0c9284ea78d5e0d2c75352b18cea4abe2ef8712a55b0d2c955cfd52553137c0b052a7898a4a9617086d2a25f1f9441d4a2f975244bc6134a17945e19d43398a16945f287433c8a2ea5430dfc2574ae38bc618fa55ed2a1087626a22c3cae30b0e2af2951c0b70172008a0d4c1a904014a8621c844d13714a7e6c8854924494a76649864b19314a6e6608ccb08022b82614cbad192e08446144ad395a611fc54f529995860ff462c52978a3e149c2db4cef870a161c6774c6f98ca31bc23f8b4ea52b33345b5847f19814a4e1f583e5252315341ce4dd1915e22cc01147558c62160457145dd9ba20f0a28dc7550a350e1e22785dd070e100a366c6cd093a1b52947c73f1d033a048aa48e391c623940114eb5898213e41c286791d693f462328fd0a51b1afc12d4fab8bbe) (ReplayFast.packedGroup 6 0x5c2a6dd321047606baa6cc03f2997153c0da4fb58e523ed2364cc930d92327a8d1cc930c6e3232756c50323463ab4395534585524d129e8c449294948fe00480e497972f2ca654d4d86b6055c3838d4ca1b749d486d46d18ce61b428e9c2a5247d0fce1f991d3027e05c265bc4c927a1328e65b8bb7195209cc6514cb7a9b22f341308cb6a9b3097c1338bc0a9af1fa46fc8164a9ab0b5c7cb537b898a4dea9fec12327f9514e35e86b90a6e36eca2954d38c3e41b29cbcdf90fd218549cb8738a9a3172c2e38312a99f1aa492c86a2805f00bc05a54cd85424bf2598cb3104e22f025e5d4cd159e08645e554cd8436087456254cb97522a9410f8bcaa14b367c85254c98df63872a63c35f059e3452a62c6b7057d530e19d88f6a983140c37d872aa97f2e0c666827917c546fe08c8130a0df0d247c24ff988aa41bc8614419a37e0bba0b2c41b0832127c7fc40e989be03a40b252358c2a48d2a5ec8190f8252ee17094a7868a0da2a48c44920022034a4894a6a9731124a5bd43502c552d63838742a967089498141e583ca070a842d0851eb12d8e5b18b6905022cc2a58c5030d1e3972a57c60326b94c3e18e834b295936262e58d888d9713dc25e86af1f42217c98788650c721b2aa54c34b295152b61618360a957168c2cb8704a95335440b150018fd2354480054358f1650d43f7849b0835529e68884d502bd529627b8d10a87f005400d80e0a09f413c3c551c1a3820bba961c43d2585474626091d0885313ac214535f896650fa8d9c47126bd120e25a84829cd30b5473450f989a243e28b5c25d23653cde21c8f36827b04f48b550d7896e435a869c4b921a51f5e21c87d6a9470b1c5ad54a18b2e1b92a4fc295293b19843544ea989ee12fc4088e45101e3754388871728da3aa2a4dc0e7164d3d7e2518f5ea9070d4c3069482a9330d2c30592a8a92f15dc6ce510788be4404883850ea9231364688415f819a057c20c543b88925244688833f101a1d2c6a887e90c0650eaa4ac2cb2465441e24e9106a927116c8ea549188923444a28880c9f2304a47c8548f89a216a437286e726be0bb2a46c3a129171adc40052f189024bc417654899b0a0c42a43c2c321fd42d66d8836509be42d43dc54858b561bb2a41c80d255335446fc92a90e7952062ac86a8a8ff1bcc18e82c31c5d14262c28508a8fb08ec9908234a8f7354470b54798d7a1bb2a3bc80d1a2151d638d8200a8e701240db54718aa21aa2a37c701062551b638882770e2d51ae37987169ccf399c0a5527b8e7e127c93d4ee98d763ba437285ab05d951a606994049f7b3ef48f45467897e0b3487f4fbd90d2034c7de545d8ef239146a8881128b951961d5842ea8c70b44414545780ea515aa30c3530c1a382439e886928bf38846dc945d9bc213640b0518d897e0d4435b918ca22b12fc88a5085a10a21a2a2dc07914b951661cf8434a8af0b440a55455802e00741bf80e1085d514e2ce86e6a8a33544a27c0cd02c551361738374a72f10ec9cb544b9c06143a891c4bd224538ce70484bd0d5e392471952e588ca4b92a24c59f0b2614daa23c213185550f6a1e8868a88b117c2875243815a490aa21c31d0e2551062c0863a9a6f34dc38b543f89e612022f0c5e119b539be16c8e6ea87b3884287540d8b5a0f8a6f5c0930b7229623b9c4bd281a11644088deb0ee550ee2249000a3cf032c8f35439a3b650de69f84eea86b1e2c6a887ef101a4682716c46b1c5950ce0868656a8630eac731542f8b021422a16c35d19c9411e30590471ecd50ae02583e49e0b13d478253e9a7d22032a14c43b22aa417c28554278afe18eaa12c6b105a63afaa11c60b13355086006801f0261507e16a8e6920513bd62328ef4a83b41ec0ff541b8df6468c93b530582464c1276ecedd28330e84a0bc4a10fd93dfe3348f7ea82b125424c84c91ab949de93b8744a00713cc094900293eb0b6c17189f49a3f36fc9bc8d1f0e55504ea018364a82319e46ff540f8f7e38848ea540d88b2143aa05c4a3085d448e421912310991e4e3c983269f37124c7cd8494a8130e848ea880d0fd24172849d0930f7d42563578f090da6135c84a4f098d5e3c22a03c049035d500e25e9402a80b0d0c0b154038f6e1efc891cdf91c42448aa00c2cf258d4ffe34e8d8aa7fb19a46c553fba0f607ea9fcc9970252272a9fbc81123393dfe2818f7e9f17140c7c553f586360daa9f9c5bb10254fc61a98164878b0e8421c83c4a4fb1d0c93e8e0c9d7f0d3475f53ef8aa6154424853ed8cea422a9f5c0430265057e3f9878f02bd4fa63f49366a033131416a86b120314d7e25484a50b5a4d7a9f2d3e510994f9e43286cb8fc21b2a886c6b122194f9671093cea7c72b0c10b8c1a9ba713ec6e941a9811216b40d48eaaa22b13dc88a50e9896e43a29f0c6730ff54a2e260928a9dc3130477053df93920e144d95123a2463f529eec7791b4537ae0918deaa7b713f42ef8e3ea7b3151c0cf53d79a1e0fe29aec38526ba3a7a9eacf7901794f4e20193810e214f461c788531ef24654027478d8f1a058283fc7db0c3e119c27184e5085a12a43a14e9f887241fa719c80d1c663a7a9e7c4bd279b13dc286441589b60e842208414a21b12f488653cb8f761f8436653c9868e3a6a9e3cecb109d3e660948f98a113179405890892269))) (q (ReplayFast.packedGroup 6 0x29165228fc715cd3cde37986b7069e3cdaaddc473250556e67c086e6ab1f0b5cac750c185ae4302adbce532b6b30240bd55ad899e3a1423685a91bfa13fc37384a92b5956ce40087f5276940ee0668445074240ec73d5035a32a449a3edc4c300ee40d23b5c5010fb625e4785897712361114170876aab63063c0c681f8ab5f05bc07355ad87c654d4ad5c55720b53fc625486b91fe142966b790a48bbb12d41c28439074217727c0cf7d1b1649b40258f80861f0c3c18b55a98d7a164437655a7854e4712ad2c6bd0d7242f2ad1cc59174a073c5f750bd8cae42f432a55798a0647743478e530dce36941be854d0096508435e86b9237e14dc78b9578a03b00f480e55a18136341aacfc47d2af93fe627a8ff8ab3b005c01081412541566e26586ecab330d348c850dd8d762d7c86e8744ab2f2fa45818243183956561c287d6ab271b8c52c55919e6616d282ac501099e1cac37286450a02133c39590550dc9563e0948ffc871f47743478e53071e1cb48df958d9ac63bf2abed57d12e5562e25f94569f9f4774347850317223f3a89cd4632272385aac4c4632119561e2a586a10a5216daac2d1ad238a1cb28d0c177128d1da625f80750892033c07d87690eda1fa440991a09def3bdc7be5583930625fc447888b0e69205628186fb102956062368f7c8ed701dc73d80cf0ed555fe3418e0caafb04a44bd557b8252553a508c43908762842abccd630e5555de2a486450bf1456e02983bf00f6456c28c5575808e361a6bfc54d2085162e404858a806f00dc6bf557380ba022aab8c115245955be25486e4aadb1b94ab5c6b904b555a629686a8aacf358418a55658e4a4c642ff5563816224aaab0c91d0cea24b2aafc52d0bfd55760588924890f1e84153867f0d52533c2439194a553082c060467f854e449a32dc1150cb609c433f47cd86964aa20b2c78f10d61e2c3f780cd0c1605922a3c4cd08c234cc846438b8a8e0e2c3e6819aaa9f553c2415197809a465aaadc339226d55667d184aeaa5b0d2ca96441b8742111420d4faf8c2a3ebaaabc3f125d153fe30a94ff1ca9170e26d85c29daf1aec76b5555859e500c1b4555380de03eaa07d40f06d1443e25b86730d5e443a857d0af234955462818e530d1e4774395804b10b1553e3fa87e91d3d553635d90169ec313fc263869724da54e47b04f2d9e5a1c5aaa5c6e50dd21c6c176539b89fe131c9cd554980760234aa3c011017955168c48fe2a72f1bcc9cb55438a0613baa61cd1d2985550606794d6aa7f032c9f8553d86923c12753c2e11d4d173e3f090e887f3173c1fc53899c8a4e22a9dd4d10bf554e62a686e4aa6f14742b586a90dc954d626883eaa68b15649a2553382ae1c1c1ad8312aa631abc39f536d838a487c9b655118c1a54449db552f8a9217da6e6c4fb0ce63732a96c6f3063e3a547ea552b80f23ff2a94c6691c79411633c82db20890cde19b869d0a064ffc936872d0e5e04bc2a986ff07323a142fd55278d2240daa92c6692a47140c72e4e3d866238f2a90c09d01794f5e0c98191062d28c6201863307851d763ae8362814b02940724a2da7ae13ba50dc2171725285e50b8a31145a19f450d473586621cd29abd40306cd470e265850329f52d8e37d91c2903b2d8c40e935699430a045d84bbb84d6328a5d9cbbb04ca09ec5d94bbb977609bc650432586ae0c92980c0231aee4c0287ac5ef21e9420e30c908c9c1f14dc2d98d3f0d0a095c84146c7898211143ec8e451dde1b1c73d47358df61404a6487310e6a1a2479a8e0eaa3f182c22586f31f3a20c439cc7e91bf23d9c24f8738aa3b12fc736551ba6621432a8cc4531a21545e1628ebe979b133c1738501066e4a1c3488bcd29f54cc6998880caa2b0d6c7a85513863239d27e4c5f32985181e25e8fc88bb3424c1b345c3893e1072129c4c505c20d0c35893bb27924aac6a287b70f7e137426f814f0ce219ac6a88e8d0fa2094c0b182bf0c0e176412185c2aa234aa43db40e98742034c0748f36aa1f0bbc5704e75859e39d2a86c6f329f1542e1678f0caa1301ac0e355078d76407aa82c34106c236bc8c855038d7652d2a80ce8d057153fea6b880ca9fb183495454fb8e5e1b9c374856d1e2d53e61668e2e9877336c5e782111875512e16b84bf28960d92a7bc50129eb17cca79c70106661cc2654c4ff10a64ce25e6c695176f15243734b5f8d761d225aec20b0bf5023e0088009011d2cbe112922a955f2cbc5578b5d0502099c5af4b2f965e2edc5e6827117652ede1348283176d2cbe5978b3304d62cea5aecaaf16ba09bc5b94aaf850a09fc1368ca895570044004808a95472aac557821f042a2a8a5b7d4f3006a00e45b754f3966600dc5e24e738cba198c158475387c2024a057c28508fe06142a183771ce6067c05787529ce711fc7398794a9e3151414280350339489e016922700f51e163c280ff07c953be1668148a9db11bc7414e7b898639eaa75c3511d0d4b262ef92c89ffb3ff424154e982523ff481754e786da0bba652d4e704f209b465254e796d609845b041d183a22fe2655ccab29ce2cf41348bb8a9cf09fc1338b6099572f3c5ba826d195553962a586d70d45538e009801901c9537e00494dea08f10f482354e1847e364698d8d90a9bf028ca3e5227a44e066aa6ec35b02ae405c69584ad1fba) (q (ReplayFast.packedGroup 6 0x22ac30195ef2812228a470c4bb1d3e1fa493240f7919622ac4378ca101ee033c48886031156112447086bb202e0cfca5c88e522aa417c9e848e18c0622ac224949111ca239c37988e09223112448888e52a0652dc48a4911a72e582ca8188e691c313d41f891c891bf191c64640f791be005c00e80e310de141c455837d06fe238423a84d10b520fa4037887f0e1a57ac2248e55101a206480087710c0603dc0589603111d23861be844921ce21fc0668b1f06fa477428381811b8652dc92948df915621bc224850706fa0dfc23c89110e1a2c8406688e111be464c5188e5511ce2374409860b09a20f8c41b8f709643141c23c8017003a038c455954110dd24462838479002e007407188ab10de112429785230bee244435d8707019e2c847a688e109ea50ea7a6cf4d1ede524419f939e9e9b177c47249118a4614bc2fb850708f2005c00e80e3115611244888f4d164e0334470554188922c9aa26c329289949ee1a2927a9943232ca8388db09ea21bc45584491a222034650954092232454afa8910ac2716bc045561188022baab07c4d107d14e5e22484f71a224e5c406560d911e225c195944ca96f034c30a8353296d582e1a68f6e9fa70d147e953f181a64fc2777c5851ddd582672294ee963318541a78b18ac0f096c18b560581a62caaafec50306fa003c01095fd0925580e2f9864e921b24343398914920b19cc482560183e24d1aafed5fd092128c62238e5510221f6440787b509e612ec1d083f1070a28c4a0455ff86fa003c010906724da57f634e813098830b3473d4bdf97be2bb41078c40abf70df47be8ced070a22ca6e5cdcb28d541e621c83f1074241e22e7c5cf0f1157e6833912924d957de283817ea81b0df41bf84cd08da5032475c07700ea23aa791c4d105d63c8aafac8ab0a5e14ac318860b0c4a11e467f51b58a56005c0e54bc1888221d2598cbc1236a09941378b30a327464c8365265901a4c1a650c61511552a8e9328aa2958f2b1c5d148e39946238c6508bb291c7328c13b8bb291bf0df40078021003a005c46f91dd11c557ce45d92a189ee4a82af3c2c31b614a8627995ea8eff1aecaf392a08b77003c010801d002e374443788a3059a12e473d8077070a1dfc2dd83c4abe311b487355ef88e2439aaf6c2cd029557ae1be800f0042007400b8dd123ba234aaf4c077082d579e0b68f50abcb0df4007802120ce49b434b8130abc71aecace55e18a02577e3809048abbb12e418e8dd2abaf1a5c936559da03e5672994c34522c541260ab9048a4d30cd49944bc1a36a49a4131826d17814a8626792a0a9b307cca6c50eb896604a416390ea9e3f12fc7904add89763c7a563cac7041e307a55dcaa91576084456e44ed89ce13b2603c701180d575616d900aab6f065c5cf559f8a061242ac1c32d065617f2aa8c10d01814bbe2f892eea93f133c372484187420e14420523f8ab2527a3eac007247d105e1d0838507e20f143ea8416aa8b0a9c97e4e4785aa461c72391a4a0fb1adc83e4fcf9f9e0df48ee5411a79a12747cf53438b56193a7e7c4cb1f9d473619f91629dd70a848e681b29d873bac76142d385a60b145045333a6663c9a872c1f721ca08026a7c1cb1a9d4b4e0dc9342a30b3d6443590c98f8241561668f0c9e0b16ac32b49378d6e0d3c782438f866e05d41c7476b90ce1fbc74f438f93060cdc0ae838f234225d21c7c91b071e2604167893712fe3c2c3b58977130a0d14aeb4937871e2604280902112ee133428b8461126e25e280cd2d30c7d24de1a080cf18f205bc586438fa50605dc4ba838f1e161184166891b12fe25e476089851ea205bc80a438f871e24d63809550871f05dc4ba82cd123625dc03b897b14f20e3c630809305d2567a1c7cb592a8a29e219bc983128e40641af8071098e05e42808337071e432449a438fa83e0c9449b433782f2575419b838f20a943261af94b100e141564bf8973058e3c2c2338977207625e21c7c35f00e2131c2808631071e223c4458981283e43244c2438f82f20cdc280835f00e256dc8ee868f2af2012c1b9838f10b21cb280cc983128e25d40bd91852b0625ec1a1850129da25dc80c8981250611a44bc8e87130a1bec83686bb0c064154aa786912b3d406628094ed12ee18c436294110b0226147f290191a3e0e841db897908d233e2aedc7012bb31a3c397558382f63df4083846912f2034c586518592fe25d416689830a023be477b84cf13024614ac19411130946161779184abaf0da47688e7aaafb01dc26182cd27134e240a54ec1868a49ec760504fa09e430a68fc6fb1a3d4616abe813516d53fa61d084430c1646147f455b59cd621343c08e7a866f05ec19b95b4abab3df4ada55d385ae0b8450455d180ee563aae7c1cf18b55736691953eaa530e146415411a8020d241af897f1dee25ec4a394111d4a54a44b953fd898a05249fe86ce9db70d2476d55cb9c8a39ea7c1c6b11e063e0c7e555c989fe39a2ae3c7c11e19571635b953cab87131c27f941e9f530e8421c860f26d23ea47b355c18f7e388468950c7a18e531270dc3451fea386aa42c4cf290905962258164ab7f1a5c6c5527b9bf21fa4305844b24f505961a58164a89f10f42ef86f328d6182c39c885482cb0594a2753ab896e19cc9d555bd8d6e1cfa714ce950e792b9e0218e290265) (ReplayFast.packedGroup 6 0x2e2a2eac0a90ba90dee92e80e280af0dec02b440da8ea10327d3c471291d3dc6383927c9a4f0b1c6934f6f85924daa040c00701013d3606792c49e931abc4004ec1896e450a571c45715c53ace2628fc09d17033c9c84abd8a0e2af2701d45501c53736044917093eb0b844fa4d598a0244da62dc4ff271d2fc6152804902612f8e28e85290d7a1664acd86a897bb012414f81ae9783011c923913310b12ec6136827117c52ca68558c9e83c32fbc5d281d31909075e0eb81e117ce075e0eb8a6703b2316a0ebc1d703aa29c2591cb2916462e7c0eb8ba696532e1c5f381dd17e12c8e0e995ce963f0adc5d848f18b96031246ec51f2ad122ae8de8b3c8d8f10fcaab46c386a63ef207bc1a120c1038e46e88f1117605e445580e3114610e41d086c301ee13144378337819a01dc7a486c70941038e46e88f111760cdc46986c302ba03dc36288ab0a5e007429180170b76230c2fb8fb10bbe038c43780cd16512a4e25b83a12b6523c607b84bd11560cdc469930710221f8421d84fd0d860df4007802106fe007400b8b1f11e2228c59184711d56221c1718f4300de0f941f384c915252c8e25e9307101a1fa49b388c291e310ec4784b1f8a0e42ec3614a939ba215fc33986cc91e3234c9e7880d0fd235446ac48e7888a40f246ec89b01ee1b0c19b88f1117622ac3588343059e23743c4919091bb234c3f08e4521d24ff445943378d8622ac473833711360c9445d88dd11b50cde47383370c4b05e444d43378d860574386862529ee0cdc78587010a02239c455889b065a397458f87312bfe19a42eb8a9291cf189436188ab16463c2c451843911ce21bc23995fa91cf10e41d088e7029a4ae2591c6c302ba0d7c0bf462581ee1b0c59186251176239c0a68b8d859e4f22312c62511352c8e31288f18d8603dc9de889a8c4b14bc29583250c4a230c46d88ab0c160df467986c302ba007400b960501c604040838aef07fa33fa361c6c311e222ea489c6731d151b0e45580f710fe244c36149059a0a24146794915a0ce0a8c9364913895a05b4489901711b6240635782e124691b0e43f801d002e1b0c1ad8fb702ea0392361c0f70d8a21fc36184c7099a05d428a800f002e023443f815711ce03dc46d85330d8a148c35088ab06fa14bc295862f0c2a2a5c6828cff19e60ef4480490d8fda21947f448f190fe23c448a48ff8d622002478cb8d01ee141c36288ab003a005c0ab835502e623fc26980e51f6e2c8c45184ad0cd223c41948ffb178203dcace890c978314ac297801d002e03947db84ad203e18bc4558bc102ae141c3808475062633fc104925b17b92f062248bc096472c8c47fcb1902e60d540ab8b8d01ee1b141be801d002e03947db84a717020ca470188ff0922124c3348dcc91ff003c00b808d0a0e0df40108e9d11fe11d45488eb31b0a0a2c24b4eb3802e14ac0e5800f011a568c87288709c0732842728e9d23a60a5424b4ca189220aa42494b8d82e62e32478c533004223c4380832d229d2e365c6866901ee12f4455837d1942132424b8491024613c421d8fa70a153286455843b171a003c010801d002e374407b84bd10de143c4088e4506fa13cc16a90ad1f4a221c23f86f519812e3607b86c516462c642648b8101ee13241aa8157097a0df46508dcd171a124a6e6c32902460a5c188870720fa236a650c4c9097a0df42488b8d89e243ea5c0c37d001e00840989355092d2c8e4598eb301ed245648a887e964320346fc86af1fa52c6628195de922b245446d80f71156226c357953c920b11fc5c04901920a240248ac707209213c41ad815701ee12f4455901f0e8e12b43018171018e50a247ec32d0e5923ee1a48dcc8b7713341be800f06fe005ca06846d07ca05e404540f781ee21fc46588fb099e16ec48a8b192bc623f258cc9151196370c46d491591f603dc46588ab0a5e007429580170e6e245458c8b8d1942038c2898b210c4a18540698b229643232c48a8b1916423284007801711f6023428988ab171a14ac0e59267152221c4475c8eb00f221d2438c8eb10e1328647d817916312c8647d8b1902f223ec48a88cb099e0df4007837f002e144c5904b8d899e0df4007837f002e10dc0bc8b1f16430f8cb0983e4963f10fc21c8874922b245458cc5bb1135245646588fb2bca22cc46588fb099e145c21b8179115621bc25c80cd122a182c46195f12bd2228a48ac4f911560fc406688fb1196057c8009155029a1f7c3fa87f311ce1e3c469816325d240bc19f960c91cf0e0428090088b7722ac069835f119623ec26795e3002e14ac00e80f701d622ac297862f06ba2c6446d40f781ee22ec48a88e7119622ac58f95e50b76230a58fc8cb122a239c455950711b621bc518c2cd1d8116eeaf885ba922b23ec489c177113523ee07b88ba91cf03dc0ba88ba81ef232c07b88e711f5241e25f90551c063eca47dd50711b5239e49b88aa91cb535ca3b40f7919603dc47288e7115610ec27a887f1b8623ec688880d1aa251a2473c8ab087621fc47294b712252396455843b09ea21fc9f48d1091bb10eca5b40f781ee232c45595ef11fe239446e89072a06185447349079156232c07b95ef11fe2394a8195ef120e12ec983880d0fd22e3246ec8dd281257bca818907a96e241a46ed5ef28122372488d1d50f9a2032472d5ef11fe))))) (q (q (q (ReplayFast.packedGroup 6 0x442c89356278e5a35842e883250e5a1564603820906e20024b1381b2ac6f1b5c0c8835f0ca6195c50885d11fba15846d0811124562f2c038888f0d0e14da865c4bf12ee143c3fb881112f61f847e790caac6b193c40581f887c306cc61c43d383220f4c04885951e1e0ebc34384d3095d0f4e1f083d3095d58ce39184eea00f1c0436b8503200e0822b18c5950a6d58ae38082570d1239cc3335007814e13ba36bc1910be60ce4396817329ee0c94a79820709c613c428196310be60ce439686690dae272c46d8ded132e4a1c34d89dd14221ac4238846b136a2a4c4e046d7867217cc3968669215e1b5c4ab89511f92401c4a446d78e5a19a485796330ca6195c508862f1e5e58ac1bf80211196050436b562b8cd2583434d962b21a6264ab19c3510cd242bc35b84bf086e11ac28580e3101a35446fc8de702c6137c40087410c06104c327960d137958c64e989530cd222ec4e1834f0d6e12e4869898f0d362844238846b135a03a44dc4a1389f22d22508c6530ad6195a343c5030dfa1a1c3974a0f81c651245078c3f19fe09146094a0f9422284c2268a0e97cb2fa41068be4ab3f0dfcacf80e2ac5f140cb16c32d24bd4b160c992c511dd58ae8c789c69b3711ac6cd50f18d2243c2b14c5951e2d4cbe997825f16994cbe997825f84be09d41318c4684bf2d3c12f8b4aac4f174432493530c5d58961098ad4ac4713a48ed8f168287050c59f4a9f9586290c0a18a9eac370064b0d56219726587e1228b86a4c325244cb8e331325467e2a78555233d1c86392872124c1567e235842ea4c3199c7875035a4c22e7a61ac44f070a101a617c4bd0a1530b601f922b224e1b9a5a3c5031eee40d4acf4b438a0612625a0cb41168630d41388c2c96832d045a38263185d2d0613e82651681587654f821716a9586698190409b1b40d42484bdfac322eba55cc5c50c8a363250dcbdf1572087450d4ab9954a084455c561b8016030a8f0d11f0b6d32966528b9f23c22cb2b0ccc2b041e2b52b0bcc99043a2b52b0ac09f1b31584e01e8130ac2346fc277560d8b2236eab05c109017552fea5f960b04f609f459e560b96d60a145e147a18a9e1e82b02c5592199580e01f81aeabef08445aa5261a4c2306aafac11304013f7e28e8fdeabd33df427f84c710a602349d183d920ce44ee7f091bf22751d2615091c48b67370c1ab85b31ad61b043a455cf80b62aac07255b382ae0c4aad1c62b188643da3f8c919128a25c46fa896e81bb03743f84d738a5235caa3dd47b0c1a20c431f4665861a1994189559d8f1e21ac7ac559b9b860bc2abbc25d0226024aab8c28321153ebe0678faea86b034ca1a52778e0e49daab4c6d510b5555e2298f7a9c23384479e5541a00a3b6431d553d86ce1edc3df94119bf23884a0852b386824aca97dce4525f654e60918fa4aa23160422e8640a9cb0b3c9e386d2a9bf04d487d82aca973082486c815b09dd52de16589fe972b2aec10b821d17292eb693a8170973b52dc5ce8c4f04c22eb25cec27b04ca2e72a5bcc5f173e09bc6224f3d89a21aec79e549f9a76390aa47d04b2b4a1bb2a3bc2eb0e361b9a7aed26d1eba362a82bc35b20ad51d602d8425020a50eaa2ac29525f950ee05180e493ff0b3416a89fea85337f426882ed053a1b92a06c53f03be3422912c51d244950263408666a47306441829238a7fb132c25746d78e5a1b5c36e84aea7d313441f24f2d89ba137c79684088d3f1a7c24a4a3f897228fa9f1d175026931ae63585b8a037001c80d4fe180123f829dac4cb27694f461bf80e306f6305c30f8434a76b4d5434986e4a73f1164a2d4dd38972374a9cbccbd06e6333a9c8c12913394e3e16d81290cf22da29b5c0cf137d4d562a6854b09213f167e28170a6274b0438b52e98ce62632971c6bb099e4a142a586eca58b508465552b980ca45ba93ed4ed02f520162aa8804a4d70d04667465b8052196a932c31d12e5498e13b82751041497637a81f8a4a707e4591895ca3f30cbc4ba454583f2080402f8f8c833f15140cf51d382de05fa8e4c631262546f60819314a32707c4a65517180824912635c54d07c9309e2e28628983b309c60e8ab9042a2b1260ec21f042e3072613cacf184e084c6355041a7c63172748cd5d268a1242678c4c11a89328e25c90409887147428f8626982f005c00e80e09777310c1228c16976709cc17b8b30969312d474843ff88a24b8a1fdc3fb15d233b41ff8cf0884f109c27743fb87f633ec1fe8aec87f70fecb084b3b81460382599c3691b5a1cf240ed07f06b909ce40e827323f22ccc13d8b7291c7238c5d98ca294c72d245318143186d238e5dd88e284e720748fc827304ee2cea8a7c3b110b1450e28091dea26f1aec1ae51338616498a87dc11b02652b4e5698ac89a6f143c27b8d36a15b2b0c5cf820f1835415e0ab9056a1570d2ca885095872a426ca9c50838ce64ed2057c077152900d601a80aea0fb026ca6f46cb8de61b2a368c4b70da1418625e90949d8313ec7604fa5898a3e92475c1cd11d51b1e27e86c6a0930574afb45dd89f21772473c4c311cd40f627a90ec871700e41c54ca9898e32a23fbc4f50fed400635d949e9ff709c4ab84fe98b8a55da3a9c3f52105150e0fa8752806f150c01b4fc18cba5392701c3811c05305660a80e29f6349ac0714b8b8462) (ReplayFast.packedGroup 6 0x6342b08e771f1604bc78b85950365090628181f12b0a2f746ab82a1093107b62ee81ed000a0dc4120474185ce4b147e74241a43209022eec1ed000a07ac1b8824198562fe41208c7883db00142ee913106be01c444785030d0e073c4ae8741020607b46158b0d04862fe20edcb150486300a0e7cbaf03b607b463081cf17f11776002835f0bba304408486d700e2140c3438741100325743e8cbaf03b729e40ed8c608e8315842ca81f7031e3c3c5b645dd800a177436bcc71220a2eba2eec35f0bba1a1c03845dd8bba1c341c783e10bd219148e3866d0ac2001429b856f0ae204047318a0e8cdb0dfc1c0842d01c51776002872d0b1e1b7c2ee962f0de917761af82f10d3a01c21f0c10d07c1163e61d858f175208545c9458f9876086c517456383e248c21f0c64b000a30741af962f00e10ece0c69629036100161af86d7000a0ecc19681790e5a58b428180710ac615841f08bcb1ac2301c1b883d30cda4a1c2d581b08ac71b5c1af83b32c5a140c038832d2866193c32b8bcb08d6043cb1343e187661b5caa88da10ca50f4e6298ac3043e31721d9c6d707a6140c1d943d38b1e0cb41ba830502e617a436b8209003200440a080a3001244240bc85ef0ac600140c8813307c2177432586450b2a16ac08891690a6e2cbc1e9962b0cba2cc44c745dd8bd21b5c2c7832d06ea082400483e1003204cc1828701002202a405385ef0bba06dcb1982ae8cdb0b544e745dda1ca07e4087880b0ca90f8619691090dae0d7c03885e9041200242f783e08b1f1b5c2f483250bde00141af910904120cb438081730022002400c80a702f20dc41888d850e5e140c37a8071038606cc4b4858f172e192c36b85e9041200242f7832d0e02006405383710622361439785030dea06cc1af807122120014192817302f200440e189690b1e2e5c05185630322044404890072892095c8e0458f8b1e35545f4458f9de6274c4a983531745159e12a8d708ac70dfc1c080e308d6104a1d9d62d0bd202ce38094b880af174431740058dae0cb40b990cb076619a42f483250bde175c25f819106be13d42c7807100ae001446d89cb0166142c4068d510e0239742719599138211ac2ee91db082626d478784a91f5a486c9fc40b3889a10ec4da85dd138100162eb84bf06a21adc8c780b3138e0014226843b136217744de40b3a31e13d42f485ef097e064405988b31c863cfc7c8844d28b659044b382eb0dcd02ce35b83510bd217bc2eb8191000a10dc22680b30bba228c72196230e5e138c8ed8f0f2812094420984a3073e1ba43e882c10f5a0aea209d0f1085902ce0718abd1c863cfa002c4f50a16382c406880f09ba137c0a781511aa237e440087b50812058c3a0839f06f2100c05980c700b2180c2b38413070a398c452800480af13d43348325032221fc4ad895100ae255c7218f3f129a1134a2d894505d6412a02bc6b710f613d425f867705aa46943368f41101a203c40888010f6a1f847228f031f063e942b1894d00ae11fc2ee84030876253a2c7d5250767163c1d945dd88e24b9488c458f89ea42ba1d9c6d721960c942eb8173065a12fc2ee857f1692163c4ab89b113ba13d422686b70a1620344078d510f6a379c26e88010766100a2c7c6d7065a05cc86585dd0afe2d2419285d7097e064427a8ded086e11ac2c7850b0baa0fc440787b508063d0c1ba86e706121c04b194f43897e142c4088e451f9e0b041738f4302920efc9fc894d1f22434c4c44ded8dae06441968fcf02e6432c2ee857f169219546f68c8b157a43c487cc4a32add43c67ee90d9085d37b636b86551fba202c2f486910412368400880090222449c92e8090969317a419285ef032211c432a8fdd16923f3c87384d11c863cfc6dd83a72a6a33de8b883e2969311c432a86030bde255c4ee88cb06a22d246cd89bd232210eca1a4b498dfa1a1c4e390d313261a2439784e3207243e22eec6d7219617a419285ef02e60cb40c885dd1692401c6f690f10dfa1a2439784e319ee191484690f9937a10ec6454cf78caa33dc7ee843b207226f2878c8cb2892366c4de843b190937b64ab89dd06a2232c4c085e9032249846f689c70d0e1324a248b4722122e5a803c5e90bde06441af8fcf0b52439c87c80710caa390c79186a71b422e5a5a4c5dd219617a41928191200e1b5c86585e9064a17bc0b9832d03222d2455e844d114626c44a689b51f22588c72190d313120b9c34890f124363c3a5a4c4f50bd20c942f784bf0322163c285880d101e16349af8fcf249e2d24459948aa49f12fc4da86b710020e7c9278208a91712fc27a850b101e16342f7945b1692259cb2086f520961a046cd535f832226c44658b492c46271c28194b8a00f12fc20780e3157a4c1c4068c8b190a58344d8948d13b917760c884bf065a432c21b847108d6163c2ea864b0bd20c94983880d0bba3e441d090072916272a7c8c9b11f9e26aa2eecf910bba26c44c48b1185ce2c422c7c9bd13523f3c27a858f136d432e19684bf0dae064439686692c6e10dc238846b021a043c86580e31796589c327857f2c7258f437f873109e2140c285880f102216343f092712c824d7c1c2963f135159064d589c728b616ac4b3563f9f2217744d89287131146464ab9191137958f63968559032214dc2ca963ba21606cab1cc52d0d12)) (q (ReplayFast.packedGroup 6 0x229411981eb286527f65108a0114063c7c4fe4a2192de51fc4b84801858e2002452c33d01b611ac088822d067a036c0f2846b022202e40aa81311681200616081db02e6047c19e80db1212240c0f2846b02ea257c3e48111045a02e410081550b560cfca638d15143a28643038a1e83b7076c165846b01b607940b989091206047c19e81cd15762af4b0982ed1002288459788a516830bdc6524b2f807e07340aa82f72a8a281255ec0db022202e4951813d26c928860ed80db039a2aec0b982ed023e0cf45108a2f839e2c8a510c1cd1212240c18c80db03ca11ac0ba8bf1045a044401f802302aa5514797807f067e138ca0a898f06ca1efc71084f51c0e34442268a2083b7036c0e68abb02e60bb4400811f067a242448181e508d628bc5f8822d022200fc0aa954505ee0b444c381db168128be06d81cd157605cc5174abba43e07247314a2f839a0bb459181cd05da073a452c1cd01b60794235815522ce02e490f82390c8a2c8a400c173023e0cf406d8909120607942358229044e088417e81112c261f241768657039e0bb4652895e823f036c2358333023e082486c86190861047e19981731212240c06d81e5145e04242b18023008a11ac19985631002439417785ab023e07ea400c33301b6079423582ed1576187430c921f1002229406286451b322964a5f895e914b0bb438090350cae2294b06859d1b6e514c29b8fb705ee502255dc0db03ca11ac55d4a2f8666036c0b989091206079423581110f92484cb018a2f1577459c73182f709520eac3908652945f0bb430e8619145e2294856895d039e494a517cdbb0dce191450d8082940b2d3462f82711889242606d846b0c3e0d6c8b3490382e628140ab80db032206340c9846b02ea0444517833d0e020c5c4458a1b0a62031444c833f067a01bca10818d03260c644498b3105da539c0448e531576240cac7890895770b5c25f877d1f9928be19988991126235ca3f88ce940b06340c78109140a07ec0fb8a0f8b560bba502c2ed2842224c0c68193194927e65ca8c331576083c5df49f7889a37ea452c9f51a291d06b0d91aa8d931c0443d8e5c8bbb3de46c344d393f211344fb420d98462e941068c668107073c4ae40058106001419c85f3047602e439684ed224a1c04a7983150a06250ca2a8243821a3c12041c32d010503ae8d88c18815717bc8ee8e4300963cfc42c408381d6020c055804505a643d40d9810d0212090a169d303224e1cb2121c0450cae19543e282e5018607fc0088f8c825f2e2c17287c48157020c086812f01d6020c0558005172619540808afb0486487c5c3412f8106043400280eb010602ac0978109038200ac5cc82d30a7e163c2f7863101da19542698499243e2f922b1c0070022030a269c3b107820efc8218c7a893301542b2915c85a7074c0ef8be524260706534820d14bd04be4ae8baf1926074c0ef8bf914f2042c02f811f9f1a1952055c0eb034e1bd434382e50226020c7158cab2c36096a041c0eb000a02ac898811f18121a1c09781c1264a0b4c1728113258a3f847258699091257f4041871d0cbe126432781170aee1f240fd408381560014898811f01d6302434381c1264a0b4c0898e4b091257f434c82e5258a140c39885e91b363c3c89d80070016020c0fd8d9f02e6050224cc71d0cbe193c1f0c5750ae612ba169c0eb0156001489881c1181204bc94082f08383494c0d3921f12ba19542388f390fa104be3a08f5a823f04bc00280ab226203ac60486872502047c0d38c6105a625720d3c1f90402017c7c6920e823f0dc420c8cab04b6047ca37412f800a02ac898835f1ca601c2055c0eb015615640d381b7007e04bc0038d6122520014192830d06e207fc7c6865508d64cbc1208a05141a185464e41a7815615646b0812f031a03ac002835f05ca069c34e868900e230742f4871d038207fc081807d062a13acacf8d76838346d429b81c11aee0c52055c12f01d61cb4055804d10b23ddc238808921220b94a0e811081571cb400280ab26820a4c0249281026604640f643b38d9231820f6c70106290476638944715a900b6016915a815704bc755872d031a03ac5a186f50dce05e40b984d3015646d408e800703822294981411d800a3e340e586550af211ac3808e5d09ce429418a811d028102ae396812f031a03ac0ff810301064c0c15780ab03cb0e04acf40ab8206001412a87c91cba138c27380aa825f03ac1af95851aae43d40d98007007e012409783b312ba07940f643b3800a30743238498825f561487a81b3000e070c09741e586be07947c58070825f03acac290f50366012401f8d5706be04bc4ae81ed83ae0a845a18070825f00146158ad5042631b41228be881d700142b083e103da06349158173025e0ecc2b181f102223074ac281b30c8a0b9c15080070012003c07596230e5e138c8ed908d0b6d0ece1f081ed031a158400283b30bba44a4149872d1d8619142ca866d1e2e1cbc43dc4e7062917761d981ed031a158400285dd2462011460885950186027443d872d114b0abc12b8f0e90f7063478b95668bbb0ecc1f081ed025e00147c59065093331c456a821318460ff461043b383da04bc9158561000a06dc86680490483298cb128c70825f07b40c6856106be01c42818687111e04bc0d883b30b2a3c3c398412f8482) (q (ReplayFast.packedGroup 6 0xc94a7b89cb12f602c470b8d5325d536663a688b30a0225444e28d99124a0c944e58d9b1c2e26ac3c593a30fde4d9c4db48b392a227246db8d99124a379c4e58e170f121e2c3c78e450fde21ac96889c711661d34ad686f52272259a459c9250e9a26ac45990a308ce26da6f3c0cb0e9a4bd483f8603136e430c1f8843f202136de4e28d99124a115c4a889c90bbe51ec4e58db386ae4be26cdc457209d36660bc874c91671d342678925115e22cc4d5807708a239ec16088ef01262a426bfcc2321c935561f18c45874e18ba61dc5f10b3e195a619c289046d308e003954681d30d4c0744a1d8dea566a4fec6bb23b249323a6c74d065a270c25f89fd06aa05cc4928d1310223914a2b8c0312cd27f63a68325139627f44e1474d939214144e184bf0e9a23cc50e474d9392270c25f8951233646343a689cb131a370c87e89c698071bd41ba4bff88a642125f8cdf91c9d2f9627484eb06212efe27184e90e5d2e56a2b907528c52e4e37386b90d512dce7288ed91fd52db642a8b4d9bf24b425a4c56b0dd92cd6ae68f84965f18dc6344b1398d60faa355c0d30d550f261e4953e95e736cc9be4abd8422326255dcc3914f7442436b4a4dab4a1b9a3a5c6bb0e9528860ff921d03f51d364088e45101a354445684bf04ba46344e58dc3138e1ac416a874c943f1ac416a92d4943b3c844e548f9868a0b3425f88f894330d0415d48f5868a12fc1b288f529f128361a08cbc94034cc4a22445f88be42124fed18d12a1242619594dc92070d4ca7e48f98fbe0da447ac4d7212523ce383866e91df16aca47467b8cd23f62337c15706b6407c86d8d2a8b7f0d2c379930f0cde19ec16b87b70f721eec6ef8db11aa21f346ea8e45093a1ad40a7815102c651ac73381490b7e014c0148756914b0d2437987df9bde0b3478d40a5884e02923e4c23f046a4fbc98f44d38baa44ca258c4c11db9109e6ae8ca087571bcc35b83511bd2218c4328dd50f561c4438b946d228d092e30586f309fa177c1f887390fbe21549e94169898601e4777415586060c0408fc5d509dd02968ca8e9125fa5052041c60f1f55014603384ef084e0292016c63101da05d423580db03ca047c0b98051010607341d5824b02aa05a43e4811109621914884820109a617cc9518f2f075a0bbc27184e909d654d45e086c524b20c546c288ef272222945c18b390502293459a802d15e522964528b7291df23bc4528cdc91df0c744e889b327be113467648a5969e0a145d044d381b607943e481fb08d604441168563039512c606d846b022208b40f2843122d2138c27483f5017212c429b85ff0e5e198465544b18a4215440e7c25b155d05a60c8890902d204248988235258905a6006846b233204442d5935b0be6030a0aac46b01b607940288083049605cc08f817502d20b040aa88f3039e04248cc857f0c8a16ac8b38a0111ea0cfc83088f8839f0644898823511dd055623580db03ca0144041824b02d20b041168173023e1f2408882ef0b5607ec0e781b901b608b40f2846b02ea072c8848007027e3cbc1d6856302aa138c27484eb0be20cfca4f8315095e0944258898f23365404406424b831a1f143e4811082d3020c06d822d00a207940b4818f0f92080432281cf9cc60eb40e5416983f207dc2bf85ab00de1f247f288f48107036c0288173023e0794235808305da0eac0e78645243e240c0b488a512bd073e23580db075605cc17681e502ea459c75e8e6302da07240b481cf1206229426982cd16262ffc1258cc4914b0bb413982c70bb62d6a0e7c46b01b6079473181c902d212a42518ebd05da15248f086e90bb6528c0e743ab8262584c0218110839f0bb40e7895e82d306340b49320845b1874a184169a35a00fc55e4083823e01440b980db03ca11ac0ba8083045a25d42f985f113fa459c2188ebd1cc619540b4816d09d2128c25483ad0756478477f86e9038e176c91d8315114a2af41129613294527f606d864515762584481cb2303ae00fc99048a5943e286478f8a1c845b047c028846b041646b488c86d6810705cc1764051823e08b4028846b0ca6020c06d846b0222280c0b981e50c3a186448189fd12ba368496287d105ea076c4524a03808a532a452c61d02e6036c235890313fa158c4ba8983038e22944b9408382e60424a6c8bcb047e0bb40414051845a05cc08f80db03ca014408496130f9253640fa8bcb047e064c501897505ae2d6a028c11f00a2281e0c681910b1e08dc445405181b611ac088822d0b42079402881e7157a4332500c0db1401014606d846b022208b42d58173023e27f40288a018c3e398c1d682ef21c927f6105858f21b236842184051845a16842d580db03ca11ac08885ad039a15fc0b9817501da281c05c92a313fa0e640288a0114130b5468a4a0792ea281c4be898505ae0d248308980940f281c5068a090692574c8304a0382121f245e5823f11dd27f60b9846b13f924260c9818d155d240e06d81e508d608fc11b810903222aec55e48a5863a565a400c4bf1c0108b6235865683b736ec396411f81b605cc484890303ca11ac076811f067a082c0ed8801114a257c3e48111046608b4951805113fa08042d68d7f140333046638a7b17860ef491349fd9e0a0bba452c1db02e6047c19e80db1212240c0f2846b02ea27f43e48111157a) (ReplayFast.packedGroup 6 0x276430789c0aadf0e144da5567934619cc4ce556589fa51aaaafd55512fe17944eb55558bbe178c1c753b9a7722742152c2a7054a5052596cb2d2bee2cfa39cc43d0e71551e1059313098e13fc7be8473021a356a828c03b20a1551617e916a9ba71bcc6e954f184162ebc56a94f117bd2fc63798bf10e2d356e1058d5aaa7f1484aaf4bf197e22152a9ec1311949492e1a9924b27e154961308ac09ab72f2c89893ef1ab5545e2f28aecaa1332e41b88ccea08f1adc7ac87af2a2d3906138827d057527ee1a88e40927b0e7c823493393f624cc03c893c93f701dc03a89faa8db34fca365501822e45d2125c43d049553f67348864a51f185421f80cf251d53c63d2821d193153be12894e78d622862a71c1a103f5534e0d29092a54b1ac49525183a3063292a63cc5104da2ebaa60c1b903f152de07180db03ca3052a4fca6901de2c0aa47c2cf18c1523622e86d4837b06f415f548b89524a4a8a8c34522a151d619994f323163472a37c66928131ac480cc2cf1a89121625b867309092886383901f2022401c1ad815724ee406435f861720f6399ca3a8a20a7a71ac416793d2a78f4f1c367506fa8121e2a6eed06f06923772a36d1030625515626395c8a6f7131c27f84911eba35742a681fa970b0d945c2937a995340746545453898e13fc7bc80bd1fc2316a14cc299035d513e27e944ea18f0d4486351698cda45a27c1c7011f05511e1af94b69f231c1c7c8540d844e585290dc02b28191c26384921a91e308a4478530d852a4c324cec74d13391d4e2318752a88b186c30b861f01c614da976d06d0c2e186ca6980e31b751036795840ca3871a3c8e14eeb85ca4bb214cc2991dd54eae27d93aa9fe31af47f85435869255528f3c45d23cd23fe26288fe890f156424354318aa25592822c12920891f6e22287daa83b13fc263823f046e027c9ea4d0f9a1e4f52a0dc631037d50263f78beaa7a70d046a253d19cd24e1e3dd950a9d770b8475d53139eee57e27e9cf1b20dd365627f88f298ef1adc3b5c6150ed63f4a14dc29b18ed32f69aa85b098ef0a746c54c6385ae051220dc61508352396224861511c908e67bc9195047131260ab870706b64f5c58c941a97d70fc49894ba385de32f2510d3d714421684b184b5198aa318c5f5829d05320a1c14d81bb18ee2e8c6248b511ff63654a78532186b62832055c68f0155383635d93210d0638329c0d381255d38367069502a6cb34fc18785369d5b1aec26791d92285396e8ee868f06fa02ae2658ec90a06396c72980ab0e023ab29afd1dd06fa394c347850309961aec7a8906d0df653049da86e50e5e17146df82f72812508429b535b8d76540c79e93212afd4cc6071846b0cd94c8626586930b3a1b92989c43910494bce30f95029cc30c347308312a5d7384c81b412d9ca657fc850812c8fbf0d143ef52d5a9c63482964c3492a794b1603a82dd0295498633486e4a2af187c8354d11887634448ab525d8692417a769c3451d0d025658c80949bbf377c1b2849d1da5417e30a876b23d124d69f78d64825b5084054ce530d1e140c0ab8701126a1cbc39583331ac602ac77e40958e02055c198923b0a06055c38084ef1ca64774025868f09960cc48ad9077025a21646b193ef1c8614dc04a859700461bac054828b03d93b5676a8ece9a23417c6885253a1922062927c43d2591487621780e2871b0e3424b4e918bbe3a4220bc4b50872105a726c4e71c994796231875323b61a6a6e2c44d1b8946d672191fca3631af435c92ee86cf0d241b34e95868a1adc74a8fd29c5f1bcc7174d498b5213446a445c3869218542e18fd2a357183464e5199840e08ea8b3d33b17cd45761a48f59058637722e1c5c30e7936b67ac8dad1d5d456e38086b904ae502247ac2cd11e9451e2578d9f2a1145063dc836a9af31ba46bc86ec9e57063c0c681f6890b3cac2424e298c1a0d243798e28a25f0cbc4c15105866645027b5c3a108721fa47b550db8c3e3af2865c3411dcd4296086823ea12714742d092da8d5711f4386867d25e5110e22186aaa10b407c80886c11a854186690825a9fcb3f94712504f8ad63dd46b5504d9ed217b4744406d80da4a8a80cc32f2a6540461ad8d2aa00f407c7f2c35b095a3eda7c8c35b02ae0c5a047c03b011e02f27c1c4ed24753d6e11b8a0304753d0e11b935904753c1e1c093d09da33b447834f41a3b21404346872a9dbb14a476e4f398e0a41aa789c4b91dff0b3477d4ef3819e4792777c3412af93b7629686289db316143204ec38a0a49d2757c34106cd3a46229863e8efb0b343be94ee9d03177c989463d8bbe18f2733c5f10b42195a2c5c70d29ee0e3a0dfc4c505c20d04358957d06d24acc6a287b70f763a343f08e45057e4a9ca779457037e14ec2c58ffa9cc701dc22280fa9c2f131482683a111fe1de23d3c615087e385a2c5c58b0f4d393e16683451e25392e1a2957c9c2f3a047f5441b819e106a705c3410bbe19d49654e01a0320d8a59ac353166919be38085010cdd37ee11a8207081937b61288a1895c72b8c89793869bcf05740bd4dd9898a01dc757416982d201e43afc75f0fb90f1e24f83c69b6f0cfc6cdc32b06e936662d581a125b5354e16295b6981b06ec6064187830e08da459cdd910a91d363a681770e9a25444598d991e1600144d5892508a2)))) (q (q (ReplayFast.packedGroup 6 0xe3c19885011162112c318840f06320b841b587b70f7649ec3ee96770bc602c493e8aed02ae1c94ac648fb91620c6474a88fb13ba513c4ed48fb85c234c447d4e95916236be318832f2aaa17f464c48fb9462277a458c319037e3a544ee48ad9b5e52b2302c8fb133a25444c689cb115a22c430248fb89f619ccaea899711f6261a819c957137a3f361669504970b0b843588b849d773df418c832f1f9a267475d89ca9f9b3f345a689a69f9b3aec81989849c731adc71c8fcc9c2b1aec2679001053a1bb21e3c07709860b841e347dba07638543ed569d858e40ea3fec7fd02893bfe0948efeab6b2684a8689d894a3161452844458656260219bc3a1088a131419b54238632127624e89dc878f11741b595b50b020f1c3dd4ecb8afe19326ecd42313411f764da89dd125e27044ec8dd905c23b2c3ee5689ad12271a571c3f10c162b8a9edc34327b55a6e263885300bb01740464303a6260c0c50d40618bfa4cda02ec05d00c20f6ab0cd61921595a664c692ab12a1372e6e58df0ad2f12e45ca569586660e3ab49c99513be0b5c1c35691a89e253a6efc4571bbd5576714895a96db55744bd471596da1c52b47c997026a4e3ab46c9810182558c5675689ad12276ab45c2c912915a264c98dd313b95a1e164899696d3285c352813516d15a169c789948d57264c4ed81290d5522ce936820103ee0f5c2b88cf48d6722cc35947398d66182c39c568382ea252a39cc73910a95a066d78162acff177c27e89490cea1ac4b3ec4c522bd38fe167870d065e557c18c967d09fa0d0c71f567d863213f49d589510d620c64262915f0cd2362c0918efea78b1ac415f5381826a26449c789c4a5d3264c4ab84fd0bbe4abe1a182c31c7d34c61b587b91baa115c95892af1a624ba2789d3b71b5e51a2460c32f130922f646088bd132218144aa4ddf9baa34c46ef4e01868238026d8cdb102ea4f144ad83191d0313f43c6c3471d02137c3c64db193b21c3418c8df110c63754ab2832f2abd1d5e2ef8457270237546d88757255e272c23f8f12a78b0c6471453818f723aba6efc6b3255e265c33e89ca9b63375469886b308ae24ba698c5df1baa4e043abc7b51baa4f12181c303023d1ad633a8fd88c0b0d2c30246b38bbe5592302ceb909b2579a24ecdad13a90e1e1a588d1119a4adc6d88365093a1acc35a84d909ba137c0a781510f6e1ee43dd8ddf1aa252643e687b51c8a058c4df86030c0a052c0638053005234c43ab8387136559e61989678acf720d432156779c8a265cb3b89caacf326444ec92ad12a959de0949250a6e30e7c26683e4a2271abc8898986969b2694379937110aa2d344a5559589f25652967d2c1226939be37986af259e39ba889c6751d6613f4889552da782265a153c17b06320cf49c58ebb130a40cc4e582e1098a0c641b58efb0f76048c3f08d8b0cd20a9c14e86cd173e15fc8fb82012a5940ce170867306d61ee46ea9032a7170b844ef938b12b103d607a8a9aa107420c4cc537189f64dc2b3ac92f2cea24b2694c3471a5159d647d8924ace7277430a89bcaa5b05d44b6897112de54b44a256718056077c1e09229243529fe1059052839f002c02181ce94fb29f453f4a3b8a3a28ea66ac555046217fa51dc5270bfd28de2e582250aaa58ea381c70322661d1251aca35146e10e451d4a7f99aa29fc1df8cd08ccf3c5c3338d1c9467114c519566f81264c54268804107c559b601f81b4acd701841f1566989961a0c372521d86fe0e0490e40b38b9602ca871c01121c5108621085d49d1f027c747533f8afa36ea79acf351ed12ede2a88bb6a09b17d4826406582020192970c65d25c10196032816f267d2e865d08a6903be31a2b29d65314d1599e370872caccb082c1045663813e59860849158aca7594c633447b876211eab2fc05d10a1597601f92fcacb73d54257510b9ad21a7483241b1836206bc28f910a988b1344a9a8dd718892a062a78d6c80c755640314a7d950229f2b2cc685288929f666983c114f92a061dd83bd1501595e0e281c30a3a001c0d950cf8aca14fc2c490cf23dd48de0e181c5002248da2e6c6fd0ac21732b2ac10d09ca145aa4fc1bb12dd2b16a4f8ac4aca703cc581565180ee26d2b27c999134626749ae899aac9744f44e246498c92280cb2551b5831a390c8da8e130512199ab26c01100120242b25d4d9022136963418da4ab6f56dc4a2562faace2692a9bc5290ad615ccb179536a3c714a4a9b4d6f83ee43948f18d6e9ad7153c6b5564997c61b9a587cfa302e12bf630f80e30c36185c744923924ed2bde2b5854f0b6d09b657e8b0f04da2bda828d0510401591e83283d71ef90e661d883989cef419473b8f76ac8b00ac3b2921aac870f5c6ae5641a39e3ecab1fc5c50ca9410e2a99042ac7b24841c28924ac7318544c25637924618544975633923201dc4b15631925201dc4d740b5812e03bc05a562f85d21bb220fc41f095d58ae25c90c09d7316fc6d48eb9261d58a61b287cd0f6d589e2f293aaac4b10946a15423a846269ab0ac0cf133557de28092f6aba7115c2278920ab9b1834abf4a33887a113c5194a3d8c1a183c51e5451a8a2376aae4c96d221e25baadbc91912ca40ec4b1559f8196034c491559b929a0e144a8559792aa255c2c0894ca24304a425c9120ab0b275430589bcaaff) (q (ReplayFast.packedGroup 6 0xb7403c83c4815f02fc4d38319054a02bc0bd82cd125e0cec36a8efb097204b44e546d58246394c9fc40bf91ce1b5448f82a5015e02fc0bd47dd8246394c9c840bf9132226c941870d066602fc054838f08c2267427c87dc8dab0a9405788b302f621b44378319066202a448e892509723bfa19dc0af0e1a0cec36a40bf93320ccc09680bf1339239e057817b1e1622cc49082a52506119c4918331025a247449281292c6e553a459c8b3015d23060588a4691671c3419986d581821b541c7475f88a210fc4d443c589861d7c1e245e38986178a42bca871f8e337a3ebc29b0eaf1a5cadc44e1ab2a1f5c4ce83832bad12160589516815f0c64057892f134e277c242899705ae1d5c27089d88eaf377c8a044e1815e12144cb833d125e277c42b913d2ca2272c24ecca914f1121605789a7125e277c18c84850eae2762242c0af134e24bc4ef82cd090a26d42288e7b0ef61ed46ea90891181121624282a4815f0a942678319093a247c4d284e1130e374c4ce8f7d09fe05ec0ab88b3134224d42ef824b133611844cc8ca9015d22ce18c89a5130e374c4ce8f7d123e11b423389991336130c03b83a11c71138624e82a5134a247c270832f01821f944ba44e1923e0c64242899908a20cbc37984fd123e03044ba80b10bca3cb4575946b08ce2154270899a8c0b275cb498958893b0c6424e8dad2b6a275a24ec319093a181419e831910ae0b341a294f906ca1bcc3dd95cb1365215e15284cf1d0a11b4ad685a909fe0bb473386570caa43dc2f595370c5d1c6603a96328c0b0cbc0608319093a181436ac0b115a91816a868982893b54344964485899e3a1423695ad0b5213fc1749429095254d41f191710cad111699588b2854b0c6422282a5090a1272258c3a11071127649589dd096212722f1c4f902520e147ab90c089631404a76899309623df4239846902ea56144ab85e302f2268a2f1c2d7069658a2258c9b11326271c09a8129070a2dec84d93ad204912760bc89db09fa264c4ee88c9118a268c75c817512ad1216242832d090a0a94222831902f224bc48e9561125a13f43578da910ae3aca242c2a5088a0c642428719093a1c3428094ed0c0a3df42638ef7086e11a425889a7132e26d4b4389d90daa1eec19993f5071d12c677b86af0bc626644d084b11335178e263870d2cf21c041998b71071e3d742f18725193122c64c39145133918163028997228a272a302c6af0c0a261c7f9899c8c0b1abc17092b71292253475a8950893b0c6422282a5090a1c6424e86051efa131c27f843708d211cc23788b1134e265c4ec89b52d0e55a49d948b18632444c45e8e812d211c6648b892f123e24741a586af05b24ad2242c2a5088a05d4497891f123a121449684fd098a39ba242c91f123a0b6449786af063213147f98925090a37744944485898e1c045b883191e163d7433493c6854b0ca415289dd090a255c198832f13460d2c4ed86f313020c649674485854a1114153c17512550a961948719054a12147be817b08d211bc23982a71bb226844cd8fab1331121638c870d054a0c6424282a7134e2d344ce42a7865e1c3475d810f054d1c661528319066212769c589a4890b111418c83310e310a9622288b11efa131c27f82a5053605d40bb891f05c22f0c198832f093a554448d8ae10bca083c6658485186d22c61948319088a127438681750e3359d448f449d888a0cc40ba892c890b4fbc76f4445893a111419681770e32276c4ab88b10656264c7be80ed018226049899563090a11b423389b1195226f403b88e7207609e45204719893a0cac38c47f9929e547c4ad471981da127422280c111621c64196837302ee13fc2638f7d0ff211b42338ae30bca02c457693ef28623d72571c94712f20cdc4bb47f981da0304aaf85fd15c6332c05882db12e51c66196899505b60dcc076832b01820e3c0588ac2890b1c3457144459a6213f4242849d06321d344ee86f31162264c33e902f0ff2216c38c85e5088934c624e8485065a276a458c3290939121624e832d093a1d3424288b10d4a277c339813527f22e0a458c49d01da0cd44ef80c1130a19cc458471593664f7c03b84512b2a291423389be890b12743a686af093a0c6427c8485065236bc37986730e29121627c86af093a0c646988daf090a05dc09489489b5f3fcc4ca4d3186be03b419a80c11a6219cc03888b1816222c2698c17712b12b8e2fe955f15d923ee1d08f72916317945788aed262203123fec0cd29351f96aaf88fa817f0e1403b80ed12ea02c43f280bf21022a3a3f2c077070a291c7e38ae88fbb2684571899a8f8749b46c5838302461ff41e2449d893a268c24e83190fba1f0c88989a68f8712744d380ed065e030424e89750fba1c3418c85e501625594576885510ba17f46fc87e50f863fac36386031336119c2a38f7d210626723eec49d01da22c44d2898706660b6c4ba80c10fb922c624e83311349127624e88b10c62508a458c49d063222c46d782e11a6136be3868dae9163127431880ed1d2a0b8493d8333116149eea0089de9d2b03b4198832f2abe03041c788fb8bfa4cd224ec49d037e27544de84671efa271c47d80ed06325a2419780c11302558c56a48fb86623c2c4c995d1136122c6060838f0fbb02c4a87449d863222c4318849d01da23ec19980c10e1a) (ReplayFast.packedGroup 6 0x12a42528b12815f02bc19780f98bfa0336aaf8c98815f03340ae806120fe038c148817908e63bdc14380f9099e1aec70a80af212a16ac00a800d113e22bc453888301220e1421c8079151503e6066815d1dee03b4030907f0c6203340ae8319065e0a6c27e82a5060605a44cd899d2ace03e2143c061050e03340ae94ed09e20ec477b80ed00c241fc31882a5819a057418c832f05360a94181d03313450a960b4899b133a559cacc84b905aa0d343c387891b9216343f08e450f56049c24092711f9650949e2853d093105a61a3816912f60a763398b8482d30d1c96081688537276c4df89a5059e5412148c0cd02ba0ca40bd42878b5238520b4d13509be4dda0afc95112b225544a68841129d03e63588a92819b0cc4066817510fa21fc030895901f2133c70a80af12aa177c267806113fa326207cc0cd02ea25640bc894b12ae38fc066817902ea252c1708ef712a20cbc4ac83192c4e251a066c331019903a63018e00819b0184383832f0182033470a950720d63fa44ac8947090a245a066c32f0182018419480cd01d2247c4ba894b134602c4a6e88f305aa3e4427f82870522559c56f40e9865e0304066831901d2251c48b89570bca02c416793ab15c20a6c4a840e9865e030403094dd11e63e4427f8287052203a4495898101620b3456140e9859e2b84666867316d9033619780610652276c496895913062694a6e80b1059e3e441438ae0815f3ca46de829d050e389a030c0e9015e057c4ef86c712b605e44978169132e44f43a68f7d019a514c4da969d1382119c19589d900c22612066c0af01d2057c4ef8179125e1b1c4ad8169132e44f43a68f7d09fa22f44ec846113820fc406680f91165057e19680ae81d302bc07486c702f2245c1b9836f02d205e448e8351058e3152074c0e901da057c38a95d30bbe51ec181871501d2177c1528319015e03b40af86c7129a01dc4a48dd3093a1d32152c0af065a03b4152835f066a1f5c06085fd266a01c238ac30301d202bc19680ed02be58c40b489910ffe1d34654832b0bfa557c539430381d202bc1b980ed02be0a94267830302d21c5439c8f7d1952514c23389a900ee230419589788e7303b4267874d06761ce403b8451070a1ffc4c58893112e119c47786048e7303b426788a3113e26a44c484670ffe23bc38c4715863210fc06687150e72130c3ed83a10d5a3f6a39cc32b12ed1c5605885e509fa1bcc21f8f2d0fa518160498a8a86070a9405786c702be03a427e894d00ee130c181837301da18146549453065623044a3460592921d34acd833b09c304d43024303854a02bc363894d08a203b41af83350fae0304038959b016213845228467129d03a6057832d01da057c074830313ad03a6057832d1366114436389590e2a2654b4e89bf08ce3df4074874d27be04d40948b788e2b0a9405789b3098603b419a87d701820e3c3a680b10e290c0e19580c10bfa4cdc1c7415f815e05e418c815f06064e8c27f874d0e72374c194891c8e730a9445e80af06e60c0c9d1854711ce11840af873908ae3d2a473cbb722851ce60578303274613fc3a6832d117a05a41e2430382be1bcc45e80af02f20c6418189230e7224a2181c15f0de613f405788bd02f2239c181824b0656560c060933712f10c0e15287d709fe22f405781790d8e25544dd87d30656560c0a680c1060625fa473c15f015e0cb445e817906be0cac06085fd090a01c20afc0af06e60cb445e81790d8e25644eb892d08ae057c4df93a308c213fc3a68169026a265409482c716c9057e22b832d07e20334305815f09b203e41958982917b02bc15283732b5922ce19589848d8f05dc05746b3a2da1b1a1e2c9d7227a264219dd09b1b9e1b9a0b4c329015d03a66e793ad0cad02be15284cf015e03a42808175250653b477c843708d2043c19d89a712b626d44ec89c109860f144cb86d505ae178c0b48149139625c43bc868f1eba4dec7468343276a06e435682be867702bc15280e9250611a426781750a023be4a76833b133237644cd84c31d3e1fac3f6858d1c8a0cc44c387dd090605244ce82c12af10cee15280e9015e4a0c23484cf02ea140477c94ed06320b341a48ddb06923fd419d460582522dea1e2c2a5214203a219dc955129a3a1c4a740e9815e0c6407489a713be13f419d89d90bbe0f140ba8997255e256a1e2c33b015e03a44ef8db1134d0cee15280af01d2277c46b88db134e0c640ba8ef7139612e4a6a8997078a25c416e833b136a01e4768814a81d303a415280af0632269430289a10d665a0a302c899113605d477b899d097244f44c3833b13320f141c38960878b11cc2d5903705d25694a42438785a201e4a31907502950cee26781751dee11ccad685a905d250a425483e3229645c49e140e986320a94057833b01d2181477b950d12b226544e490d30bc619a47d389b281d30cbc074955f06320cec1c384fd1b950e1e4eb8959059a0e1a074c3192a1a0a9426780af06763be42718ef708e60d2418c89c909720b3445993df136603a484a83c5137e476c9c1835d039632ec60582e9293d0f161e2843900f232fc174896e81d3133c16686b71dee272425c89591df2138c1a486bd01d226fc9c1835d03962d42459c3192b5a16a417494290952452c0378e4e8c0b181445e8e812ab90cee0ba80ae817f))) (q (ReplayFast.packedGroup 6 0xc64197832912ea1794a35834f07f11c86b0b8bae87f32154a08885c81ab1c8406a806113a1035606a872107f21d7c03083192a0e540c4a9861f1f9a26e23afc75f07f21c840308319139a3a044a9475f87f20c64383835b02ae0b341f9834116a11ce6174869521bd1c861fc872106321ce4a3389588e730fe42eec4bf279a20643e085dc8e570d1c2ec4721aa0e03522eec3191d5d035606a85dd065e260238acb5518fe11fc64b46c7832606447c846b389961b92355c2d12375177603085dd01aa0cbc4be43ed899202246e685ad07da538a2eec0d50bba44ba33cd3cf10321f04a8945dda79e20643e0951307f30ca406a91f886c30ca44d240d587f203541b043f986520e36030817e86c30ca4147c06103050356105900729ba040406a8f91051e53c214ec15d02fd091e1238c2a850f13241c64239aa0e05ea0aac47d0d4a04d48e0938e81d310fc35940af8cf25752030c0e902f203a405780610e0e08e428094ed02aa41ac941860308d20a1c4c387dd1332266caa7935f13390a1e07482390a0253b40aa8175015e0184383906b0c064a0c234828726be10dc14e83f9059a553419f86bb099e3d0418c833320a60d8439587b70cd235446ff940501a626da1fcc94d129e55ec4a8429d9312262c4c684f909860e1474f82a50fd6175c2c690310e550556030828701d208e428094ed1a3e02bc177829d1346261c16a89a1133205542c0813527222d9a14ec0af01d208e428094ed050e018468f817505de0a7439c8319059a0fe40aa85dd138e178c4d845dd86863dbc9fa415586661ce428080610e0e3df42638b470bba11a40aa90ac87f3264c4c889890d6213142c094e4853b255cb45959719910a1e030907f047203a428081751df2129473e80af0e0e3da4269861b0c0611cc9418ef706f653b439c833305f60bdc8e084ef07f2002400d80a10e421cac33491272c9e0b344fc423981d202bc030870706320cf414e8287099e553483589fd067e0bec17b82f90d561b1c38a875f04720b1c7cb899c8ebf133c1618239026a592c2ef8b7f196209c496542399efa13fc23784691a7608e43aed13b1f351c5619a89908d8f26544d282c3295a54143dd89bf1c8a11a47be962b13911aae0578061063203a414384cf053a27f40ba849d92b2255419ac5df19310a1e14e8175066a127435586c7050e268a363d3c113424ac4458945510b51aae4d289db068e3dbc73a449d9326261c4c88995059e4f6a19ac95912ae5a2cb3f8954853b05d483f84731efa0a742678fbb1dd213c43348335093a0b1c805899d2a0a26da24ec959227a254219ac98712923f344c5429d826a0bbc14e8d150d56271a14ec6a505de04d438a86b1053a0cd41a192ab2d0a272219ac95912a213f4822429d929226544c68343053903a60308335093a03a419583039b862602074c3350e721274057806106321b1c074892d1256247c48e89172a9a0bdc1818e8112510c0e48b891f0686133c436886f1dae19a47068dff124903a603080af093a1b1c38383190eba1f4c07487d72a9a0cfc18189a51342115c065906b0c06430c3af878b0eda20dc7c98f7b00de15fc95e91e713311f5e4d189db25d22752074c94b12b2255c4aa82c320d6115c2ef80e88fa7261c4c889491d0226523aec49d00c202bc3638707063241fc3e9875d2b3e1d7e1a690c31aa21edca5689a313361aec3af475d80c241fc05786c70e0e0c644a58957129e0b0c835843f0682033c301875d22a91f4e38389931292262c35d959f0ebf0fc497f46c7aa0e23cc68a899313b613fc7cb89c6893b0cd424e86c70e1a0ce41c746c7815e018424e8177066a0cac1ab897305921b1c2fe955f06e6332a363c94720fe567c0738b1c893b0cd405780610e721b1c496891f123a0b3c36293c10682127448b47398e1a5a52363c061015e0c6436387390ebe26844c389a505921ac427e86750bbe3a2c8af93ab133613044ce939b13311d7e9c982cf12b2255470589488e731b1447982ef09fe144c352938108ae1c541678cc68e2b1b14177898705aa4e445b446c7815e0cf403086c5063241fc36380e70e2a032c39c8987134a266c3588675087e1d7c4cc84c10742505c851475f88da56043528b248e730b3c1a39451137e4aac4c54715a02a253a363c06120fe1b140578707203e0d6c0ab88f320220bbc35f93d70a26511473389f518b230ec3af449d86b62e8a19ac061066a1b1c24e820b064a560c6e1955f2d191b1e05780610d8e127410580c10632370419286ad2abe1c54496891d2ac213f4164967c8e2b018410583250fc91b1e24e820b015e018418c833d0a0223cc29e8917123e24a416786b106860d8c3db87bb1aa21f8473589212746567c0b1453d816212c610580c115a9127624e806120fe0cd46e1832525ea24ac4de89db0c0610fc06786b2866b018410580af06691276362806120fe082c057849d02ee0d5c19280e70962245c49695612b3e17941a68b1728622c6a258c061093a41fc058817701ce082c06080af06e612c4acf8a9a8963253cb4580cf15391276030849d20fe082c057833d123e266c785875f07e21ac40678999104a1304a0c449d80c2082c057835f066b0cf428088f302f50c0e45690c2854b0e1427c84b0815f0cc4057429b991a320c148c3fd15a90a1e74089d482d3) (q (ReplayFast.packedGroup 6 0xd3488a950928be09a43d682b89a2301b435a8d1112e248344b64d1180da344465f4d71a8c60d3c3d7906882d305a44b44d31a08e2732688cd1112ae256c68fd463069e1eac4328fa09a2313dc8c689dd1bc23b14a124cbf93b6277c8c78958957f1bcc6f486b710ca1eac75f4a1d92e246344a2416982d2273a4f1c92d172a277a1f9c6af1a610a1e906897082d3254c4e8816913a61eac43292d080db1ad419583570e0e370c0368773197e055c82b896d02e60fcc178828d05160a2450e8abf050e278a50ec357197e055c3838a1c99cf0a7c15082891d3a125265fc3570e0e1ad49b6806d1b8625b4658cc0b12ad31ce35a82f08ee70074008800900322fb2036c3570e0e1dcc0368157143b1d1c76190068b6706ec15e406d80da05f20b4d42512a501b63b98dc30e0e0d5c35a832b143a01b46588747202e32fc77885b90b66153c8278c7308ca08fc0848168997f27343a690d513ad32c63a6896921aa25ba50eca1d0ee70cac1ab8dc30d6a1dcc82b82f1051a0a2c1448173202e129424b8abf2a6608141c949e386562964abb84c90726125a3b9cdc30d6a0bc403682871b6625543b98ef113c51dce4a2895909ee4a22143cdc306ae0a1c2dc46b586561bd417281130ee6131c27f817906e21ad438095ff02ee347a35ac77306e21bd40bc811305ca0bac1959179061a081c65f81770d6a2c6e4ee895713b637d449546b59efa05e427f84c719623a1423394531952039c35a93af16351ad64ef892f2ca21ad2658ccb125f2256a658ce69283e21945d6cf5912a92c6ea0f89168ee71bd4175832b05821dcc0ab83551962140c19287012ab60c4467386691eaa2eb469d8d1113ba2c6c4ea4d118d62344269dc9d316362732688c4bd0d9e2134710919a99631dcc1758cb11a2227744ed8f1f139d34463b98cb102260b0468889d313a213146b84d31a7ca3aca688c2c102261dcc65886b1097a0d5487e89df069e448c9cb95711a7532c61aa82e50dea0cac38390572a66081410388f31a2205cc8a484a50d7e4a348d79325034a0e4c65884969a231c1c698477385d634441928d591a221bd428187012ab60c9416086b10ee6274c4e684c51cba3cec7ac47738dea140c380955b05821ac43b989551cfe43123b9c6f50a061c04aad8325058246344ec8773136a35d62648e6927ed344608982eb1a2235641608d1512a625644ad84bf1ae30d3c8884d5993ba255c8c689ce9a2b34548c690fd13bd34564e98fe713a1344637a83571a220bac6d989571b66254c08982c112aa25643588675218932fe2638b8109fe0cac8c58707197e405c9708d151d1134ee7d28e311d4534c60b989089a3f32fc34394f328ea39842f682251a3e0c4465581592036584c896916f223e07ea68fc4c71b0a3d540098d9f223e57a40fd4d118656462c78392771a2217c40d281792839345627f817927de5072688cf0724ee399c2f881a5214a05f2673d5230de932fe8bb8d7122e932ee9ea87c899633a748b985db040a002c05e81870aa22f8a64bcd69268a4bf4249800b0bb63a721c9cc970726011c5f14c97817a061c2a98be298ab305c60a4c0faa4224d2605c1bb069a303a036c32906ae1c1c783936d202e4bd48c58567095a12a436086bf288a05f497781ad047e0404084806c97db462c980428789920b9c17283290b6614749aa828705163a72143c5b31b1e0a1a5f1c235047e081c2fb4ba38526357424b4b7b982a041c5bd4b8588a6555c8e794a4904320845b5827716e9159e1948566949b37f42d48a4c96ff43ec1594b7b8a5614bc313866c96f3112406794fe91cb033c4724b71870a06ec5f64b6d832606341564187830e08fa5b4c63319112d9e35e8f4e92130d648a487470c3e4b54946890896cb011405e4b3d85022cf250fca1f03722a1a5aad04b0b564b6c2ac81b7185a001c5a8c1cb24cd1996102866492133e444849056969b187430c81da968f043c1f14b258b524f0a58ec6690a063c4258dc34f19cd0abe15892dd055d2c5e8368d750dcd2c4e37d927e95fb06ec1a78c0e957f0ca41aa918b0e0e415ca9992e71b8234ac146828b094a2bf424b85f1050e2afa576cfe321c9229e40887e105aa3c0c2bf88a68e3303b438c4aeb85b63e62571c1d3219d2a762cc964895270ca46c0413da43a04f2416c32910590a9621c82a4950f0b549e24a35946628d205ac0612a8d009e01380b4948b591c6ae4a41865250c24fcc3291f1527d619491f291df1ae4b3448e78d723692460c32921e922f61948e72916701846ac42b186520ac2157c329055d0ace19482b2855b0ca415642ab86520aaa19ec329067922c603094c8915b1d6c6fd48a7865242e22dfc31d0b7d216e2e89238904b082c8b547ff86524bea07bc32901ed1f96194936e8fbb0ba46cc470b85d623ba24cc1d909310c3e385830e8fb70ca49b940d581aa49ca3ebc4f51a2102a658c80a88f4f033c3d347d3899e3d02364c35f1bcd196e19686c88bbb0184638433197c64272197c6410c7e15fc2eb8201248608fa09fd217038604fc7db43298662035603080d50652274206ac32f065203544ef432f865e0c6447a4361a30e3f2c68b865a865f0d84194c32900c2035419789d286530ca4379832f00c20c64a7c899e865f177406a832f0652269a197c32f0ebf0c64964432f89ee) (ReplayFast.packedGroup 6 0x1b547ac8990827f1ad4195806d1cba3a7402883df142a2afc28181350e5a45cc112874d09e205cc160813f0252402c59e8b7487bf0cac036872d1cba45cc1128e9d0a062efc0288005064a2dec0bc817323161c0435a82f10ace095c1458d1d04d21d345bd817906560f7c1e6d213021e040c1e685b903c2519451a43df83a2070c003924516510f36042807f17d90e4e4ab89d512062772134ca1d12d104fe605894880a30144173806d0e021ad4160813f0a02397493f8689051a0a841b894f702ee0c9462a85011cba19a4380832b17ca0c44a3a814d04d21d341c9921f242e072499d8435099a145449f8c8c872714046f581d1099a4e8c1d38fff0c560f7c2be86ad196236b425b86cf1b2e3b9209fc05105ce01b438083250d6a0cac09f8393051a418c143439380da4414036813f0d6a117a0dac29f282904fe1b88051027e0a340368701065645ec188413f86e201b438080511cf201440368701065605f40ab831105120a2c35a813f0e9a06d43964269928a25b44b88f8712d506d60e891711651014603687010d6a0cac02885f32ab64414134800b1b0a3a741aa832b0d6a01b402885f3220a09a4007800b000e3d0c1038f8329ee06d40ed86df0dc21b640a08a1116ce193c257842308e90a1e4b6828712d109a6a668186836b01b438080512ab60cac2f991050a0606d41b88e9c836b36144a1800b030d01460368701064a1ad40da839304d2055c0bb85b3079a01422d9c26900da31cc19583550e02055c18881b50d6a16cc37086d92cb516ce0bb845f864a39741e6c4f1123225c44b5845f12d10e4e0da806d0e020c9435a832b04d2055c1aa81771f6e34841788311095652c47aa825b0e9a2efc6b98435123225c44b48b7912c909a635a82f1036a1ad403694b10e9a0c940be85011cba19a44a2897121a6257a0dac06d0e021ad41958269242e0e4c0ab835505e20c4c18894b1026a05ac2d981b50016096c6c285210a52198c3968225045629641e6804e836b1ad4134839306aa0bc403687010656055c188816b0b6648ec189907d242e02f40da86650bea089452c86e30db6447cac846658e5a533411f41b5a42e038c96a943b04b6019c2908663036a564c03145b3812646f4ae784d11e66002cab5439386561ad4134907d242e01b419292bf144e315403380bd28fa081c178817d287e14049418e5d1d2e1b7c36c933e84d301b438083250d6a0cac134815706aa05dc09f8d2105e20c44a58825b1b0a1d346b98bbf25be0e4c3328afd0b651996b4b89d28b672704abf876887272bf4497426986e201b41928c150e021ad4195918b18e652c40be85012506133c72e94f30d1a1b7c34086d90bda3c5473082252676296413495a3012509a652c8f1d0af9029625b891280db02940bb806c814b01b40bc86b504d2370c3f886b500da09a417384cf2676370c1b882c10b660e4c04980a50e9a1d1c33240a58d6a0cac052474789723e5c4f14665923a252489c89968b671ad4036826905ce133c99d832b06e2370c16086650b661d32332c66509fe32ec6b48c97092116ce6d48dac814b13fc7be80a50e8e50721c9c4cf1b860cac8c58e852be211b42d484ff22e637dc61d8655040e46c487b91e30c5d09a61b886b504d20e4c4f38c7887270e4c03686b505e20dc419585b30e9a131c27f8f7d19ce4cec742941d01261d1e3258a588b670e4c134806d0d6a0bc41b8832b08fa16cc14f82a10512419474e8e850126347c03a85bb95322a3c23f8a528b6701b4134839308fa1ad417885b303a2071490f9219038615e432a80070a2a21422d9c3710d6a0cacabb8aab269e456423684cd0b6634d411a823f0caa081c8b88d5483a329e40e88bae8b670cac8c58e850b76164c2cf84e71d3a095ca36439384d21ad417882c107261d342d989e71b0116ce1348d1f0d6a0bc41c9874d06561d1c2d992130386485c61193ae8e8f0a7c1509065165116ce5fc8baf03a2074c53c8c9315564564a70439386e201b419584c709fe24546738393283a056c49a426986e2405c35f86c10d5a12a4252806d0d6a0bc4383856706561dcc9b6874723160b046198f0720fe49dc30b92ef035a507411f81870e9a4fac8ac804704d256dc23683e484d32964a2495870562094413484b900ea052c3bc8e8d0b6509a64958917125a19cc1344c3386e21ad461992f9128930ce195837100da1ad417887070e8e405c3608c3326da36b435f84a9094a1dcc658807518d6144c9d18dae9867350c314830d0b8a30ca6d7c0930b72161c5384c6ba316145c70184e309ce3a748b9946d0512350c217934f18d629626d6c9191816245a6d4c4b913c601d425c94e9172a265a6d2c3531291347e496892b1a3e24ba6c7c9951326443c4cb4d81ab9225c2514ce89202d19960ad8664944f41f40704a25944a28a47a68a269a232764606c5df13bd199600c8664957f07140e185290026096a428d33b14b220a6ab98851011509a61a68c0c80db09a403686b50f03274c4e88d7112d109a613486b505822afc78f896f10521eb43c0958b02e624b255fc26900da277c35a8971097e4f344088e452b1605cc49742b993be46344ac426984d201b435a82c112d2254c4e88abf13a509a603686b506560b0468882e7143a09a44ad8d7112b109a6134918d13bd09a655f89970376)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210a204c05d2176140472e86691a36210c7fa892e87b7135c4fd43cd950e15fca6043c5ab3a430a1cdc32500b90cee69284df166905561a7928e822f19f40948ca281f70b1c63040c980a247341ba40af9c123aa2040c35101f500ce204840301a20c8c019902c80db349c26c80ae80bb017403680c9034201443fc84cf067501763fc806d01920684194805100ba4b9ca698081022e131c27f839b000e214c87240fb8ffe40a2064c05100da1fe40bb806125ce032449689df132a25640aa8353058e1adc06590c30f121e2c72287ab0eda39ec15f89b3037256b42d781ff13ae01bc22b80fa82ab1fe40bb80c913b6265402887f900c24b9c4ef895902aa570c3a6439b9efa13fc0d080611d0a50743258eea84bf18e463440c98ff201b402880c9099e097c0d0833b86623664267833125b616bc03083db07990cc62cc947884bf1fe4064805100da133c54e833104be16aca6991ed0726419c654901b039607fa12fc3310ff203240368051153a05dc267806125ce315412f84ff1efa239c65494531ec611dc79588ad0d2634fc29b81a307ea58447cd425f80da01443fc806101922a74267833125ce05dc62a83c5079a06941c9833b026a1d341ba833f04be117c028806d0ff2018497380c902ee0dd4198874d099e31541e28a9d079a0cfc09a833b04be36741cd445f84762ae41cd425f8cfa15e491f825f2a124cb45b543cda5b616945f143c5953a55241ed8c231e5606940d182231aee34fc05e8315003248fc12d86b90dd10e6e1e291ab132d0e4e5c986ec86631fe4064806d00a22a740308375067e05dc26792e72b5a16bc7918c552b624b6c37386ad0d7206940d186690d5214dc69f84ff040e343c9d1823b0bae24d418391bf265e24ec3798f9f10c6375427e8710819301443fc806100da4b9c06481a100ba1fc4a698081022e13fc7be846707b6134c11a411786620352040c5ad0735017603681a100a2045c04084c709fe117c7758cbd0ada15c402e81f6810301b40d080510726495404090511fc61f6c9344393834203dc198d18915d9045e03681a1099a045c22f84ff00c2507460787c8822f01b40d0806100a2045c0d080f70b4e46a46838be2822f495404392db0a3a3f7ca6f80d4819301443fc806100da4b9c06483cd29a60e4c1cd833103462c1426384ff022e2e047be909d2632197c233875c8663014403687f900c24b9c06494d307260e6c3f8854506621954289846709a50e6e74284cd08da13fc848865721ee15142e290651aa90e4e3fc806101921fc419f805100da4b9c2bf85ad072607cc1cd84ff1efa119c325945309a608ea1cdc74d0d4a0e6c2bd8135132e24e42dd457b826a1a943a6867d0af34a5466e827584ea2e0a1c9c7f9019201842bc83931ef915e603687f900c21fc40bb805125ce1d34352813517661a9450f43dbaa9235fa198d0510469032634487f902ee0144030806d25ce294c19881a30192045c84e8a2520364ce2198ca530ff205dc028806100da4b9c0fc92db0af215ec19883da94a71a243fc817700a2018403692e7213e294c0d285b10ada15bc1edc3db0191294e34487f900c201b4028931d14a608fc003954921c928fe1bf837d07c5287e51f89931b4a287a344c7f902ee014403092e7160a13fc57e93a32b5e2c6c344959f05aa2c52582c7f902ee014403092e7019303243a64afd8ff20144030837484b334fc6bb82590045032609a86a516364e3c064425986220964a3640c98d4a2c6c51f891d01922522512c08d1a9d045e263917f1b16004c08b901d22de07fa49cca251271294e98e818687b745fc6c5811707b528feb4789dc944b12dc332493b944a24ea50fd06910ca1f8472287ab143d278e4ee84bd13c5289e1a7857d22c5279e159811b0559278e9e788a78d62204487088a68ff3240c0be406d80da1fe44b7490380a20d546cd47f980da240c0bb8919128a1d1c3fc493f9faa244e3ff8864920701b402889690e8e25c435b8db72a39214616a90b68ff337d44b8474786561d1a036c32b00d91fc602883748ee74cec8dd476989a226d2036c7470ed205dc03687731ae244e44ac477392b606ec168834d21861e2472287ab1d9e515a3b4c7470f021dcc6b887688ee712fc4f14769925e277c27b90ec8e8f014497346db8c1a2dca35ac9552666256a344c95512b21fe448b46658d5e19cc9f38fa08cc717b468e8e43294116cea5789648afb12fc26289ce88eb132c281868f23ba394c34395fd08e9145619c870d0e9a57ac26585030d1e4774729868708eb1cb48ba94210096347442c811716cd117e0d5800900c2131c27f8cba879b006c00680bd0eb50e4e325941c84930dc463c413f983e31d41248b0480db24b46b8892e80a301b40288005064a1ad409f817912d213d423a413f80a201b4160813f05ce05e4a58874d02e6001419283df08be345a09fc05102f201b402886b505e204fc146869d05421a2433482c106e205cc3a680050e020c941958e9d17ca0c342b38c0716f651d411583cd0726074421b921702210e4e51f839313a6273499989ce872713d472a880d221a0e4a09fc371027d11d64b4897117fe25aa1efc98f12a634c44e9413f80da3974281874d00a205e400283250d6a0b041ef8a15027e25a44b584b31f66117e25c880d102237e472281490252) (ReplayFast.packedGroup 6 0x160422e83c726fe5234387967a87e725d4170807707e613041f68d9513d641fc4f4867b0f850fce4c283ed07e614244f583ed098e13fc1c7851708ce1e9c4f44509871e05dc4ba847785c24b3223ad4fd1be10fce4c2845d0b021b6c1c743ed87da131c27f941f13090fb69c9897506ae4bd426380ed09fe145c0ae8e9721e50f7e3db87bf0fd238848ff43cd8322440a1c3d1a319390d4e11390be86a318b45fc433986563214647863519210cae19586390c6e3252195cb69190d0c8e4d3835312950a560198269800a03020d4c213167e11fc61041a7843e32620b4c10d013e44620a7c6730cfa264a07dc0a321b2174c27740c9842e30aa057cb4707d1020614a8ba280bb355c65040519eee3632019c0af00ba00cc00285bb13a2240c06485bb015e22dc45d814f135a130c0288969070e1d1c4e9405180a200cc040805d034216ac0d49254819316ec05789cf12a60204194805125ce274c1a8906910ca1f843d580c9135a3b844b481a1079a3c0a064c0810652014402e803325ce02bc2dd800501f605a2057c90300ba00cc00280c9015e234c467814f1366020419484bf00a24b9c4ef8387143a06842d581a683531514907414f80660174028847114990326040832900a24b9c0a7895b097e03220a7c08100660174057944d0652014497384f7067e16ec8c68de1101a35440b19599018e27041168d99038a1aac13440af86460204194805125ce053c0408051015d03ee1f681a8815f256c2d389dc810302042dd898f00a203ea040c0810e8e265c040918d12062522040c08100ba00cc002805106564b9c48180af064616ac8258a9d067256c4334803300ba001402889df11a6256497790d311ce1d32191c32b1206014402e803325ce001465f40af80a200cc04080af2096366c334833f0672175c19183ab89ee1bcc1fc871086730144019832b00ba16ac9738f052866193c087846b047647ec933432380ba00cc0408051000a2a7419585ab25b6412c2ac95b125ce236c2bd874d0996239c38592ef0a6e04348cc40af8656240c02892e7015e256c1f98956815f02bc0a7c5bb144d02be195805100ba00cc97380050b7634544ee40818e8e020402e80330b7600143c0408192061d1c50e80af01020b1419140af80a23182040c2c5132d00ce0a780330b7602bc45d88b7010252c4588915b29861d342cb8dcf0b3215c43034081806616ec05789cf064a240c4a989d3029e0144040414f815e00cc2dd898f1206254c19289d3029e52c43a684b902520b1c6f9414f815e00cc2dd898f139e0b6c19289d30d5e2734481895300ba01441a883df1eb225a443287e10f5639ac7818a87135a15fc96940af815e053c0198903067252c42b643398e9a13cc25f8903029e0ce4a8d895486731d3427984bf227d0c8e8c68948815f00cc0a78903064a02bc283805102b6051c7ac834f1225056e6d28578829f00cc19280af00a2265c46d88d7029e2774348928722b613d42f694770a1225c20a7c03312060c940578051132e27640a7874d260a27e20a7c0511a2e13cc25e86b1234e229c50e40d182b608140f640af84ba00cc19c80af0a2a11d409a8051067204a441040af815e0174068918d02e6255a068c05d02e602bc0688147a31e2552068c0af0d5e00cc19c92d90e9a0b6c0688669218903462818e3a815f00cc192803313ba02bc801874d0a0635d2057c9d913ba26d435882c9031500ce195805d02e600ca039c45312d500ce019805d02f211dc4e889531b8613f49dc80af04ba27444e986f3117222d402e805104160d7c8148ff51cae3f5c722885502a2053c3c087170e221b0c06881a1064619a44dc82b30f623d1c0918751135a01cc2618146815f27444e984fd12a64ee41d5898e806711dc6e1803312b2277ca3089d6806711dc057825d1b86082c1af84bf279a20346fc8689097e4f3440787b5101a354427b8d1111b223544ec895b0d6a114c0b08e0902c634dc26e8151029e00ca057c4771b8602bc25f93cd101a37e434486b5869a256a344d18d175914264ec8689273e1da215cc4f70a121bcc388885d1c423e3a057c2b909ee02bc379918d12aa114c25f911a815f13dc4cb895b1a2202bc6f0468983760b448b34607935a2dc44b4457ba27a265a284c9d9136a14244b844778e8e11dc2dd8d5888ef01740bc857b0e8e11dc02889d313a20dd4379833f127d15ee3a3847700a2141c1ba833f0af632fc134860713c515ee19f84bd00a215ec35a465f88ca242a2ddc17900b9169e1a6857b897a1ffc3c488111c6911de02e805106ea0cfc0bc84770e8e264c2bcc949131e38cc4cb447780ba05e423b87471ab115b68c6895688ef1d1c02e805106ea0cfc0bc847713be256471989d088ef01740288375067e05e433a8d1512aa256c365895288bf1af45a444098196033c4a7432f8a064d8202ec05d065e370ca5880510e9a1fe42808fbb214253dcb168e5d086e175c33481770812117c07d894888bf3fd441890d3223a2642204c0fb132d0e6e78b917c867746547bc823e865f0e6c19d805d067201443fc850102ee53d4204893113e627c47ac860d18c2219c16382d10eda20dc4f789e50342115c197440980a20b54630433b881201741928701217622cc49589dd0d6e0cec4ea44098736017420490bb0a0239743348d1b2056)) (q (ReplayFast.packedGroup 6 0x229446d445d817621bc44d837d08fa132caf284972bd614243348697101e177c44b8dd5288504ce05d80e306fa003c010852b0a46005c22e808b1136230c44382dd00ea051472288110a1257949ca8133114616d45284509917657cc880445d81c6003c00b845d00de023426885af147e10dc23088bb2be612fc798445d8176038c1be800f0042007400b889b030657949ca8dd1114601dc1668ffc8437086c5d740bb8a1214bc019801d0412148c2fd8033001e007405d845c8a1300cc007801d0176038c1c0852f06fe082428a8e03182e142421a45158a5e00cc00e8209001e02ec1aa845d0a5e00cc00e82091b86003c2958523289a06dc28a82eb16a91456071800f0a56005c04581c714d61514231864b0a29151600b852b038e003c045866d21ce2ae428aca5910e11426323845c89af082422ec03300e2003c291823b14360ca40db445ba27e21fa11ec52f003a082411e423b983a08ec038444998e230ac10a8c98888f249443b8fad10e910961a38948847b08f4551807087e70d0c85a43df897a2bcc9e742db85b619d4415438f896613cc28688190f820d1470c435985ba12cc279850d10321f04a534303a4c60da2124d24902c503e618e8cb8819b40dca8187392cb102ae1948691162d01c60388975068202aa038c07121660d34055c0cd12fe02ac038817902e625f44a384bf28be517442687ad01f226043588fa51f963c9c7818d1b150e01bc4ae857f1c8206e496b40f980e202ac0bc824912f903360558071019a25f407c8981049305cc4a3918d1b86261207cc0ab019a25f40388005130643f49e78973102209243ff40cd82f201c2055c0ab12fa03344c080f912f225d40388175128e0b8478940cd81f225e4055897d071e1c34030897500e20334237847312ee25fc2fe955f06b2261435d8cdb063a25cca5a8f610c060c0a1acc38f0496182c18140cd819a180c055897d01f225e47dd84e520d658e2066c975015625f407c897907e203341c7806100e205d47dd894719ca335c67f84e509ce0c744b9913701a62c9c8098fdd0fc90c0e420897a81f30334055897d071e1c34038846901f217f4aaf8cfa81f302ac4be907f00e211a40ba942d019b02ac4be838f12ea10dc07c89470606260406689850de60d644bc83df12fe3eec77b84e309ca139c4bd84b92bba25cc3f28413073e397a1efc35912f202ac4be8303130203344c2897501f2251c227807112ee3d1c4ae82dd21550d66055897d06062604066898501f214244a340cd899e25d407c8947086e145c16680cd1e2625e2066c70720d60e3c386907f1d5a0332181c975015615144be40f982ea01c2055c0f9130a25d41818359130202ac4c184bf22c503e64ba830306b2260438380f912f2455c229897e81f31c1c0558983111e222c220844712ee25fc26885a920d63cf4839861b0c2e38341608e1312f6499470340ab911e222c229897f015625ec07c8d1686b325d41ac943513090d661ac894707930d6c63c4359a77a25d2181c975097e143c07cc8190f823862038c91b00e225f41ef897708b610944c2834f060625cc07c83f312e903e6604835912fe10944c2834f0d6e246c038897d07be25dc22d84bb01f22604447888b0892217c37983c888930d644bf807112fa03e44c0888f111613dc1e4c0ab13050d662128985123601c44be83df12ee12ec500430381f226041ac897505ce10944c2834f0d6e246c038897d07be25dc22d84bb0606369c4bd84f310be137c37983c91306251c1aa8a14884b246c1ef897701f226046e18eef12e90fce161940e87bf0f7c4ba8359a4a60d621efc0f913020c0c038897d12360d644088e452b163c8c4ae430381f2260435d8985069e1ab4038897d1236223c446888911160c0c4bb84bb08b6524c7368a01101a203c4c1897f1bf21ed439f873b0c22184c26b84db0dee02ac4bd87f7070a100c2a085e6860703e44c086bb130a0d3c35e86b90d5a0c0c447888b06b220346fc90690e7e3d644c1860312fe3c3c2d484630c990d66038897d1a26246a07cc07112fa12f448d80f91ff2251a07cc07108ba3024038897d01f22614a1a897481f301c44be845d12f6345c40c87c12a160d62038c0f9130a0f7c4ba838f0e1a0c0c48d817700e2251c7be843708ce25fcaaf947a87bf0e3c1ef8947084a2614a83898107e612dc33993d2884b22941c743df871e246c06583df201a26121efc91b060641fc383897f07be26048359099084a115c64643dfa726246a181c9790a2a2614181897d0892246c06782cd07bd112648d897d089212fc287880d1aa2430c4a3835992ea0d64038845d2a9a2602181c515130a03e648d856d0ae225d403880f9060515c61af817a8adb05dc4ba83410a8a541c4c04545871e13141f98673281114564bc891b019e18542b6897d0a2a251c2a281770fbe25d22b6c449097e535c7b6454589ae1bcc1c788e512f9145630a949112fa142636186f3071d0f7e48d844907be3c3222ec97d08ba246c0c1825d097a344c81e895d0226229a22ec97d097a246c4b98d1310221f847228fa521fa209c845812313063dfc4bb43f392f60fcc4ba80f902f2246a1f9c97b098e0fb627f93d0878f4e8475288650cd239149ba8d8a81f313fc1e38977071e1c3474280f8878f0fb48d08975098e13fc1c782e107e6) (q (ReplayFast.packedGroup 6 0x521ca3f83f30976235c3348f3d113d0b9e0c981911f220054449947f11ad0ad60c88193056a235a162c4f7097a39ba15bc4bf05ae381215acf9110f9005600a88ce803f0054449813123160cfc0c88193119e0c7400f88d71f221c1c43e82b52bcd007e18e918b067e06440c682c4802b0d8443e86c702720db44498131003e003400d801511ae0adc161834506c61efc7108d1705ce37421b6c361112604c4463887d0322064c1b68f9111ad0db616c819103261c040ab81ed062e0c6419f941286c304c41b082e7277a231a1b0c131112604e445782b70966521a173d4211ca50b161fc84f728d6175c1044139912604c409c831d0322064c45f82c510fa3e4471488d6858b13dc3c64139919e0b1409c813111ae463443e42c5827206440c988bf1126235c0ab81ed0632457209cc139026206440c98f91277a21f209cc8c7026206440c6801f001a006c0c9801511264d7c7c881391ba221f465584b309e60c6439542b78322063418c831b224a01c2098c8b7112606340c9800d003e04c40308caa856b06440c9814d06290a5e5d888aa846f06440c6875b226201c2104c2370b1e01c2075c1e5065a07941b980eb041223a40c6818f145d0826075811300663cac104800d0036582a104c18d006601c40c88bde81d700cc0388535032206340c78525032608241738297158e03ac16282b5056e09bc17586a317ed0a5e10481e50a6a003400d852506c20bac3518817052d0d861048033001a006cb058f2a85cf07940c6801f001a064c1b6953c856b06340c781f9006601c429a8531032200342928193143603acb0c85f904c20ad413285ab0d462e3a162c191031a063c0c98ac701d60adc5c3420983ca00cc03882c511060dcc10442c583ca00cc038836d110606346a94297806601c40c8818d003e00340c991b7185209c40988b2c841306340c78193032e0b145de8b1f1711079601980710322063436b41558d6e05520d7c51d1ee90606007819120b104ce8d681af008a08ea071c00f0d224a1c588854900660ca41738b1716da470c3a685d701c613cc259857f08a649e428540e3917e0ca4348872d176e02ec72689d901c62734194918d12aa00cc1aa953a81c7003c45f83290d221cb45db91c3138a02ec4e689d9071e268205dc00f0e5a2edc28084cf29f500864aa801da31a276200bc2d506c1003e00b80bb0a06007400780bb026622ec19288db231e0082007c00f002e02ec281801dabbe21fa007c89b070202ec00b800f0df6550c0a68b8d0041003e0ae800f18aa003c0ae8fb102fd003e00b80bb01c64e940078005053a0dfc0718381001e38b4a5b887e801f003c05d80e3002e4e9458c832d0301003e00e852f001e082400b80bb0a0653d2007c00f003a02ec05e81e50be608ea0f2c00f003a02f40f2423d8066079608e80708177079411e886f017618c401081bf1135079646982970176079406393310c060dfc07183811c5a52dc01088db10fe3fac1a58fbe852f08f444d40bb8a460a5c05d852f0bee230c46985df06f902ee00b80bb0cbe038a1bec021017614ac29185b1103e340214bc23d002e02ec1be845b00c2131c833926d17020a5c437889b00420b849c988c3258e21fc82b88da88b7060c11ec45b006614bc29185ff182222ec00b837d00c257e411e445b91a6008425e803300e214bc2918c110bfe116c4618fb310221f849f68f27112e221c19482e505aa0f4a22dc02101c6116c231846b1146209c4374133abfe005e09980bb002e14cc29186a1193d15e61a48fa08a2b590474840218176232a00bc1330176003c010801d002e234c46586731ba1116e1be83fa826704cc22d85150176236c465887f231e22ea099c51502663ec422d8c548267116c28a80bb0266236c4658ea710fd116e2bc8033003a14bc196870108b515e62bc95e1117515e628a800f0042007400b88db1ba202ec465889b0a8b52f468b45158a2a22ec0108017001e00746e883251136345c40c87c10176542c465451581c641fc05d84d7116219a40078021003a005c46188cb1ba21fec45144d78a024e8a22dc209088f0d54ad9413381c6119c3128e02817702ec019801d026614bc29185fb1822135a124c0330e4201c205dc1330176038c1be82491176111c38688c32bd6114c6418c8d070a119445144478a4604cc29785f7049222ec05d80e306fa0e041bf817f1c46036c21a921d1186228c4698603021e177c5c2837b94e60efc63f4249826602ec26795e31f6104ce05d80e306f64cc40f2846b296e180c063813302f24a0c44d887f11b6234c1a586f3049104ce05d95ef114602ec1bd88db01760deca5b88bb09764a8422d40bb817622ec43781330a2a038c23388a308a257ea05dc0bb113615142238571897e4ca22a2c8db02664bcc0714447888e11f4af544478a0e003c00b81330a2a02341be854510ea21e44928447070a04a4547887311d6549c438456d9f9201c22a2c00f002e008400e8dd1001e005c0998515011a0df42a28077070a2a3a2a2c13311461456071837d1a9114261dd8a8888bb04a46314133817621bc461889b0266494c28441338a8a02ec43781330246230c22e9257112e0ca444d817b0a2a14043bf872f11b61bc43ef45158a2a234a2a2c0bb10de04cc09188c308ba495c44b889b0d22234c0bd8515aa0e) (ReplayFast.packedGroup 6 0x17fe10585fe8187082c061423f847e01c22fac5f500e106960d280708be317c403841ad835a01c211ac23500e10cf6105833c816f02dc03840b9817201c2102c20500e1135e24280c1139a18444eb89a113b2135c85085c3837e275226bc9c5132204a4ae889af09ae1a644dd87ed10ca033c2e1461193b22294308469989725822276c6fd0e3a13b2331c4ff098e0184729868f23ba1a1c34c82b50e5a012c37f88590cc63bf21cdc39b00e11a660308b910d3249b23d4cd5b0f9201c232dc0610d1e47745c88f5c890b12144e6861113b2196c494472b863e4b3a32dc65b0e2b22944eb465b80c21404a7689af0cb642844c8465b8bc6576c4e2461181822682242c929018227340ba89d5098a268417089d912aa1abc1a58ea51c92210c3bc92a724a2368c29d80292052431c25083b9093103064e6861102f2275c494803300e217f406084848c2327642808611132205dc72e89550cd240a486987e1138a346ca5889d4832f00cc03880e112d6065c5d74611917e18444ea850102ee39744aa866921a117669be9097280913b62fa866287a70b34959432f8f520d148b04325806601c424b8446860720642ec87c106050a6621f928f093e3eba143c6cb0dd5084e0198071065a02b40eac0e11871050e0ea8a9f0426050c60d41d59486084c52f40e185320cb41ba80330cb615640d980092422471434e869112860c941aa96570e2a13b4b16832f0a0203849a481d7050d0386019865b0ab2484419687152c5a1404917823b036600248e2869d0d22250c276832f0ba2138c14c807107a60dd4b2b8355064a001c0c680050c9e038494b872b124e02c45218ab3153607544f047158066196c19685590366002491780710f4a047232dc0331aae23f42aa81b300922d0c0048b8b065a01c43a687a5035106c60d88c8e888f1d34134c26918dd0cbe380803324790a66019832d0e920a648d6872c853300cc14c80330e920cb4004872d0f4a0a2401987490cb506a689581a918dd09a638a821f15a506a60d48ad284231c0422341b1842a30920cec03304d20872015c02b033904ce0d88132833b48a40ce416986e605a41978123006601c450d8baf193204241088a628f5f202c0f5864e865f00cc038832902d20cba124c5d106fd05a610e8249006605a2197ca1b1c562cb2007c00f065d0e6e007839a879b003c1e64663801e198a12cc00f04b11eb600788228f1b003c5144781801e2d32333c00f0ccd173600785cc80c7003c031477f801e3cd23b6c00f23691da600795588ebb003c587475b801e3ce23a8c00f25d51d1e007946c8e77003c9b24739801e288239ac00f26b51cae00791e48e37003c8d84717801e4132385c00f0e151c1600791fc83b7003c0ed46dd801e583236dc00f2c451b2e0078e428d8f003c70846b5801e216a355c00f24ed1a8e00792ee8d37003c7874689801e3fc233dc00f21b919b600790bc8cbf003c40a40d7801e035a326c00f0d3518b60078fa28c4b003c76b4611801e2f32303c00f0e6917ee00791c28bf3003c70745f3801e52aa2f3c00f286d174e00794388b77003c7b8440d801e10322dac00f254516c6007871a824b003c09245a7801e35da2bdc00f214d14de0078f168a67003c709452f801e36ea295c00f1d61148e0078dbc8a0b003c744448b801e1c1222dc00f105d0fe60078d3e87e7003c6a043af801e34721bfc00f0a6d008e007802286433e843d78a8685b71abc379832105b50df627d939c8637323c634821f15990bee0198c3900e10ae66298c5f05022e7a0e2c32106362692039c3b10b69019e1be80730996019a039c37f05f6087419e822f0652460a033c00f06fe15441be8329002a1a0c03385c508be14da033c2fb043a0cf41178b4116be08741bf855105f60cf411782290466175c98d85f70b920fcc1478061194a0bfc334832902fe07147e080730206019a039cd210bb5019e194801500c2013c3e882b9095605c406d8067020e0ebc7508bdb00e625a215cc00f095e55640b58d38838b1bb47af84ad02e20714057810326a234ec15c896e87e7087417d833d045e329417f837f06fa0e06245932686ff0bec10e833d045e52fa1bec2fb043a0cf41178329297e32941b6c55129390bee194813506fa0bec10e833d045e0ca44778d0b06d90df610e833d045e0ca498593171a162e721b6cbaf18c2098462842fba616003c1948d0b0a92087419e8229002a4c6c69f82fb062e055c10e838c85f70ca4685821d067a08bc17d8329173a4604a3886dd091a24d20e2c1cd038a2c8a13dc27b15be09bc56b427b84c209ec56c4363801e56a4977436186c230641318b3e86c3587410b8263158109e68208c4d04c60d8210ed583193200cc1b98279043a0ca4038836315aa4334b0d852104b620921b1c03300e2085caa28c2a86c358745a2427986522644ac18278843b560c10e8329132209e60198329065a282c64c421dab060dcc10e8329006601c43908e2b194a0bf45d7827916590876ac1803300e240d45e182fd04390b9e2468504843b3294a0682e7043a549456142e7989a098462e42b580c2387209cc03d285504c61078bc281d7003c00a954a803f17cc038401581d622640988893002a007c09c93c110f904e6162815d0569007e1738131002a13dc00f8319112604e4161887d118e)))) (q (q (ReplayFast.packedGroup 6 0x3c452140f381e6222a07ac0f51611019e0338119070308bc2e6818a852f062c392829680cf0bdc030803303061acc0338329075e1c942a88f5506da0bfc6af81712a0e1b7c083810301b60e0400e83e7234618ac48d43af823208bc1d7818a8ecb1d9468446b380c200cc0bf43af975e2d641428c9e85cf2ebc64f826f18a104660338329002a00cc09a82ef05da132c08c87250bea17b48ee86cb0096409c37241198652019c09a803305de132c1d7901b002a0b9c27381190b4e4f8c01e86b2875f4c2c99242e780660ca403382ed026a406c17383af045208bc0c5931b039620148ef8903124f249c5dd826f186209145fd4927996609bc68246b380660ca403382ed05de406c11786df03f64c6c0e542e7806601841738182875f15442468d6485cf0ca4033803305da07d403782ef026a175c0308319011205fc08781032a0e0ebc04a84e305ce10bc25486b2923728cc67f406783160ccc0334909889e28aa481cb9b2c3e2f82428c261198d1736a638b58852f0a5c5dc85cd19691d7e6748bd1050a2dda2e6c28516c10d5e3db87b91aa237546f281608317062c1948061131d062e1ab83290316261a1abc3290ebe17344818dc306ae264c20c885092070ca43af85cd231a265a3afc32d0652265425f893906521c1c0b98909043919e60898a9d1205062e33c83290316264c48d9507132e1d7c4ca491b8cf205740c5832913260054054891a8cf30b3419485cd063210941b2945f0f7d062e0c583290cf226520c5c3290632062c4cb834926ad062e19482cf0632062c766898c83171ac44938329059e0c6462485031322062c1b589890f761324734492786320b3c2e684bd21fd246e2e68329124e12cc48d80330666261c4ca95072652265a48dc9271262246c2598329130e26546e189399e42265a498c32906320d7c19e951511ea265a493c3291319246e194832d130d173619489488ac306447c485cd0ac21744282874491172c240778aca8e93214ca994715859a0b1c4c3430f861e222a367c1570e4a176c0f646bd8d964ff22e1c1f30cad15164cf8f1f134d0ebe1d7854513a254344e94545897e0bac9e684ed90223914af643af933e269c4d2899b133212fc37984411a6d0bae47a89de85b716549a942d9934626941be89a685530aa491f8152858b2b6c550827115e108465ac8c5104e2327a107c90b1a8d065e9f785fe828f30f4574820f17a9030678282ec812b132c49a40218d721af429b83af0e6500761088021018200743a684f313b202544c8832d01c6275416a8147069e065c40691a4832f1adc7468df905763f5412886f120c5025601080c1003a1d344ec825d026a04a416384f30d6e41144ea8b6b05d6065a00ec9d9004203040198095132200744aa82c513aa0b6c4eb835502ae1c04196954310820c4a162c0212962084200ec021003a030204ac9d90042030404a918d12a9025604a8211804203044eb8f1f13b10256010869d0a060ca40198211016641da010c9a113b213b41a482c5090a1adc01089c525020b62010c4ed090a00844ea854513b100864ec84ed06920b1424285c30042025438a45c393b21adc2768349090a0b66a8e89d6858b13b4242899113b2170c4ea82c513ae0b6425e86af2246500c6da86cf06ca27143808b1c8b8727642768485132251fc4eb88f50632170c38ac38f1389170e38085032bb113b616684ed13b20d24ae0836889db27644e684d70e2a22fc33185c280e313b4038420b84161d22099c20b02651ebe10587ae9227082ca9f436386c601c2068c0d100e103ee10580fa80bb082c02e433b867601c2007c00f00e10f361e680708157082c05540518416014212cc25900e1061e0c38070806700cc03842af855e01c2485c20b1475240e1058b548ccf199c03840b3841602ca47ec20b1d1d23be105921091d7082c91b48e9841639da472c20b280d236e105947291b3082c57348d584164c4a469d4e300e11d1e3a380708e731ce403847dd8fba01c238dc71b00e1232e88280708e2f1c5c03847a584161e92461c20b2c7522ee7ad807091733d0c03848b5987601c2459ce6700e122be1058d86915b082c7e148ab8416580a169c20b05a51d061058740914f082cb0d48a38416471a2b1c20b0ac5226e1059634912f082c87844138416104a449c20b24491e8610587a0911f082cb02488d841642a2445c20b297122261058c2c81ef03dc038488784162f72351c6a300e121fe1058e5890f3082caa848778416362233fc20b0cfd121e105848690eb082cad3487384162a4a438c20b1481031610580c490df082caba485f84163dda42ecf0100e1216e10591c490b3082c8664855a9e601c2429c20b29b9210610590d8905f082c893482b916601c2411c20b2605208610593408b6b16d4038481f84164a7a40bd25b00e12056105922a9017082c91847f984163f72300c20b0c011fc610591ac8fb7082c88c47c9841644a23e1c20b1c551ec61058da088b7082c22d4699841635821d7c3af00e117b62f680708c23082c686422f845e01c2118c23100e1068e0d18070835706ac03841b7841606da119c23300e10cce19980708447088c0384227844e01c2115c22b00e108a61148070844b08940384221844201c2103c20700e106860d080708367082c0d945eb8bd601c22fec20b0bf9) (q (ReplayFast.packedGroup 6 0x21f44a6959b12a2131417086af19da3fcc21c8949129e230436d817104c34e9c397414780c224ac43686af05c2098449685011e16248416f892526963fcc1c2891d198223043b5892308ce03d436d882b0e5e4aa4150814685bf3c2c49086af274a1dac491426185c21bcc130892509fe3df474284671242497449140598a521b24357834b1c92210c953857f05c21de48c3871f00de0d7c0ae8ef705be11cc32a86032a6221944348db90a32058c0b0839f06f201641dc8151229622743b089aa8a530d2c0ae873706be2314464892b08e63df44e384f9108e26c47858e8513b6139427386f30a52264c3f286c301ea26f2423c4731efa271c2f18993108e1e1c3c7858d10d6284c3348e3d1be2276a423c4731efa271c2f189930696057439b835f02c60584063814d108e26f407a87e509ca13a4a058ef8908f103c8c84841a0de058a412c4cf00c20ad43968ec90d371bf434d47d58d3614dc398471f869639249ee423f979608fa385c4e510f51c1627f806120ce316c99c8d5d17960cea377c7bb29751ba6067936b137a11dc4e042db85b618ba0e0c1c114a91a0e16889fe84ab0954177467f81da1f5232ec23b111a082232cc57f1d25191e11d8821226116fe807841c88272a0c54c870f152903ee1be8177274a03d4233813501f6261c9c883a516fa16fc48f40fb86fa03ec32384671f76138c2678191082610bc0b584af0d121c6c2ce865681f7119c07d464786fa05dc9d280f5026a1a9450b898727222e0a2f2cac3160203c462c45c19346211c4ce418180b606021bec17b06fa119c03080331082104c25183ad1ffe2cec21885d12552195c2ff83818aaa30e21bec46720fe01840c8817b006621049548f7d0826128c1d683a51ffe2cec21885d10c02438c1c081190a9e230c601870b067e24b42f2837c8b7f11444cc438187020e2a08cc0f302322a422bcc5330e1115962d385d285d70bac4ad45298de60c742df8357261d146626284a082330464524448988ce0dda243c95b2a5a277223ac1a3047d0f1e17092ad132a363c1e3969885d70bac4ab40f581ea41fc1b3441180ee11441c28fed15210d9e0b8920518f105c61a3834912b503d623380f501f73ffc25180fb085e13a4420882a81f714040b380fb0b1503d607a816f068231e207ac41108ce03d47dd84e323b6139c7be84cf02ea41fc0c884311a5a10bc30185d1095612a41cf8171067e0d9c49789250de612e481f4367a12a0d9c4e59651136a55bcac7845108ea265a1b3c6f30e7a21ac3e088630b1a0d9c599831d05821ba43828669131a284c4c4441188ce03d47dd84e323b63df4267817520fe06444ef892d13920d2420884311a5a10bc2e889b327be12a403b95d108a242544ca847595161d44049441182ea24b42338f7d02de10444d993df00ee114442b441188ce3eec2718f7d2b1216a41d290f7257a1fe4459966e81eb03d4208907f114a2772208c0f520fe05d4a0d892f05c20d242bc910f10ca515449240f582ea18c44ed81bf125903ce07980f4871701849548bca8703172c2a485fe85b30b644ce437d925a24ac497837d12490dde2198431094634ca1b0c5a70629085e10b82c7031509e61b082170652223c33f87c906ee4c3498c8871058200240c5966504f10dde10b8329065a28221b0c3770bae085c194888f03161f2434c836086ef0bf410b82c1104a062a10bc38b067a0e0464c8329111e2b5410b8c2b06ee1c7c393884109dd0e2e1b98c6087030e2c33f803f000e0e0443a438b8e4a17f21c0c72510e221cc4858b5086ef139c1bb87251226121a1bbc37706020ca4447837320810dde0ab838c849315ac124436383de22aa187cb1326bd0bae39b82e112b20d7c4ad817f04c2254426384ff08e909861a4910e848f0c04187424590ee044209bc27b026d08a66a8880d0f161fbc983849b2761019e1238b0c80bf017c03385f1003e175c194801500661aac114822f03160c64119c2eb09ee0d0415b422f831601844e8947f13a508a618c8061134e26944cf84f717e107a6571851883370ec4048405f85ee017a0c2ca0f05d904de55382651561017e02f822f175d017e02f822f0ac901a60f4933a80bf017c194806707021bbc122853f030a007c114823300d21e443cc8809026e460432c819b1856320c64e85c106ee10420cdc32900ce007c29f82330dde01a43cc8809026e1a9423e864703360e2c641419b99060eec64641378d8a019c3188329002a16242af86a30d0604d2034c19b23de2b2202fc32900ce0e04122822f03a62fe40e6801f00be098499d405f839a15fc8fb805f003e005401e92150a5242748fa836280bf0054034805f040204dc6cf91470cba1a8a09bc013000e122409b42618dc212243524245848a098464946e3959a0ff463e4261870208bc0c5803304c22e740f5933b0dc6364a130c03300ce192c1c082330652062c37782610dbe07ac17a426184c2214465742458702019c114823303160914649864512061bbc48d8261924e098456d83fd1959249e66083fd15c1246e19480330dbe0bba481c92703151596173818a848b1594033864b1826019c322864b045233fc1228c3e8acb019c2eb929d1909146629f8d090f3220242c485190aca0eec55b488b924a115421f8a38900b269c4d28f1f133d0ebe1778ca48233) (ReplayFast.packedGroup 6 0xf2636b885902390f1e397869b0e59005e1b494090f6e1eec3df8e8d0fc2391471082bb0da64f3429d8016878b494c7c7438f813e59921a5c52d0fa90a9600f9342845311c46f14165868e034c1148162829f053c48e838f12920d7c38a92ba829f0e3c212814f13120f140b2834b131505961c7835f054a26440b2907f02fd0f161c78949078a264c152899102ca034c4c5907f277a263a0a7c38f12920d7c1e28993054a26440b284c5053a41fcac08f0b131626344ca80d3029e17621e2c38f084a0a944c88165129200541af92f30d76262c069834b13121b1c39a8f3d1bfa26544c6866909f6058c25c87870b1a4bc21a5c38f10822522152c1650e0e0e3c4a48015031618c41a58603078a263c1e389950a0222c4a7687310cd226242eb85c50792264c29786630c462634152898a87930b842c093cb276d0f1e1c78949112222541e3825313250f1e38683c5131e18c40b284cf13fa0cd21e2c38f12920f140b2834b071e1ba440988370c06114c4068d51129200540c5863f1d22175c4ca872d0d021a34acc857b13150d2e1a580c7071e10940b28707129241ac4c982e11d310d2e1c781650e0e25241a5898f20d6264c17093b71e261edc4c588ff08d20e7c219434b871e25241a583c5a77a264a1a5d50302cb0e3c4a48997079226440b2834b13121164306891086970e3c0b283c91322265c4a483c5123a520c1a59106878b0f244c88165078a203437443c5871e0f244c88997129252a4a4c87cd018e3bd44c54165871e25244cb834b131e0b7c0b283c7132505964cb82df132a37c443587c110ce20dc35b83c50de6263c1e48991071e25241a58fd71dce031c4af83df123a05947ce938513150f7e2d7846f1e8e02244c5893d2a690f161e48991132e18344c4899705be2654379838f12920d2c39e8867106e0f244c885df089e18fa16fc98f079226444cb838f129200540c58501078a262c0b2860b123a0f7c4c9866329da263416f8989070a18ac67943df87921c0c4c843c587be0f244c8891d071e25241e2899687bf263c1e48991132e11a4941940113250f264cb838f12920f248c6898e87930e3c1af8ef7028d0e3e1e4871f132200540c583df071e265c1ad953320ae1d248038d2b1196158433081070c3619b21c7c747131e13d41c78993097a52f4286438f8e8e263c00a871f13220f7c0c58fcf131a541c1c7899687bf0f7c3a3898f132a3e3c40695071bf237c44cb43df932a1d1c4c78993083219a41ef4419932a264c1678747131e1c7c4c88015031610647c794bd197233344cb831f0e1e0d6c66585f10d551d1e0ba83c9923a1d1c1e489968e8f1d1c47c898e8e8f1c7c4c883c9132e055436d898a87930d041e4471f8e3e241c4c7472b8d6e454238fc71f02ea115c48e471f8e3e262c0ba891d191a11844c48e4b2afa40844cb833f2a9a264a38fc175123a28c44cb871f1e9a265238fc7070316140439885d71d151c0ea0089968dd313d4a8c46db88ce1afe7be81468ccf1104a1e91e886f30de44d445798a6a15e232dc4ff2d35146625d8dc4850f1464143432382e20c8a0e7c045039d0176a6d823480a30174028436386c62222312c1012b4100e601c93d88493064412440d186660342062c0c500bd14a6b3280328a332db400a44e1832619841bf44778df636ac976862520d61aec77144118a421db20e7c25d039d0ffe2fa866686cb1afc3814357a3161d1a175d5cd00390b7e9d69065210208fa0a3c2df028e0164725820313510b7e0a38467049a4a0c16f88a513650b7e02c826188ce1144646424d849a119c0a3805900c20b7c17582e1098a1abc02c80f508ce051c0308357113e26cc4d58501228a262446083490db609821abc0ed00ee11445488cc7012655240f78235823a08d2175c9db138e26c49a583fe85bf0934233814700b211dc4e38411136109360a38059049a0b7c17587a713610bae386873700ee1e9c4e386e9082d0b7e02c80ed06be05ec0ab82eb138e272426282e105bd0bae1268901028e01844ed89b1269654a216fc6af00b203b403085010b161c04954872f0cd2351419f8311128630e2126c14700b2392c4d44147914a051a073c0e7087e2c9a101c6b7059a48d20a3c46d1e1601640a389bf087e080c126834919c909360b7936b164d080e4df80ed0ffa25620a3c05901da0d7c0bd8e8509c634b407a84e709ca01840b7831280b3051c101846d124221b402c8061049a24b432d934b104a2494348838509c22472126c147040611b449084671e6e248a101c0591f76138c0a38349250624b4379824d1242417c49191db0e563df449295dd123a1f74101424d828e0164941892d0de63df449295ad2bba247417482039ae224620a3c35f00b2133c0ba8ef9028e03d439b806106ba45ca0a3c73702ea05c42399283028e080c45289bf1366034c4204203828e1cdc0ba817106be133c77c84e709ca11cc9418f7d00c216a4ad682c105be0bac4df89c901a618540b187890f1639143ce962b049a265410187e485d70d7c379831f199e0d9489b926106ad0b7e2d48b250caa17ac317857519ee31120a3c73702ea05c423992831efa25444ac894f0de6417caee894d129256b41748d711289016639b8059028e0b7c0ba82ea86f30e144db42df88e63df439b806102ea1404785934b12ae))) (q (ReplayFast.packedGroup 6 0x17442e28208818305cc80080eb0b4a19ec94281f1116201a426780610b62389c18280c081d704bc80080690d76133c03087071b5641ac6b68d3d1502370c28f8521047e0824075809f060a341c158412fa00205cc94285a3025e19ea0b9c069099e01840c68191002a030434888b0818327f410440699b86541c0bd950702e6540c30b84cf002a11dc008817720fe18c435d86c500c211cc77c8ef7026a0304385817d039a3c142d5948523b217fc8848225036609b4088806922e202245b781d519a230145e281e919a50756acd80d306f106ce08193fa82fb541c00882ed058e41cc5ad86492482532a060c173099e3ba423995030c2e186c00a847709c20db406092e282e7133c030817d032606440b981e50e163be20b9c17302ea21b20bec6bb2a06186c30b85330af205f20bbc173099e05dc0ea8477125a05e40d989a483ab21b4add88ce83670d7c267950703660054008847705863be477b8ee909e22724334900a8367540c30b861b0d7642842bc88cf036505de35d84cf00c2541c3838dc32a9a540c19f861b0c2e05dc18e80110af23be4273923b036714cc0bec523200105de0b9907f0d8a247c44c899b129611cc06985c1108244f44cc89870a663cf20b9d5071b8603b40bd4137a6b2280c800412f86e208e2071c5d10c9d005e17084bd0682005a050c64b121d001600280a100662f7c097836f0142001409b80e30066244c0b99181121600542aa81b71042217c1fc8177232e2ca43a641778016139cb0340e380660cb411a86470aaa06dc071803f048105ce09b8005006605cc196841882e704dc00280a1006617f42b0837317be1fc410b904a826f02840028329047904be097803281c70dc40d980e300163614186412f825e001605080330b9605f40b980050bfe15540bb818b06e60bf409b827b155105de1c08032800b0cb4002835506ea028401981770dea07520bbd52302e7172c01985510bfe1c74478800506aa05cc0bb837503ce06cc005917b2911079e47881e682fb172c019817d0bfe155405082730b9600cc0be85ff0aa21554050820e82fb0014019832d06aa084c60185030165001600280e100a2243a002c17d0b9608a40198b5d000a17fa114c555014200cc114827386e630e2114c5510aaa00cc107cc3903160bf45ce420b8226279c08d88e30021079e05082fa836700cc0db82e50365038e019830d22e60a240718822825f028408e40e3846a00cc8cb804d009206a43a640a180660284062c10925510286019820b008a2e2c45680a1052a33542e288790caa079c1a88c9c815713f44e840a1806604bc1058b8b0f8a155406285fd112629fc01988a30a6e02ac02280c3014222b4476856324fe21e446c843101c63da46a784a52915038e29b927f0e9a00cc47482eb06c21a6448240ab80664aa40bc80450186028445688a30bf6038c5888691015623a43a688d909ae16bc43c8431147a28d467e8b5308fe33aa105d1090066031436b412f806604bc0628a7a833b0ac45578010818b0ca43e2805f03161f0c1b980c505fa23c459840c586e60ca402f87c30f8a062ca5f821d00be067448992a906521f0c06293190aa2171c2e282292086533c273820b06de0c5a105c05f033a244c1948143914e096a099d2a90065044e1598273002103be2aa80490365038601980a780c230e4019817925510236030850124bd01e603c841280a300cc03081792552023402880a7187101460bc8033255202340778061187200cc1af806100a2267483286f501c2221c13480f38b9615542ff40518066131c27f88d505ca0142077c061046a08ec2aa80a701de13fc7428f5c81df08d4019835f133a419437a88870351029e01982a10416235437a408d811a01841ba817702f200cc07780f306fa17542e587a5014e4b9c18581130bfe083c2a486548227140427740f382f200cc9548061023903be030837502f200cc954851308ce134c08e408d82f200cc954806102ee08ec1be85d506ea02342899132811b194c50885d125ce18ba008c1130a5e0f7c019813301da062c0bb83712552050c11f823506fa56bc0088ac501e6149cafa80ef12bd004619280090022172c019808b011a424c78585fe81e70f7c089818b026603b429780332552050c11a817706fa56bc07985d91491050e09980ed0a5e0f7c019811302ee062c1788823257e0f7c089818b026614bc178803310460024192803f11aa04d407692a906e2050c56243258b9614a2178c03311aa04d43a6885f01da4aa40bb8015047609a41be8559105e56bc004803f023214a4289852d0696533a089c3df0a5e00cc09980ed031615ec1ba811305e24aa4267823f10be216c47283248bb3032c06789ec8af7062c1ef813301da00cc954841906ea30e408986a68ac300cc20cc4190dad03be0778b9684331e9400494b281df03bc55281df148503be10c8afb01de2952297c52f241604ca0d3cc71034e2b52297c3df031614bc08990ee8a5f04cc4c7903d12bd149e325823e88b3119c7be84cf1a6a16a41d28dd71a921e148329171047d109630f877e826704cc1efc14f130d056e21d8f44826724740b98179000a00cc0c583df0266044c973867902b6264a20cc4490f8a04721efc03303162aec1ef415b82b6265a1efc0330316082411f810d013e1f6a1a5c5270695) (q (ReplayFast.packedGroup 6 0x73c10b822f065200540c5832d05fa0be41808ca5026a08e4473848d09961a4cad4873a845f073c13c8721039e0ca4196931906a5073e0e782fd03160dcc5ce421183ea02420e7c1a906e60ca40d48033065a0bf40c58239047a1e8432780331fc218020d4c2f902520ca40d4822104ca0bf40dbc211031506a617e818b173a0ca417741798ba21e32094d54d0225049664c86331939044e092838d022608bc1948015015104961c68329002a044c05489a500c21512089c061063204940948179058206a408989ca83530c6403084b90352274c1a2877c83530c647664179865204d4092871516d504a60c58061133a43ac4cf412583164e4419483190316018409493f9022723d44e140e198ce2cbc63640b18a4a14c42fb8a06814f1294847408d80c202c494180e1011a08d42678015104a1404169800b001211cc053865d0d9e3be2046c0b10a0202cc04640e1816221e494140c3828e53544e540b593be051c4d240b18162018461c80e10162029c03080c3008602d44898179024a06a417681128353198436f8176816b038405a847d002206dc0d486a90b3a049609292a8836f038405a847d002251c40d440e1816a11f40588061046a0824923891328e2073a05ac0b1002a01840708913121602d42a9837f0b9608d49239581208502d60708913016201840db8235039e51c405a92a8839f229c936874100c2096c0ce41b781c201a42e585ff0aa249b44ce8147139506a603081cf0185038605880e082f3018411f82090b56226c3d7812511fa07ea070c061047e082404f838b08e61f6a058c0a7016221fc0bc40b1899e01a42d582691d9202c428f85550cae193c233862e8163133c2d588d504d21b9442f8011002a018446d81b710b21b2c00580e12ada038c2e581a9124a02c416240e381c608ea134c8d500c223744178559111e17fc004966504750386030847301c105e642d82ed0dcd03861b1811101c208ec3fc865281c315543f885ff0b5658fa053c03301c2235405340e182f200cc030813501c20f240bc8033036e002442c885f0e9a01840028269011a05e401981b700122374294426980660c94134417980660c5c46a813500c20c5c2ac8555006605e495482c2862f001428f803300c20c5c1c7858e862f00cc0308bca85f71c241bf42f1999a0a0c5b5427b86521f1413d94328427084c08942e58e52358a164c2c91522337c1df8ce285930b2454283c119c10b261de8508858f07bc47741d383a62fca161cd8b20ca111c01942b3843e290a12fc25f18cd0ac61588014846700a424c422f845e0c640c5806104662012155c453121109963088264852b42c426c83da84fb06ec4b0427b808a153c0db427388a6254a136c2c30592268a11ec23d140909967f0966484c702e423a4247802226420e2c1c507bd090615594a3132108f611e827d04c6313a11ecb5704ca2d2a11cc21d067908a664c8c9d0c6a3232109d4bf0315083e38082f905fa091a038c72d00e21cba0f4c501099e018419880bb0d020e6a0f3c001244d07964d0843d13350756695874503671714282417d8cae2bdc3294177a9460aac0084173807e024c045846d099a59aa0afc5050e85052615680108277175c765412588e6195a061c09f018501a60348dc3047102be03095f680f32e7c7638be680d301a40bc80ae80d3133c034812513fa01e403084ff1efa1a5ca76813b08d21c1c05a8705047641ac19d85d1227502bea8380ae8277133c075c10d0a2d02be0b980af099e11a428b84e520d6188c03c86210a66138c9c18069024a27f435d8061039604ec36f82ed1e8e42540a4923f01d61c2a0a4c23f0412598c0fd413b82e602bc26784690a2e1394835862300f218842998069024a27f435d806125c65274385813b047e027cb3081011ade34d46bc413b824a02bc267846900d227f483280eb91da0fea057d54d067e133c034812513fa01e433486bb00c205dc28b84e509e241ac0a4860302be12740d78edd0c0627f435d813b138a26ec07584b928d20e7c3c3858d09020e0c9f480af0212092411d413b866a26fc9df813a82bf42540af8c8303aa058c3c587ef06f2210496189ae82ef133c034812513fa01e435d80610a26043411f823b0ab217540bb868505421bb412494b482ef049403c83652901049626780790cd205cc03486bb00c21bec28081250fa6198c7a8906d25061a44340817524fa4bdc19f860314fe043c234839b1b7e15dc22f857505da07ec11284af1eaa0c540a6814907be05dc0be89c5136e4d8c4a8417d9bfe04a4aa7894e82ef25346ff89aa8293252c4d0899b026f0fc4069843d202503ae4aa89bb28d2034c1f885be81831fbc20e40798d7652d4030817320024a1406084cf00d222c44fe80eb00f2082411d8a81026e53b4144870a80f340042b5806102e64a142678069116227f407586bb00f22a042a785f30d6a19ea03cc4cf00d222c406089fd00c208fc03c96551b5501e6800817300c2133c03488b1018227f411f809f02ee168c0bc928501d63e04160830505da0ac4b30812302fa05244e489ab00f2259a0a4c4b902921dec722858d0f76120c865896282fb26644ce952b12c105de2b586bb0cf6122c35a40eb8d7607c42cc85a50e0e553410486b50eb50306942900102e6018407581f10b3216943ad80c1025f) (ReplayFast.packedGroup 6 0x4b344da4401800a060a1edc06f0112052c1c6c2dd01f10dc6406919b139d0dbe25f82cd24650b96a77838e81f30b9407c896905eb13d425f92530a190b96002896081d7131c27f80eb07b503e600280f90a0225841728971116201a4334896d071a25ac1b78371123253b44b1858705c21fec66489670d3a0bd21b8c2e512e201a44b6838d12d603e405785d711621544441845708021c5c2f686030a0a18fc73e883d067e1f04002806912c2511c1b442e5800a258421286db01f2140421293a312c60b942288883090a25b4331896706e254a2242c00512d6258c76d896085cb001407c8501084a4e8c4b1873712c2141c1728919090a11a4227928312da16e43aa8cf8884b001439b80f90a0225842838965084a0b9448c848529da3b4c4b1442592ca100407c85010e020cf42eb882b1d1625aa200c0ed0a790e3607c8f0b12c6220c45880af071a1dfc21286690b66259a07cc527000a258403480f9128a0d6c1798683141903e6002896100d225b44b782e10a461004179834320fe03e44b287ff0f1251a2293c00512c225bc45289708a4700144b78961059e148c4b88df1068a3c6a291c96b12de10060028401128a1ac44b082cf0a270e3c12892b2880300144b08881110a094a1b6c0051349070600289a08317062c1b683c103810e4e1fd84010dc90bc6a6c81cf072509de00280ed030509d6178827704e9142600282ec89e30014a83806902fd136638d80e30d95071600281c489af1d0c6b1850482f340441ad81790561134e64281d917dd0be6002835b02fd00ce1f88ef2800b00cc17c800500cd0be626988ed000a0be2269c033093b0b1410dc1a704363262070c80b00cd00b601680e0891f00b453e425f805a097a071c02d01c502c601680b084c700b4131448b805a23da241c02d140d05de0168176838300b40e04241805a0902038c02d00e10676016819c825f00b40974477805a149a23ac02d2ca5117e016870a86c300b41b043c7805a0f1a22cc02d08b10b4e01682d2804300b40104449805a1d2205dc02d01750c6e016831a857300b415c4237805a08da007c02d001d0e6e016839a84b300b412c4187805a061a223c02d0f0110660168bbe882700b45d04357805a0d5a08ec02d0239100601688ba87f700b445c41ed805a07b21f9c02d0d0d076e01681da87b700b43d443c9805a4cba1d7c02d25ed0176016805c847700b411d438f805a415a1c6c02d0cbd0e2e016885c870300b46a64379805a534211fc02d047d0dd6016918a86e700b491d4371805a4d2a1b7c02d16c50db60168b9886cb00b48b94235805a08d21b1c02d1d390d7e0168b3886ab00b45e44353805a1cba1a8c02d18c90d2e0168732867b00b4398433b805a31b2104c02d04110cd60168ca6866700b45a74313805a0c4a188c02d06210cc60168c46865b00b45f44329805a2f1a192c02d14d10c560168314861b00b41864319805a2c0a18bc02d15c90c060168cd685ff00b466c42fd805a1062159c2b314e50be601684490065005e3588016856300b4a99419383260ac2171c2dd05c6268a17bc92b13ba392c4d842e580b225c2162c02d15750b0e646829799060ef453c428f991a320c1dd8c9280a30144318821680a3014448f427b805a2f3a13cc35b0eb909b62828e2484d300b4103823920ad09966118f8c84ab403ca34423d85122afa11cc54b09c108860168cda843b0d7c0c142179252087410b892c843b00b402c892f00d20b34436835f0c0e3c2c32f934b05de58f4660421792520164497806912560b341af80f90d92245c99082f3042e0164497886d063e1ce207cc02d06be091c17780f8842f00b41af817b042e24bc1ad926a842f141c39b805928021212106c02d187106de01687c9036e30e2105cef7026907565d28267189506de01687c914f506a600f804525522e2c0c685ef0b5a3aac044847123962f0443783a70a6d069e0168c70831700b41064169805a09541054149805a599a0a1c02d0bc104ce016844882634aa43904129805a1cb2089c02d11c60522064c46b0fb502a601683f3061a055c1ae4067805a069a030cab517fa1004600405f88ae11544e6402d805a00cc194806100be04a4033405f80c200b4019832900be019e5048c6080bf00b402f803300cd0186016805f00660ca403082ef00cf0d6c0894061805a00cc194822080bf1acc016c16900c205fc016806702d20cf41948015031604d4054826d05de017c194904115c230dc4108130805b05a40a182f705fe019c19e87010266017c194801501922f7c63c82e51f6a085c2aa8009001607545ae914d005a0c8a064c0670191050e0338169067a032439281b680cf0ca410e8067111e06dc194806710b214840a1406780ce06a210ec3290f85019e0b4882d02d20cf439283290f8a04cc02f818b052e0bdc3af810100cd05a6099821d000a05a413d80c8826704cc1478033000a0322117c5732679089e803907b202104ce099828e844304a417741a980be06a461542178652208c06441cf83de59b20d4cabd175d032602f8c9901922b5202fc1cf0666073c01982f902520ca40c5822105fa0ebc19481cf00660be409482ef039e0be40198129065206a4352848f00be089c504929a824b0494649420f80621d920e7c1cf0352085c393820e842f0cf40e7c00506e6))))) (q (q (q (ReplayFast.packedGroup 6 0xdc20d2d0db010104ee002829c81d3432c07c40e785ca039c4e7816501d1039e17280e9068e039c09d89d508da11cc03688fb125504ee09d892b01d24d9c3f9878f218504ee07382e501d211bc0d2806c81cf03a420780e72ce62774060c6c309be0302073c13b01ce180c17280e9068e034c8aa87f30f1e058a09dcf7d138e039c30182e501d20d1c069815d081e0fc421f8439125601b426684b902c61e243c58e450fde0f6c20e839f07ca4a4c9208eb681cf039c4ea860f087a3222073c0e901a63df41f889c709f2039c03683a108722fac1c284b50fd61fb43da87d9080604ec1e140e785ca03a40698e8509ca1d0c35694050f121eac07391b301f2511c75f40e781d2034c0ae840f01ce24aa053c5ad2366029caa9892a81d303a44ab840f2ce607f6301901081d3255c0748303139e103c172824f13aa07f4153424f849e273c2388381125507f631881fc8703033c3eb430392ae03a418189cf08760b941a0835b19c90c3e1a082e486070b9407489cf054f57144ee424f939e0b940368081088212ec4ee83490cce105428740e985ca255c181830f01d2020435f89dc81d30a9c1728f0b13b656040ba89c712560d0489e84b9059a033c0a7915501d21fb43f98e450f3e4b140a5824f01f201bc0dc85ad11a50a9e21f82a6861f05d44ea892b08960c3c4ea892b08964c22181c957086e0e041e289d506064c2449543c588e611b4040892b00da106c4ee438192ae0e04239846d010224ac0aa89dc870310dc4ea8303061f24ac4ea82e5019e493c4ed87ef10ce1fa441888490bae02bc39589dc86070b944ab846f00da020476989dc8183034c36193f12496136c3c5849f0181021626480851fed0bf669a8f7d05fa040c9d442fd899a0e9404283e5009a011c1c884e30a0242348ef823e827304e465b42e5800a268a155d08d00d909a632683c684ab1c0419e4253964603e20d2c255088503360028ef6810301b40d280cd06b6094c040826918923e2422488cb0c06187c2c5866913724d744e14269810219bc0d280cd04a60b3c03689cd0d6239ac4218e8d071e094410b408184a60694066808100da27440ba892d071e094462087791d1a085a129c38f04a20694066806d04a6085c76291d484a711340364217859e539a0fed085056106960028081034a247c0ba836d2a2a085c0fe9006842f0014a8a89a300da07042c082170c060aac9cc884b106e190210bc0050382268c7f280db1f5206fa0d2c081034a01b20dfc0051335069600280ed034a060c0df907f11e6140470b89be837f0014a8389a2834b00141ad81a513463d441b641a5a0420702040c25300da0e3c12884010102033416781a5042e1ac49cc88431d1a28620d2d01104a61004040806d019a130430181a50b02544441a87e1254906961298401010206fc0664081a03e001403489a3000a12b41ad8fb7094a4ae4034808101f224cc17986830126296a040c35b06ea05e422481a50562081c2568fb7094a4ae436086ad071e02041ad837502f211240d284ad1f6e1b0403482b104d216849bc8cf5047e49b4312826d96522672040c00500d201b496d82c105de0a2c040928b1339094ea839007035e07f61ad8375089205e408081070be222cc0be823e835f0d6c1ba8d2b200e05e406d81ae825b15542fb40cdaa0e033409683c5139d04b603681751dde24aa066c0cd025a231c4ed89cf116202bc2a88178825b01a4a8a89d0819b01b427a84bb089a494c28540a585d203e2036c06d04da094c4d7406d84a626bc00280a504a604b41c0889f136a41fc03489a9089226c44a68347059e1ac477b84c513565414036831f048e181c4d940a5800a094c0968381135e26d40fe80cd20fe01a44d989a91362029416786b102ba3bdca3485cf13550ade18e82b684db03341c04253800a094c0c182e5070204b44da80691362094c13642e5870204b44da80691362253416fc38f04a20b8435892b284a704b41c089b505be26cc12989b100d20f144d642df84a626c41c0812d136a0c3c4d58069135a494c68b4253800a04b41c089b505be25341a3825313660a74262946f1161094e16f894d07022274450825285bf0e040ba82e483fb0e042c58302825b07f416f812d13661bcc3ef838085bf00141c0894d03fa05ec0768059135e0b34855426da72624820fec38111f226b2096c38102ae1c0409689af028e1b6c2c595432502175417e412d8702141c39b812d05be4284a0089b0825b0e0438082d703fa26c409689ab056a19a488b41fda8020e0205dc69105d202ea040c4c7010213fc6c5869f051a138413685050ad6196c0fe4381800a2662075c005098e13fc77b817b084e03aa1acc5ab05d2068410040cd800a0c0c4d982e5136203341ef84f128fe26d2066c2e51362227c4d683592a0e03344a68347097e525407c4359860626cc4d6857113690c0e17289ad113e26c472d84f513560c0c34895270916230407c85e90d960d642dd89b4860700141ef84f1060626d2197c46b003e111c3294303869212cc1818d1685cb1b144d68017136109361a282cd065d029605289a9135a25341708f8f101a3a3412682e5136909364d68b211f1d02964d48381129a26ac36282e1084a26d412680a50c1626ba212c2e10ce612dc358937d10863a346f6838e8703253427f82e10702) (ReplayFast.packedGroup 6 0x24c2d580d700f2140427384e508ce3df42a480d501ee03cc189409380f20194322846709c6476c2a385490b6e01e4271837506ca01943228467085a12a48ed85490b9614cc04940d780ca119c32283770c4a08dc03c84e3085a12a48ed84e709ca3df42a481350626172c04984e106c5024e061870907990216032864508ce138c21683ad0a02151c1bb8f7d0206024c7f181f303ea0214109409388ce019432283770206151c04940858b5607d40f98d4b02ed01e623380650c8a151c1bb85490a2e128c7f7807900b6040c04985431fc616540f9821309c205da03cc00500ca19142338517094610b427584e91fde3eec2a38f7d275a0ddc2a4837506260c44884824f054e352c0b4808502f6035c027820b051620fc0fb80f90d0601e2042c00500ca1524233851709463fbc1538fbb1efa093c6a58169221219142a393ad06ee05d43d6805101f6013c145883f03ee1c643418a6680cb0214233865500ca138c0a780c523e23e320a7c0650a02139c272808502e2119c32a85c50aaa0a9c66a846720fe05240ba805102de0462032c00502e241fc1ae806508ce05c4042817502de014408c92a9046101962338085257a3df49d686550a2e128c0c7817302e217142eb80c5029e007c032910906120c2c93a811104ae487a032d07f08ce08d4032842f09d213ac0a4817504c9053e44b814e831f063c0c680c482e718742e2821082e3119c32a861d0b8a021495e8f7d275a05c40b9851709460dd4108c6a306fe225c2aa814e82e7140427384e502e2119c32a861d06e60d9435180f3058905c604292bd08ce19542e2852102e205cc1b2910906fa0a9c0fd811082e7139c272846720fe05cc6b3816b0a2212bc35c822f062105ce27384e31f8905c623386550a2e128c253817102e6459421741738a6a1484233842902ce174a0b8c00508ce145c2518fbb0a6a148404292bd1efa4eb403682c90caa187483f817b02e226741fc817309d6056421780d70202084411a830d1286012459442118a42171415381fba0f603120b9d275062644240884149800a0d7418940c594b207ec07c4085810a052406285f0810b175c23380850422007c2f585f11efa43dc0b98093046e195430e86a307f2095e002823501ea119c32a861d046e3df483f80fb06fa1d4412b815706220cfc16c4173842217c42338f7d21ee45c40428005007e01440b99023034207bc38a85e48423119c108829d031a00fc32a85c50c3a116c16985fe853b084414e85c5054a08d214ec4670ca908462aa82c48187172cb328877001200648b44085810a155416285f0810b05d42338f7d22e2175c83f90f700da0a740c6803f0caa171430e837f05a617fc10881470186277c4ee89cb19de0214243421188ce195430e860304210b4e0c6801f05a61bf4280864d06a508460c6837f08ce3df483f82111f76133c272841105e10a9e11282a5849e17fa14ec00508ce3df403785d720fe040c244822d046e08d430185c501ea093c2ff82110e36133c37686e5058214cc00880b529d22672127c01f0a0202ca108c99d00c600140c189a503af1abc33984fb03471bcc9379004830700144d341498212119c7be90f72a91044e28e851f0c5e119c7be81130aba011c1cb83a5099a34d407f92928227147428f862f08ce3df42ce859f0b4203e40a48113033a010c8c481c7042207420a4c4671efa052402190fa82930014179821281c70014071858b0305038e00f81290ada08fc071965d021e3c12071c005003e08ec11f81290ada0054197868d09e2075c2d582a50346136407181db05b615d40a484af1eaa215410283630c5a0d720ebc01f047615b400a81290d1a1a0407c824f03ae16441e641d781c6193c0eb857703b5093e002856d05d9064e00288988317140c3478352829f062c09cc3e700d903a6292818d0a6a1a840c940e789c613a419e40dd85d207e2061c069099e119c28b84e301861d4c81c854708b216a40818c4481871b6c03484671efa272c267851711ae03d4036956f018605d4497807708a257440a780dd02de0d9206ec467099e145c27191db1efa1224217861909521d4484a86048187001436d806908ce3df4267851709ce13947ff89df01ea030c3f2814e80c70b9407389bd00c6037483f86db13b9037618780e7137a018c4ea80dd1256115c07489570272118469a816f19c904e617280dd01d2255c04082f681d300146f340dd800a018c07389bd02ea11a406e84cd05fa49f206ec9d501ce26f4031806d08d2113c646406385ca018c4ea8907139d018e09d895701ce26f403180a781b61002042c1a101f1018e4e78063138e13cc172813b12ae18c407389bd119223140d289dd0692345c406880f102220646fc87b50fb21f046f78df10d6e432c26d86f70df2276c39f86030c263af403683850fee113420186690bae1504812880309c6516428c4063939e018c4ee88f905c9018e46382e50276255c042892b139e039c4de80810c3e06941d2881b08c6132406e80c709c6115468981391032018c3e08771014e03a2042c13b12ae039c4de80db034a277423589cf010a01b425d824f073e200440886b70941093e25d82e50692039c4de80db0866180c27a89f6810b0b9407389bd01b606944ee834908d6273c46383a51a5e4b942648085097e180c3b486ad269a)) (q (ReplayFast.packedGroup 6 0xefc64241a387d201b20cfc453087a26e2099c49d11da04ca0cbc4e50b8e14dc0cb419da74601b20a0c32502820bfa0c5c2a103690616079822482fb3df4832416fa242371c22e4165847e154407a41618d9608420a4c1d9065905061df835082770f9c247806c826311c4036412789f619cc16a8dc9024e1ac425b9599069a1e1c3c4858d0fc239143d584810da23f2c15f83890931044e140819e81f7030c0d080e881eb08fc98f823481e34af403640eb8cee08ca06bc3a500d9014606b80f5125e03ac028808f0d6e0d1416680f081eb03d448b834701d60144047806900c61ac4a8582cf0f6e1eec7898d510fc2248c0b18e6b018e34d403640f581d601a416f806281e3035c7e9892e81d7087406b40df899a01b2064c0af0bae22c43348d4506d21ab43dd87bd1ed21f8441b86030d9a18fc2c08437017b3a0c03640a9886e113c155408f80f224a2040c08106b6023a04dc2e900c5023e1ba807908e20ac43558853116902161198a8680f3023c4e68085003a01e47a889d5097a070427a80ed01362554040838f07620944170850d101a204474687e11c8a1ac47818e4726fa3f2c049c0930579026e04789cd010a007403c8f5113aa4ef40e040798382023c4e684f5003a021437d88bf067e0d6c4aa8165277a26ec031818b20da271431186211a2e12cc0ed880f1c6e01e42eb87b5219603e47a3806d089a3992049c53b0465023e04781c0812302bc45885511cfa06cc7c4408f803a021428094ed00da22c4334806913aa023c42187790fea47449288da3142603e4091806f138a4ffc2638f7d092603a46ae8444811f0074042850102ea25541a6806913aa1ac416a80af1162154437d88bf1aa23a340b09599057605344dd825109ae11a4310862303da29fc7be864d044a03a409a8240810f0d3435882d5098a3512042c08512aa06bc00e408593ae070404789d5010a4f0412340858382275c04789d505c204ec3588087138a021486b83b51d82210c037806d070623fc2379370810f04ec0ae8086811f007403489cd068e0dba043c4ff29da03aa042c01d00d2275435882d51a3643a433488b113ad01e626e84d51a31019656a88df01e22c32027c4fd034500fe027803f00ca01e40288109047d01e60768065007e013c03c8aab22b208fa03cc26100da03b4032803f009e021c098818680cb023c0368079274a019407a907f08ce024425184cf112e018c4ce858b012615fc0c1836d09fa19cc35780848123019403c804f007e08fc3d886190b16027c048842b0956023c036861d274a03d40c8907f08ce145c32b84e509ce15fc04d80fb06fa341c7db833f060a06742998063133a13040c1866506d9026e02784670cae019403c803f047e1ec430c83ad095618740c8907f02ea16d404d80b50acd026e008820b0242061411c94be812300fc0278467047e024428b84e320e10246027803f047e019483f846700f2187444b82051a0e0df407d86190a2e195c271842f02d605bc2578363117a08e40898248811f4e9401f804f08ce0e9426693952526011c11f4085870a3a4a032c03f009e082201fc06500a200fc04d808f08ce021427191db09fe1404272818d009e046411d86570ca6467c05180fb06fa18643fc81ab01be05ac3d6825901520aa425286b480cb00fc047808509fe1404027846701223c1411d811101ea028c06480648123021427184671e5e05d401f809b011e476c272818d009e08ec32b865302fa04442a782490c3210ac2678689082212bca65800b028100fe04284e308ce024421783ad007d024602d803f807e026c02784670b86024204dc08509fe41942718467074a133481c939507c600fc0f991bc811f021427f906509c6023c81c80ff2729023e04d810908ce026c02785c3011d026e04d88ed010a05d427384e520fe0522054c18d0a9e098c1bf409b91da011495480bd013602a2131c41103424782054c467010a138c21784a90956128c218861900a211d48ed84ff0a0213940c6804f2352195c2a7837f015216ac20883928153153c8f081f1034200443528274800b00140544257800a0b8a105c0050415093e002827c83cb00140f2422f800a5852116c00507bd084e0028804842300143414185800a06120fbc0052c5d063e002832282ff0014157417b800a28220bbc00523a505ce002956682e300149c84169800a41220b3c0051281053e002817e81ef00140bd40e9800a0bba06cc005133d035e002891e81ab00144a540c3800a0bca05ac00506b902160428093809e119c32b406583420192042c4671f763a14042809307ee02d402880c303e62d9408c40c38a9e16dc57b856f086502d6042809309d613a4742854f08ce3eec83f8175045a16dc0f9811111da0522049c4671f7210ba042ce850a9e119c7dd818d009e01e457b8429010a0364080823b0ff2098c2b2408580f218742a78005085206340bd81670bcd01e6233804f0ca501960028063002241fc05a8aeb1339013e002804f08ce0194322837702de2072027c093002a035c03c808500ca191423384e3085a0eb48ed850109ce151c7be93ad06ee15241bc83650bfe4424153804e8127035c03c808500ca191423384e3085a0eb48ed850109ce13942a38f7d275a0ddc2a480930b5603a406a81f106264424061804f8146013c12c40d580ca) (q (ReplayFast.packedGroup 6 0x2ae27a80aa84c301942ff41c580ca071212fc54f2c01096603285fc81a30194068425380ca17b200fc065003d091603285f484870ec41ca424187620e5a036c3eb00d908e61f1806c84670f94036422588c601b210fc3d700d908761ec806c84331194036421787a201b210ac5ad00d908362d4806c81130224036420b8b3601b2103c39100d908062cb806c83ff168c03641f987aa01b203fc07f00d907be264806c83db0ea403641b7874e01b20d9c4d100d906c6032839a83573e3c25f84ec830f0b340c341a9863e069a0c3c7591be105ee0328717075d05d65239223149505860ba805082a316bc036414580da11bc028411988da01b2060c6152b7902ce37886f30052019441540a180ca162a02fc61501810086032804d0ab6472c83280a10d1e409402f818b232606340108e531aba132402e8119079602cc6bd40a180be019407d400f80ca003a038c25f0441017e83280711aba017c885855b031a0194050407180be156c6ae9065031a01940388d690143166c007407180ca06848328d5d0992017cb21804d0ab6472c0c68071148a0d4c20c88171ad61bec00e908d033e323202fd0651aba1324026855b2396063402e806500be003c050812906a6007c37d8145034200740318ef101f105168328d5d099235a40ff80b31b3d02866ae855b20ca063402691cb0992017c34e80a082330194264818d1b060ffc149917682230464077c11100a1017e032868f00421baa02ec0ef0212017402f823e81df017c02e804100ca061a03ccb7f0559017e8b8928110c20f3c02080650bea472c8b8805d00be1a3c03c80a182f6318203cc68f01d1017e02f84c9092a005403285f50bda03a4a8086bc80bf13248bb8b9d045901761ee804100ca156c8328d5d23d6472c26480790bda017405081cf00be05ec347828680bf019400f8f7d00be331a059d501282902860288231031a062c0d08829262a05842f2405d80ca01e411282311aba4194020855b23960634044807f22160174a0a829301a214aa03ccd5d00f20224885812880f347ac8328f7d0801019603c806525520282032c06500f203bc2a480b3046e06ac2f481510b2a06a41bf83c7002219840db814503e20f220a8c0790166054424e41ab816604740a2890f00f102ce03c80b3208601b4084810d058506a62f4859504d105161628078816701e407780b30b2e166c2c9881e816706a40598144835301e407785490a6e065e0c6849c828b019445740ef80f203bc0868109028a410c92380470aa62f041d388a3099201940cb88ae828b03bc084810d01c30f9c03680e1028a06ac537414587760f0453640e187ce038403640ef814201e2070cc8514e20ef463e40b3808a1272050c06501660472046c37b1a0101e6032825480cf115406c405f80be0142032c0650a06127483280a1011a0514033806d06360eec070835080cf028424e850320ca019404680ef00ce138c2808103086e3f440cf865700f1051603280a1093a140c832808d01de042403340ef886e069c1f3806d01de23b40d981b0811b0194281849d20ca028440a808d00da04cc077c1a701c20ef415940e19592087c63f408d893a019c032850320ca028421b850109c603847558079033e42347e887f90119038624e806501c1019e03292a900cd0196281849d014214042718723028a0144954845100da01448328437023a243c03286552b1216b40778b291115019608e87f900c9051624e8723014214040a2811d121e038c03181a903da20540f783b283db047421b8244835312740a28151946e04720a2c49d0aaa140c83280a10a02138c02288ad028a06a40368437052e20541474145886e01e453f8431033d02860a280a1015a019a050c145015a1c8c0a880a1041a155440a811d11de0b1c487904b0766018a0a8c145015a140c832820c81430514056820d028a32340568c8302a2028408e4151828a32340568501023a29e4649890f077e01b42388400828b3c64258412389ee0ada08ac051011b040411d408188c201b2014c36d005227440a78401011a241c040408d86da23e44ef4029824601a403186b1098a00a41b68341059a4acca858f6f1a8a09443dd822d0cd239149ba817e80530db4091806900c64e1c1b6812300d2018c3588341059a234446687e11c8a1eac0469251042e2a1c0de8029022a09440dd838f12b203dc0f680ed028a275c73593c900f605443a7414588e63232091c36d13be46144eb803f00b205544df408d86da0b340a58fcb028a12e40318123139201a4adf89df011a46144eb41ed82ba053c1b681ed00c601a470d89de83db0b341a184c50d6250249dd93890f6e1eec74688ff1c8a3c4c95981bd150e0edc2b487cf230e1e8c7fd40f3893a03cc03340e3840e038c10081ed0802090c071869103f20fea103c20103da1a4424e888f00cd08060f68691003e080424e82190239080600f8201058907b6094801f093a080408e8219025217a42f7818d0d963cfc0f642018f8a549c5c541f989060cbc27881290d021a3410388ed079a1b74508864f021647ec06241edaa4e17bc2f4801f11861e940f6964d11d603120d6c1ad047d07ce11a8289062907b62a485910a661b2c17d41db84021f4407c41d98ade15ac21941b583f2094a0d9c3c107762a3410a8a60835f583c03641ab98f6) (ReplayFast.packedGroup 6 0xc7c0dc80c30afe234a093c30901aa0c3c06c8063014200a400d81bf04f23df4069834d133a2104093430f861e0362153c1b3054d0c3e00d8069031e060c0df80b31f790aa615b82a8861710ec0df430982c2036214ac18301aa0a5406c41c9839248540d14305993e069c3878c988257037c11c41198c6204aa00ec63102310046008801c80cf019c00e40b381660072039c63100e503b631880ec8287050c00e42198c620862175c63105d50c0e31891b8817b02f400e42a98552007213cc27900390bbe177801c81c7038c00e41658c62059207ac63101e904b6318812c834b069400e40b18c6202c20f2c63103c9016602c801c84cb099400e4147828e007204ac63101290bf63188c2684b318c412c401f803e0072050c0a100390bee31893b885e318c4a4b42cb8c625892161c63112690a763188c4284c718c46b240cd819a007212dc6312a5d095e31885f8849718c46c842438c624c6a11bc63126450896318930a843f18c498b421d8c62146a10ac631081907e6318924c83b718c448741c78c6236720e2c61f0039070e2d5801c82f718c431441778c62189a0bac5f1003904c65248b07077e2c2a095d06b05d6327208fc06d05b6295c0f681c6823315ac613411180ca06a401440e983660a7204ec6550039013627f839c804f19540e240258aa6153415f4021837e547c0c140098c1e06fa003c007001204640a281f9000a0444010855301ea011c9239203013a13fc49a402180120014003821d043e0464040870d004222c4175862b14ea324419d8bab1936486c14087928043001c00481450222094c2808081000a1c7401080f7046a055c08f4021808e480c04e8a2c80230d64008400984ee0022005c28d1eaa176c009916e801300140868007026200840838051043e087411f8237046a03147a9826305d6340c54b8be1165601345774007800a0024086823f229e012c2a98243000e008400583f3250208b412d85cc800f0014004810d047e453c2a9824308fa012c0128007020e043c318847703b603140e181cb039a157c5d78ad5192614fc7ca87950f2e1e643ba87671012162436280e904ba05d4b228027000604ac57c4009801209da088c00502ed013604b9644801f003c311817a801300140048177021a08fa004c03f0012007421b83830bae154c1cc82430096394c6c580630cd20442020c60d030500fe026801d001309e401f800502ee17c41cc80070012011c02080e5275d05de11f8209008e0b0a088c581210e59ea04dc09b01f101363188005009a154c11f8209008e027c9018020809b0e6402380f48043043411f855301e900162ad804d073205dc0888005004200a411681190102051400e85dd063a08367a681be83170c742ee417d8306092c0df417782fa04460028d6904ee0084014822d009a156c0c6838320ca0e640f780890316083410a86570caa01b416d82310bd6035c088862f02ee1aaa106c029003a069c18e82fb01b1062e21b813100a200740d3831d01b206fc25f91530bbe1f8c0ad413d844a0072002c02104ae00a41788005034203e40a78d712a0e060a002c2f1034203e4165827705e2053c01081a104ae00a40c6855b009a41941cc82f1041a00742ef813d2c86001483286970ab601341cc81ef0d761bac144838e827b06841068029003a177c0c6813d0e6e001664c8c61030a4c6c1448004827b00a400e85df05fa06344e986bb0316067c06b80db027a4ff20c5cc59190e0a240c5818508bd0bf600e82fb88a63232106c02901f207bc106813109e20bec4e981ab00de050c03689c1039210ec26942fb81f20bde6b8802885e3095c83284ff03161d5a12bd0650ab601341cc82f104ad0bce0a28f7c84af06840f780f904ae1dcc07c42f18342030a0d8c01503610b4e08c801c838b0e1c00e406780ce10fc1694143841a089414940d1805207140a140198032176c06842ef8a0202f2176c43d07e2100c41c87b5073e20cca13806c85cb037c15d401b807e0072006c01b001a480c11b42e389c613a41a541b58a3a15242aa921503690b6e0db806c824b0494327801c85b310e40df42d3807e06fa164c65700390b1e10a801c8587027c901419bacbe066a145c11b0516584a143c28700390afe19c82bd8ca2007215dc0d700a208ca15bc20d00390a76100829c817b046405e42b38472017403642af8ce61ac468d8fd91d82210c03783b5070623fc1cf8232854f007410682a6855b035c0288432817702ec07c42a9826204e20e0c131003906ee16e834120aa06ec76a81c0854f0894152c0d704710a760db8238852f0544149c1b301ae01b2147c06f0355070616680752711023e03692910465007600e808f0382541c03141c1803a070416f808e8117597c04540cb81ae10ba047c1c112aa023c06583472d023862076c0ed08f5022e076808a843303b423c40e581da039207bc0ed01ed014610c8050826304c402840898112014203fc07f00a10a1e235805084fb11a40284107820e0142086c10d00a10406080805084f311cc0284105820a0142087c10f00a1042e085805080fb01f402840db81b6014205bc0b700a102e605c80508213042402841038206014213ac4fd0fcd03ce03280f283d301940f441d583aa0c02134c15704f109961ba86aa81830d3c060415b89ea056a131c0650e2d)))) (q (q (ReplayFast.packedGroup 6 0x55c2a882530d021b2c00c827302da13bc20f914c84e7055c38083130622418421090088193018c358806305c24a9cae3884e81231404034806305aa1314064833f06ea02420d7c219000e035c0d7426981ae0aca0bfc0632a161eec722953900c6542c1a086b100ca131480c83d31ede19a4128817f04590466850822c801b0464006401d803a0032010c02100190836106800c801300240064041808200320bec17d001908a6114800c826f04dc006426585da0032039c073001903b6076800c805b00b4006421984320032068c0d1001900ce019800c8107020c006426385d60032038c07100190986181800c81930324006416582ca0032054c0a9001903d607a800c833f067c006425ba30a0032096c12d00190966139800c816302c400641e583ca003204ac0950019095e17e800c849f0964006424b85f60032123c5150019090e76c800c84830cac0064237981a0032117ce8100190896178800c843f0b2c006421d8586003210ac63d0019084e61a800c840b53ac00641f99f0a00320edd5570019072e14e800c838f550400641c584c600320e1c90d001907069f0800c837b4e6400641b99f5200320d6c25b001906ae12b800c834b092c0064197a88200320c3cf2700190616a17800c82f7090c00641799d1600320bbd369001905d611b800c82d708940064147843e00320a1c21d001904f68e4800c8267085400641279dda0032091cf9d001904760fc800c82073d6400640fba4020032079c1db001903ae810800c81cb394400640e39de2003206ec1c70019034e511800c819f182400640cd8b060032060c60d001902f62ef800c816b35f400640b3887a0032055c44f0019028631c800c813b18dc006409388a60032043c17b001901ae31d800c80cf18fc00640598b0a003202bc58100190116307800c807f190c006401ba8020032009c457001900460bb800d802600340c18011003605540df401b803600440098045007e04f406c800d104e018c0718212808b004c0338010807f004c008803f00ee09dc00d81bf045e105c7be899c807f004407b801304ee006c0df800d030602cc06f803f00c63eec117861505322c9c67f833f02d60f8402b8364807f004c008827705de00a400d81bf001a1e9c0c14013802209dc00d8011001a004c4e0843f019e00fc4e5804505a63232022c077082d00fe008801b001a004c4e080cf09fe02f483c87f30ee2398a009c0a10052051c27f8f7d017a004c088803e80270d24936801328fe091a009c6690d2e018c16a86af19e1003600680450022401c1c782b106b640440bc8449202e08140e280e50cfe004c90180eb251900360068010808b01149058010808b01a403180110036011402c9393129d016602280110036481c204843f2a162c9c3db8f6b05a50116008801b240e102406a8067037e2c9c19b82d2803f01ac7c64017808e09041cc85571b15004602c8011008a005c0c980b701720404283801f04d2053a00fc011002e042402c85070306007c06a8295231e0c2c226814300c5007e0088045002e060c35b805909ea064c05b80b90202141c0ab875d097e084c19f850d01c624dc406881100c63a343f08e4505aa42bc7818fcb1e92518c0de853b07720e8a00bc01709e2016428380e30022084a00bc01f00220164043809301de031c055806309ea12f4358850d101a20446a88e8d0fc2391404e80d505aa0e3c72380171e0502ae00f809301de004402c80c7100220346a887e917d606fc06d80d5013b0d340b14093810e004402c8437050e070408391d5101a1fa40df8beb11c2034c3018fe501a9021e04981c100b210dc8ea880d1bf20a1c00880870305024e00f801100b203bc0c1806309ea46948c7880d01aa37e406d8087818206fa030c33f0755007e022806102ea007c00880590a0e053c109835b04c901860438061020601bc00880590a0e053c40081a51022084c72280e31f96018a043c061021e01bc0088059037e20049f988e115ba180c2bf82bc80c301bc02c808900c2021c07c84f514b90186044807f008a08fc002810300220ab4153920901f2093c16880fb00c1021e008830b00b101160798133032e019400882c5030a155413085c5023a04340808045114e2e2c646809d22d20b6416340179a363f2c128809280230164008801700c5004602c850701c600a4043844d0a0e038c01484f7068206a40d5945b024601bc00880f8810f07040d982b7051e06a4154806d05b60014042c1ed0396031202cc127015609e40b08059035a006c04280691382034c7dd84e7019a0d1c05a8841056e0b2404e80dd06f218ba042c063024e02ac050802904f2058402c81ad05aa03341a3801b04f2061c4db80872b32034c33887891a5221043f08e450f563c0c0429250830f061c358928a835b0284014895b00d2033403182cf0d622544945818781be0aba079c0f3023903ae0ba81ac81bb07040d980e922e20b6a055c14f024e02aca8380e313a600a437982cd068a51fc6f894f9048e219418f87ab05ee531407c81b90342070c06e40ab824e018c16f812700c60b842be89d30d5e02ac1a48187048e4a044e186ef0fc239143d584a11a364a949288fcb298a0ee4075418786923dbca5d40ab93a6049c2be8063015600a473782470de60b841a2818729f20c8449f8f0900de) (q (ReplayFast.packedGroup 6 0x13f44078833006e090c052402f805213f4001802f00a2009a017c24f0bae06fc0f283f1071600ae3da800d9066019a001c1ad0b8a00bc09e824f000600a40bd85490a62172c2e385c9001a098400b80630cea19c40d281cd03ea07ac018866b0b7a00ec5d58a7500562fd201dc18900760664b10403b8f22011406788a9100d00ae02a802a801b1d6c01c800d034e00c418e807305d208b201cc0411939000e0d6802f015a171429885490afe005c0bd85d70052002c00a801309fa00fc419883b0f6a3884203838300061d6c01bc06302e630bc93680d88007000c64e403180a20aaa017c17b035a172c01881a50a9201cc00b824f001603d412f80050eee00e456a8c2b16b2320c04c80370f8e00ba01cc01504d900c60f88234804700548ce80d8803f037c00a8145011202140364017993e002e16086690016005c2bf854b0052018c36688450f6a375401d81f102ca02b4011801f0bae093c0a3814302f608ac151828d04c207bc22f8493070613f42054023802602f413a401f802e00ec0f8821b02ca02b433482c10afe00a400580630d9a213471088450a9602e400f826107323f7c84e856b122a00e4114843704e9007e00b803b03e205940568669058215fc00580630d9a211400f86a5045a0bcc01481a7063a036405e809304e9007e00b803b03e2059405c820b0412027c0fa80b10cd20b042bf800b00c61b344268e2105460a3400f80391931007e2a5814501be0f34345808f095607b401185a70241005e01e803b001600a40318043002e051c352822d01a2007c08580070062012c0924031805200c4028404b80164c6484e8086803f0afc0388603063a02f427e80d3011204e40f7838300da099406b81be802f010c01e80170aa203ec0868026802f010c01e810d007600f402182a1093a082405880b9016e0a3415182bf002e053c0a9802300fa03141138224802f0a8401d803d00860afc151801f002e0424070401f8112037c062801f00d900f601e8043808600a405e800b028e3262021c2a102c900f6056800b0cd20b040148063002602f413a88451e4a1314031403b8016030a01cc029279e092a005c00b05420ba436f86e1007203e499d8a588073002c34a86970d0a0a8417486df0db21b84ad581650076066c045810b0162009c074812f06fd002e36f8039049e15440b580fb28e2009c003822d00961f14005848d008600f2005c6d90dbe1b842e690671eaa12bc00580c5021603b410b404b8db200e412786df0aa203ec0138007045a00a40b5947102f604742eb86690096496483384e7034e0c741ab818300c20362025c165007215440b59471091a012401ed1bf038900e60148035817a3262018c0bd0119006e07681ae80070054020400181e62ebc127822b000201fc5658003021e290a001c24f000208ac03f8acb000e2b241df81df244e014c0838a9a8003093c07985cb00fe15fc0188003006a0c040708a6f007a154c90d81df000202d43ca87970e1a1ecc3b1807b07320c9c025801a806b000c29f80f3049e15fc0038035007200f629f9645041e48848fb827f04ce0a045278a6514ee046c6c24039849e000c0038097007a00e40838b06807b03cc2bf81cd03be296490b8a488073025c000857f049e000c0038039020e04c201cc24f244e041c524403588260c940a0835103ce083a001c1a701e6093c115800302ca1c342e5809500fe00d404b80a1007a1e4c01c403d81e609fc133805b01462c245a9803d0301028e0828b0c80b7016c0828aff02362bd202dc1d502362d4a01ac24f0a7e083c91081cd03ba09742848c60800714fc079824f0006025c911820f04ba07340ee85090571000e03f800306320414180400380fe172c04a80a10a7e000c0878b08800700c41278191020a028c6458281022648843c8800100061e0c02d803516a600f4011811b245a312a050cc7b020a2c1a03fc07f0142172c09380951905049e050824f045603cc04e84370afe004c077812715a22eac53a9645000259c2093c0f303f502860508c9880ff028421b812700fe09041fe87b1159d01fe009812701420eec1fe8acf04462ea421b82410afe0e0c09c807f011203e490481d2824f093c115829081fb035c095409580ba154c05a401b9c3e2eba00cc55302ea03ec15540158036005400c82e9059a318200cc1bb01f1005600a8029003609dc11682d7063a0dac3dc858d1baa40bc7178029045a0c7403482371396088438984ff012a19a40ac917e802b09dc00d806902224a0c00391dd002a006409a86d516b100668508276802b392c00d8277214209dc00d84cf003215fc00a80fd056a04a437286ff048a1b2a07ec01b022209dc941800723ba08b400c857f099e140407e81a300de0324334816f040626da07ed0f9036e1a4434686810361006e0bf801a8193037c0408268803700a413b801900c6015c06f83ed01ee1ac400d82e1019219cc28989ca819313149e9407589fe49b400385168033004c00c802900ea018c17084c501921ac409340c980c60324170870f0d9a432442740c98bba09da03ac2770032004c034816d007e0b3441a879b10761dbc01480c9031603e403a81e301fa06540568c931932152407a418b85d231820b6c029114a08da064c18b0459006613b85010e02032426790a12506005407b8255056a) (ReplayFast.packedGroup 6 0x323200bc0d9233a20343f484a90956003c0058183006606fc1ad8e2508563eda007c017029e003c014820d0016060c034806300020b5401480bd1996007e0bd81bf03ca002c0c1806900c6002412b8083028a331200bc0d5029e003c01480bd0002002c0c1806900c6005c26384ff05aa39a43c48e71029a08746654017829e003c01484fd0016060c0348063133a07dc0e080f70016060c03480630d62005c0378fd8802f0b9407883830cb1003e0c9800b030602bc12282530a0a1bec0af88b10a0201a403180d5026e06fc311800f0c9a26748a2822c8023036404984f500c630bc40887e10379003603680070345002e006800b037e017c06a815502c1002e00587370071002e0c987370c06072c005827d0102130c03b80eb00c6040c5ca886510ce03e472288370296048c16081e90051002e3018011003e018c00b810310ce20dc07281770015007e39b81cb250600a407d80bd19f5005e35786c5005202f40278f7d02e5004639b8437002602ac0f2816101ae005c94180c900c61abc00f83f5004210cc0ec80108043035439b80c7031e058c69181f8803f02ac00984370152032c2b5810101ba2ae411d40178156037c0f28437005202f400b80630a2e3df4271899d0152180c0eb4017886e3df401486f3017a00044ce8117045a007c34a8016803f07940558193003e08040a881ab0156004c21b852d07ea02a406580fb0492045200fc1e5015610dc01d905b0525005e055843703fe00ec832820700f1003606c8093097e143c4068df90205002e2bf80c88007000c6308063059e03640b480630126000c27e80bd185e204c41b800b00ce0034a4780d4801b180c808826301b60614156400b812613f46178813106e005409180d503fa0102001c70d00030004005830500510006014800b0bae093c00b80030002155411880f3025a03ec2e3801f086e0034010802700460a7c016822c804f00041278003002e00a40318675045a068407180f8804700143bb84fd00460684116831d1b96272c034874b13860cfca25402381f2008c144823d045a073c18e832502920bfa011c023045a0c7419982710661008e16081f3061a05340ab833f1d362542010c0050cfa08b414f8b28801b00042aa824f000a005c014800b004200344ce934716510086000812d0b8e093c00280f30aaa0634001816b00160084024829f20364c941b0402181f6125c3bb84a503de018c08e80570082340a00fc0010aaa03ec0018026800300040018c92801b05cc4ce82e90cfa08b2000c00d0006005c014800100c619cc0668057003e00a40d38baf0f96320a00fc603049e001c0134001803e08b4006809d0006093c17480f900b206cc000800726760782000c0f900b206cc0bd80290392000400a903d01b201a401080810549000604e8001005608d200fc01702d600a4005867d0cea018c00f8553006200bc011827a805f00a4005802e8063007c2a98029002e19f4005803e803f00a400b867500c619f4006809d02d6002c05a85cb003e008c13d802f863a2674265802f0eed008e140828505ce4c94199401f802e05ac1278007003e0ca4141826b166e4c945da401f85020c02006c003002e05ec12785d70052002c006822b01ea154c00f822d004600c400086e3190900c600a8013008600c40b982e901f209dc02c81e1099e0722011c00b005205ec00b8003001a093c11580f50a72154c00f822d0bae10dc01e80430046204c41b8122804713f400a8437006e0ba407c802300b201a40408020808713f400a806b1076388401b802300d2060c35b81c6807b007c127822b00022b346488ba7043e488c585401f8bae19f400f8437007a0004035883110761fa47108043063a0bfa021c437133a49b406c91d722a6014424d8f67037d007e33e824f0456007c01fc001007b0054018899c803f007c1408aad17ae0ff45e9401f86be04ec1aa828b04de0cd2006c029001a007c016c31d034d007e11a800d003e00a400b867500c619f4001816b0016267406c84cb012600b424b802f89224c9422f402d849e001c2a980fb005a0a045ec401f8052005c33a80630cfa093c0058069003e26740be926d008e001c8a78018803f00a400b867500c6133c33e824f0bae002c18e807500d213f46e589ca801b08d4001822d001a007c01780e1002a0422017c0150219007e00f824f000e154c07d8c88803f08d4127822d001a005405b80b9000605ec21b802f0aa6491c8a7801901f607bc0cf801f2cc2047c07c402f886e02ac00dc015021204e2006c003002e093c2eb80290016003407d8553003600bc21b803b8156024c0f280fd01b100be27e802f00c605cc01b880f10261ed441b838b00d6065c1f880cd03de06fc07c8089057500be11a82e901f2487c015c0c50216078200dc00d01f6154c11a80ad0bae002c009803b0056004c01484fd0006005c127800b07160fc40df80d7003606cc11c808104ed006e014803102e5003601484fd046a02b40018017049e175c005802f002600ec00687b5080e0e2c1c183ef07e206fc06b82ab086a020407f801b034607bc0b9400d8026003201dc01300761ed4419806b032e016404d403b8026084c203899d070600c69368276805f08d40568017049e175c014800b017200bc8a780310f6a084c4ce926d01b2130c12340318156))) (q (ReplayFast.packedGroup 5 0xa4077805d0535001600780db000a0964646400f82ba053c002c001005214040ce800381563232000c009002a000c002800104fa3232000c70d017a000c0008c9902f6095c64e826300d2004463040058012000c00781a90e1a10dc05580b301be000401a817b02d6001400c894f04ae0d1c117831d045a004c01280f5079a011c0809247009a04fc10e830713e9004e00480130e1a000462b801707190066009870d006a02ac21b80191905004e1c18005006a1c3400180ab0002037c00982bb021202240da80f480270e0c01a80ab016610dc0098017800a1c3400180ab0002037c21b8089046607b4872401380120e0c3868001000603e400982dd13824a6403481a50035001600480350e1a000c0008437035204f42aa812d01f61724054800507fa4a6418b801715a1001600481a9000a1c34000800306a2315c6408017863a098c116806903420842009c0090e1a000400180df09fa02f43798df10182218c4338dd5106e1c4410a86690afe03340958f6500c5000e001870d002e1aeca5a80010e1a004c01a40178012003c1b34013976e03ea007c009017a1c34000800f059a332a007c009001a002c0b088b700061c340008bb702f603ec3ad89d3016a172c2e38157062a0944126400d802a0022005c2f5001300340058183001201a4031800f01d60582006c009001e002c0c180df001a00a40578fff0bae05840408179037d0036004800b030601a4007870d00020034040816100263164008c2d500c50036004800b030601a403182d503ca1c3400080bd041a051400f8cc2801303640498017002200340148009003a5292004c011037e036400488e0803b02f40df80d9101e1ed40ad8383102620dc00181b3003a08e40d18219021d00762bf800903b5003606c800f001a007403184bd012613d461788110fc2061c07c8e45101e1ed400581830df6019400881bf1a363e94334834b0a0626740b8847f045a10140d080ad047d00760059515030500360328011037e005c06c800b0306064c2eb824504a61414010806320da002400e817911c206cc372800d0dda1a4404485088043175c00880d9012613d46178813106e0024033401181b2024c27a80230c06009c0318c2f102620dc00885d700cd00460c9800b0306008c3108623004e018c06c84bd000600a404984f5185e20443f0802b0042005c171842f04ee0044028402b8cd21934845822c804f002c0c180230c06003c06c84bf004e3d441238028804f002c1ad818280470084007800b1fca060a010c0a7001d005e1cf80d9233a20343f48017037e002482e4017802e0364049800f0016060c06d8fe50846) (q (ReplayFast.packedGroup 3 0xc00c800900c64a0c034800711ae27048ee89cb00220e1411680130175002600180090029000e00680030015002600580090001005e005800d02c100560dc89c08017002c00b801513a5005e00b82f918f100660328000800709f400140098122002200bc3410011005612d8008800300040144013817e0022008c5e30011003e63b8008800b4a9c00440038012005400180090002001406583f7001e598400882970052039c088823108320fd400981670cc204ca009c00100120014065800f0052039c088822b09d613a418a40118012000401480050196039c088800f04620fdcb3082ad01f2487c0e8400f8002) (ReplayFast.packedGroup 2 0xc000800b000a3ffa001c003001600340a240058006037c00540038006005c004800700ae1abc00288430fc2070c9c6894e800f000c00b8009000e003c4a740078032000c000800b00c64a0c00391dd002626dc008811880270814004c0010016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36834 : (runProg 6 (evenMask 217) (s36834,get4 s36834 0) p36834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h24 h27 h38 h64 h76 h78 h87 h88 h93 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s36834 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1041 u88 88),Z5380,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u38 Z1962 38),Z7527,(R u38 Z1962 38),(R u38 Z1962 38)⟩,(R Z2786 u102 102)⟩,⟨⟨Z177,(R (R Z4125 u14 14) u78 78),Z177,Z177⟩,⟨Z1325,Z6851,Z1325,Z1325⟩,⟨(R Z2176 u41 41),(R (R Z7670 u24 24) u88 88),(R Z2176 u41 41),(R Z2176 u41 41)⟩,Z2973⟩,⟨⟨(R u80 Z381 80),Z4600,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1500 93),(R (R Z7108 u24 24) u88 88),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2358 109),(R (R Z7845 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5099 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7291 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2645,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,Z5619,Z1126,Z1126⟩,⟨Z2026,(R (R Z7571 u24 24) u88 88),Z2026,Z2026⟩,Z2827⟩,⟨⟨(R u65 Z227 65),(R (R Z4155 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,(R (R Z6916 u64 64) u128 128),Z1348,Z1348⟩,⟨(R (R u43 (R (R Z2225 u11 11) u41 41) 43) u47 47),Z7688,(R (R u43 (R (R Z2225 u11 11) u41 41) 43) u47 47),(R (R u43 (R (R Z2225 u11 11) u41 41) 43) u47 47)⟩,Z2993⟩,⟨⟨(R Z455 u105 105),(R (R Z4759 u14 14) u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1537,Z7159,Z1537,Z1537⟩,(R u113 Z2508 113),Z3193⟩,⟨⟨Z920,(R (R Z5153 u14 14) u78 78),Z920,Z920⟩,⟨(R u43 Z1789 43),(R (R Z7425 u24 24) u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2667,Z3553⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1159 23),Z6716,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2054,(R (R Z7629 u64 64) u128 128),Z2054,Z2054⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4175 u14 14) u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1413,(R (R Z6971 u24 24) u88 88),Z1413,Z1413⟩,⟨(R u43 Z2250 43),(R (R Z7753 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4872,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z7216,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,(R u49 Z2527 49),(R Z3237 u47 47)⟩,⟨⟨Z972,(R (R Z5177 u14 14) u78 78),Z972,Z972⟩,⟨Z1856,Z7451,Z1856,Z1856⟩,(R u49 Z2694 49),Z3619⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1309,Z6811,Z1309,Z1309⟩,⟨Z2080,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z2080,Z2080⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z347 u87 87),Z4240,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u12 Z1432 12),(R (R Z7000 u64 64) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z7798,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3094⟩,⟨⟨(R (R (R Z747 u11 11) u16 16) u47 47),(R (R Z5078 u14 14) u78 78),(R (R (R Z747 u11 11) u16 16) u47 47),(R (R (R Z747 u11 11) u16 16) u47 47)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (R Z7247 u64 64) u128 128),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u49 Z2576 49),Z3352⟩,⟨⟨Z1009,Z5201,Z1009,Z1009⟩,⟨Z1883,(R (R Z7487 u64 64) u128 128),Z1883,Z1883⟩,Z2749,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u87 87),Z5440,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u38 Z1967 38),(R (R Z7538 u64 64) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,(R u23 Z2794 23)⟩,⟨⟨Z186,(R (R Z4129 u14 14) u78 78),Z186,Z186⟩,⟨Z1335,Z6858,Z1335,Z1335⟩,⟨Z2197,(R (R Z7675 u24 24) u88 88),Z2197,Z2197⟩,Z2979⟩,⟨⟨(R u80 Z390 80),Z4674,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1506 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R (R Z2456 u47 47) u64 64),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5118 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u38 Z1748 38),Z7401,(R u38 Z1748 38),(R u38 Z1748 38)⟩,Z2650,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3800,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1130,Z5652,Z1130,Z1130⟩,⟨Z2038,(R (R Z7576 u24 24) u88 88),Z2038,Z2038⟩,(R Z2836 u87 87)⟩,⟨⟨(R u65 Z239 65),(R (R Z4163 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,Z6936,Z1353,Z1353⟩,⟨(R u107 Z2238 107),Z7703,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2997⟩,⟨⟨(R u12 Z475 12),(R (R Z4764 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1546 93),(R (R Z7169 u64 64) u128 128),(R u93 Z1546 93),(R u93 Z1546 93)⟩,(R u113 Z2512 113),Z3204⟩,⟨⟨Z924,(R (R Z5158 u14 14) u78 78),Z924,Z924⟩,⟨(R u107 Z1819 107),(R (R Z7430 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2671,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1164 23),(R (R Z6736 u24 24) u88 88),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2058,(R (R Z7635 u24 24) u88 88),Z2058,Z2058⟩,Z2872⟩,⟨⟨Z305,(R (R Z4179 u14 14) u78 78),Z305,Z305⟩,⟨(R u27 Z1417 27),(R (R Z6975 u24 24) u88 88),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2270 107),(R (R Z7762 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3067⟩,⟨⟨(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R Z5060 u14 14) u78 78),(R (R u12 (R Z588 u11 11) 12) u16 16),(R (R u12 (R Z588 u11 11) 12) u16 16)⟩,⟨(R u23 Z1581 23),(R (R Z7226 u64 64) u128 128),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2549 113),(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z986 u91 91),(R (R Z5181 u14 14) u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1863,Z7456,Z1863,Z1863⟩,(R u113 Z2713 113),Z3637⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1313,(R (R Z6820 u24 24) u88 88),Z1313,Z1313⟩,⟨Z2084,(R (R Z7655 u24 24) u88 88),Z2084,Z2084⟩,Z2946⟩,⟨⟨(R Z351 u87 87),Z4262,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1454,(R (R Z7021 u64 64) u128 128),Z1454,Z1454⟩,⟨(R u109 Z2325 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u80 Z753 80),(R (R Z5083 u14 14) u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z7255,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u49 Z2591 49),Z3392⟩,⟨⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z1887,(R (R Z7503 u24 24) u88 88),Z1887,Z1887⟩,Z2762,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,Z5476,Z1102,Z1102⟩,⟨Z2003,Z7547,Z2003,Z2003⟩,(R u23 Z2802 23)⟩,⟨⟨(R Z191 u76 76),(R (R Z4137 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1340,(R (R Z6873 u64 64) u128 128),Z1340,Z1340⟩,⟨(R Z2202 u105 105),(R (R Z7679 u24 24) u88 88),(R Z2202 u105 105),(R Z2202 u105 105)⟩,Z2985⟩,⟨⟨(R Z402 u88 88),Z4716,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1515 93),Z7129,(R u93 Z1515 93),(R u93 Z1515 93)⟩,(R u80 Z2474 80),(R Z3179 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5123 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1773,(R (R Z7410 u64 64) u128 128),Z1773,Z1773⟩,Z2659,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z5786,Z1140,Z1140⟩,⟨(R Z2046 u111 111),(R (R Z7587 u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2840⟩,⟨⟨(R u38 Z263 38),(R (R Z4167 u14 14) u78 78),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1358,Z6944,Z1358,Z1358⟩,⟨Z2242,(R (R Z7729 u64 64) u128 128),Z2242,Z2242⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4781,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1552 93),Z7192,(R u93 Z1552 93),(R u93 Z1552 93)⟩,(R u113 Z2517 113),(R Z3208 u128 128)⟩,⟨⟨Z931,(R (R Z5162 u14 14) u78 78),Z931,Z931⟩,⟨Z1837,Z7434,Z1837,Z1837⟩,Z2675,Z3601⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨Z1254,Z6759,Z1254,Z1254⟩,⟨(R u38 Z2062 38),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u23 Z317 23),(R (R Z4183 u14 14) u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u27 (R u12 Z1421 12) 27),(R (R Z6979 u24 24) u88 88),(R u27 (R u12 Z1421 12) 27),(R u27 (R u12 Z1421 12) 27)⟩,⟨(R u107 Z2276 107),Z7776,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3076⟩,⟨⟨(R u45 Z633 45),(R (R Z5067 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u27 Z1591 27),(R (R Z7230 u24 24) u88 88),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2553 113),Z3321⟩,⟨⟨Z992,(R (R Z5185 u14 14) u78 78),Z992,Z992⟩,⟨Z1870,(R (R Z7467 u64 64) u128 128),Z1870,Z1870⟩,(R u113 Z2720 113),Z3649⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3988,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1317,(R (R Z6824 u24 24) u88 88),Z1317,Z1317⟩,⟨Z2094,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2094,Z2094⟩,Z2957⟩,⟨⟨Z357,Z4448,Z357,Z357⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R Z7036 u64 64) u128 128),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨Z2329,(R (R Z7829 u64 64) u128 128),Z2329,Z2329⟩,Z3105⟩,⟨⟨(R Z776 u111 111),(R (R Z5087 u14 14) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u80 Z1657 80),Z7260,(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u113 Z2605 113),Z3399⟩,⟨⟨Z1030,Z5307,Z1030,Z1030⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z7507 u24 24) u88 88),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2773,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1112,Z5612,Z1112,Z1112⟩,⟨(R Z2020 u47 47),(R (R Z7567 u24 24) u88 88),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2816⟩,⟨⟨(R u1 Z200 1),(R (R Z4150 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1344,(R (R Z6883 u64 64) u128 128),Z1344,Z1344⟩,⟨(R Z2206 u105 105),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z2989⟩,⟨⟨(R u65 Z437 65),(R (R Z4752 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1519,Z7149,Z1519,Z1519⟩,(R u49 Z2490 49),Z3183⟩,⟨⟨Z905,(R (R Z5148 u14 14) u78 78),Z905,Z905⟩,⟨(R Z1780 u102 102),Z7419,(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2663,Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),Z5838,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u38 Z2050 38),Z7601,(R u38 Z2050 38),(R u38 Z2050 38)⟩,Z2852⟩,⟨⟨Z285,(R (R Z4171 u14 14) u78 78),Z285,Z285⟩,⟨(R u27 (R Z1381 u11 11) 27),(R (R Z6959 u24 24) u88 88),(R u27 (R Z1381 u11 11) 27),(R u27 (R Z1381 u11 11) 27)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z7740 u64 64) u128 128),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z510 u78 78),Z4835,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1560,Z7197,Z1560,Z1560⟩,Z2522,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z936,(R (R Z5173 u14 14) u78 78),Z936,Z936⟩,⟨Z1847,(R (R Z7443 u64 64) u128 128),Z1847,Z1847⟩,Z2679,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1299 93),(R (R Z6794 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2066,(R (R Z7646 u24 24) u88 88),Z2066,Z2066⟩,Z2893⟩,⟨⟨Z333,(R (R Z4187 u14 14) u78 78),Z333,Z333⟩,⟨Z1426,Z6990,Z1426,Z1426⟩,⟨(R u45 Z2301 45),(R (R Z7790 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3082⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5071 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1608,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z1608,Z1608⟩,(R u113 Z2557 113),Z3326⟩,⟨⟨Z999,(R (R Z5189 u14 14) u78 78),Z999,Z999⟩,⟨Z1876,Z7476,Z1876,Z1876⟩,Z2736,Z3654⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4044,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1321,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1321,Z1321⟩,⟨(R Z2099 u102 102),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z2962⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4466,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),(R (R Z7052 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7836 u64 64) u128 128),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u80 Z823 80),(R (R Z5095 u14 14) u78 78),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7272,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2616 113),Z3432⟩,⟨⟨(R Z1037 u88 88),Z5347,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1939 u102 102),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2782,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1042,Z5381,Z1042,Z1042⟩,⟨(R u38 Z1964 38),(R (R Z7530 u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,Z2787⟩,⟨⟨Z179,(R (R Z4126 u14 14) u78 78),Z179,Z179⟩,⟨Z1326,(R (R Z6855 u64 64) u128 128),Z1326,Z1326⟩,⟨(R Z2177 u41 41),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z2975⟩,⟨⟨(R u80 Z384 80),Z4602,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1501 93),(R (R Z7109 u24 24) u88 88),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2361 109),(R (R Z7847 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R Z5100 u14 14) u78 78),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1731,(R (R Z7292 u64 64) u128 128),Z1731,Z1731⟩,Z2646,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3793,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,Z5622,Z1127,Z1127⟩,⟨Z2028,(R (R Z7572 u24 24) u88 88),Z2028,Z2028⟩,Z2830⟩,⟨⟨(R u65 Z232 65),(R (R Z4156 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1349,Z6933,Z1349,Z1349⟩,⟨(R u107 Z2228 107),Z7695,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2994⟩,⟨⟨Z459,(R (R Z4761 u14 14) u78 78),Z459,Z459⟩,⟨(R (R Z1540 u14 14) u29 29),Z7160,(R (R Z1540 u14 14) u29 29),(R (R Z1540 u14 14) u29 29)⟩,(R u113 Z2509 113),Z3201⟩,⟨⟨Z921,(R (R Z5154 u14 14) u78 78),Z921,Z921⟩,⟨Z1807,(R (R Z7426 u24 24) u88 88),Z1807,Z1807⟩,Z2668,Z3555⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1160 23),(R (R Z6719 u24 24) u88 88),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2055,(R (R Z7632 u64 64) u128 128),Z2055,Z2055⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4176 u14 14) u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u27 Z1414 27),(R (R Z6972 u24 24) u88 88),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7755,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u12 Z579 12),Z4885,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u27 Z1578 27),Z7217,(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u49 Z2530 49),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z5178 u14 14) u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1858,(R (R Z7452 u64 64) u128 128),Z1858,Z1858⟩,Z2705,Z3620⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1310,(R (R Z6817 u64 64) u128 128),Z1310,Z1310⟩,⟨Z2081,(R (R Z7652 u24 24) u88 88),Z2081,Z2081⟩,(R u113 Z2934 113)⟩,⟨⟨Z348,Z4246,Z348,Z348⟩,⟨(R u12 Z1433 12),Z7005,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2315 109),Z7803,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3098⟩,⟨⟨(R (R (R Z749 u11 11) u16 16) u47 47),(R (R Z5079 u14 14) u78 78),(R (R (R Z749 u11 11) u16 16) u47 47),(R (R (R Z749 u11 11) u16 16) u47 47)⟩,⟨(R (R Z1647 u24 24) u64 64),Z7248,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,(R u49 Z2578 49),Z3357⟩,⟨⟨(R Z1015 u24 24),Z5203,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1884,(R (R Z7488 u64 64) u128 128),Z1884,Z1884⟩,(R u38 Z2750 38),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5441,Z1095,Z1095⟩,⟨(R u38 Z1968 38),Z7539,(R u38 Z1968 38),(R u38 Z1968 38)⟩,Z2795⟩,⟨⟨(R Z188 u76 76),(R (R Z4130 u14 14) u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1336,Z6863,Z1336,Z1336⟩,⟨Z2198,(R (R Z7676 u24 24) u88 88),Z2198,Z2198⟩,Z2982⟩,⟨⟨Z392,Z4688,Z392,Z392⟩,⟨(R u93 Z1507 93),(R (R Z7113 u24 24) u88 88),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R (R Z2457 u16 16) u47 47),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5120 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z7406,Z1755,Z1755⟩,Z2651,Z3464⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3801,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z5756,Z1131,Z1131⟩,⟨Z2041,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z2041,Z2041⟩,(R Z2837 u87 87)⟩,⟨⟨Z244,(R (R Z4164 u14 14) u78 78),Z244,Z244⟩,⟨Z1354,Z6937,Z1354,Z1354⟩,⟨(R u107 Z2239 107),(R (R Z7704 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2998⟩,⟨⟨(R Z484 u14 14),(R (R Z4765 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u93 Z1547 93),(R (R Z7171 u64 64) u128 128),(R u93 Z1547 93),(R u93 Z1547 93)⟩,(R u113 Z2513 113),(R Z3205 u128 128)⟩,⟨⟨Z926,(R (R Z5159 u14 14) u78 78),Z926,Z926⟩,⟨(R u107 Z1827 107),(R (R Z7431 u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2672,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1167 23),(R (R Z6747 u64 64) u128 128),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2059,(R (R Z7637 u24 24) u88 88),Z2059,Z2059⟩,Z2878⟩,⟨⟨(R u23 Z308 23),(R (R Z4180 u14 14) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u27 Z1418 27),(R (R Z6976 u24 24) u88 88),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2271 107),(R (R Z7765 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R Z5063 u14 14) u78 78),(R (R u12 (R Z590 u11 11) 12) u16 16),(R (R u12 (R Z590 u11 11) 12) u16 16)⟩,⟨Z1582,(R (R Z7227 u24 24) u88 88),Z1582,Z1582⟩,(R u113 Z2550 113),(R Z3263 u111 111)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z5182 u14 14) u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1864,Z7457,Z1864,Z1864⟩,(R u113 Z2714 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1314,(R (R Z6821 u24 24) u88 88),Z1314,Z1314⟩,⟨Z2085,(R (R Z7656 u24 24) u88 88),Z2085,Z2085⟩,Z2947⟩,⟨⟨(R Z352 u87 87),Z4280,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1457,(R (R Z7026 u64 64) u128 128),Z1457,Z1457⟩,⟨(R u109 Z2326 109),Z7820,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3102⟩,⟨⟨(R u80 Z755 80),(R (R Z5084 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z7256 u64 64) u128 128),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u113 Z2602 113),Z3394⟩,⟨⟨Z1024,Z5218,Z1024,Z1024⟩,⟨Z1888,(R (R Z7504 u24 24) u88 88),Z1888,Z1888⟩,Z2764,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z5489,Z1103,Z1103⟩,⟨Z2015,(R (R Z7556 u64 64) u128 128),Z2015,Z2015⟩,(R u23 Z2805 23)⟩,⟨⟨(R Z192 u76 76),(R (R Z4138 u14 14) u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1341,Z6875,Z1341,Z1341⟩,⟨(R Z2203 u105 105),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R Z2203 u105 105),(R Z2203 u105 105)⟩,Z2986⟩,⟨⟨(R u1 Z411 1),Z4720,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u93 Z1516 93),Z7131,(R u93 Z1516 93),(R u93 Z1516 93)⟩,(R u80 Z2476 80),(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5124 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1777,(R (R Z7411 u24 24) u88 88),Z1777,Z1777⟩,Z2660,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,Z5797,Z1141,Z1141⟩,⟨(R Z2047 u111 111),Z7593,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2841⟩,⟨⟨(R u38 Z266 38),(R (R Z4168 u14 14) u78 78),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1359,(R (R Z6947 u24 24) u88 88),Z1359,Z1359⟩,⟨(R u43 Z2243 43),(R (R Z7731 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4789,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1554 93),Z7193,(R u93 Z1554 93),(R u93 Z1554 93)⟩,(R u113 Z2518 113),Z3209⟩,⟨⟨Z932,(R (R Z5163 u14 14) u78 78),Z932,Z932⟩,⟨Z1840,Z7435,Z1840,Z1840⟩,Z2676,Z3602⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1279 u29 29),(R (R Z6763 u64 64) u128 128),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u38 Z2063 38),(R (R Z7643 u24 24) u88 88),(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u23 Z320 23),(R (R Z4184 u14 14) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u27 Z1422 27),(R (R Z6980 u24 24) u88 88),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R Z2294 u76 76),Z7777,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u109 Z657 109),(R (R Z5068 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1592 23),(R (R Z7232 u24 24) u88 88),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2554 113),Z3323⟩,⟨⟨Z993,(R (R Z5186 u14 14) u78 78),Z993,Z993⟩,⟨Z1873,Z7469,Z1873,Z1873⟩,(R u113 Z2725 113),Z3651⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4000,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1318,(R (R Z6825 u24 24) u88 88),Z1318,Z1318⟩,⟨Z2095,(R (R Z7662 u24 24) u88 88),Z2095,Z2095⟩,Z2958⟩,⟨⟨Z360,Z4450,Z360,Z360⟩,⟨(R (R Z1464 u76 76) u91 91),Z7038,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 Z2330 45),(R (R Z7831 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u80 Z811 80),(R (R Z5089 u14 14) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u80 Z1663 80),Z7263,(R u80 Z1663 80),(R u80 Z1663 80)⟩,(R u113 Z2612 113),Z3412⟩,⟨⟨Z1031,Z5311,Z1031,Z1031⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R Z7508 u24 24) u88 88),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,Z2775,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1113,Z5614,Z1113,Z1113⟩,⟨(R Z2021 u47 47),(R (R Z7568 u24 24) u88 88),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2818⟩,⟨⟨(R u65 Z221 65),(R (R Z4152 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1345,(R (R Z6889 u24 24) u88 88),Z1345,Z1345⟩,⟨(R u43 Z2212 43),(R (R Z7685 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2990⟩,⟨⟨(R u65 Z440 65),(R (R Z4753 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1530,Z7150,Z1530,Z1530⟩,(R u49 Z2505 49),(R Z3184 u64 64)⟩,⟨⟨Z906,(R (R Z5150 u14 14) u78 78),Z906,Z906⟩,⟨Z1781,(R (R Z7422 u64 64) u128 128),Z1781,Z1781⟩,Z2664,Z3510⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z5843,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u38 Z2051 38),(R (R Z7604 u64 64) u128 128),(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z294 u78 78),(R (R Z4172 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u27 (R Z1383 u11 11) 27),Z6961,(R u27 (R Z1383 u11 11) 27),(R u27 (R Z1383 u11 11) 27)⟩,⟨(R u43 Z2247 43),Z7741,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4837,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1563,Z7200,Z1563,Z1563⟩,(R u49 Z2524 49),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R Z5174 u14 14) u78 78),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1849,Z7444,Z1849,Z1849⟩,Z2680,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1304 u91 91),Z6796,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2067,(R (R Z7647 u24 24) u88 88),Z2067,Z2067⟩,(R u49 Z2902 49)⟩,⟨⟨Z335,(R (R Z4188 u14 14) u78 78),Z335,Z335⟩,⟨(R u12 Z1429 12),(R (R Z6991 u64 64) u128 128),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2309 45),(R (R Z7793 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3087⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5072 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1614 93),Z7238,(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2558 113),Z3327⟩,⟨⟨Z1003,(R (R Z5190 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1877,(R (R Z7478 u64 64) u128 128),Z1877,Z1877⟩,(R u38 Z2742 38),Z3656⟩⟩,⟨⟨⟨Z164,(R (R Z4121 u14 14) u78 78),Z164,Z164⟩,⟨Z1322,(R (R Z6847 u64 64) u128 128),Z1322,Z1322⟩,⟨(R Z2101 u102 102),(R (R Z7667 u24 24) u88 88),(R Z2101 u102 102),(R Z2101 u102 102)⟩,Z2964⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4576,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R (R Z7070 u24 24) u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),(R (R Z7839 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R Z5096 u14 14) u78 78),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7277 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2617 113),Z3433⟩,⟨⟨(R Z1038 u88 88),Z5373,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u38 Z1955 38),(R (R Z7521 u64 64) u128 128),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R Z2783 u102 102),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z5436,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1965 38),Z7532,(R u38 Z1965 38),(R u38 Z1965 38)⟩,Z2789⟩,⟨⟨Z180,(R (R Z4127 u14 14) u78 78),Z180,Z180⟩,⟨Z1327,Z6856,Z1327,Z1327⟩,⟨(R Z2178 u41 41),(R (R Z7673 u24 24) u88 88),(R Z2178 u41 41),(R Z2178 u41 41)⟩,Z2976⟩,⟨⟨Z386,Z4616,Z386,Z386⟩,⟨(R u93 Z1503 93),(R (R Z7110 u24 24) u88 88),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7852 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5101 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u38 Z1742 38),Z7398,(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2647,Z3460⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z1128,Z5637,Z1128,Z1128⟩,⟨Z2032,(R (R Z7573 u24 24) u88 88),Z2032,Z2032⟩,Z2834⟩,⟨⟨(R u65 Z233 65),(R (R Z4161 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1350,(R (R Z6934 u24 24) u88 88),Z1350,Z1350⟩,⟨(R u107 Z2229 107),(R (R Z7696 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2995⟩,⟨⟨(R u12 Z463 12),(R (R Z4762 u14 14) u78 78),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1541 u29 29),Z7161,(R Z1541 u29 29),(R Z1541 u29 29)⟩,(R u113 Z2510 113),Z3202⟩,⟨⟨Z922,(R (R Z5155 u14 14) u78 78),Z922,Z922⟩,⟨(R u107 Z1815 107),(R (R Z7428 u24 24) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2669,Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1161 23),Z6725,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2056,(R (R Z7633 u24 24) u88 88),Z2056,Z2056⟩,Z2867⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4177 u14 14) u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u27 Z1415 27),(R (R Z6973 u24 24) u88 88),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7756,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z3052⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R Z5057 u14 14) u78 78),(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨(R u27 Z1579 27),Z7223,(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u49 Z2531 49),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z5179 u14 14) u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1859,Z7454,Z1859,Z1859⟩,(R u113 Z2708 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1311,(R (R Z6818 u24 24) u88 88),Z1311,Z1311⟩,⟨Z2082,(R (R Z7653 u24 24) u88 88),Z2082,Z2082⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z349 u87 87),Z4248,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1450,(R (R Z7008 u64 64) u128 128),Z1450,Z1450⟩,⟨(R u109 Z2316 109),(R (R Z7807 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z750 u11 11) u47 47),(R (R Z5081 u14 14) u78 78),(R (R Z750 u11 11) u47 47),(R (R Z750 u11 11) u47 47)⟩,⟨(R (R Z1648 u16 16) u64 64),Z7251,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u49 Z2579 49),Z3375⟩,⟨⟨Z1017,Z5205,Z1017,Z1017⟩,⟨Z1885,(R (R Z7489 u24 24) u88 88),Z1885,Z1885⟩,(R u38 Z2754 38),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1100,Z5442,Z1100,Z1100⟩,⟨(R u38 Z1969 38),Z7544,(R u38 Z1969 38),(R u38 Z1969 38)⟩,(R u23 Z2796 23)⟩,⟨⟨(R Z189 u76 76),(R (R Z4131 u14 14) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1337,Z6865,Z1337,Z1337⟩,⟨Z2200,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2200,Z2200⟩,Z2983⟩,⟨⟨(R u80 Z394 80),Z4692,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1513 93),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u93 Z1513 93),(R u93 Z1513 93)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3158⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5121 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,Z7408,Z1771,Z1771⟩,Z2653,Z3465⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,Z5776,Z1138,Z1138⟩,⟨(R Z2043 u111 111),Z7578,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2838 u87 87)⟩,⟨⟨Z247,(R (R Z4165 u14 14) u78 78),Z247,Z247⟩,⟨Z1355,Z6941,Z1355,Z1355⟩,⟨(R u107 Z2240 107),(R (R Z7717 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2999⟩,⟨⟨Z495,(R (R Z4766 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1549 93),(R (R Z7190 u24 24) u88 88),(R u93 Z1549 93),(R u93 Z1549 93)⟩,(R u113 Z2515 113),(R Z3206 u128 128)⟩,⟨⟨Z927,(R (R Z5160 u14 14) u78 78),Z927,Z927⟩,⟨(R u107 Z1828 107),(R (R Z7432 u24 24) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2673,Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z6749,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u38 Z2060 38),(R (R Z7639 u24 24) u88 88),(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R Z2887 u128 128)⟩,⟨⟨Z309,(R (R Z4181 u14 14) u78 78),Z309,Z309⟩,⟨(R u27 (R u12 Z1419 12) 27),(R (R Z6977 u24 24) u88 88),(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u107 Z2273 107),(R (R Z7768 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z618,(R (R Z5064 u14 14) u78 78),Z618,Z618⟩,⟨(R u27 (R u23 Z1589 23) 27),(R (R Z7228 u24 24) u88 88),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u113 Z2551 113),Z3317⟩,⟨⟨Z989,(R (R Z5183 u14 14) u78 78),Z989,Z989⟩,⟨Z1866,Z7459,Z1866,Z1866⟩,(R u113 Z2718 113),Z3641⟩⟩,⟨⟨⟨Z139,(R (R Z3978 u14 14) u78 78),Z139,Z139⟩,⟨Z1315,(R (R Z6822 u24 24) u88 88),Z1315,Z1315⟩,⟨Z2092,(R (R Z7657 u24 24) u88 88),Z2092,Z2092⟩,Z2949⟩,⟨⟨Z353,Z4296,Z353,Z353⟩,⟨(R (R Z1460 u76 76) u91 91),(R (R Z7033 u64 64) u128 128),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 Z2327 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u80 Z756 80),(R (R Z5085 u14 14) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1652,Z7257,Z1652,Z1652⟩,(R u113 Z2603 113),Z3395⟩,⟨⟨Z1025,Z5240,Z1025,Z1025⟩,⟨Z1889,(R (R Z7505 u24 24) u88 88),Z1889,Z1889⟩,Z2769,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,Z5494,Z1104,Z1104⟩,⟨(R Z2017 u47 47),Z7558,(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R u23 Z2807 23)⟩,⟨⟨(R Z193 u76 76),(R (R Z4139 u14 14) u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1342,(R (R Z6880 u64 64) u128 128),Z1342,Z1342⟩,⟨(R Z2204 u105 105),(R (R Z7682 u24 24) u88 88),(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z2987⟩,⟨⟨(R u1 Z414 1),Z4732,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1517 93),(R (R Z7136 u64 64) u128 128),(R u93 Z1517 93),(R u93 Z1517 93)⟩,(R u80 Z2479 80),(R Z3181 u64 64)⟩,⟨⟨Z883,(R (R Z5125 u14 14) u78 78),Z883,Z883⟩,⟨(R Z1778 u102 102),Z7413,(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2661,Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1142 u88 88),Z5798,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2048 u111 111),Z7595,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2843⟩,⟨⟨(R Z268 u14 14),(R (R Z4169 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u27 Z1362 27),Z6949,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2244 43),(R (R Z7732 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4810,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1556,Z7195,Z1556,Z1556⟩,(R u113 Z2519 113),(R Z3210 u128 128)⟩,⟨⟨Z933,(R (R Z5164 u14 14) u78 78),Z933,Z933⟩,⟨Z1841,Z7438,Z1841,Z1841⟩,Z2677,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1286 93),(R (R Z6781 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u38 Z2064 38),(R (R Z7644 u24 24) u88 88),(R u38 Z2064 38),(R u38 Z2064 38)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z328,(R (R Z4185 u14 14) u78 78),Z328,Z328⟩,⟨(R u27 (R u12 Z1423 12) 27),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u27 (R u12 Z1423 12) 27),(R u27 (R u12 Z1423 12) 27)⟩,⟨(R u45 Z2299 45),Z7782,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u109 Z659 109),(R (R Z5069 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1601 93),(R (R Z7234 u24 24) u88 88),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2555 113),Z3324⟩,⟨⟨Z997,(R (R Z5187 u14 14) u78 78),Z997,Z997⟩,⟨Z1874,(R (R Z7473 u64 64) u128 128),Z1874,Z1874⟩,(R u113 Z2726 113),Z3652⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4016,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1319,(R (R Z6826 u24 24) u88 88),Z1319,Z1319⟩,⟨(R Z2097 u102 102),(R (R Z7664 u24 24) u88 88),(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z2959⟩,⟨⟨Z366,Z4458,Z366,Z366⟩,⟨(R Z1465 u76 76),(R (R Z7041 u24 24) u88 88),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7833,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u80 Z812 80),(R (R Z5092 u14 14) u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R (R Z1673 u88 88) u128 128),(R (R Z7264 u64 64) u128 128),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,(R u113 Z2613 113),Z3417⟩,⟨⟨Z1035,Z5342,Z1035,Z1035⟩,⟨(R u109 Z1930 109),(R (R Z7509 u24 24) u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2778,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3767,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,Z5615,Z1114,Z1114⟩,⟨(R Z2022 u47 47),(R (R Z7569 u24 24) u88 88),(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2819⟩,⟨⟨(R u65 Z225 65),(R (R Z4153 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1346,Z6891,Z1346,Z1346⟩,⟨(R u43 Z2213 43),(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2991⟩,⟨⟨(R u65 Z446 65),(R (R Z4755 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1532,(R (R Z7151 u64 64) u128 128),Z1532,Z1532⟩,(R u113 Z2506 113),Z3189⟩,⟨⟨Z907,(R (R Z5151 u14 14) u78 78),Z907,Z907⟩,⟨(R Z1782 u102 102),(R (R Z7423 u24 24) u88 88),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2665,Z3540⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,Z5846,Z1146,Z1146⟩,⟨(R u38 Z2052 38),(R (R Z7617 u64 64) u128 128),(R u38 Z2052 38),(R u38 Z2052 38)⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4173 u14 14) u78 78),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u27 (R Z1384 u11 11) 27),Z6962,(R u27 (R Z1384 u11 11) 27),(R u27 (R Z1384 u11 11) 27)⟩,⟨(R u43 Z2248 43),(R (R Z7747 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z551 107),Z4859,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1571 u78 78),(R (R Z7201 u64 64) u128 128),(R Z1571 u78 78),(R Z1571 u78 78)⟩,(R u49 Z2525 49),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u27 (R u23 Z953 23) 27),(R (R Z5175 u14 14) u78 78),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1850,Z7445,Z1850,Z1850⟩,Z2681,Z3617⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3878,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1307,Z6803,Z1307,Z1307⟩,⟨Z2068,(R (R Z7648 u24 24) u88 88),Z2068,Z2068⟩,(R u113 Z2921 113)⟩,⟨⟨Z341,Z4220,Z341,Z341⟩,⟨(R u12 Z1430 12),Z6997,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2310 45),(R (R Z7796 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3092⟩,⟨⟨Z724,(R (R Z5073 u14 14) u78 78),Z724,Z724⟩,⟨(R (R Z1623 u87 87) u91 91),Z7239,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,Z2574,Z3337⟩,⟨⟨Z1004,(R (R Z5191 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1879,Z7480,Z1879,Z1879⟩,(R u38 Z2746 38),Z3660⟩⟩,⟨⟨⟨Z173,(R (R Z4122 u14 14) u78 78),Z173,Z173⟩,⟨Z1323,Z6849,Z1323,Z1323⟩,⟨Z2155,(R (R Z7668 u24 24) u88 88),Z2155,Z2155⟩,Z2965⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4588,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1497 93),Z7073,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7840,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R Z5097 u14 14) u78 78),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7282 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2626,Z3434⟩,⟨⟨Z1039,Z5377,Z1039,Z1039⟩,⟨(R u38 Z1956 38),Z7524,(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R Z2784 u102 102),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),Z5438,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1966 38),Z7534,(R u38 Z1966 38),(R u38 Z1966 38)⟩,(R u23 Z2791 23)⟩,⟨⟨Z183,(R (R Z4128 u14 14) u78 78),Z183,Z183⟩,⟨Z1334,Z6857,Z1334,Z1334⟩,⟨Z2195,(R (R Z7674 u24 24) u88 88),Z2195,Z2195⟩,Z2978⟩,⟨⟨(R u80 Z388 80),Z4620,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1504 93),(R (R Z7111 u24 24) u88 88),(R u93 Z1504 93),(R u93 Z1504 93)⟩,Z2435,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5117 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z1743 38),(R (R Z7399 u24 24) u88 88),(R u38 Z1743 38),(R u38 Z1743 38)⟩,Z2648,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,Z5649,Z1129,Z1129⟩,⟨Z2035,(R (R Z7574 u24 24) u88 88),Z2035,Z2035⟩,(R Z2835 u87 87)⟩,⟨⟨(R u65 Z237 65),(R (R Z4162 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1351,Z6935,Z1351,Z1351⟩,⟨(R u107 Z2230 107),Z7700,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2996⟩,⟨⟨(R u12 Z474 12),(R (R Z4763 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R (R Z1544 u14 14) u29 29),(R (R Z7162 u64 64) u128 128),(R (R Z1544 u14 14) u29 29),(R (R Z1544 u14 14) u29 29)⟩,(R u113 Z2511 113),Z3203⟩,⟨⟨Z923,(R (R Z5156 u14 14) u78 78),Z923,Z923⟩,⟨(R u107 Z1818 107),(R (R Z7429 u24 24) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2670,Z3561⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1162 23),(R (R Z6730 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2057,(R (R Z7634 u24 24) u88 88),Z2057,Z2057⟩,Z2869⟩,⟨⟨Z300,(R (R Z4178 u14 14) u78 78),Z300,Z300⟩,⟨(R u27 (R u12 Z1416 12) 27),(R (R Z6974 u24 24) u88 88),(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u107 Z2269 107),(R (R Z7758 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3061⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R Z5058 u14 14) u78 78),(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R u23 Z1580 23),Z7225,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2532 49),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z985 u87 87),(R (R Z5180 u14 14) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1862,Z7455,Z1862,Z1862⟩,(R u113 Z2712 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1312,(R (R Z6819 u24 24) u88 88),Z1312,Z1312⟩,⟨Z2083,(R (R Z7654 u24 24) u88 88),Z2083,Z2083⟩,(R Z2942 u105 105)⟩,⟨⟨(R Z350 u87 87),Z4252,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1452,Z7016,Z1452,Z1452⟩,⟨(R u109 Z2317 109),(R (R Z7816 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u80 Z752 80),(R (R Z5082 u14 14) u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z7252,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u49 Z2587 49),Z3378⟩,⟨⟨Z1019,Z5207,Z1019,Z1019⟩,⟨Z1886,(R (R Z7502 u24 24) u88 88),Z1886,Z1886⟩,Z2756,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,Z5474,Z1101,Z1101⟩,⟨Z1996,(R (R Z7545 u64 64) u128 128),Z1996,Z1996⟩,(R u23 Z2797 23)⟩,⟨⟨Z190,(R (R Z4132 u14 14) u78 78),Z190,Z190⟩,⟨Z1338,(R (R Z6868 u64 64) u128 128),Z1338,Z1338⟩,⟨Z2201,(R (R Z7678 u24 24) u88 88),Z2201,Z2201⟩,Z2984⟩,⟨⟨(R u80 Z397 80),Z4696,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1514 93),Z7119,(R u93 Z1514 93),(R u93 Z1514 93)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3176⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5122 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,Z7409,Z1772,Z1772⟩,Z2654,Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,Z5777,Z1139,Z1139⟩,⟨(R Z2044 u111 111),Z7586,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u38 Z257 38),(R (R Z4166 u14 14) u78 78),(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1356,Z6942,Z1356,Z1356⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7722 u64 64) u128 128),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R u43 Z3005 43)⟩,⟨⟨Z505,(R (R Z4767 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1550 93),Z7191,(R u93 Z1550 93),(R u93 Z1550 93)⟩,(R u113 Z2516 113),(R Z3207 u128 128)⟩,⟨⟨Z930,(R (R Z5161 u14 14) u78 78),Z930,Z930⟩,⟨Z1833,(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),Z1833,Z1833⟩,Z2674,Z3579⟩⟩,⟨⟨⟨Z87,Z3864,Z87,Z87⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z6752 u24 24) u88 88),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u38 Z2061 38),(R (R Z7641 u24 24) u88 88),(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u23 Z310 23),(R (R Z4182 u14 14) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 Z1420 27),(R (R Z6978 u24 24) u88 88),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2274 107),(R (R Z7775 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u45 Z631 45),(R (R Z5066 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R (R Z7229 u24 24) u88 88),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u113 Z2552 113),Z3319⟩,⟨⟨Z991,(R (R Z5184 u14 14) u78 78),Z991,Z991⟩,⟨Z1867,(R (R Z7460 u64 64) u128 128),Z1867,Z1867⟩,(R u113 Z2719 113),Z3644⟩⟩,⟨⟨⟨Z141,(R (R Z3980 u14 14) u78 78),Z141,Z141⟩,⟨Z1316,(R (R Z6823 u24 24) u88 88),Z1316,Z1316⟩,⟨Z2093,(R (R Z7658 u24 24) u88 88),Z2093,Z2093⟩,Z2953⟩,⟨⟨Z354,Z4318,Z354,Z354⟩,⟨(R (R Z1462 u76 76) u91 91),(R (R Z7035 u64 64) u128 128),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7826 u64 64) u128 128),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u80 Z758 80),(R (R Z5086 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1654 80),Z7258,(R u80 Z1654 80),(R u80 Z1654 80)⟩,(R u113 Z2604 113),Z3397⟩,⟨⟨Z1029,Z5244,Z1029,Z1029⟩,⟨Z1890,(R (R Z7506 u24 24) u88 88),Z1890,Z1890⟩,Z2771,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,Z5611,Z1105,Z1105⟩,⟨(R Z2018 u47 47),(R (R Z7566 u64 64) u128 128),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2815⟩,⟨⟨(R u1 Z195 1),(R (R Z4140 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1343,(R (R Z6882 u64 64) u128 128),Z1343,Z1343⟩,⟨(R Z2205 u105 105),(R (R Z7683 u24 24) u88 88),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z2988⟩,⟨⟨(R u65 Z434 65),(R (R Z4751 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1518 93),Z7148,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R (R Z2482 u111 111) u128 128),(R Z3182 u64 64)⟩,⟨⟨Z894,(R (R Z5126 u14 14) u78 78),Z894,Z894⟩,⟨(R Z1779 u102 102),Z7414,(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2662,Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),Z5807,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2049,(R (R Z7596 u64 64) u128 128),Z2049,Z2049⟩,Z2846⟩,⟨⟨Z276,(R (R Z4170 u14 14) u78 78),Z276,Z276⟩,⟨(R u27 Z1371 27),Z6952,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2245 43),Z7739,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z509 u76 76),Z4812,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1558,Z7196,Z1558,Z1558⟩,(R u113 Z2521 113),Z3211⟩,⟨⟨Z934,(R (R Z5172 u14 14) u78 78),Z934,Z934⟩,⟨Z1844,Z7442,Z1844,Z1844⟩,Z2678,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1287 93),Z6790,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u38 Z2065 38),(R (R Z7645 u24 24) u88 88),(R u38 Z2065 38),(R u38 Z2065 38)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨Z330,(R (R Z4186 u14 14) u78 78),Z330,Z330⟩,⟨(R u12 Z1425 12),Z6982,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2300 45),(R (R Z7786 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3080⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5070 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1602 93),(R (R Z7236 u24 24) u88 88),(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2556 113),Z3325⟩,⟨⟨Z998,(R (R Z5188 u14 14) u78 78),Z998,Z998⟩,⟨Z1875,Z7474,Z1875,Z1875⟩,Z2734,Z3653⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4032,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1320,(R (R Z6827 u24 24) u88 88),Z1320,Z1320⟩,⟨(R Z2098 u102 102),(R (R Z7665 u24 24) u88 88),(R Z2098 u102 102),(R Z2098 u102 102)⟩,Z2960⟩,⟨⟨(R Z375 u16 16),Z4464,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1493 93),Z7044,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z7835,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u80 Z813 80),(R (R Z5093 u14 14) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7271 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2614 113),Z3418⟩,⟨⟨(R Z1036 u88 88),Z5343,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1931 109),(R (R Z7510 u24 24) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2781 u102 102),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3771,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,Z5616,Z1115,Z1115⟩,⟨Z2023,(R (R Z7570 u24 24) u88 88),Z2023,Z2023⟩,Z2821⟩,⟨⟨(R u65 Z226 65),(R (R Z4154 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1347,(R (R Z6905 u24 24) u88 88),Z1347,Z1347⟩,⟨(R u43 Z2222 43),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2992⟩,⟨⟨(R u65 Z449 65),(R (R Z4758 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1534,Z7152,Z1534,Z1534⟩,(R u113 Z2507 113),Z3191⟩,⟨⟨Z908,(R (R Z5152 u14 14) u78 78),Z908,Z908⟩,⟨Z1784,(R (R Z7424 u24 24) u88 88),Z1784,Z1784⟩,Z2666,Z3543⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),Z5854,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u38 Z2053 38),(R (R Z7622 u64 64) u128 128),(R u38 Z2053 38),(R u38 Z2053 38)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R Z296 u102 102),(R (R Z4174 u14 14) u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u27 (R Z1385 u11 11) 27),Z6967,(R u27 (R Z1385 u11 11) 27),(R u27 (R Z1385 u11 11) 27)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7748,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z556 107),Z4869,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,(R (R Z7215 u24 24) u88 88),Z1572,Z1572⟩,(R u49 Z2526 49),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R (R Z5176 u14 14) u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1853,Z7449,Z1853,Z1853⟩,(R u49 Z2682 49),Z3618⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1308,(R (R Z6806 u24 24) u88 88),Z1308,Z1308⟩,⟨Z2069,(R (R Z7650 u24 24) u88 88),Z2069,Z2069⟩,(R u113 Z2924 113)⟩,⟨⟨Z344,Z4232,Z344,Z344⟩,⟨Z1431,Z6999,Z1431,Z1431⟩,⟨(R u45 Z2311 45),Z7797,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3093⟩,⟨⟨(R (R (R Z746 u11 11) u16 16) u47 47),(R (R Z5075 u14 14) u78 78),(R (R (R Z746 u11 11) u16 16) u47 47),(R (R (R Z746 u11 11) u16 16) u47 47)⟩,⟨Z1625,Z7246,Z1625,Z1625⟩,Z2575,Z3339⟩,⟨⟨Z1005,(R (R Z5192 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1882,(R (R Z7485 u64 64) u128 128),Z1882,Z1882⟩,(R u38 Z2748 38),Z3671⟩⟩,⟨⟨⟨Z174,(R (R Z4124 u14 14) u78 78),Z174,Z174⟩,⟨Z1324,Z6850,Z1324,Z1324⟩,⟨Z2175,(R (R Z7669 u24 24) u88 88),Z2175,Z2175⟩,Z2971⟩,⟨⟨Z380,Z4596,Z380,Z380⟩,⟨(R u93 Z1498 93),(R (R Z7107 u24 24) u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R (R Z7841 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5098 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7289 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2628,Z3436⟩,⟨⟨(R Z1040 u88 88),Z5379,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u38 Z1959 38),Z7525,(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R Z2785 u102 102),Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36834 ok36834)
