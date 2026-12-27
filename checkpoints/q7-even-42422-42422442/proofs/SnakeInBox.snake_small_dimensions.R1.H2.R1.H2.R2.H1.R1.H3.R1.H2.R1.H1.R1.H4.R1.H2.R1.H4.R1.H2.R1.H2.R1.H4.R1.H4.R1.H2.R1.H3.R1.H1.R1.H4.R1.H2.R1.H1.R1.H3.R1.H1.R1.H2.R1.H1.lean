import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s38856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 7010510435711887654948) (lf 57349)) (node (lf 101716168335525) (lf 109964249989192) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115941660810297348) (lf 86869472444446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 127558315606120) (lf 1597603) (lf 1597603))) (node (node (lf 110511187370119) (lf 3244351) (lf 846777896155971622) (lf 110511187370119)) (node (lf 11476983951) (lf 1080956279210246184) (lf 11476983951) (lf 11476983951)) (node (lf 59928820162629) (lf 927853684967718988) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 828759097586614280) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 8707800048277673082928) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 1144046256412147824) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 9371900854828492554298) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 792724797103849484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14832607381) (lf 837759151492251678) (lf 9002866895261339729980) (lf 14832607381)) (node (lf 106115557187757) (lf 6715371534432717832222) (lf 106115557187757) (lf 106115557187757)) (node (lf 761931) (lf 9372026969911710318676) (lf 761931) (lf 761931)) (node (lf 8121147447) (lf 855785093800116238) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335435) (lf 3211535) (lf 828760198977306660) (lf 1335435)) (node (lf 128104984289417) (lf 116561319755860) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893181639) (lf 7822257249148155150376) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 140752455336016) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 3457353) (lf 828759099868315690) (lf 1006739467)) (node (lf 167130062790696) (lf 954863186225037366) (lf 167130062790696) (lf 167130062790696)) (node (lf 1062970472298815690) (lf 7822257256844736544822) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7584194661) (lf 1044936277747367944) (lf 7584194661) (lf 7584194661))) (node (node (lf 3691192343) (lf 3383707) (lf 140749837844530) (lf 3691192343)) (node (lf 135801968418983) (lf 7084306412609045069848) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 9371864829330008408128) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507191877809) (lf 103366441533452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1581209) (lf 1144021518340046878) (lf 8781713131959281877052) (lf 1581209)) (node (lf 11732696719620923932726) (lf 1144008873956327454) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1728715) (lf 116010422517772) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 1153052356020912142) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 9002857874867945439268) (lf 10000343173)) (node (lf 102815948431499) (lf 837753103238774808) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455614661) (lf 9371873823335123632168) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 6493893499862860808200) (lf 16577847527) (lf 16577847527))) (node (node (lf 1215988393071165446) (lf 3318163) (lf 1153049059365027882) (lf 1215988393071165446)) (node (lf 132504104607917) (lf 927847086018904128) (lf 132504104607917) (lf 132504104607917)) (node (lf 8191291231262545068174) (lf 954863183003811894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080994217999302828) (lf 7674728314962298044424) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10330573011789929414664) (lf 102265521307706) (lf 936852088934760508) (lf 10330573011789929414664)) (node (lf 864792845495894168) (lf 7822257240352062128152) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974871) (lf 7822338331533634011208) (lf 974871) (lf 974871)) (node (lf 9445818463007429755056) (lf 1098986069003108364) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 774711505958748292) (lf 100066497658934) (lf 1153055658179723332) (lf 774711505958748292)) (node (lf 140200551833759) (lf 8855274911780210950174) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810637) (lf 950373881590972452) (lf 1810637) (lf 1810637)) (node (lf 14020074998952721350716) (lf 7674638249566820237332) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 13355835527) (lf 3244337) (lf 8781713118765142343716) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 918821195066474526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 1080966176693944378) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807751488355205487820840) (lf 7231862342004387381256) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731956873) (lf 3309929) (lf 140749837828144) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 1080976070419546188) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 7527172404258653405242) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 1071934784021839884) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080595979) (lf 13087408248) (lf 1062963873617641552) (lf 2080595979)) (node (lf 103916399648923) (lf 918817893310365720) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002143725928598) (lf 9371873843126332932172) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 7852679253) (lf 7674584203072756809742) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282290311) (lf 1144016568389681187) (lf 1153055660864077932) (lf 12282290311)) (node (lf 17248559289) (lf 900806794946347038) (lf 17248559289) (lf 17248559289)) (node (lf 843843) (lf 1062965521945559082) (lf 843843) (lf 843843)) (node (lf 9445881521099733975230) (lf 9002857866071852417044) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 1153012775078117412) (lf 548875)) (node (lf 128104984289447) (lf 112163273048140) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377215173) (lf 1144001175227400222) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 17181597880) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261111941) (lf 3408193) (lf 140749837746214) (lf 110512261111941)) (node (lf 16040419471) (lf 105564660170816) (lf 16040419471) (lf 16040419471)) (node (lf 59928551661581) (lf 116559776055380) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 7674638242969750470664) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677893637) (lf 3473785) (lf 8707908134668730171440) (lf 1677893637)) (node (lf 105015777091763) (lf 6715326495137909162008) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 1080966173204283450) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 140748897206284) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960982613777399830) (lf 878307491057238046) (lf 8707746011679214305340) (lf 10551960982613777399830)) (node (lf 105565801365676) (lf 7600815249972386922526) (lf 105565801365676) (lf 105565801365676)) (node (lf 1007691) (lf 139646433427552) (lf 1007691) (lf 1007691)) (node (lf 17114783987) (lf 8560136005003482988558) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 9002812838871671652388) (lf 7158066364012550996100)) (node (lf 8560081976655523119240) (lf 131954482479200) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893165191) (lf 7822284270745919422504) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 140753462091886) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3408207) (lf 1153019372550635562) (lf 13624270987)) (node (lf 11879686313) (lf 1144014370574942262) (lf 11879686313) (lf 11879686313)) (node (lf 61028331806735) (lf 9371783759039157452854) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057873101) (lf 140749837500424) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282175639) (lf 3506559) (lf 1153024870645727282) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 954857689203769368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 927847084408291392) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419347153) (lf 130854232637452) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 319523) (lf 107215270019136) (lf 8560172060188781084734) (lf 319523)) (node (lf 140200686117051) (lf 7600878300367170224158) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 950352989393338382) (lf 1663131) (lf 1663131)) (node (lf 8523833403) (lf 828752501322055700) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221666949) (lf 3211559) (lf 9002866882067200196644) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 927825095786348568) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614601) (lf 92367030583336) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 8781289765007005958152) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 3473761) (lf 828760199782613040) (lf 113809185431691)) (node (lf 3959873587) (lf 105562780926016) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 100063611977782) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 8781587002582412951560) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12416393367) (lf 107215269789760) (lf 1098981675520393276) (lf 12416393367)) (node (lf 34638710399019) (lf 9371783742546483036184) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 927851480844189768) (lf 1777863) (lf 1777863)) (node (lf 111830139851395719213236274) (lf 140751447654412) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1026915284114751620) (lf 900827140340645946) (lf 8781713142954398154832) (lf 1026915284114751620)) (node (lf 35738356260913) (lf 7527136360068471586846) (lf 35738356260913) (lf 35738356260913)) (node (lf 778271) (lf 140752454975524) (lf 778271) (lf 778271)) (node (lf 69827243663423) (lf 7674647256766074994708) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1122313) (lf 3227955) (lf 1153055656032239652) (lf 1122313)) (node (lf 1062952877965025444) (lf 1080950781652107294) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302231115) (lf 927847087897952320) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 1153011673687425032) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14026940559) (lf 3244397) (lf 8707709976285125509168) (lf 14026940559)) (node (lf 3422855189) (lf 113259362123854) (lf 3422855189) (lf 3422855189)) (node (lf 114912858284177) (lf 900822188109135930) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114734831) (lf 936830091722391564) (lf 17114734831) (lf 17114734831))) (node (node (lf 1269899) (lf 734173610880778264) (lf 1062977067757174888) (lf 1269899)) (node (lf 138001260109995) (lf 9371873814539030609944) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901717) (lf 112158239883340) (lf 8120901717) (lf 8120901717)) (node (lf 958565) (lf 1153012773601722382) (lf 958565) (lf 958565))) (node (node (lf 1384489) (lf 927848738507571264) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 918821191845249054) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 140752455024682) (lf 1925349) (lf 1925349)) (node (lf 141304358904001) (lf 8781587009179482718228) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 828759099465662500) (lf 1204357)) (node (lf 101716705222821) (lf 954876383787122766) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172896167502018) (lf 918828893258481704) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 140751649865788) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261243017) (lf 3547567) (lf 1153024869840420902) (lf 110512261243017)) (node (lf 16040583311) (lf 116559776448596) (lf 16040583311) (lf 16040583311)) (node (lf 130306155323595) (lf 131952938975328) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 828760197098258440) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876947) (lf 3219847) (lf 1153051258790969392) (lf 10268876947)) (node (lf 105015777091751) (lf 7526983234382605828120) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 900825485033406528) (lf 1744981) (lf 1744981)) (node (lf 132507192107241) (lf 936845484885409804) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579279) (lf 954852741804097566) (lf 8707800054874742849596) (lf 10671579279)) (node (lf 69823350956091) (lf 756691606870229022) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 950352988990685192) (lf 1827037) (lf 1827037)) (node (lf 16577781943) (lf 1153025967741452302) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 1044936279626416164) (lf 2483101701)) (node (lf 1342104577679573002) (lf 139651063988320) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 57729259987013) (lf 7822320299542938452008) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 792708304429219848) (lf 7449944167) (lf 7449944167))) (node (node (lf 1207006482449645572) (lf 3424597) (lf 8707709972986590625834) (lf 1207006482449645572)) (node (lf 12953460905) (lf 927843787484020794) (lf 12953460905) (lf 12953460905)) (node (lf 100949364644900102929432590) (lf 864791190456238134) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 8560136001704948105224) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282224791) (lf 83572547936280) (lf 1153025970157371442) (lf 12282224791)) (node (lf 106115288719529) (lf 6863008534118911098904) (lf 106115288719529) (lf 106115288719529)) (node (lf 974937) (lf 9371900858127027437632) (lf 974937) (lf 974937)) (node (lf 141303419314353) (lf 936852081955274764) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1368227) (lf 13087637600) (lf 1153051259730493502) (lf 1368227)) (node (lf 12819325111) (lf 819742001653530654) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 140751649538068) (lf 6510321749) (lf 6510321749)) (node (lf 16846315707) (lf 9002749779680795328532) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 9002893903664964468772) (lf 1006706695)) (node (lf 103915460059301) (lf 83572548370456) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502109321) (lf 864791195556511798) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243913) (lf 6493920521460625080328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 113810124972175) (lf 3162467) (lf 846777896827060272) (lf 113810124972175)) (node (lf 102816619585683) (lf 954873081829687368) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750412361) (lf 7379562422871689527354) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584177088541573222) (lf 1153051256106614792) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 101715094446217) (lf 112163273441356) (lf 1062953978012991550) (lf 101715094446217)) (node (lf 94902964506261946789871642) (lf 864774697781821464) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023635) (lf 1080973869248675912) (lf 2023635) (lf 2023635)) (node (lf 16846348531) (lf 140753461166092) (lf 16846348531) (lf 16846348531))) (node (node (lf 10847144904496058220550) (lf 102265520914490) (lf 1153055658985029712) (lf 10847144904496058220550)) (node (lf 106115691421881) (lf 8855301933377975222302) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738600517712) (lf 140752454991910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884494345342271550) (lf 882806691967041556) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 6936768496512700645414) (lf 9740061028098481635332)) (node (lf 16040468651) (lf 819747500822282280) (lf 16040468651) (lf 16040468651)) (node (lf 15772262603) (lf 105564659974208) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 6936723444023752441864) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114910844559497) (lf 3285391) (lf 8560145030894435418160) (lf 114910844559497)) (node (lf 7852236837) (lf 116557897007188) (lf 7852236837) (lf 7852236837)) (node (lf 132505178579089) (lf 918836586618650682) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911055) (lf 792723697592205324) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627475) (lf 927848735823216664) (lf 1099008063799459948) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 9371900836136794882072) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 1080977167783559246) (lf 6510288921) (lf 6510288921)) (node (lf 16443654356) (lf 7231916388498450808846) (lf 16443654356) (lf 16443654356))) (node (node (lf 26940786663433) (lf 1080971125838446656) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 927828391100006430) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 140752455073840) (lf 1925351) (lf 1925351)) (node (lf 141304291786944) (lf 8781713109969049321492) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 7674638258362913259556) (lf 1204359)) (node (lf 128105521160357) (lf 113262784872526) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172895966150788) (lf 7084369471799921393704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 140752455188542) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793297612932) (lf 3293509) (lf 1153049059096592422) (lf 7379454317793297612932)) (node (lf 1071961176731369614) (lf 837769595913191478) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 130306960629957) (lf 1144046258291196016) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 846777894142705672) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 3441021) (lf 882806693980307506) (lf 14295408773)) (node (lf 135802102669479) (lf 711652312061558808) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 7600977398250670227520) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363561) (lf 101167015542796) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302681) (lf 1080971123556745246) (lf 8707908141265799938108) (lf 1302681)) (node (lf 34638576148511) (lf 864785697058848798) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 1004417075240370184) (lf 1810587) (lf 1810587)) (node (lf 1693419988264583256) (lf 8781695092272004923406) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 140749837729828) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 139651063988344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729796874249) (lf 918826691014000680) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 936823494652559368) (lf 16040927463) (lf 16040927463))) (node (node (lf 147339658502148) (lf 3490135) (lf 1153029268155433002) (lf 147339658502148)) (node (lf 16174686353) (lf 102264246042682) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967695) (lf 900819987475267638) (lf 131405666967695) (lf 131405666967695)) (node (lf 1080994218402152620) (lf 7674701293364533772296) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13745439023113) (lf 13087637648) (lf 1153051258925187122) (lf 13745439023113)) (node (lf 864792845495894168) (lf 8855256894083166552088) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 679959) (lf 1080969471739166784) (lf 679959) (lf 679959)) (node (lf 9445818464107210014896) (lf 140750105313292) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10773348921001831055364) (lf 900819985864507427) (lf 1153049061109858372) (lf 10773348921001831055364)) (node (lf 17114325179) (lf 7527109338470707314718) (lf 17114325179) (lf 17114325179)) (node (lf 761941) (lf 950356289404665892) (lf 761941) (lf 761941)) (node (lf 1711434936395595868) (lf 1153012774004375572) (lf 1711434936395595868) (lf 1711434936395595868)))) (node (node (node (lf 10134560903) (lf 3309867) (lf 8781587017975575740452) (lf 10134560903)) (node (lf 130304007577765) (lf 819742003264143390) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 100067101835318) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 6125057697579801018376) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10671480967) (lf 3342691) (lf 1044936280431722544) (lf 10671480967)) (node (lf 837769598262853778) (lf 1144024266179592264) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418185) (lf 864793389479493690) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584176538450182222) (lf 747675606019325964) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 119309428007049) (lf 13087408224) (lf 1062957276547874884) (lf 119309428007049)) (node (lf 94905178115550791936065562) (lf 7527172385566955733016) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826967) (lf 9372026963314640552008) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 1153002877996924942) (lf 2007157) (lf 2007157))) (node (node (lf 11342766215) (lf 102262634922019) (lf 1153052362060709992) (lf 11342766215)) (node (lf 12953559225) (lf 7600959365160463040542) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315920) (lf 950362886877184042) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358985919) (lf 1098979474081218580) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 9740205152083657170950) (lf 3359035) (lf 1153018272770555942) (lf 9740205152083657170950)) (node (lf 12819243151) (lf 918826692624613416) (lf 12819243151) (lf 12819243151)) (node (lf 8634004080183119200394) (lf 109962706288712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1049465172316979368) (lf 828755799051681800) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422724115) (lf 3457393) (lf 8707746005082144538672) (lf 3422724115)) (node (lf 1387172460931465236) (lf 131951059927136) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 8855378520966094717072) (lf 9371873833230728282170) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856946281) (lf 1044925280483049484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12684845205) (lf 1144003925751349272) (lf 140753864425588) (lf 12684845205)) (node (lf 4362575931) (lf 1080947481506611224) (lf 4362575931) (lf 4362575931)) (node (lf 14564368585) (lf 1080980466318442580) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 9002803819577788989454) (lf 2023543) (lf 2023543))) (node (node (lf 57727649128485) (lf 107215269593152) (lf 57727649128485) (lf 57727649128485)) (node (lf 55530505183301) (lf 8855392005370522796062) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990891) (lf 1062965522482430002) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 6272640672762163413028) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 7231871364596804927524) (lf 90117)) (node (lf 92919941079177) (lf 1144024264971190307) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 1144001175227203614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 134152767570003) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111943) (lf 3277119) (lf 855785095410728998) (lf 110512261111943)) (node (lf 16040419495) (lf 92368641392680) (lf 16040419495) (lf 16040419495)) (node (lf 44535388872717) (lf 112161729544268) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 6936768480020026228744) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3408249) (lf 8781587024572645507120) (lf 1220629)) (node (lf 11437512784544503578646) (lf 139647641436280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 680003) (lf 1080966172667281466) (lf 680003) (lf 680003)) (node (lf 62129856716849) (lf 101166210138124) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120958896783508) (lf 837756396606275614) (lf 1153025970828460092) (lf 120958896783508)) (node (lf 12953559227) (lf 6862945487022662680606) (lf 12953559227) (lf 12953559227)) (node (lf 1007709) (lf 1144030862041350228) (lf 1007709) (lf 1007709)) (node (lf 8523800691) (lf 140749837549582) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1597579) (lf 3293455) (lf 6936777502612443775012) (lf 1597579)) (node (lf 128105521160329) (lf 1144030866671910996) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 837761896110571560) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 140753059438696) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885787659) (lf 3391821) (lf 1153018273038991402) (lf 2885787659)) (node (lf 1369155863667154984) (lf 100065222590518) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1062970472097464516) (lf 837769592691966006) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194637) (lf 1062950676256882696) (lf 7584194637) (lf 7584194637))) (node (node (lf 3691241495) (lf 3408255) (lf 7010609522600271380530) (lf 3691241495)) (node (lf 105015642742935) (lf 756688306724732952) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 7822347334334842257472) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 104465953177612) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1581201) (lf 107213658980392) (lf 1153051259596275772) (lf 1581201)) (node (lf 11732696719070832541726) (lf 6863008537417445982238) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 2056403) (lf 134154579509260) (lf 2056403) (lf 2056403)) (node (lf 1007731) (lf 1153055654555844622) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 1153024869706203172) (lf 11074084997)) (node (lf 129205167038635) (lf 864774701003046936) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595147973) (lf 954855486422417448) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 828740405888663560) (lf 16040911047) (lf 16040911047))) (node (node (lf 1216014781350232070) (lf 3375457) (lf 1153051258388316202) (lf 1216014781350232070)) (node (lf 132503030833297) (lf 954868683783176256) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781650092566125297806) (lf 954863184614424630) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 1153029265873731592) (lf 1957999) (lf 1957999))) (node (node (lf 1261056275853262856) (lf 102264245608506) (lf 1044938479991849020) (lf 1261056275853262856)) (node (lf 105565532782744) (lf 837753100017549336) (lf 105565532782744) (lf 105565532782744)) (node (lf 103367511432038938879508502) (lf 918844281589432392) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1990771) (lf 140750642249740) (lf 1990771) (lf 1990771))) (node (node (lf 1026915284316102818) (lf 107214598307894) (lf 8707908152260916215888) (lf 1026915284316102818)) (node (lf 17114325151) (lf 837756400163045406) (lf 17114325151) (lf 17114325151)) (node (lf 794719) (lf 1004417077119418404) (lf 794719) (lf 794719)) (node (lf 1711431637323710524) (lf 1153018271562596372) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 11208417415) (lf 3309873) (lf 9003074047650059616292) (lf 11208417415)) (node (lf 1062946280693907620) (lf 927828394321231902) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560262142083443769480) (lf 102266125090874) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 7674584199774221926408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 97316511015049) (lf 3342697) (lf 7231970450385677025328) (lf 97316511015049)) (node (lf 4094058533) (lf 112159850692684) (lf 4094058533) (lf 4094058533)) (node (lf 132505178595533) (lf 7600959380553625829434) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 738671705165299724) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3959676955) (lf 139648916652158) (lf 1071971072872398928) (lf 3959676955)) (node (lf 138001394393267) (lf 918817894920978456) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 954875277631717452) (lf 1777753) (lf 1777753)) (node (lf 8121131093) (lf 8781388847497343172622) (lf 8121131093) (lf 8121131093))) (node (node (lf 15503646887) (lf 1144016568389754938) (lf 1153055660998295662) (lf 15503646887)) (node (lf 17248559281) (lf 9371846796239801221150) (lf 17248559281) (lf 17248559281)) (node (lf 876611) (lf 1071972721200316458) (lf 876611) (lf 876611)) (node (lf 9445881521099197104318) (lf 1153024868632461332) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 7674611236765148987428) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 1080976073842098252) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111478853765) (lf 819749701456150568) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 17181696184) (lf 7047258181) (lf 7047258181))) (node (node (lf 92919001391241) (lf 3440961) (lf 7231970444888118886438) (lf 92919001391241)) (node (lf 12819161231) (lf 109962706681928) (lf 12819161231) (lf 12819161231)) (node (lf 100344827939109294114947140) (lf 1080980470345105492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 8560081958509419560968) (lf 16846266603) (lf 16846266603))) (node (node (lf 46730922074117) (lf 3506553) (lf 8781695110963702595632) (lf 46730922074117)) (node (lf 101717107957927) (lf 6862900447727854010392) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 9372026955618059157562) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 101166881308684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960982613777399822) (lf 900827138461597726) (lf 8781532987974186729532) (lf 10551960982613777399822)) (node (lf 1564735) (lf 7822176178857304195102) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 1144046255204139120) (lf 614427) (lf 614427)) (node (lf 16577880247) (lf 8707709957593427836942) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1089541) (lf 3473689) (lf 1153019372147982372) (lf 1089541)) (node (lf 8560118009301034123400) (lf 10939727968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15503777927) (lf 864783493874843688) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 140753864646772) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624500363) (lf 3457359) (lf 846777896424407082) (lf 13624500363)) (node (lf 12953460909) (lf 864793392700719162) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465414) (lf 7379562420672666271798) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873069) (lf 7010609499510527197192) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671546515) (lf 10939924547) (lf 7674701316454277955634) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 94568201322520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 9371873836529263165504) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347121) (lf 134152767569932) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 352291) (lf 112161729380387) (lf 1153029269497610302) (lf 352291)) (node (lf 12953575607) (lf 7822239229252087496734) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 950352989795991572) (lf 2056347) (lf 2056347)) (node (lf 17114816755) (lf 6936714443421567451156) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221798021) (lf 3227943) (lf 1153025969217847332) (lf 13221798021)) (node (lf 97318390292645) (lf 954846693550620696) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035269) (lf 9372026945722454507560) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 9002650693891923230728) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956871) (lf 3490145) (lf 7231925414389403238448) (lf 9731956871)) (node (lf 7717969971) (lf 1144019868133081152) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 1144014369366736950) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438324303) (lf 9002947931467330224136) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101715094462601) (lf 109960827043907) (lf 140750106329148) (lf 101715094462601)) (node (lf 33539064487979) (lf 7379562404179991855128) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 8855365006862502707272) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 140753058463756) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368103) (lf 927848738104918074) (lf 1153051260938453072) (lf 1368103)) (node (lf 1441187619047702576) (lf 7600923336363444011038) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1827023) (lf 950352991003951142) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 9002812830075578630164) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 40133852209159) (lf 3391797) (lf 6567806593440074252326) (lf 40133852209159)) (node (lf 11879669927) (lf 86871083253790) (lf 11879669927) (lf 11879669927)) (node (lf 7181279307) (lf 954868685662224448) (lf 7181279307) (lf 7181279307)) (node (lf 132506789388489) (lf 6494001586253917896712) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114910844559503) (lf 3309933) (lf 8781496952580097933360) (lf 114910844559503)) (node (lf 7852154917) (lf 1080977169931173966) (lf 7852154917) (lf 7852154917)) (node (lf 132505178595473) (lf 9371846811632964010042) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194319) (lf 1098959680723648524) (lf 16175194319) (lf 16175194319))) (node (node (lf 1532059) (lf 878288798956634136) (lf 1099005864776204392) (lf 1532059)) (node (lf 7010609527555859234970) (lf 954846690329395224) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385241) (lf 1144026463994642508) (lf 5973385241) (lf 5973385241)) (node (lf 958549) (lf 6936741461720796839950) (lf 958549) (lf 958549))) (node (node (lf 26940786663461) (lf 954870336271843392) (lf 26940786663461) (lf 26940786663461)) (node (lf 581699) (lf 918821193455861790) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 122607895969840) (lf 1990885) (lf 1990885)) (node (lf 17249059056) (lf 9002947938064399990804) (lf 17249059056) (lf 17249059056))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 6936768495413189017636) (lf 1335429)) (node (lf 97318121808009) (lf 113256140750883) (lf 97318121808009) (lf 97318121808009)) (node (lf 7822338331541218279556) (lf 94569275064360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 140750105600060) (lf 7315693605) (lf 7315693605))) (node (node (lf 6198790635083801870468) (lf 3178821) (lf 8560145025396877279270) (lf 6198790635083801870468)) (node (lf 855780697633505422) (lf 11543904352) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130305886871749) (lf 11543707744) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 7674647250169005228040) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 3375485) (lf 1153052358302613552) (lf 14295408787)) (node (lf 105015777091735) (lf 7600770210677578252312) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 8855337980866691924032) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1062946276330831884) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546511) (lf 954870333990141982) (lf 8781587031169715273788) (lf 10671546511)) (node (lf 35738356211743) (lf 9371702681051725103134) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 1004399483054063624) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 8781532962685419290638) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 1062950678135930916) (lf 4630585349)) (node (lf 1342130966965346338) (lf 131954482544752) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 57729796874309) (lf 8855337967672552390696) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986815079) (lf 101164196659208) (lf 7986815079) (lf 7986815079))) (node (node (lf 1207006482449645572) (lf 3490133) (lf 1153024870108856362) (lf 1207006482449645572)) (node (lf 11879653521) (lf 954865385248292922) (lf 11879653521) (lf 11879653521)) (node (lf 100949364644899552838074382) (lf 8855301946572114755638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 8707709954294892953608) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12282159239) (lf 86871082819614) (lf 8560226096787239862322) (lf 12282159239)) (node (lf 106115288719513) (lf 7084369463003828371480) (lf 106115288719513) (lf 106115288719513)) (node (lf 729111) (lf 1080969471202164800) (lf 729111) (lf 729111)) (node (lf 132506789224625) (lf 1044938474622779404) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1400995) (lf 131954482970736) (lf 1153055657777070142) (lf 1400995)) (node (lf 105015911309471) (lf 9371765731446508404766) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 140752454844436) (lf 6510321741) (lf 6510321741)) (node (lf 16846250171) (lf 1153011674492731412) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 1153029267752779812) (lf 2617319431)) (node (lf 130303739125925) (lf 1143997877900525592) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 900819992575541302) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642341) (lf 828743704423596040) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892722831) (lf 3195235) (lf 855785096081817648) (lf 13892722831)) (node (lf 133603213631667) (lf 109960827240520) (lf 133603213631667) (lf 133603213631667)) (node (lf 62127843434569) (lf 7527136375461634375738) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 1153052355618258952) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 119309428007061) (lf 113259361976387) (lf 1098982775032021054) (lf 119309428007061)) (node (lf 94905178124558541550665770) (lf 8855301930079440338968) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728663) (lf 109959216627784) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 140753863868428) (lf 16577880243) (lf 16577880243))) (node (node (lf 88859811120682653817520134) (lf 102261024383034) (lf 8781713156148537688168) (lf 88859811120682653817520134)) (node (lf 12953575609) (lf 864777997927317534) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 950356289807319082) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 936849887495585812) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9740205143286557491204) (lf 3408183) (lf 7010555472807673069606) (lf 9740205143286557491204)) (node (lf 12819243175) (lf 837761899331797032) (lf 12819243175) (lf 12819243175)) (node (lf 13758980235) (lf 1144019870012129344) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 7674593206973476683784) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14027202705) (lf 3342703) (lf 1153025970023153712) (lf 14027202705)) (node (lf 7852236821) (lf 1080980468466057300) (lf 7852236821) (lf 7852236821)) (node (lf 132505178546321) (lf 9371864826031473524794) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718415) (lf 101166075904012) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627467) (lf 107212585041944) (lf 140753327554668) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 1080947480969609240) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901705) (lf 113257751511118) (lf 8120901705) (lf 8120901705)) (node (lf 134706416615636) (lf 7674638246268285353998) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 57727649128487) (lf 105561169854499) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 8855364983772758523934) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 116010826219570) (lf 1990887) (lf 1990887)) (node (lf 17248944320) (lf 1153051256911921172) (lf 17248944320) (lf 17248944320))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 8560081973902582349860) (lf 1335431)) (node (lf 128104447385737) (lf 1144027568137027662) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 819747497601056808) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1062957271447396420) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399558) (lf 3342661) (lf 1153051258119880742) (lf 7379454317793767399558)) (node (lf 1071961176731336846) (lf 864791193677463606) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8707854109071898132676) (lf 139649520484472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 855785093397463048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954846693886673028) (lf 3506557) (lf 936849889508851762) (lf 954846693886673028)) (node (lf 105015642841255) (lf 9371657641756916432920) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771141) (lf 918839883542921280) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074449) (lf 936846584397053964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302673) (lf 89620801847326) (lf 8781695117560772362300) (lf 1302673)) (node (lf 69823216705591) (lf 954857689606422558) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 140752454746120) (lf 1827019) (lf 1827019)) (node (lf 1693419988264484952) (lf 1153049057485979662) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 7010609514903689986084) (lf 2483200005)) (node (lf 12550774955) (lf 711652313672171544) (lf 12550774955) (lf 12550774955)) (node (lf 99135754527527676485877828) (lf 927833888658145320) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 140746615259144) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3359067) (lf 8560226092389193351210) (lf 1171471)) (node (lf 106114751766697) (lf 1144016569598197818) (lf 106114751766697) (lf 106114751766697)) (node (lf 131405532717199) (lf 900819989085880374) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 8560145008904202862600) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261021641035644936) (lf 100066498052150) (lf 1153055656971763762) (lf 1261021641035644936)) (node (lf 105565532897448) (lf 819738703118647320) (lf 105565532897448) (lf 105565532897448)) (node (lf 778263) (lf 9372026958916594040896) (lf 778263) (lf 778263)) (node (lf 8892402629997261095088) (lf 1044939574134423564) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 95119098552453) (lf 900819985864613942) (lf 8781713136357328388164) (lf 95119098552453)) (node (lf 140200551866527) (lf 7600896314765679738910) (lf 140200551866527) (lf 140200551866527)) (node (lf 761933) (lf 1004399484933111844) (lf 761933) (lf 761933)) (node (lf 1711434936395595836) (lf 828755799856988180) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 11208302727) (lf 3326251) (lf 9002947946860493013028) (lf 11208302727)) (node (lf 130304812916909) (lf 837756401773658142) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769540) (lf 1144014372453990454) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 6493992579054663139336) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706439) (lf 3178857) (lf 1062950678941237296) (lf 13892706439)) (node (lf 1089973376620322978) (lf 927853683088670796) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 62128917192781) (lf 8855301948771138011194) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 792711602964119564) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7969822186296669536392) (lf 131951059927107) (lf 1098986073566904388) (lf 7969822186296669536392)) (node (lf 105016045559987) (lf 900803494800850968) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023623) (lf 1144024264971583560) (lf 2023623) (lf 2023623)) (node (lf 8121131123) (lf 6125057700878335901710) (lf 8121131123) (lf 8121131123))) (node (node (lf 15503532199) (lf 102265521111098) (lf 1153055660595642472) (lf 15503532199)) (node (lf 17248559293) (lf 7822320294045380313118) (lf 17248559293) (lf 17248559293)) (node (lf 843877) (lf 950367284923760682) (lf 843877) (lf 843877)) (node (lf 141304358887615) (lf 140749837598740) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9740205152083657170948) (lf 3391803) (lf 828760199111524390) (lf 9740205152083657170948)) (node (lf 16040583345) (lf 927833891879370792) (lf 16040583345) (lf 16040583345)) (node (lf 1679437) (lf 1080973873275338824) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 7674611221371986198536) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10134659219) (lf 3482023) (lf 9002893910262034235440) (lf 10134659219)) (node (lf 1387172460260261908) (lf 9664659552) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 1080978823360118928) (lf 954865382027067450) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129856946257) (lf 1071946878649925644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1548437) (lf 819744752982736926) (lf 7231979464182001549372) (lf 1548437)) (node (lf 4362575931) (lf 9372026936926361485336) (lf 4362575931) (lf 4362575931)) (node (lf 14564368537) (lf 116556286394452) (lf 14564368537) (lf 14564368537)) (node (lf 8121147507) (lf 1153018271159943182) (lf 8121147507) (lf 8121147507))) (node (node (lf 57727112224777) (lf 918844280247222307) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336097181701) (lf 954849990474891294) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925315) (lf 140751649783858) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 6494001601647080685604) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3326211) (lf 7674593222366639472676) (lf 90119)) (node (lf 128104447402149) (lf 1144024264971190339) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747322053) (lf 1080950780041494558) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 134154580066420) (lf 1876069) (lf 1876069))) (node (node (lf 92918464454789) (lf 3350935) (lf 1044936279760633894) (lf 92918464454789)) (node (lf 12819193999) (lf 1144006673993547816) (lf 12819193999) (lf 12819193999)) (node (lf 59928820162573) (lf 1080976072298594380) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960491) (lf 7010555456314998652936) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677893651) (lf 3424633) (lf 9002947953457562779696) (lf 1677893651)) (node (lf 11437512780695877238806) (lf 6198817661073102192664) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 942163) (lf 102262635233338) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 846767993437601804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1302559) (lf 878304192522305566) (lf 7674728343549600366652) (lf 1302559)) (node (lf 12685107373) (lf 7084306415907579953182) (lf 12685107373) (lf 12685107373)) (node (lf 761883) (lf 131949449314400) (lf 761883) (lf 761883)) (node (lf 8523800679) (lf 7231970431693979353102) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335443) (lf 3375385) (lf 7010564478907416199204) (lf 1335443)) (node (lf 6789194545579406164104) (lf 131948912312355) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512007) (lf 837761897721184296) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 1099008065611399276) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3490125) (lf 828760199379959850) (lf 2885804043)) (node (lf 167133284016168) (lf 1080963975791640630) (lf 167133284016168) (lf 167133284016168)) (node (lf 1062970472298815684) (lf 8855274924974350483510) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7315693645) (lf 1071957875511640072) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893331) (lf 3441023) (lf 8707709977384637136946) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 819749700382408728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406084) (lf 927847082797678656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 127555697704972) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 105563720712336) (lf 102266125443130) (lf 1153052359107919932) (lf 105563720712336)) (node (lf 106115691405495) (lf 7084369466302363254814) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728667) (lf 17181597708) (lf 1728667) (lf 1728667)) (node (lf 1007723) (lf 6493992585651732906004) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221568645) (lf 3326245) (lf 7674701308757696561188) (lf 13221568645)) (node (lf 12550758539) (lf 900803498022076440) (lf 12550758539) (lf 12550758539)) (node (lf 110514274869385) (lf 9371900844932887904296) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 6936615357632695353352) (lf 16040911015) (lf 16040911015))) (node (node (lf 1216014782356905994) (lf 3408225) (lf 1153052357899960362) (lf 1216014782356905994)) (node (lf 132503030800529) (lf 105562780729408) (lf 132503030800529) (lf 132503030800529)) (node (lf 8781650092566125265038) (lf 9371900852629469298742) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856929871) (lf 8560226073697495678984) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1261056275853246472) (lf 107214867136570) (lf 1062952878501363772) (lf 1261056275853246472)) (node (lf 1531963) (lf 8855274908481676066840) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 8855355999663247949896) (lf 1777875) (lf 1777875)) (node (lf 7986913395) (lf 1071971067906097164) (lf 7986913395) (lf 7986913395))) (node (node (lf 8412490009117514285188) (lf 107214598504502) (lf 8781695128555888640080) (lf 8412490009117514285188)) (node (lf 9371810785588751548574) (lf 9371783745845017919518) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 778319) (lf 1044957720103157796) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 828760197903564820) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3326257) (lf 1153051257985663012) (lf 13356032135)) (node (lf 1062952877965025450) (lf 954849992085504030) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8560262142083443753096) (lf 900825490133680192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 8560027915313891016712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 114908697059465) (lf 3178861) (lf 7674692308155511570480) (lf 114908697059465)) (node (lf 4094058517) (lf 1144026465202847820) (lf 4094058517) (lf 4094058517)) (node (lf 114912858316945) (lf 900822186498523194) (lf 114912858316945) (lf 114912858316945)) (node (lf 16175194343) (lf 101165002031116) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302683) (lf 139647641436227) (lf 1098992670636671056) (lf 1302683)) (node (lf 105015911276715) (lf 927825092565123096) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288981) (lf 954875279242330188) (lf 6510288981) (lf 6510288981)) (node (lf 991349) (lf 1153011674090078222) (lf 991349) (lf 991349))) (node (node (lf 15503515783) (lf 900827140743299136) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 7600977379558972555294) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106994141370981130044981282) (lf 1098994318964588586) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881518900173848766) (lf 1153025968144105492) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1153014974101405732) (lf 1106053)) (node (lf 128105521160359) (lf 112163273244748) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377247941) (lf 837764099965665320) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1098994320172548156) (lf 7047258149) (lf 7047258149))) (node (node (lf 110511187435657) (lf 3506497) (lf 8560136018197622521894) (lf 110511187435657)) (node (lf 16040583335) (lf 112161729937484) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114947084) (lf 116559776251988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 9002803816279254106120) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704458261) (lf 3539321) (lf 1153049059767681072) (lf 5704458261)) (node (lf 101717107957911) (lf 7084261376612771282968) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 1144016568390189114) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 846773490995822604) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777367054) (lf 918841536971112478) (lf 1153029269363392572) (lf 10551960982613777367054)) (node (lf 35738356244535) (lf 756691605259616286) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 1004392885984198664) (lf 1007643) (lf 1007643)) (node (lf 17114783975) (lf 1153024868229808142) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 872488965) (lf 3490073) (lf 846777896021753892) (lf 872488965)) (node (lf 8560118009301034107016) (lf 13087211616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8486430125394151096454) (lf 8855301938875533361192) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 639585914816921608) (lf 15369543845) (lf 15369543845))) (node (node (lf 909820593553129611) (lf 3211601) (lf 1098979475557613610) (lf 909820593553129611)) (node (lf 11879686289) (lf 900822189719748666) (lf 11879686289) (lf 11879686289)) (node (lf 100948774286038799349235726) (lf 7600923349557583544374) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 7231970428395444469768) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159251) (lf 13087211555) (lf 8707718984583891894322) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 94568201519128) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729171) (lf 954868680561950784) (lf 729171) (lf 729171)) (node (lf 132507057660081) (lf 17181376524) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 417827) (lf 112161730093132) (lf 1153035866567475262) (lf 417827)) (node (lf 140200686117047) (lf 819742000042917918) (lf 140200686117047) (lf 140200686117047)) (node (lf 9224371956932425629850) (lf 950367283447365652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816747) (lf 7231862348601457147924) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 882795696851320965) (lf 3260711) (lf 7674728330355460833316) (lf 882795696851320965)) (node (lf 103915728511147) (lf 83572548173848) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912455598217) (lf 1144006672785539112) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1152999579059339272) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431687) (lf 3514795) (lf 7674647272159237783600) (lf 113809185431687)) (node (lf 7718002739) (lf 918844284810657864) (lf 7718002739) (lf 7718002739)) (node (lf 53331750412365) (lf 1080963974181027894) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438291535) (lf 1153035862943596552) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268876937) (lf 109964250185800) (lf 882809992917844030) (lf 10268876937)) (node (lf 34638576115755) (lf 7600923333064909127704) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 927851482454802504) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 1071986461069115404) (lf 16846332147) (lf 16846332147))) (node (node (lf 10846928731713944436742) (lf 954870335869190202) (lf 9003083079038570184784) (lf 10846928731713944436742)) (node (lf 175926223028284) (lf 7822284265248361283614) (lf 175926223028284) (lf 175926223028284)) (node (lf 2089183) (lf 1004399485067329574) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 1153019371074240532) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 40133852209157) (lf 3424565) (lf 1153014974235623462) (lf 40133852209157)) (node (lf 12819243179) (lf 1144001176435408926) (lf 12819243179) (lf 12819243179)) (node (lf 5167996939) (lf 105564659777600) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388457) (lf 6567788562548890320904) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11879456905) (lf 3342701) (lf 1153024870511509552) (lf 11879456905)) (node (lf 7852154901) (lf 113259362320462) (lf 7852154901) (lf 7852154901)) (node (lf 132505178579145) (lf 7600977394952135344186) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718443) (lf 140747420631052) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671579283) (lf 864780748853870616) (lf 140753059119208) (lf 10671579283)) (node (lf 9224227824150620029098) (lf 8855392002071987912728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288969) (lf 9372026965513663807564) (lf 6510288969) (lf 6510288969)) (node (lf 134706416615636) (lf 828759097989267470) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 22542605918217) (lf 105564055797824) (lf 22542605918217) (lf 22542605918217)) (node (lf 614467) (lf 9371864810638310735902) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1044957720908464176) (lf 1876163) (lf 1876163)) (node (lf 17249059008) (lf 1153035863748902932) (lf 17249059008) (lf 17249059008))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 7010555471708161441828) (lf 1597573)) (node (lf 128104984289445) (lf 113256140750915) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 94569275260968) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 140752455172156) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 1153029267886997542) (lf 7379382255801213173892)) (node (lf 1071961176731369638) (lf 11543904376) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306155323589) (lf 139649520484448) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 8560090965708674318344) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876933) (lf 3391869) (lf 1153055656837546032) (lf 10268876933)) (node (lf 135802505339063) (lf 711652310450946072) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 900825486644019264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 1071953475719790604) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12819095695) (lf 89620801650718) (lf 9002947960054632546364) (lf 12819095695)) (node (lf 69823350956087) (lf 819749700785061918) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 122607895642120) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 1153029266276384782) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 1071957877390688292) (lf 1409392645)) (node (lf 1342130965958639626) (lf 1144046259834699888) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535120437257) (lf 7822338313941447966760) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 846751500762972168) (lf 7047274535) (lf 7047274535))) (node (node (lf 147339658502154) (lf 3359063) (lf 8707718980185845383210) (lf 147339658502154)) (node (lf 16174686377) (lf 102264245846074) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967755) (lf 864791192066850870) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307497500845) (lf 8781496930589865377800) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 6715326495144419672198) (lf 107212988088350) (lf 9002947954557074407474) (lf 6715326495144419672198)) (node (lf 101717107875993) (lf 7379517368183718068248) (lf 101717107875993) (lf 101717107875993)) (node (lf 680007) (lf 105561170116672) (lf 680007) (lf 680007)) (node (lf 141303419117745) (lf 1062952873400696844) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1466531) (lf 139649520484387) (lf 8781587035567761784900) (lf 1466531)) (node (lf 140200551866551) (lf 7084387480700872769566) (lf 140200551866551) (lf 140200551866551)) (node (lf 794717) (lf 1004393987374891044) (lf 794717) (lf 794717)) (node (lf 1144052310303654074) (lf 828753600833699860) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2617368583) (lf 3195179) (lf 8560226089090658467876) (lf 2617368583)) (node (lf 130304812884139) (lf 756691608480841758) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668971721) (lf 100067101638710) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500738601) (lf 7674512142180183867400) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10671480971) (lf 3228003) (lf 882806693846089776) (lf 10671480971)) (node (lf 133602945163411) (lf 1080973871396290632) (lf 133602945163411) (lf 133602945163411)) (node (lf 62128917192783) (lf 7600923351756606799930) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573198) (lf 1153055654153191432) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12416393353) (lf 10939924576) (lf 140750240546878) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 864774699392434200) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827015) (lf 1144024264971386952) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 6493920524759159963662) (lf 16846315699) (lf 16846315699))) (node (node (lf 10847144912192639614982) (lf 107214866743354) (lf 9003074085033454960744) (lf 10847144912192639614982)) (node (lf 17248559295) (lf 9371810767442782191646) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348696) (lf 950357389318963242) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358985975) (lf 1062950677062189076) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 9740205152082650513412) (lf 3424567) (lf 7674638259462424887334) (lf 9740205152082650513412)) (node (lf 11879637135) (lf 864783497096069160) (lf 11879637135) (lf 11879637135)) (node (lf 15772278987) (lf 918844286689706056) (lf 15772278987) (lf 15772278987)) (node (lf 1080992019110461608) (lf 8560036922513145774088) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 936845489248256136) (lf 3375473) (lf 7674728336952530599984) (lf 936845489248256136)) (node (lf 7852040213) (lf 116557897203796) (lf 7852040213) (lf 7852040213)) (node (lf 1080978823360118984) (lf 927843784262795322) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762366017742) (lf 882795691481792524) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269909) (lf 89620399194136) (lf 1099009163311087726) (lf 1269909)) (node (lf 9224227823600260169882) (lf 83570937561112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973286937) (lf 1144027563506270286) (lf 5973286937) (lf 5973286937)) (node (lf 134706416615636) (lf 8560081961807954444302) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 57727112241161) (lf 105564055994432) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 9371873817837565493278) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 950367285460631602) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 1153052356423565332) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 9002803831672416895012) (lf 1597575)) (node (lf 101716705222793) (lf 116561319559252) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302198343) (lf 819747499211669544) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 1098994320709419076) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454317793767399556) (lf 3408201) (lf 1153052357631524902) (lf 7379454317793767399556)) (node (lf 1450033) (lf 900819990696493110) (lf 1450033) (lf 1450033)) (node (lf 990906280989769924) (lf 7084387493895012302902) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1941613) (lf 882806691161735176) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3539325) (lf 1062950679075455026) (lf 1237015)) (node (lf 105015642841239) (lf 774711505085333528) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 8855355995265201438784) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074417) (lf 1098976173398310924) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1581215) (lf 107212987891742) (lf 9003056046445689634876) (lf 1581215)) (node (lf 69823216705567) (lf 94568603975710) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 116008409006092) (lf 2056415) (lf 2056415)) (node (lf 1693419988130267224) (lf 8781713106670514438158) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 8560136017098110894116) (lf 4630683653)) (node (lf 11611234443) (lf 94568201715736) (lf 11611234443) (lf 11611234443)) (node (lf 99135164195684672269221896) (lf 8855364989270316662824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 6051171642093026263048) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789794827) (lf 3391835) (lf 9002947950159027896362) (lf 43432789794827)) (node (lf 97318390276241) (lf 900825488254632000) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405532684431) (lf 9371846809433940754486) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218401956012) (lf 8781505937789120135176) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10330573011789929414664) (lf 100065222352950) (lf 855787295641944124) (lf 10330573011789929414664)) (node (lf 105565532897432) (lf 9371765728147973521432) (lf 105565532897432) (lf 105565532897432)) (node (lf 974919) (lf 1144019866925072448) (lf 974919) (lf 974919)) (node (lf 9445818464107209818288) (lf 1098982770468175884) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 125905692598437) (lf 900827140072210486) (lf 1153051260133146692) (lf 125905692598437)) (node (lf 12819292319) (lf 7822257243650597011486) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 116010826104868) (lf 14832804045) (lf 14832804045)) (node (lf 1711434936395464764) (lf 1153014973027663892) (lf 1711434936395464764) (lf 1711434936395464764)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 1153035864822644772) (lf 13355786375)) (node (lf 130304812884133) (lf 864777999537930270) (lf 130304812884133) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 864793394579767354) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 828752500516749320) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892837519) (lf 3211625) (lf 1071957878195994672) (lf 13892837519)) (node (lf 1089971177395601554) (lf 954875280852942924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192777) (lf 864793391090106426) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090831) (lf 101164599328780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1269787) (lf 10939924600) (lf 140750643200068) (lf 1269787)) (node (lf 105016045559979) (lf 900803496411463704) (lf 105016045559979) (lf 105016045559979)) (node (lf 1630359) (lf 927853679867445324) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 6493992582353198022670) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 100616656707719) (lf 102262634995770) (lf 9003083094431732973676) (lf 100616656707719)) (node (lf 12953526449) (lf 900806793335734302) (lf 12953526449) (lf 12953526449)) (node (lf 876645) (lf 950373881993625642) (lf 876645) (lf 876645)) (node (lf 140204578824383) (lf 7674692292762348781588) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 92918464454791) (lf 3440955) (lf 8560090982201348735014) (lf 92918464454791)) (node (lf 16040468623) (lf 954855489643642920) (lf 16040468623) (lf 16040468623)) (node (lf 59928551710789) (lf 109962706485320) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992018976014504) (lf 1153014972222357512) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013707411) (lf 3391859) (lf 1153029268558086192) (lf 12013707411)) (node (lf 1387172460931350548) (lf 139647641436256) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 1080978823360086160) (lf 8855392020763685584954) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129856946225) (lf 1098968476816801804) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1810581) (lf 878301993499017246) (lf 8560145037491505184828) (lf 1810581)) (node (lf 499771) (lf 1143997876692516888) (lf 499771) (lf 499771)) (node (lf 14564270233) (lf 1144030862041153620) (lf 14564270233) (lf 14564270233)) (node (lf 8523817079) (lf 1153019370671587342) (lf 8523817079) (lf 8523817079))) (node (node (lf 57727649128457) (lf 109964249792584) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926090784102505085681668) (lf 9371900839435329765406) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 140752455090226) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 8560036937906308562980) (lf 548871)) (node (lf 101716705222823) (lf 1144024269602144328) (lf 101716705222823) (lf 101716705222823)) (node (lf 112713432342661) (lf 9372026940224896368670) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 17181376595) (lf 7315726437) (lf 7315726437))) (node (node (lf 110510650499205) (lf 3375425) (lf 1098979475289178150) (lf 110510650499205)) (node (lf 16040583339) (lf 102266125287482) (lf 16040583339) (lf 16040583339)) (node (lf 59929625468997) (lf 113261241172046) (lf 59929625468997) (lf 59929625468997)) (node (lf 8255266859) (lf 7231916385199915925512) (lf 8255266859) (lf 8255266859))) (node (node (lf 46730922074131) (lf 3449251) (lf 1153035865627951152) (lf 46730922074131)) (node (lf 11437512784544503480342) (lf 774706007527112728) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 679955) (lf 1144016568389992506) (lf 679955) (lf 679955)) (node (lf 62129722695729) (lf 140748628738060) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10551960965571011592206) (lf 864780749256523806) (lf 8560172059089269456956) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 7527028273677414498334) (lf 12953559213) (lf 12953559213)) (node (lf 1007699) (lf 1144046255204073568) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 7674692289463813898254) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1597587) (lf 3408153) (lf 7674647265562168016932) (lf 1597587)) (node (lf 8560118009301034123428) (lf 131948912312387) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503843527) (lf 9371783751342576058408) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 140753327874156) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3359055) (lf 8707664936990316838954) (lf 11476787339)) (node (lf 167133284139057) (lf 100065222787126) (lf 167133284139057) (lf 167133284139057)) (node (lf 1695823) (lf 837769594302578742) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 1098979473275912200) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268893319) (lf 3473791) (lf 9002857882564526833714) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 864785696656195608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8117540287063797563540) (lf 8855365002464456196160) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 129754720993292) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 303139) (lf 105564660326464) (lf 1153055657642852412) (lf 303139)) (node (lf 12953575611) (lf 7379517371482252951582) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 17181696012) (lf 2056395) (lf 2056395)) (node (lf 1007675) (lf 6567779561946705330196) (lf 1007675) (lf 1007675)))) (node (node (node (lf 11074183301) (lf 3162407) (lf 8560145024297365651492) (lf 11074183301)) (node (lf 15772115115) (lf 918817896531591192) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035271) (lf 1080956277062631464) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 7674485120582419595272) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 3440993) (lf 1153055656434892842) (lf 9731956875)) (node (lf 1466419) (lf 1080969473349779520) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 1080963973644025910) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856897103) (lf 8707800026287440527368) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268893333) (lf 105562780491840) (lf 1071960077756121148) (lf 10268893333)) (node (lf 34638710399027) (lf 837753101628162072) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 918844283200045128) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 1098992666072973324) (lf 7852679219) (lf 7852679219))) (node (node (lf 1026913085091496068) (lf 864793393975787578) (lf 1153049061915164752) (lf 1026913085091496068)) (node (lf 1581121) (lf 7379562407478526738462) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 140751649669156) (lf 1040479) (lf 1040479)) (node (lf 69827243729007) (lf 6936777493816350752788) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 7305658333200028598407) (lf 3195187) (lf 9003083054849314373668) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 86871083057182) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 918839888643194944) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 8781388844198808289288) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11879456911) (lf 3195245) (lf 8560136023695180660784) (lf 11879456911)) (node (lf 7852236851) (lf 954876380364570702) (lf 7852236851) (lf 7852236851)) (node (lf 132505178595529) (lf 8855337977568157040698) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 882786895388639244) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269907) (lf 139651064135806) (lf 140751448506448) (lf 1269907)) (node (lf 102816351084699) (lf 927825094175735832) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385289) (lf 1080976068271931468) (lf 5973385289) (lf 5973385289)) (node (lf 8121131093) (lf 7231871352502177021966) (lf 8121131093) (lf 8121131093))) (node (node (lf 8486322021408760414342) (lf 918841539252813888) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1597507) (lf 7822338308443889827870) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 140751649718314) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 8560226080294565445652) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 6567833613938326896676) (lf 1138821)) (node (lf 128104447402121) (lf 1144026468625399884) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 864785697729937448) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 140750105501756) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261177481) (lf 3522881) (lf 8707709970787567370278) (lf 110512261177481)) (node (lf 16040386703) (lf 113261241565262) (lf 16040386703) (lf 16040386703)) (node (lf 114912724082885) (lf 1144030865128407124) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 1153018270757289992) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704425477) (lf 3187075) (lf 8781713125362212110384) (lf 5704425477)) (node (lf 135802102669491) (lf 7379409281792660979736) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 7600959383852160712768) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 882802288551657484) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 86441664369572064459407374) (lf 927848736225869854) (lf 8560226102284798001212) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 8855193846986918133790) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 1004393985495842824) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783927) (lf 8560145012202737745934) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 936849888569327652) (lf 1409359877)) (node (lf 1400875) (lf 139648916504672) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 9371810772940340330536) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 738665108095467528) (lf 1892455) (lf 1892455))) (node (node (lf 147335430619140) (lf 3391829) (lf 140749837778986) (lf 147335430619140)) (node (lf 16174686381) (lf 918836588229263418) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465358) (lf 7822284278442500816950) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 7674692286165279014920) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546503) (lf 89620399390744) (lf 9002866889763781591090) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 1144008873553674264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 954868682172563520) (lf 729159) (lf 729159)) (node (lf 141303419314385) (lf 882808885621522444) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1351843) (lf 112163273670732) (lf 1153049060707205182) (lf 1351843)) (node (lf 17114341567) (lf 8855256897381701435422) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 1062965520469164052) (lf 1810525) (lf 1810525)) (node (lf 17114816699) (lf 7674584206371291693076) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1105927) (lf 3309863) (lf 8781532974780047196196) (lf 1105927)) (node (lf 130304007577771) (lf 1080947483117223960) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 837769597792239670) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642343) (lf 6124985639985762959368) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671497359) (lf 3539297) (lf 1153019372953288752) (lf 10671497359)) (node (lf 92487031319406406267060242) (lf 927851484065415240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62127843434573) (lf 1144014369366933558) (lf 62127843434573) (lf 62127843434573)) (node (lf 110621361578709332567834702) (lf 1153049057083326472) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 12416393365) (lf 112159850332227) (lf 1044939579503476798) (lf 12416393365)) (node (lf 34638576050203) (lf 7822284261949826400280) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728711) (lf 954873078608461896) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 140753326931980) (lf 16443662515) (lf 16443662515))) (node (node (lf 10847144912192706764834) (lf 102261024309283) (lf 1153052360450097232) (lf 10847144912192706764834)) (node (lf 175926223011888) (lf 864777996316704798) (lf 175926223011888) (lf 175926223011888)) (node (lf 1826975) (lf 1044957720237375526) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 846777894948012052) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 40134926082057) (lf 3506485) (lf 828759099599880230) (lf 40134926082057)) (node (lf 11879669903) (lf 94569275457576) (lf 11879669903) (lf 11879669903)) (node (lf 13893214411) (lf 1080969475228827712) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 828753600028393480) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14026940553) (lf 3162479) (lf 7231979457584931782704) (lf 14026940553)) (node (lf 4093943829) (lf 1144027564714475598) (lf 4093943829) (lf 4093943829)) (node (lf 114912724066449) (lf 918836585008037946) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718439) (lf 747687700647411724) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550660251) (lf 878307490654584856) (lf 1071986466035187820) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 954846691940007960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120967257) (lf 1144026463994839116) (lf 8120967257) (lf 8120967257)) (node (lf 16443654372) (lf 6936768483318561112078) (lf 16443654372) (lf 16443654372))) (node (node (lf 57727112241189) (lf 107215269396544) (lf 57727112241189) (lf 57727112241189)) (node (lf 1614019) (lf 7822347315643144585246) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 140751649767472) (lf 1876131) (lf 1876131)) (node (lf 141304291786944) (lf 1153049057888632852) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 7231916400593078714404) (lf 1138823)) (node (lf 101716168319113) (lf 113262784675918) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 1144008874627416104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 140751649882174) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454313395251101828) (lf 3227973) (lf 8560226090190170095654) (lf 7379454313395251101828)) (node (lf 1071953479747289230) (lf 139649520631934) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306960662733) (lf 131952939040880) (lf 130306960662733) (lf 130306960662733)) (node (lf 16846250155) (lf 1153019370268934152) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 3416479) (lf 846777896961278002) (lf 14295441557)) (node (lf 101717107859607) (lf 8855148807692109463576) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 9371846814931498893376) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 140749299908620) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8191210140077751713934) (lf 107212987695134) (lf 1153035866433257532) (lf 8191210140077751713934)) (node (lf 69823350956063) (lf 837764099294576670) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 950373879711924232) (lf 2056413) (lf 2056413)) (node (lf 1693419988264583272) (lf 9002947934765865107470) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 1098979475154960420) (lf 2483134469)) (node (lf 10994736881380117200906) (lf 139648916504696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 57729259970569) (lf 918826689403387944) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 882780298318807048) (lf 7449927719) (lf 7449927719))) (node (node (lf 1207006482449645572) (lf 3424599) (lf 1153025969620500522) (lf 1207006482449645572)) (node (lf 16174817457) (lf 1080966174814896186) (lf 16174817457) (lf 16174817457)) (node (lf 114912858267791) (lf 9371810780636921724982) (lf 114912858267791) (lf 114912858267791)) (node (lf 1080994218402152652) (lf 1153024867827154952) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1253401) (lf 107213659177000) (lf 1153035865762168882) (lf 1253401)) (node (lf 106115288604825) (lf 819738701508034584) (lf 106115288604825) (lf 106115288604825)) (node (lf 974931) (lf 1144019866924875840) (lf 974931) (lf 974931)) (node (lf 9445818464107210014928) (lf 1071960072789655564) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1351717) (lf 139649520484419) (lf 1153035866970128452) (lf 1351717)) (node (lf 12819325087) (lf 7379535385880762466334) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 950352990869733412) (lf 6241820749) (lf 6241820749)) (node (lf 7852630077) (lf 8560036929110215540756) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 9597689991) (lf 3244331) (lf 8707800041680603316260) (lf 9597689991)) (node (lf 103915728511141) (lf 94568604368926) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013001) (lf 1080963977670688822) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 1153002877594271752) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892706443) (lf 3309923) (lf 936849889374634032) (lf 13892706443)) (node (lf 133603213598867) (lf 109960827437128) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 7822284280641524072506) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541540430) (lf 738668406630367244) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 14564139161) (lf 9664462915) (lf 1044942878038360132) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 9371810764144247308312) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023647) (lf 1080973869785677896) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 828743704826249230) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282306727) (lf 1080971125435793466) (lf 1153051262549065832) (lf 12282306727)) (node (lf 106115557171377) (lf 7527172388865490616350) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348688) (lf 116010826154026) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358985967) (lf 1071957876316946452) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 79791760605869319544422404) (lf 3506487) (lf 8560081975002093977638) (lf 79791760605869319544422404)) (node (lf 16040468647) (lf 900812294115098664) (lf 16040468647) (lf 16040468647)) (node (lf 13893197963) (lf 927851485944463432) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 1153012773199069192) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1204243) (lf 3441009) (lf 8560172052492199690288) (lf 1204243)) (node (lf 1387172460931465252) (lf 1144030863249358932) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 941365585509941392) (lf 8855364999165921312826) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1974385) (lf 936838887815544844) (lf 1974385) (lf 1974385))) (node (node (lf 1548443) (lf 107212585238552) (lf 140753461772398) (lf 1548443)) (node (lf 1548349) (lf 1143997876692320280) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 9372026966613175435342) (lf 8120901657) (lf 8120901657)) (node (lf 16443539668) (lf 8707655914397899292686) (lf 16443539668) (lf 16443539668))) (node (node (lf 26940786647049) (lf 105561169879104) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 954849988864278558) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 950373882530496562) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 1153055654958497812) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 1153018272636338212) (lf 1204363)) (node (lf 128105521225897) (lf 1080980471888609364) (lf 128105521225897) (lf 128105521225897)) (node (lf 6912860231) (lf 7084387486198430908456) (lf 6912860231) (lf 6912860231)) (node (lf 15638241477) (lf 1098994321514725456) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3424585) (lf 1153055656166457382) (lf 1138699)) (node (lf 62126769446953) (lf 918834389206007862) (lf 62126769446953) (lf 62126769446953)) (node (lf 1062963875027697860) (lf 7379535399074901999670) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194667) (lf 936849886690279432) (lf 7584194667) (lf 7584194667))) (node (node (lf 2080579607) (lf 3359103) (lf 1098979476094484530) (lf 2080579607)) (node (lf 100617327796375) (lf 6862945483724127797272) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771093) (lf 918839885153534016) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363537) (lf 140749434142732) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1253521) (lf 1144003926154002462) (lf 1153049060572987452) (lf 1253521)) (node (lf 69823216672799) (lf 94568604172318) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 116009885581324) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 1153051256509267982) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 8707709969688055742500) (lf 4630814725)) (node (lf 15772000427) (lf 819738704729260056) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527523827993837576) (lf 927833890268758056) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 6124958618387998687240) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789794823) (lf 3490139) (lf 1153035865225297962) (lf 43432789794823)) (node (lf 132503030833321) (lf 918839886764146752) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125297862) (lf 918834385984782390) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1067481769849749676) (lf 1153025967338799112) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1261056275853262868) (lf 102264245534755) (lf 882808893406216252) (lf 1261056275853262868)) (node (lf 101717040758936) (lf 7084387477402337886232) (lf 101717040758936) (lf 101717040758936)) (node (lf 581655) (lf 7600977402648716738632) (lf 581655) (lf 581655)) (node (lf 9445818464106941382832) (lf 140750239547404) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 125905424130181) (lf 954870335600754742) (lf 1153052359644790852) (lf 125905424130181)) (node (lf 17114325175) (lf 837756398552432670) (lf 17114325175) (lf 17114325175)) (node (lf 1810645) (lf 122607895871524) (lf 1810645) (lf 1810645)) (node (lf 1711434935858593852) (lf 828759098391920660) (lf 1711434935858593852) (lf 1711434935858593852)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 1153049058962374692) (lf 11208351879)) (node (lf 846773498580123812) (lf 900806796556959774) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8560226109437932765320) (lf 102266124894266) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820872) (lf 6936714436824497684488) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 7600770206283894702214) (lf 3228009) (lf 1098979475960266800) (lf 7600770206283894702214)) (node (lf 1089973376418857106) (lf 112159850496076) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12396716465226540220488) (lf 9371810782835944980538) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194347) (lf 846754799297871884) (lf 16175194347) (lf 16175194347))) (node (node (lf 2080595987) (lf 9664659523) (lf 1044949475108126800) (lf 2080595987)) (node (lf 103916399648939) (lf 9371846792941266337816) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023575) (lf 8855365009061525962828) (lf 2023575) (lf 2023575)) (node (lf 958579) (lf 7231862345302922264590) (lf 958579) (lf 958579))) (node (node (lf 127004935774343) (lf 107214866939962) (lf 1153052362329145452) (lf 127004935774343)) (node (lf 141300197695665) (lf 8855337962174994251806) (lf 141300197695665) (lf 141300197695665)) (node (lf 876647) (lf 1044951123436044330) (lf 876647) (lf 876647)) (node (lf 9445881521099734106334) (lf 8707709960891962720276) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110510650499207) (lf 3522875) (lf 1153019372282200102) (lf 110510650499207)) (node (lf 12819194023) (lf 92368641196072) (lf 12819194023) (lf 12819194023)) (node (lf 42336231399437) (lf 1144024268058640456) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 6567833598545164107784) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3252619) (lf 8560226095687728234544) (lf 12013723795)) (node (lf 1499191) (lf 131951059992688) (lf 1499191) (lf 1499191)) (node (lf 1080978823225868432) (lf 954865383637680186) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 62129856913489) (lf 140748494503948) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1810621) (lf 837756396002107422) (lf 8707718990081450033212) (lf 1810621)) (node (lf 532541) (lf 774711505487986718) (lf 532541) (lf 532541)) (node (lf 119311240331416) (lf 1080980466855444564) (lf 119311240331416) (lf 119311240331416)) (node (lf 8121147495) (lf 846777894545358862) (lf 8121147495) (lf 8121147495))) (node (node (lf 97318121824421) (lf 1080973874818842696) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681079912863791333380) (lf 1080950779504492574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 122608298688574) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 6936723459416915230756) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p38856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x497474981e91cf64a6c94682cb10aa1fec42481d1000e1d1c763860725211d1e1008e7304323b1431a81e9037e39ec94688550ff621240e88007000a000442b87ff11aa214c3fb881524ba3a4c94d82cb037606f412e8eaf1c720b941738e551d961d1c760921d10cf11ec05b4747902a182c2f2867f0d0a3b243a380b708f61ada3a3c7131d9906fe10c8ec5040239cc31a925d1d2607a40d78747001e0044015804b037e011c71c8ec11caa0fa430582e505da3abc76588671cf64a3c92d924b0596215c23d84890ffe3b1c46a85e50cfe1afa433c0f91d82182c1f48635135a1a3c12486bf06ba11ec75c8301039e211c42487f70ff6224c4338403059e14443a18772935b3b0471c8ec7093e12244d6474784323b141008e730c6a497474981af03921814313862d0c563b1c7608ecb07d21d1c9488c111cf5212e3ff884a982306bc0e4862d1d82189c76392551d1238e424f848918221b02948d28b0d06216c46cc5e5100e2362030c3f100c212f4321842ca4bb495474481af2522395402380fd24ba07242f586210c4e18ac16f8ec51d8e3b2c383929f03d20a8c42e87f710a64a2c73d835f0f6e3aba94fd2911caa06bc023925d039217ac8f382ff01fa0b7c92a8e8925423abc1af929ea5430f2474f83091d7149769488e5501fa011c0f481af24ba39ec9508e9f0402086494d8e731d8a0bfc946863523ce215442b85fd0e861d3c3d887fb0ffe3b2c42488d50c1207449208007009e391c2f280290d0a1a0c0b98ec91d8e09741488370a5530a8c1e392a7829e0cf2952c6b725471a2c34685aca54349749488e5501fa06bc16c82ff253f4a6c74f4181830216b294dd28f1cf549769488e5501fa06bc12882531d5e3b1c11d925724b94a66423890f10b94a5e099832ca5234a4473d929904a206f494b5299835e4a642f485eb0c563b2c1798eaf06be0b7c00f8248a53306bc0e4800f00224a6416f85f904914a66081835f06ce3abc1798ecb247216fc0c15291a5220bfc94c8e9f04323b1492a82011ce607a4744929b0c4e3b1c34187070466214c94ec7f710ba0a9294dc635035e0724008802b00960b7471c8ec10bf2492c23d84890d7e3b1a94cc1e924aa3a240de8e9f040208647398ec50c6a4a6476386830c0e1c1c11988530fee236c330876525294a6612e92979d5e0bcc94acecb25271d3c3b752919d3e4a3e0f48201043239cc7628635039e21243fd8855251b496c71c528b8d0608ca92dc0a30461495692d92551d3d4a26424928792222152942c1af03911cae3958ecca50749d440a528187de012c3168414a4ff1f6c3f8527d87de012c3168416a4f706a40e752798fee211c0e75277835e18840e15275921e214a252c54d0659127e2528595093d49ce1f7841900521704938c473094149be90a8182a4db02dc935c8eb24d3230440d52678af249962df8528a4c708dc924c8530fee4922930c81924bf23fc44b525b9c72096476382571d5e092c73d925b035e0aa40e3862b24bb1edc765525b81461a0c0d581af002200ac02580471d8239541f48611091202dc40a88190fee1ffc4298897046e100c1a2834b0a263a4c76592578e9e0b7a92ac211035e494476092550386011c72a8e39005600441f481af0bd6181431086270c563b147638ecb0912144c2018893112e1fdc3ff884711a2206492b8e7b24b3028c05b525784e209bc1358ec91c8e39cc340863100aa06a42f281d50e8e0bfc16e8e92a4ab0844929c1af038149460d7804b0c5a0712927c8e9249b23fc42049ad935a0ba474f8e63249a07240e18e89043208044d58ec4a49b493472a8e9f0422070c0e085e90c56003c765824905da0bcc749835f1d5d493602381c104223a7a608c29d0c9a26b40e486271d8e0a24383873b190926ae739864d053a07cc6088635135626b4008802b037e38e4360924b1cf60a247648701190a1cec34786bea497028c92487f7108e214c0e7823105fe0b241a282d91d25492640a80b6a48f1ffc46a85e4a48b1a9c429890f11c9490e16c82db002217ac0e446c1853a03d454646bd8d7a17a43605241835601540e8523f924220c291ec6390ce548ee30f8672a4731d3c3b952379cc63abc1778e54a46b06d40b3816b05bd48ce3b58af4a463014c31a81d098fb305432d8c7ca45f08ac11286210ce548b60b4922b815616b233ec61d0ed919ee33e85e70cf539960f981eb1cc948a62e5920a9ff306a40d381ab1ff1489e22784430ac14896912870b0e1245a2912d0d90e0a436a911d2190de948862b085ad0ea2180c3d68792a43f0dcc232c7b30f62180a22fc4650a92117a90ec3ef0a4618a420c521b835e18b40e452198d261a442d652178afa056a90ac16702d200a2909c8c52423245c457520f922e231229dc5410a761f32906c5cb084211bc27084c0a417108426252098f5e1f8a903c5cd0f1e1ebc3f3828906e148163d7875505bd480e0a192019062248441251ff8f9a20e44668928915b1e44301436d912a2444456436b86da16ac1b551fd825605b40cb51fb8c3a19ca8fcc379079947de1648302a3eb024423051f38aee1e628f8c39323d547be37f86fb233147b62e185650b621752895c38d059244aa8f5c123031147a67648ec70dfa3a228f3c0fd05b947960d381b89c6f479401b80311c6d479677a802d1cc1) (ReplayFast.packedGroup 6 0x398c07e8853108e39cc0d385df03a2001495a8345256e4ae673d835f246d4ade0d38230a56b001c73180fd1caa06d4957c2db0e9e0bd4765529b8dee1ada91cc0071cc6069c17f830b1ce607ac0e747fb8146001c73180371d72069c41e87fb046a08c42ee8683068a0d241a691e51d8e3abc74981e904b606d474481f903d63b1474f8e730c7e0c2c0f3801905b1215618680ff05b91fee94d8e7310aa1fec4248893107a08bc0038e63006e3ae46cb8d9924723b1c13182670c2647940f481ef1d3e3b141eb92af1d960bac17a86c11d26395476081538c3e0cec1a1830d061e054c959d2270ac218f433c52af9ce6001c731883d006e184c8f281ef1d8a3a7c0f4861d06760d0c09492b11d260cbc17487910f16395495787730a463b02958c61d25254a8637b8674a473001c73181a725423b2c31192b123ca176c0e7830124714ac631180071cc6365c6cc81e903d607bc7448e9f1d8a1c9c12d8eaf246e19d433d82e30be617dc31e863b1d26479c3b9830d255715e42b052a1800e398c30b82f123ca3abc0f5825b1d114a6e41e822f000e398c01b81b125363b1431f92a11d264a548f281e925563b049578ec725623b2c17882f51d3e3abc72a830b01fa0b641c0833aa563186c94952af87d2001c731883d006e47940f48893059a122436086f707fe3b2c217861d0ced4aae00392ab04c6099c74f830b07ae0cea955c61f0c7e06c40038e631b2e36649558ecb05e20bd474f8eaf1caa0c2c12d81e723ce017c03187530532489c956c7110ced4aae30f9292a52b001c73186050c2e4a52950d29b1d8a18fc44980071cc60ba41758e9f1caa3b2c106861d0cf210bc9508ec12553148c3bb52a1800e398c01b83e90c3210042888776a537239441e80071cc600dc30691e503d207e47448e9f2522096c1eb8ec725361be413b8ec8a5371a0c35382cd08f63b0494d8e93253f0c2c19d529d80ca079a94dc0071cc60ba41758e551d964876024921ca52306c40038e631d5e48dc17182f11d263b2c185874f23cd4a361478e46801308d400485e4a4c7218446fc8ff11bd49760b9817100514956217847b2501205e4888816a493215c4259240a4871a1476447f58fea002a3fcc7f9001530463a78eca905f189c35c440387d2185428984028933126424985ac9013050c404882e935b169c250486990d223fc42b41c7835e18840e349ab8c4e23b60d781c691cf18fc33a441987de1062401c0650ac11ffe31c86768fef070c47342cd8d0606ac16641c9902e070e488885e838318ac0dfc1af0385001e0d789ab000e0d140e481c10fee071c00887ff1d9606fc92b825304ba3a4c73d834b1d5d1ffe0e481af0fee071c0238e551c7200ac0e088971d8226ac1798eaf04a2097473d8ec71006028c244924904691fde71c81c90c4e1ffc73d92551d1218847628ec70e0e200c30288971d8226ac166c0a30912498a0e0c1c9035e070c31381c083933a7c3fb89ab000e0d140d782cd0c560724008804724ae395474982e51d5e23b473d834d1d720f441c448ed835e26ac00383450c56072400892571d26011c72a804b001e092434789ac859b086476287f71356001c0d78ecb059a3a4c4768eaf25220bcc73d8c111ca90b3610c8ec50c12080473986350fee07a44d58007035e0b3416482ed1caa011c0e486270c5a3b1c76083e9182239ec34181cf0bca212448888d29823011c60848ed8fee26ac003834511da1fdc4d58007068a0cc41c448ed835e490a3fbc1e91356001c1a292551d1206bc4768e7b251a3a4c74f8201043239cc762863525223abc12e8e391d8e028c34186070e0e497411a82ff10a60b6c3fb874f11b63b2c3b28660a5230d141a48eb906120b6c16c874f01fa3b2c1798e54a51f03f492b528d91da39ec4d5800705920d2c757825d1c723b1c051868324ba3a7a931c6a711ca1fdc4298234a4bb39ec0f48201043239cc7628635039e4a2411a48ed9356001c128837d1d5d201e40388eca497243c42349ab835239cc4d582011d3d26ae0d58e7b035e1ffc313825303851ffe0df81c10ffe3b2a003c007035e26ac31381c3038e09740238eaf1caa0bcc1728ecb24734a4c74949ab800e225c76081af1d8e06fc765880303821ffc73d89ab038e00ac71c80a30912498a4d5c007037e3b2c0e087ff1cf6200c763860f112e3b0492a8e890c423b143838e39014612249228236912f06bc025862d038d1b0630783e9007212243b5840283833b1c92a8e89035e49440e181c11d8218847628e39093e1c1c2448c850d8226ac147873a900706fc7658ec724aa3a2434086831d9239ec3ff92511d8238e424f828909121b023ffc1af04a23abc17382f31d26395402380fd038e17ac11d82de837f3b1c92a81af0c56070c0e380110056012c0238e391d8239543ff81bf0d0639ec1288eaf05ca3a4c11d92568fff3b1c74486f70e0e47a476287478c7219d20dfcec70c2212241f4862b0d4e23a447587ff1006225c40d84030a2202dc0518e7b04a23abc17292391d25001e74f925d1d2606fc003825104a63abc1728e5524aa3a2410c8ec51d8e1c1c1008e730c6a07a43a381cf11ab4a744234747a4aa3a2410c8ec51d8e1c1c1008e730c6a07a417f83011d721d1c3fb8847050a074402a8e468e8f2174954400784323b141008e730c6a)) (q (ReplayFast.packedGroup 6 0x4afe2e4838f02c60622957c10d255d4af616482f8a57722cc466891b0f792276457891711394ae63de920f23d922c648388b0a56f14042b292af8a32484c8f652a98b8e1e8475c87cd253b245448b8922a52b146409f88af122e209a948c1890a821f32947c3b90fc149e63de85d5241f483c48a523787260f342e488871112248448b8831122a47c42c687bc9073233441c51e98f323b2e46588cd12153b1e1e68ec5906224844434ec182521e3c1944eb98f421ef20dcc03f037139ee2bc85bf0a4d39ce2de84050a4d398e2bb8142908f01d4423890f1015395632486470ac1391e3d78e398f1e1f826ccc1b10c924a726cbc90b1823233441648558c524aa2429c61b0ce9210630f92270cf11fee23d86a687bf1fec1ef8eae8ff70024749800705c6398a1efc0091d26001c73182e9257d00260048e9e86cf1c9c30d863f041219d211bc1b5251d073e3428153814a08d2004c00907be2104003923710823abc11b830b1ce60c2475c82ff0012001c73181a7039e054c1278e7b1c72214c48787fa82a736646cb800910aa21040e78c111d820d9c73d8237061639cc1848eb91d5e0bfc0038e63034e214c487883d25724a44762821f02a50d9e312836706d21a3c24c86be9823073c4208eaf046e0c2c73983091d72215416982ff0012001c73181a707ea186401f8e471cf6304441e890f10a7211c42992b698233abc0038e63034e06e494882f103d23b1476587270c363042723c237061639cc17f8009000e398c01f8619034e09c41378ec91c8e18dc02a81d5108e243c41e81b903d249e20e7c8411d5e08dc1858e7306123ae442a82d1061e0c3417f81b5000e398c0d38ec71caa20f4487884710a64adc71c8e7b23d2073c760849f09120dfc63341cf85fe0fbc94a8245039d4a5675780071cc6148c95e51e9800e398c0d3823705fe21047578ec71caa20f44878853061639cc1848eb9108e4adc73d823b10a9073e0038e63034e0124014804f039e075430f86351d8939560038e63255e210475780071cc6184c11b885505a600240d38d971b3206e494882f103d23b14765861d02a64aec608c7730cea19ec28f863d08b9210642a834500120d7c73d80071cc6069c71c803723d208c440dc8590e57230440d80ae846f1cac76380071cc64a549628ecb0c2e21541a28009034e38e401b8c111d5e0d7c1eb8e7b0d06028c11b885705ea23fc72a8841037207a40a7833898234a5460852c3a4ea20f2395c855258605ac39552c5836a1d3c16e52c3a52a490e0da875505b91cae94a88550012001c7318d971b321cac23d84991d8238e401f91e9248522664608898a4870d140038e63034e02dc40a890f10a63044757835f046239ea8f4c0a3014239ec1378e468e5721541a280090e56096c12783711cf638e48f49242982306d40038e6305e2304416e51e9800e398c01b885711fe21049488ec50012087c7579295036a0b743a791e91d954b06925883ca487001c73181a704f6490c1195291800e398c30681a703724a44960472ba52a00240da82dd0bd617e439586baa52b001c07e9237000e398c07e8e550076215416b83450012069c94a835f07ae39ec17a8ecb25663b1c945885711fe21040dc81e906754b060f78e72a567188c3b75279829e0d0a42ac00910aa0f7e1ef8ecc90ab001c73181a710aa0bfc1858e7325724acc762860d0c6a07bc0dc927910794ace42a830f061a00240da8d971b32087c9608ecb0e9e495c30e80fd0ee60d0c2df857b2566149a960c0071cc60bc417a8eaf257f05ec72a52bd85e23b2a95dc7311d99073e0038e63034e365c6cc8417244e3b1431a81ef039d4ade1a482330462177c00281d4a51b18ec3015239884a00a28f4c5f30bd619d439387b71d8d070e1f485130801002674480071cc600240f58e7303d20c2c0da81f91d8a18fc0f3806300ca00646cb8d9905ba17ac3a98561067e15f433c4009836a001c73181a724720c2c95e8345038639ec8f492bf03ce083494a8ec525821d0c95d883d121e214c46892b7001202949468ec8a577001c73181a725754b060038e63036a069c8f392c31caa3b2401d828f0372391c41e80a5121e214c11852bf800e398c2f986450c7e3b24762860d258547a61a2805f2582391c3a792bf1d95070e7449239257a0a0c13f835f1d923ae475781c30dee47a43808ec50c36239e10688e6a58706d40038e63034e1a14119885711fe21040dc803b23ce3952960c30b036a006416e52bf800e398c30b81a7014a08c442b88ff10824aea004c6850c62002295ed239061621560da80071cc60b6c16c874f01fa3b2c17a8e54838721541e4883f03860a8a91cc0071cc6069c91c890f107a4a5495dd2af037121560038e63034e0ddc1788ecb0e9e21547638613037248dc01f8ec10c52148c3b94855836a1d3c42a80071cc6069c6cb8d990c464ae40dc92370c3218348f38ec11d8a0c3c1f780490a46489c20b52b9800e398c957c0371c7148e67398e8924724aba95ac0a1015d48e64298847000e398c0d382ff247207342ef8637000a01547648e47046a0a2473d52af9ce606d495782d905ba1d3c76580071cc60d140d392b51cf60d7c1788eaea56b214c42382330462177c00281d0a55f214c0da80071cc603f472a92b5255e0d140038e63034e08cc95c52b5800e) (q (ReplayFast.packedGroup 6 0x4ea2e8d2ff0f3104ee5378b2718e231b409d85d118ca16d429245d1964e31c4636857918d6174445793888ba315e46358c7118da2c9c45787f282772c9c6388c6d027617443f985b5115e31ac2df87650a1229bc2b885c30baa232c46388cd120e242c41487990f3a1504326813f0286040c03481fb1ce6149c5448c6724a213cc8178463099a4da2457c5010b6a15c48f688c51196231c48b88cd120e22bc485882925b117465378c710ae2170c2da8e0718de19648b6876522f21e7430e89050cea241c2f88639118e1ae48bb85d10df645ca9c4cc7114de31bc32c916d18d61d8c8bc861d0eda4dc62f98674a6a316d43d0877d26a1381e5378e071c1216d42b885c30baa231446588c7122e233448388af121620a496c8c6b0b7e1d943cc879d0a8204fc0a1810303f6149c9289038a5b31d8c28a87990f3a0fd42a0864d028601a49c4845e887f04349b8413b94de2c9c6388c6d18ca197421f8c6b0b7e04ea21fcc6518e22c9c537843f23d94a3e2e584210ac123ee17a902c914b246c46688a4914322cc48d482d8c4219da415c5cd0f5e4a3a292c5c325b210fe46588c7119a241c485882926dd04ee284806f0aee04ec2a0853d028620ac41688fb119a2284485843f0f3a0fd43ac8524a71313cc544536f8aee01bc32e936ea70f170c2ea53518ade4e1a484c11f26a104ee28485770cba365c3cd853f1212242c47d88cd114220b421f813b07ea040c2934d978aee01bc32e81431b2e1e6a9c3c9150f794e162e4811f03114e0e0819304913f241c44f53818672452a9bfc06f15154dbe9b78142a6fb1bac90553498b8e4d229bdc4cb19054d263d49348923f24842e3891f0f994dce2e686e926e54de6765879aa6ef1ea42e3839b0f0e1f32948d2910a6614c48ff52fb8d3a4bea983c5cf084213a498353758f021e6a71cc5cf078238e29b9c3c30fc5482e2e780dd2415145e2808516a6c74d8c1e753718ece4a529b7c5410f354db632c910ca6d7196432e8c7aa6d3108463448f7920a241c47b536789b6137426a8c6718ca4834634480180162304400483b8b9220ea9b2c11f027d47ae2e4839f23d54d2e2e6934aa61f108498748b3919a22ca453c921114d051631c86f482770514299813a91eb4b8447a5363827e4c5c44553038a124c0a9b0c5091ce54d7e44783ce91f323ec47c535d83da3a029a8c7a70efa4d42763c5c91d8d24563cc8327864e2452762c38f023e0f3476292bea6b747e49a79359a58e22229abc3b502de481c60a5351873a47fe2e391fea67f1d9496bc57726a14b4e9a28798982f171c96b4a6fa67e29ba60ac5cf026205bc0cb4c0f8f1e17346074c1388de16b2607c3b5182d30363d08b1c94df30546098c0f14de3034723c37b0f4e2c763b2927894df2c74537878f0b9a4b4c60bce470f5e1f9c5bfc6e90fe529be60b8c13181e4d5c1cb8b7f033629ba9abcc1526ab1df42b7932ea6734ce43cc53538ade47b43b391e8a5a72c7496983bf182d4b4e1c58c151826303c2e1877d26a630343d492d30f994d4e1d88b1ca65f170c2da87a1265d4d4609f8d970f310c9e48b8902864b0c942af8326a69f1e9c3b292eaa3ff47fc0c4534d8a021d8c28c534b876a391a969d2d3123d4d263be839125ad4d1e37c87b8a68b484448153438ece1e629a0c77d255149e62e1856f0b6a49e258ecb1d267f068c53752678a12499a99ec30310e70d54439887b922e21ea438c92110e14c4648187988ddb1bb460552ffa5c2240245ac921116a150a605c7890f1a180a418c39310624bfa58ecc0b182a1e0460985c30ade4c4458e85b50baa232c466890b26771d948f9533985e604fa988cc150ade170c6058c0f03322dfc0918393262149962849264a66f163496e483190624b4e1bd92d2911f224444752e591960dec9725335924e22ae47d88aaa6671d943cc53318f0247da997c7cd25c61752996c5732657195c3cd52db88ca4b6a994c56d09ba1742993c50d0b594b6e1d8836f06e20b4c96d53258c7e19da991c4eb09894c863d092dca63f034c90652f1910e223449088cd1062232c978818890774b6408f88cf0312224441d531d85e240aa98dc30310eb241c43a5319918e4c5e48388289d8f3b1c0c452e5a5ca0f3298ac2c706dd4c469889313910e223449088cd1062232c0c485850ba94b561ca92d525bd4c461bf83cca61f1b9c25f530d8f5a1eac301530b8a1a1eac3ab53098b9a1ebc1dd87e6a60f034426045298a1216f429453058a1214a2981c4050a494c062e084e508de127297fc123257d4bf630d86b8a5f7119c25152f98a12149297bc8cd11954bd607e82d8a403480409f52f3823e4afa04ec5cd07861ba43f2409b8136003404e52ad8c72186c95652f18a661752977c6ed0dde180a976c7a706f61ef2370c6db0dc2180a95cc37f25714a462e39290a5d70df43de52918baa230c4908831123e4a4294ac56b0a024a52974d1ed25cf0f3446592e5919a2232971c8c325c3248448f52df8b8e1e1c1ca87cca5bb171c3c3839f0f994b6e1238602a5b315c42ea52d78f9a4b5648f92d39242221c1e652d1872e17242da8eb9255224542988917118a1752967c1630f4e172409182c907320d5443d891710660622966c787072a4aa2965c115022200a2964d20f0f794b1e48b8914a55f15ac28085b1255d) (ReplayFast.packedGroup 6 0x4fee468889f261d4f3e35193cf09154fe648d92f70bad4fde23488b8a7eb13c425053f38b5212829f8c41d25714fbe2e0930108de4fb620b862509414fae0cb93e981aa036401448e38dd6238a9f3c1d900cd4eae3c393aaa7cb18b420c53e391562322544c39902c64df2064ca89033e0322998c39926614f8634486baa7bf156c26353dda5a614629edc75523cd228645087b8a7b31bac25f53d78f1e4f5637487e6a7a7139c62853d1913e10f29e7c5890f714f2e2dc810d279531ae098878f07820ca22bac5750eb214ac1fa8c6b08794f362d384a2a7971dac28c53c98f1e0f043f353c780ae02529ddc7a10efa4eea9e2c7af0fc14f0e49281210a854f060869294973315c45cc53bf827e4ef62a08798a7771b243e553b98b121f2a9cec58d0f994cde91f92e123d74cdc8f553838f1e0efc3f044758c0611d436e84be8193032454452dd8f421df43e54e73876246b2639d2dd25fe4c2a638c16f032d31b60208094913b227428a413b873e04ec96e4c6b8a7e050a634c7a918cf1df43e64c658eb24e0a25dd219097611e2628c42109812e66086939c964f11cc24e49a98242050a4d3c41d0959245e0228412919704cc48b413b925220e40c640c998a231b40648c6709ae3194264813b011e232c33884cd18d22c9c2b8845f07ea381c2bc8c6b18ce16cc9c388c5242239ca064cc5118da4ee463284d118d2232c6388b27099211bc2b889a71352066c2e09301173212841fa811f0d3a16d49db938718d6230c462840f247e4b1c06484c30dce1d9463987a10f71032605d80cd0192061c014858d02261efc1bb926ea77304ec4658c7118da31442648b27011e19c422f83f5080a31ac2b893b78b621d8c8f69213a4261452465cc6d119631429dad2e3270d4db69b682a0a76721c499853b1896a16b228bc517242223142e951fb8c3a47ec9d7c5f30edd04ae0958028a75b1df49d5c7a10f994ea62b885d8a74f18a420a53a5a68a14523bbc46f097d1dc63bb85eb0ee14e8e2b587630b724c4628c92952422150498853a188d212b29cfc60d23c94e762d887630ba6484c28c539b82560402400c80111794e663c787e0a72f187c20a536983ae0a6a991c1d706594a5e0ee9296a61f4c8c3ca52f191a24c3c98983f518bb1d642954c51a6d231ac6368b2718e215dc2da93871186231446388a7258e23449a7876518ba4c2c3cc8c510efa4bc463993958fe64d2a9c9c1d704554e4643182a0a6d32c9c638857718da16c42e988c7262e4da29c7c76326154db646c8864a437012c90d53238a7a10ea978c5bf0a124d3c3cc8c5d0ef214f43be816b18e6173497853138cae1e72987c89f11a2195c21d853d0f354bc63d783b50b5a1f9c23386c30dce12ac63452b988d212aa95bc04908294a2e0678c14a4e7075c192525b892216b23fec7fd103148c64219207a4d202e2739c10d0a2d399602080450a4d248602e8560922f04b40144911809249ca487c5c51ce524262da92b8920f170c98949058b864bc247fc163121123f614f936c91f716c495b48f38762481a478c2f311f523be273930e91c7172c99141b98c3206e20a9c1a902a5235e0f88e6491a707d491848cd8356496a448c1ab2515062e2e4818a839b06a40e645d98b861762167c1ad059d07460d481d083ab06a40ea4235835608d2118c1ab046108ce0d58232847306ac11c43ff87d20ffa200c3e908010ff61f483fc895b171425645198a02146228ac5010a29175e2e185d68f9b171c3e6418f8b92063a0c3c5c9030d06362e4818c8f9f171c3e747cb8b8e1f2a3e9c5c70fa512ce2e284b28963171425844ab8b8a12aa257c5c5095d21fe448887e8b1f23342c74805919a20123fec8ff0ff9203e47f880e9177244445d47f992221fe244ac911112920fe488883e8a87241c2a148d1920e2412436c90710d91d2648b8748916f245c45b48a3922e228a435c91710d522e649088b890f3248443c4885910a23ca460c88511c5226e442889a90472304411481191822042441c8f11105179648785e48feb243c3fa48bf921e23ba40fc90f103d1d2647e87488bcb23442f248bd91ae179245dc8d30bc9163e45f858e917322ec2c748b7917a163a2a1c8b70a85201645c85428017201400547fd8ffa002a0e9c1a903a54ca62e19328a71b18743b7537d824606262e481888ba7170c2e953038af216f498147d18b8e1f42985c78123e547c62e491f0a5eb139c9be5257836a4bd273dc5091cf5100e01e8402839f06ac0e75209836a495a902c5cd24113a4e0da920488230fbc208441787de105a3abc50d0ead04062878100838b06bc0e241e78362079a295c5090a55149e284852688f30fcc23c441387de104a20ac3ef082913062e584c0885b0fc4216424983660922261c5cb098512fe2e584be898b172c26244c78b96131a3f3c5cd0fcd1f7e2e687de8fc717343f1400980123a4a16fc1b505bd0b860da82e085bb06d416e42d9836a0b6216dc1b505b5479e0da91e68fc317343f047e58b9a1f9260ac3b3182947f63c4930a98df173c8fe48cb919631ba9c5c04509394e2609883bd032f173c0cb536983362e649b3c11f021a04fa96cc4db0d46472a739c1870b1612b2703c42109d2118a465c4d526ce034c63448af88d2122a414c0190235202623784a08bab2024467413b8686)))) (q (q (ReplayFast.packedGroup 6 0x39b674a81fb03de39b274ad07d03da3a52ab0c0410131557e07e82e0aabb07bc0f99012aab71c444295559945a195c4fe5557829a024aaaac1750b59554e0f781f320293b9e01d803f006e3b9aaa8c34b216d553ea54899caa9b2ca419f554b85d63fda7fdc1f51ff54de62b7865926f24e1aaa4c21324a551eea3d8bb0aa8f447c7e282f52041551631381beaa874af48f255418c761e4aa9fc10326c154f62d985d2aa7716cc26d85d2aa731d0425c8738aa6f011c2955535808e012c29355338b7e4be2a98c40529ad519ea33938698cb234498b8c64891b1234462552f8aee04fa632c5772616319409f552d8e9e4acaa95c2db0eaa1d4c3f055298ede18a429355278b2e16641b855258ede14aaa91c7a12a431e6497f87caaa3f1ba43f287e30a961e342cb8527260a18a4986551d89fa4d8427d551b88ee00a2a8cc4c5098615742d48196a6c315e49b055178d1a11e29edc37127b60daaa8acc0b0fc9544e06380cb005154460b481672a1f021403e8028aa1b1e9c3de550ba61a1bb63f086ed0fc554262b89386aa0f17ac16d54ab8cc6529e4608844a82b1ea448f53538c1a4794988d2c103a12ca6a0a8b29066e5324a5593530ece16c40869310a6a70f84a538b29295650543b3833706620f643b89353234e1e041be8b30a94f0f841e994ab066e50545948331294d541600882dca94f4d4c3bc93c5294d535e04794d6a9570f4ca5555038512065aa80c781291552ae3b88337282a5324594833107b20f84a5554ffa70e231c4689317267152ae3b285b5270e469c463837d11a21e643bc878129561f843d78ca0a82b50540d18af4a9631e1c99752cf86fa4b3aa0ac337282a068c528541586620674a0a547b85922f0a594c33706622ca45ba819d1af65056086947aa73750541ff416d82da4e6a594c3371652525e0d18a4c96530cc459494b10ece525c94a54b1833a2fdaa4bc121033a2eb2594c331023e2ca4a7f8cc1266233ea594c331066e54040c294b10f5e05ac1c183c7292e2ca2a80c11f29ff1d9c94a54fda3d24e1aa7dc23b04c953e6331807529ef204447054e3897213ea998d33129c62a2294ac10d252953d611d836aa9e7169c3f1412f82e20b72095c12f025521ce164839910e64cc2969c76325a553c63748738a9df1af4a76c381292d53ae35187a70f7d53a6034845c900b107440252d3a5a61452998c12326615276086949ca9cf059c23c85aca9cb059c16c54e3907221daa70c5bb2915537e3b287a706fa49e2a6ec5b52915536e2c7891aa52b16e494a52bba5761462a6cd1d1226e0bac82e52bda49a2062458c56b0b721dac9e588b112324baa437c86f2579535e33884f308bd522e3b2948aa9ab03ec09a4829801a20a2a69c0470c564a12a68c00f003e046aa64c56f2991480608f92012709533e0248418a99b160c9c354cba5c6174aa64c5690aee2daaa63c5b70a31111e22a84470ac118f631e863b0ac153162d88518a9872dbc2b88d7aa98318ac3b9448d91461232a4cc4e109394c76a4c94c1263a44a2a60c2e705d6410aa4cd0692932469aa5fc787123f247c2e954bd80d252ee3268228a9731df43c08aa8a96f16c49ee54b5824204faa59c7670b6e4f72a58cb6b1afa33045fb8c738f421d9463954af8eca1e84a56c5d10f9952ae3be8781198952a63cc8ecb0ba5529e3be8781167952963be87811995528e2bb88d1262e1e6c2a0813ea9432a84a09c5772825527e45889190f8151ee2dc876b28f64a5408f8bb0a93b16e4a3d4231814a08c2a4dcdc91c2a0b8c6fe549985c644eaa4bc3a7292b08ec1b854938476097aa48c23b06e5523e1218602a91b15a43b185b927b921be459886ea57b0df495e548b922a4d3a98dc78726362492a44d28710bd521e1c98123290b241c1e6548382d650baa09c5b50eca504c9c354818816046473d547f900e1a9a48fc91f11854dfe9bf8a6ea8fb0374906547b82421dac94a547989e203d2a3bd2c7106551d696387bca7270ac49c95473814e00a2a38c3a507c951be30a8800a8db0374263546b8eca4efa417c68f105d51a63c79458a8cf4cdc461546587e616b2a31d1e923d951862da877d28bf4e1ca2ec8c711a24ccaa2dc7e928b31ba43f254578fd251561d494538dd24812a28d38f1d9647b2a27c3f5093951362d885d2a82f505c064544b8ed64baaa24c3af0de61f92a23c55f032d51160f08028a887507c06454418eca50a2a1fc87710ea20e48f5c92523d550f60b1839d0f524a42a1dc77d0f3150e6158943783ae089a337c6690cde180aa1ac6890c05504e765930a965303245949412a8671d9464652eb8f4e4baaa18c6f3053522f645e889907fd50ae007942aa85f1ebc1b7542d9822050aa15c5c124dd50a63d0877d0f721e5437c87caa84f49841ff4247848e0dc2a12c5c10b5950860e5830496530324594941723da231490893cb2841508e1d6930d0fc150860d18a3ca83f068c54a541d87560f92a0dc00d03cd50660fb90e0965350645948571191150662b585651655505e0d18a92a82b226c422541383462a42a08c6250829503e2168560a81b1e9c45c4805900a242aa05c765234d21fe1aa887f1239502623984a2a80f4bdc9c354058e9a1dbaa01c7af0fcd50062ad8462a7ff108425f53fd8cb21e72987c5bd0a52149c3ac83f5261d) (q (ReplayFast.packedGroup 6 0x9dc13987e6ac9741dc2bd93a72c6159268ae917309123cb2b23c5e90be219e2b22c1250201590e8ae8f2d0906459a23bc16908ee02b2b20c1b503620caab1fd1791fb6144c8ae5587871e561a415c3b910562dfca01563da17e44dc1a59196ac77059c0da82e10bfa48529a1c569268558e626d84cf15d158de491887b06a9227628085b7116d01ee2b985bb07ee1d8c44e843a80f301e4000807a8f2f1e5c298879cac6b1bac9ff56338efa16ec3b2837f255150362db85690cae0fdc9d2d3a50f394c8e0b1940c86a715a41a9497d877e1e3c0948335264525ee4bd897d005158c608b9264ac5f1df41cb92a898a3034c2748c50ac5b1bac914562b8f1e1e2416e56298b760fdc96954b38aee0434a595627a75a2aa2ac3c38d07222eca9bcc1f32b0d48963c09378a2bf48948af55238efa548a94ac76b252953ae2dd94ea90e7058c43956258aee4ff2995c56d265512ee2ca84ba8277048c09d53138ada4c4a484c76b12111aee34786baab7f0e54adf4d4b9a7e352aabbc4d52aed555e02095568d7f1a3c35f54c3a992530a9dbc565276d588e2bb9374a7eb17049fa49a98aee26a23a4c5050e914b7e3d092deaab718e4aad554980865522593c5c1164d4f2e2b593ca91df173447741b9834e06e228bc5650b62145ab10c7a90722319ab0fc7a1072e4a42a8dc4c5098610a4a8d561d8fd20f92b0dc78d0f124c3437087e2a5571424955561989a210742554539a47e17243d392bf02c614e445c56178b5a12ee05484ba922b1df448a8eb8ac2b0174222842caab30fbc2fe85ed0b7e5562b09c7a90a5d58461bd94eaac1f45147908489227d583606984f4ac0b0fbc1f885f50bda15e4b0252bb87de0fcc2e084f1093926ce3b592ba935f26bc35189b2ac171d8c8f056099246581e96387b8a0ef16fc83b560588b611740478674ac071d8c8ed560187de17f42f6857b2ab31dbc97c51c58f6a16b21a9c76306a5470e8e190ff0dfa4712803c4ef093939d610981c4944755645144a0f89e6288a46bce6b141e235c80381f71ce95076155941cabff0e74afec7cd2bf715040c4507d821a3f6283bc57b20f9406e0b285ac94470fbc1f8808d0afa1172507ce6b1d16406c0f69076940f16fc29348a182620cb235dc24f0d751f0e5078a0707ee288a1a9c5b9114214621a8c3530b1a0d42348c6390d22180a3ddc7bb0b061f0aafcc0ef045957de2c1858d10751b7e37286df0c0557d60eb832aabe706d40d98372abe31a6c30155ef80aa5612469c1a911a54f9e2aa855927cd57b62d9943cabd74b040e655e982c64e12af3c5cd0fd95796310821b008607126dac20f1b69578e1cb8391177157864088842abbf122463a55d58b3e1674a4a55c3847e08f4aea95c303cd577631f8dbeabb70a4c32286f49bd719140f34dbf8e46214a6cacdeb1b7e07dc6ca55d9a506073aaebc039256957562fa81e50051574e02d8057052d511611e9444aba329b41c78abaab9717342e795cb2ba256fcaddd5bb17a95746ae585cd0b9e2e9465b8dcd873a3272166c611059936d631f8d9380b6079a6c7c683046936366c68dcd1b2607b46dd4d8d9b1e07ac0f88d8c9b1f363c0fb8db49bdb1a043534dcf8082025a6e2cded1b8a36d40fc8dce9b8b07cc0f58dc49bdb36ec6f681ef1b99573e21784f4ab97173cae595cd872e0e541c88ba2ab9717342e795cb19520e3c5d955cb8b9a173c1c683931789572695e80aeab8f49a495a54918b3e16742e685cf29220f12ae1c01d0c05569e2e685cf2b4e17342e795c3170a57161ce8c2eab8717342e7838f2b830e445c955bf873e0e6c5da55bd80a65682addc39919bd56e6341957cab6f20fcadac85f054956ce0528234ab63014c0e955af8d0a08d2ad6c7010c62198a1b2c365078956ae02a95a0ab53016c01455a7983e2e0cad2c397184d568e02a81d0ab070014ac155a18c6e0742acfc6f72ae956763568602ab37015431a81d0a89b1594a265599a5c21f3aacbc8c110a14b0e96182349c0338046f581f91b7d56560fc81fb1d01564e01c83ff24c3498405855918062479235fc62704a61afa927c6132b1e493c35354ab8c6252aaa44c0a3291152ae30694ab2b1f00dc8f2558da5021054022822cab17113494054898d0a0a94a448234ab0f0154ac35589854a072405955878c6a56161529583a5320742ac0c5db0bbe1a9aabfc89b102555f605182349f8b55f47e282ef204155f617282e31f5155ee20e84d10959446e06e8c149aaf15bc2b68d569abf3f4c81782e92235352e6a58d4509a2357aabcd03305d2447269fc4db1a7d55de26784d31a8534fe26a84dd1a7d352e26684d71a9555d634486b6aae7039427f46e38dc6109c25f55718b7a11bc27186af081a126a7f3c4530c3e011420b4fdd9f823f747f3825d1f5e3ba4ab7c03703f24e7aab6c56d09a2174aab5c56d0bb155a627582c30e754fee2e08182924f15cc32b93fa8a5f1354364852f0f9614c429e85d327c612aa297c927125222ac97b84ab0a5e174aab3d2e7270d5596022861f08a610528afd16121ae1c1c8af55638d1e189c12986baaa8b094caa2536b8efa548283ec1170a4d3fee21786729d2b156c2a5846108b603bc27d4e6b9cd607e40f981fd1cb139ae74a81fb03de39aa74acffb1cb5325e21783fe98fb29bc9b58c7d192d) (ReplayFast.packedGroup 6 0x5a9e3b29178a3d715dc3c091eb073e52ba8f5c1a315f920d641a91eaad4b0ebc8c156a38852131ab50d267082a14aaa8fd6a10f024cc4a59876519f64c2c48092e12642341c3f483af13a22754a8f56a1a6622d0a6cbc46b1b2e5a72b4fc5bf0b595a760d18a66a74b08ec14c4d9788d6525c235800b274a068c6cb569b99ca197461156978b9610849554d979916365c9e9cafd11fe2ad26cbc3a527a6322c08f857715fa1df415b8ad30eca365ca918a7f0d86075c549968b84760a52b1ac5bf28b754a493253d3a8b62ad447f8c8b0f4e058c2dd811f0aee17249a7948b122614dc91f88b9030e119c23480bb27a635d2a2dd6271af2516c6bc877d29662bc2a2dd6651af935e69338e7b081235e29d2c1a3154516de32e85b707ee4e92a1dc1dd0051331606d802888d711ac5a0c56f0b661d949c388c711a21e042b7879888d7068c005846b168228fc2b785b3148a135c2e988c5258e4d3c520856f0b66002c52284d70ba6231c46887652876589c5294a3f834628fa5a0c1a300162d04b1a85bf0ade59e446388d1118a4b1c2d9876525d61e643bc877d198a2aec1c1968a998b0eb4a2d4b419682068c2df85092cf2231c46888c5258e15bc2d9847b0eca4bac3cc8a99070605ac36d94b89683068c662446b968211acb4ac1a31475508e90792ea88d72d04b4a81a32d2e499c73d83ef0812508c3ac856f0b6611ac53656998efa47a2a11d4230edd5a5e64587650ade16cc9c39665118e2ff4468943aad2b068c52c4b4183462d02b46c7652d2a4baab16c7650f2d58760868767298d2d062d9961d1682499c73d83ef081235e4b1687590ede508c2b79387118a231c96388d128765a269758b48ac5b59e446292c70eb216cc3b794232c5a4bac55d562da99e59e2a11c78b0bfe17cc3f494229af30e0c0b583a52d052d06b0e96891681139e273962c96835a342b785b3270e2314963934f1682289c6458d78ad1b589c3b2856f0b664e1c46388d12876294ab44d61d2c6b1d94b3c8c8b299e59e446292112c69533e46388d1299d58d69e58af6ac4f1fa49a5561d998a39ec20492670b7e1424b0e561bac365162b0ec7590b6615bc9c388c5258e230c970876f280a1d3c9758a99070611ec0b586db06de0e2cb134cc5998a28faa67c56f287533162d9856f270e1d9446388d1118a48442b7943b0ee255349e591790fd23312a34c3ad2c39518e3558602a88b075c252c54b09491b6e2e687e907521ebc902922b0b5a1b6c3738478a4330e7463452138536511414c4d79ad122d22645c3ad0fd251a2513c763144d31861d493c4988f139cb1a400b801606740cd8ac6944b1334693489d8ade4e1c46388d1262e4efa005c89d00162892513c77d0ade518a512c19f158d22760058b53001634ccb3c88c711a22314963856f0b661fcca098cb30eca4d3c3cc8cdb0efa4d2c69d400b8342002a32ac625299d163e3c0879888fb016c04b446da58e48442dd85690ec6145423e889c87cb135c1fb92130ba5002e00583e517fd11ae3be94fc87cb0f9458b443f8c561dba1f2c7650aee16ec9c39665118a231c5fc92c711a24c5c630934f277e2f04081968c801716ec6458b730aee1d94b4b8cc700161fac6c3877d295e548c48a948b07161b0c1bb8d0319220aac11d83e5020b0dac185829480172dccb4b8cc7023e10fc6bc800b1a060e0c90c400b8eca047c2bb8a25144e17242dd81630f4e4d3ca4589131236246429b877f0ef648fc60888d10b1e061c09f81430f2e11ac236805102120414034864d00164e4c46c8655188d5a5e3b293312616340c48092e12642361cb288c90ad0b130c263842109fd322e6459684ad2b244c1ce92e12759322e2b785bb270e23144639211258e234498b8c611916040c9a6969316da1d949a78b45243250ec5bd5219874a05ac2df850908f617343c787af2456500c67ec5ad243233f2b49c10326c948ae2e687af24560dc2645cc8b0346293ab48c2ab07c9322e2dd856f270e23149638c611916068c2dd856f270e231c46887650ade1e643be8b00ad1f1d94a1d4c6187060e1c63085bb269d322e0d185bb0ade4e1c46292c7269e322c55b968d8b7e5a2e0b5818299fb1bcc23c4c8b9916599467e4c8baca2599464556898b7615bc9c38501276e1d8c46292c7118617242dd81630f4e22e423ec47d0f715a162dd856f270e231c46896852d0f1e04999568583462a92b41d4050ede0b4c1b7543183ae0ac4a185681a50214aab3fc4d715a959f63ac967b8af658c29c9c33127251f36afb87ccacf316cca8456778ae259d62d99673a6ca59c698c9508acdf0dfc3b2965d2cdb0c9c3cb534986f24d22ae6c393071e32a2ac3d5cd2b0e2f12b35c37f079a3b1c444858d2cd34b1cb33c37f0eca1ef2b32d4b30a8210fab31c79f0fcd596e1bc8ec4a673047c3be8397267248fc970965aacc30e5c763858d182d4ce64439339079910fe2db843eacbf044c08c8028a67315dc4808825267159763b286a30f75596e1cb965998ce16349c2479b8aee1e6ab2bc3270f715956333866d2619594e37483bf053559461dc87af2169593e3c0877d196d44b615481d7119608f414950b582d60e14a4a50a7a14e42d4896834b22fd429eb2790b1068e429ab27c34d06924492a68c50929a1539e00f850f29cd4e962b493a4ac9b))) (q (ReplayFast.packedGroup 6 0x2d0ab79c11f2cd55bc66158b231d8a308a9ebd40527ad5bbe2e687ed1c155bb646592d6add74a0431490390ede0ba43a79120a7a733649e98d36add34524b73c2ef206d3f167e2902d222e0ba47e7487f90fe4baaa1dd3a72876149ab72c5ed0bfa1dbab71c5ed0bea19d2b6cc5e72db147162fe85fb07e64712b70c5ed0bea19ca9eec56927b911b62e481630f4e11b2b67c24f0d795ade19683250f160b7a11bc1a1046d36ce6e48db305d237f29f2c04b27c95a9e20984112502011430f822cad431c543ef555f8bd217c433a54ef808e23b2a70d0df05e24042a2fc4590cf50b860b382e0a763011ca5753978bd217ac3da534581fa0b7a991d4050b5945ae8b890df0e0e45aa8b1c6fd22c54b5e21292aaa2df06bc0d9825ea2a70b8c81b4c439cf613fa235d6b32d410f662259396846f1d9411b43538ad24d3211bc23707b211ac35181030b76454c1a987a70f42310c8b783e12a9a4d2ca708b76a2df16ec08186a306a61e9c621879f02ea1bdc23d877129de45c28a9c23708d61a8c594877122a645c28b0c0fd0651454e1ec846b046e1dc4594817502f61bdc23d86bd057645843f583d522a61ebca418371036a03f4129868f04821adc2f6861b044e08b402095a8a2a711ec37b817b22a64524b5781032d9e557c88f83472761458659496a69887532467d8b4318464d349a2962486a70d4c3dc8b6b1886246446896249e4f05ac3d783709b2f436c8b7870322c108de1ec81130232144423586a30dee16ec23d8f2728be365c19f817b046e05ac1d292d723c21af41ee89ab29254b5e37b921d2d8e547cb4191bd20ca18748eb86570cb25b7a11bc6f7046e1bdc8f096af05be26ac98e4237ad8e547c11b91a322720b8c8324d978226040c1988d9727620e0c0b596b707160ea499194a519964b5c5bb56b7a7b65adc8f086bd2d5e094c16e931cad6f5b1c96291a322720dbc17194050c564192a2fc3e11e4d4ec6651945f1685365e19893311b2e2cda793c46b0d461bdc23d8f2722b345ccb6391789e4f0f6423586f70fd6068c0bd817507aa0f8c2e685bf0a121a8c37b847b1e4e45c48ac857925f2102495251598dee11ec27f96b69e4f16fc28486a30dee11ec90e96c70a3e456479395590906458427d93b104d22a4a9d8d6d30b9a06bc3158c0b280a4ec43f356df807e18642008899108606e2b5bd6b722c95b7634786b6adb718749d78674adb317c435b56d7808e046ab20c7b723ad50ee2a6854b06565904a1d56d58e9a1ed2235c3c7030a11aab69c5e90bf21dbab63d6af25655aee3a687b50bd25012b56c057012558263be87a12cad4c8e3d0960887b35ab499183c7030a11ec17d86a32d765b1c1f08b2907b20f4c1ee876523c21af48d38ff7067e0bbc17290692276094c313830b2aea0a52b63d6bb2d8e5a9ab68c2590d795b1eb5d83c7030a0becb56932308f60f6c1ea96c70d461d948b856c78fd61af4b2896af2d8e1faab67d6af2d9b1e3cb65c1d72d930c94196812d05bd5b1e3b28fd922920b9488f82db05be1e3c096832d03c6075c6df916b0cb22c8c0868c42ad8b1bcc27d56bbad5a1dc2b5bc4d915a55ac63d387a11a1555e6abc8fd4ad5b0f1c0c282fb0d465ac4b56847b2646068cb5d96b723460f7488886a31fe611ec17291392d8a1d948f056c5a52618a430e8e7b23ae13fc38591caad871e3c3f256c195122cdab5fc7a70f42341ab5ed0e122ee1c048b65609ac124eb2b5dd6b12d5a0f1c0c282fb0d464c8c23d96b722e55ae62a385acad6f16fc28496af2d661adc3b7868d0d164994933852b0a8e4a042d6923526395ac61f093230fd65ab41e3818505f60f5423d96b10d4645147ea876505ca0bbc8b8911d20665ad63a7843ead6316fcb5986b70f5a5ac2b59c6230c4a14aab58d6af0ede55d4932854b0fcd5abe2f585f90d6d5ab61e3818505f61a8c991847b070e1af41ed83d922e54c8e1e381850dee11aa6a7c5c9264528fe2b485731a9d11ae23582fb147e5a72b4ac42508c52d06063965e947f5a5408185b30eca227217dca3f16820beab46c4cd2a795a261cf9420aceb048cb3c93192a5d52be3139284a5af048c96b545f82461e0499f4a3f88d60beca2f94af147d53f611d93daa8bf002c23582fb295e53f4a2f5657acae1e62b13c0d3245153f600587652c4e1df42b785b329f9589eb1395218346294aa2fd4af2a421df42b785b328bd54862b785b3270e2314963876519165a22a57c56f020659d2a2bc24106e10bee17d9496a7a716ecb4642fb88d6002c9e99457001611ac9e9816b0706047c08182b7295e0e9c2dd85770eca04fc413886b258e325411d94ed06d61e7c16387b905f61a740db8260aa3f18ac47654e1a74635f29e9c11f02064f4c3f483af28b21de499f4d978aee365a9e9c1a327a552be3be933ea8431df4a574d97a69e1b6e48d8c1126c911ae005846b1b2e1b6c58a94e12842515c60154218f4216eca7081210aee1e043b294af26162454a90838b1202242c361887118222e7415b952f04760b94a108294a9c32efc2bb878129c11b6e6cb846b00161b6ca8f56ab89d6130ab40c5bf23d7499cb404c618c461db236dc6db28ae2ddc0b58781073e52bc2b194c90b7e49942938629280a53b459546db82d60e0c17f847b23d61fa463085510db616fcaa696a98ee2) (q (ReplayFast.packedGroup 6 0x5c7c0488a7f12aa16dcb19878f15e22b1409f882b156904fe3b185690a0216ec23692ed1206244c9fe8d4f15f2119c23488ef15d10246b8f895515e21d8c2b485010b7604fc2db857d046e2b14b1985c9012225f4551878102461e64969890107ea22d420d84610c9a19c4b378af8a9671e041bd92ed1226246448e887111a2223c183879703e60f2a4aac2372e3e2b1409f85b72c6611ec4aa94b3154525562be963120ee18a43b7874f12b22554b698c0b280a1d64a4085bf0a12173409492d7251e4854a7397150b5a00a455a80ab076a0dd23cec625082116deb8f8ad3046e2b1409f962914fe19743ce8af10ec616da3cecad30ae616fc2bd81172c621d643ce8903258e5c5c55a816b03060e145495629ae3e2b4c2b99633027e5c8c578897d2c522a8ab91d71f15a615cc11b8ac5027e11ec2df857b022e58c4b2587591cca056c551878107261e64481890d258e223cb8b8ab502d64f5c0c1415b82520cd40ad57218ef220aaa59c393024652cab8fc19f027d5c760948091066a485ab8bc5bb25d958ce09f9717033e58cc57e571b878a5c668988fe505d2412ab8bc237027e067c562571582c60e3c1bc97150a663b1ab8ac38f02c60de48fc8ec72e02222ab89c84b10315c460eb8228ae1f19643cb570d8f022cc2b85c7af24560dc4b84c69908f158be5a4837f2c5d5c1e23285acae0b594451e56298f0258a2b81c39727595c0646893bcadff0dfc3dd5633872e58cab7ec10303055bee1868560a8a70ee4a29523987e248e2b7cd2c70f754c563cf838b26295bd634e87baa67f040c99f56f3870a0322b78c81710195bae3c783bf0fcd51663c783bf28b15a6eb348902acc7599c2c68186aca7075c15a9652acb322dc41949b3821a26cab2bc78f077e1f92b21c7a10f4e337ab04c6e9052d57e64698053108d57564088074ab1b165cb7555238ec61ef2066c0cd005152f62d4818282831f845bf87e6827f04fc0a08b37024608dca5e8b50a5b716fc3b84141827e050408f92db2672548cb2894bd18a9548e66594bd872652ca96dc577046e32c43c087650f32240497093211a6e4566b2880c8827f050411b813f16a216ec3b2837f2c5e303c5bb431f8586099209fc31f2672599411b811f0aee050423d92db0fe64d2c6c38d7d0eca1a8cb37837f296645643dd864d07160d0c48d891d03ae30444478e63027e0f3c0348103053a08a464a96f921694b6e18f9339046e05040c28c0f07621fb41bf92db192a0e14157823b020a452a96dc37f0eca28bc518816b0dca52f48a591a725b606941a1862b0c3a188c15c81d70e8203bc11454bd870a3252a59c5bb2cd50c7e11b857702820c7c00587f30b761d94351934b2c1234da18fc31f028124561d8829a864348fc9709658863f15dc11b831f2842303c69b431f846e303c1c587650b7615dc3f68d370efa1e84a9189152cae52cc36183770d3a34b4064823b0a125754157836b052a041439c873d0642075c0f1831f22f218742238678a9771e042bb8887111621c4468931706064c2c176813ea7af0ddc1e653d583ae0acc14953d389d248a2066c8cb03ba01f4066842900cd4d6e047846291ef1e5c47b870c90e711a445388b90a6a4ae236dc6db19b20e5c68346db871e0e7469b4141846e16ecb4d81410db652f43d3887319625bcc59b46dbadea15dc36d8cd90726328a36dc38f2a0232c20a0c2372b1a08dc9e9878f2d361d942dd838b02824bac3de965d0f3e4f546814141846e5bd408f85772d361b6cb7887651236246460888b310da23449e587972df64f5c081814103f60bf236dc2370b7657e49ad8103046e4f4c3c7969b0eca16ecb2196f503ae15dc08f94bb0fe61f843cf86db0f7952ee15a86e92cc652eab55c6e72d554d6e11b85bb26b64f5c11b96f52cca5bee696838f19f55a6e1bf837d19b152ee2bb87650f7a246c48c8c1110da23440a082fd0f2e01a40db94ba8bdf17bc2ff876ea97b3364b798b42a7af08dc9e9878f0eca16ec0c2847b27ae0d0cb4d87f3034a4d6c1c587e10566075c3cf96f5023e5be4a5e92eb2cce3362a5ec5771236246460888d1028652f43cb56f9ad025bde3159404adeb2d441c78b42addf41a47fb82e922755a6e11b93d7068616fc9e9878f0b7606140d2935b058a0e2c37481d72ca61f9c14a80e12d365bae2d58182ad3706cc3d5838904a208a49c6965507de14aab21c2372b1b16ec9ad53d3a7a60dfcac655f987164d6aac6c7650b764f4cb178b772cb6341a9ebc2370eca11ec9eb87f322b21a8c6998b732877596c68153d7846e5bbc2df85090b7606140d2935b071650ec2bc8e7b2902499c20484f32ab21dbca0285ff0e961d3c1948133119648542d6818301520e2416180f5011e225c9eb87ed288b3f6c89082e9207150ee11b85bb26b60e2c0c281a528765114615837f2de151169ad8765288a1e5c481890b258e30449758b4319ca15dc08f952980de050aa22d69b0cba0e3c688543ba8765114932543b8b7e11ecac6943b0a961e2ca94543badca16fc0c185bf02ce05a4904943b1f8a0ca42a69534ab1b0b142df847b071256347ed96eb2c92590c12e87252bf156363f696f50f1e0ca42a685270c525634a0287190fcd4d6e3b2935b16a23364af4947725d55bd63a7938d0ede18aca1b53af8bce4eba9add6f326b6) (ReplayFast.packedGroup 6 0x16d4b9387651186231446392e1258e2344a1448c98562068c2b79727118e234446292c711864b842da88c928261d94a148aa8919315bcb9388c711a22314963921111864b842da876527964bac44e942926262aec0818af71af22b623a4c56f0cae56d426e88c729464bc2387d1970f6e472a329c0d71989193e2e085a90945107e2ad8066875f54fc9df43a18ade5c9c46388d12d0d0ac60d181a105625c141d042b1874206840d183c7030a0ebc327841f03460e841d7864f0ade5c9c463931711a2231496392111146230c43885b507060ea4a4182c70eca4c2c54f84db279e0fd49e593bf05624c4c0818e7b1539193e32794131549193e2b79727118e4c5c46888c52422230c43885b507060ea4a4182c70eca4c2c9e593bf05624c4c081936115390ac655082b1244a2ca453e42b1823e2a843c09225060a588c4d48a7d0396193403482b104550ebe2b79727118e0e841c181a103460f1c0c2934b07c20f8c1d7841f0ade0e0c1d49727118e0ebc98b88d102d61ebc1b88765277e1e5c081864d0c9e5a0cb6387710c52310c8af464fa2d6452435f96e6875f4c5c46887650b8205acb7e93be874306840d1856f07425e7c52043a18342068c1e3818507420ebc20fc2fb15c10ebe1d0856f2e4e231496385b503464d3c2b79727118e234455783af15324e3c98596232cea2acc3ac86570206499c55643af955e24fc4a18765075a1e3c35184db0ade5c9c46488f9118e234446292c70b6a0f1cb1287b90f3e1e943d187e70d861c34387864f0ca64db21d0c5b50ade5c9c46292c7269e15bcb9388c7262e234446188a7118a068c55b934701760e84558920d155a195c9b7962314e650c454c43a1817602f405f87652c4a0e849858a98874329cc15883af09aa16d43e283c705fe0cc40eb9747064a0a6c09682c70d86107c41d83a11102212c0e692090662075c843441f927e250c4a08945258e162c2c6815f09561ee429e841f0d3e1a843a48801150e00ac89653478ade5c9c463811f03464d1c558931711a21bcc2708aad0cae4dbcb118a732d9a2a629a3c56f2e4e230c91f81870b1a162c46388d1118a4b1c45385b509aa243cabd84af0a7a2ab49a387590ec64c0c559579faf365c9aa18c3ad28615b3619883af2dd61eacb66579d8bb25e6e46292c72f2d5e669c58182a68f4d1c3ca44e188de13849ff57978b6a4d3abcac3b90dd95c1e2e586e3264d55c6ab89706a64f180c2329326af271704202849caf23170428a851907ea040ca5ed4bd09395e3e21088e2a7a313449e8956caf031374bc048ad825215ec20685610f1622b2bc6d78512455e2e26a8d0e944b136c51253758cb24dd2bc4ccd7073232babc3c5b1021a1d9c44e422583ae0892bc2c87b06ad5e0e95d89f0af031344693577f8c4a1062b9ac00b1a39245636181d7122907760ee8066ace35cd45a455b589ba1762900d20126ca1614b385299854a4a640e655a5910a21429d3c38f2b49149e29393a7260922ee45d95b4986f024461b53a587624e92bbed40711195dee0239252a7df13949f75779855a5dde11d8292a9270ab4a495775836a06c419755cd872e57322e8c77d0ba25882bb9c1f12b795dc6b2f9266ae6b233c4479628860715bc1c994872e6a0b9c181576f836a06cc1b5576d808e547abb5c3110fc1238e06988e2aed30c2c14d57678f4e16e490892c70a2a1ee41fa869d093d5d9635982c304d15d8e02f81e6aec3189431192f8aebf5a1c599575d9056593a673c3991075338e67184dd09a233da671cce309aa339aa27d2f71166174c28a84c9289d5d6e9a78c9ca71717042d4938b24295d662d493f4aeaf225c25149b38b7226cab86c765269e5c343cc5755820659ca41dc5b510755d4e39887f2ace716d4b39540d8ec650329e7c5bb279d4fb69f6849caea316e43b192ecacbb49ac35351e98ade5c9c46292c70b6a1ef43cf88cf111e0f1c1e691e92cb905063c783bf028132863d7970e993f32849b0974d193d5d3e23784e509415d3626e92f0a947040ca5156f9adf22312ba5c40f1cca54d402657498f3e1efa9f8c4cb27e15d1e0eb878f077e0cb2ba2c56f2e4d5d0e32e8796ae83101483b563186fe59acb1895ccae7f0ec419e573d8a9e16b2b9dc4050af248e403f845cae731034236573790965682193c797064e1eeab99c40526c22c9c43b56ed8b724bb29e8d3d1118d21dea4096ed2cbd0c0e3c08123060621dc97b88392e655cd62c78901121648fc97b9733a3e216149c35731811e0d0ab95c5a70b2e5014206972aa3d31de43c78ca30ade47a4b93572f87125cb635984a0ae57188c24d57298b121604b3357278b6a4e1ab92c5b5295315bca54570f8dd25baa9afc21f0cf50a7eb87829f121b4d7c48653a3821a4e8ab35c37f0eca0f3444588d1277a59ac2c28ec6a77b14cc9de572383ae0d0ab8fc23b04c55c062999700ae170f1c3b2837f269e599c1e687991a021e7cb37c38b0ef20502b2ec38b028158ce1e38c0eac631df41cb87a1182d58a61c791f8a74313349d054b38ade521a548d651152137361cf8dcca5a70dfcb2e49558ef2500a477d70b0b5916de1d881d7056a0a6a236cc0b105508de1c28182827f1e3c1da9402812308dcb8f8ac52c6616ec4aa8af10ec6024453f813f15460e4c09194b3156a5944549413f846e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e4c081817b02ea1d64b95859b1b024bb43cc962f2be61de4b994b5785621fb40c281a502ba17045ab912d075d48961cb83cca25b061415881a509e23d247108509118e231496388c325c2229c0ae85c108f616d4b81912d06ee05ec0bb8fed006a489423385a708de317424f91cb081a103c942853905860e1439e8cf90d865862942d31711a24a1482e861301722cbc40c936f249a563a62ec5090d3a126462e87baa44b17049fa85ad0d3a5d22896c4f106fe465a843c103046d2d5e27895310686459a1d7c8c7262e230c970970316be3604b2d810319d608dc63f415d8ade0574b934353a10e2af20c4c4a3093e11bc27e415d96ae0ebc0cf88c711a2231496388c3247e14dc2e082b106a605743b28189167130be39496a0967316d49784189a25a2aaa0aec78f0b9a04a42e085092cf615ec83b81172c02103420787592c6a1584a0285ff0e9e2ce40ae921500ca062259cc78f0b9a04a42d6964508e600a4555806502c60626197838b277a06221a9cb5706a60ebc46388d1118a484446192e10a6e0ac42b787ed185e1dc43b28b39243314543cb9179086e055476a4c2facf615ec08b87592c6a5d0c3c5874f244a307c90c8c2ea44b04a419a95f496af14dc1588c0f16ad421e26e8ac696af0ac41d7819f118a4b1c9088b57210e0ac43b2819f0ade040ca628ac2a10f17046594b5782d61704b3d81170eb2060c1bb8b569a634d1c66d4b399a62486466b42d185a259121a9c2b10a6e231496383af033e2ce43b288c711a248442e0856f0b6a421c3f9922526964bc41a9912d0206334466d971d268f4ff460f52258562231496383af033e2ce43b285b52422170491296430f7249e434e837725e20d4c9db810307ea193c0c152f1a5d6335a843c5b5056214dc46292c7075e067c59c876525e2303c84352f18b6a0ac446292c7075e067c59c8765244a421e9758cd1210e335a912c16b0562231496383af033e2ce43b285b5242215bc5ab89a902064d345614b578b6a3ae45654b39a0ee101455e46e78dce1fca4d4c37727f50ebe46292c70b6a4d3c91282b10a6e17041d78b5716721bdc3f9934b13521d2459f4b39830a0ac40d28537244a2d5c59c92f0a61f4c5c468946b167d4bc69ca8cda96732ce40a04a9f953e060a59cc5a716724fd25abc8c7262e23442e0856f16ae337c3b293bf020632ce11b80c896731acc06443af830a0ac40d288c7118a14dc2b7922516721bdc3f983af196626a49a592f0875f4c5c468930f26962cfc1d78cd0a61f4c5c4688b571a2e0ebe3b283ae96730ac40c281a5244a231429b856f167232cc4d48c0f25e14bee3cf8140a5e3231c98b88d128d604346984b39830a0694bc18b3909de4d8498184052f262c9c24f859b0c461dbc2ff878b10ed2ce646388d116724cccb908d16a44b231c468856f2d1d47d644f88d10af64c3a8b5c7590ec659ec66b512d8f4e16d446292c7118614043b193b71a9e1ee41fa92faa10f13b462b4cb396962d3c2778c56994b034c2728c9f88de130a62bc5b1258e48442b78763276e5e441fa83772dea127a59cc8c7262e230c91f8d1319a22d2c2788163023e061c05d82b901ea01a40a14537874214da4d4ccd72f0e2cfa371c7670b1d10c620d856f0ec64edc3ca83f508621934668857d23e914de29b86e3033e2ce40bd82b1020626a419e87f318a70dfc8a549a993522cca59cc2b10dc6067c19e85370b8232cc62982371672421c2e082370a2215bcb938aa1118e596c64f4b399672596c652423782d608da629c33d18ae314c843c7f32d51314e9b085c1164a1d246294cb399662cccbc38caf26c21d246554d81823e54ba654c7a7182716d4b938b3da41e1efa28ac5b10a2914de15885371826067c2b797271186231c97088d119520c0cb818b3d15421ebcb35966f266532a62b79727118e2344baf4c1399520c0c371cca90ade5c9c46292c70b6a1b8c1bf96310eca4d3c8f446e38ade5c9c46192e119525c0c15886e30ef2304a6bcd6872eb532a62b79727118e2344b4382b11535304e4158aa88a6f0ac40c28137034a1b8c3c0877d182626a408185372cb632a42bac37f0eca47a229bc56f2e4e23143c084f10a6e15d260cc6b32eb115d66578c9d0ec65d9a29bd3610ade5c9c4639317113e234446292c7118648fc2da87810a6e13c408f85c12c9e32ac64e936f02c61e9c6a78c19030e119c16280bb27ea03d4b55869d00d232b43dc84d10ae933164839201079a310e08183770305304e27886e302d617042b785b52e4e26a446188c5118e233c081923f258e4c5c447818306ee304c08f8e63079e01a414e80f50176598a609c7792eb92ca60f18294963b0adca7d48f9823e1df42b785b50eca53fc9a842b185621df4371c56f11f10bee28485cb08de138c371957085630bec0d082b12a4124fe2e58c1285630ac40d087e9127e5154550c56f0b6a5c9c46288c7258e2344b8649a98ade59ca17dc1a303420f1c0c282b10dee0bec4d48ae50ade5c9c463931711a216d408f94132f0e1d9444e8aa902862bdc3cb810300d24d84326939315b24dbc5424a9f86ee2c724d4c93f0562068c3f494550ade5c9c46292c72f2e504c54c493f99160ac247cd45d2e4d2326bc38d808563232415881a30ade5c9c46388d12d1e2c02464c8c9056206840d1856f14a6) (ReplayFast.packedGroup 6 0x1e563ca97811a251e5626e978a8ef74bdc41c95090b0a4e123bbc78723fd1b762b896728d4b544c07a443d8f661b7421e465d823e06322c3ca51160612ac55345758ae25c9a255c5b50ae2519a21ec5cb08de138cb9e877685f3457421b916c82bb19ac2c3415b82b6040c158856f0b6a5c9c46188c5118e233c9709211258e2344447934d05f210f4a6f970302ba045cb85415d918e4c5c6c08aa102ba4bec5a4443d85f216d42b7815b02065c9c4629211269a4b1c158843d022e1d9459c443d8ade5c9c46292c70b6a231c081934f261d0be62da856f02b6040cb9388c5258e21ac0ba817b087a59acb3393150eca0dfc17c443d8b6a15bc0ad81032e4e2314908934d118e23440bd82b1087a12ac0cf8b4f12da25bcbaf8113023203241d89513055a08eca49826527aa26aa255c2b102b616d42b781032e4e2314908934d030a069408b8ac2887b15bcbaa44318a9a0cba0adc43d0862067c0ad84ab0ade16d4b9394df0cba537c18185748cbb230c9709703119e223c463931711a22314963967113c62784679811f0eca4ccc1bf966725a6398c3cb877f0ef61a92255c56f2e4e231c468843d0862067c0ad82b10a6e15bcb9388c325c25c0c467888f118e234446292c7114e0c0c3f68795076212ac32e8b2f0ade5c9c46192e12e06233c44788c7262e234446292c70b6a047c45d8e628cbb0e1432e48bb8eca1e643cb877f0ef626dc4da837f2cce4b4c352c3cf0f761e940fe86a5117512ae3b2933306fe5ca43cb853d079e1eec326829d0e0e1a746b687390e821b0c37584c9095635823cac33d06fe452c1c28c5a887b0ac42b79727118a4b1c218819f118e234421e8795122a05042d5879f0b2e2a7a48ad79719be23e459f479587625bcc064865d8476549c11b443d8b6a15bc6bc843d0a6f20ac3bc9332887b15bcb2793328863061415881a502b610f4218856f2e4e231c46894df06061d94999837f0ef220ac8f4443d88621fb42b7972729be230c46292e1258e5c0c29b843d0cba33cc9698d0a8cbb15bcb9388c5258e16d41d88ae525a6599c3cf90b5193110f62b7972711864b84b8194df157614dc2b7972711864b84b8183b1152e0e1415790b50f6210f43b88765234e44541e491b28a6f15bcb9388c325c25c0c1818aa88863537c2b79727118e234429b87f32e6a1e5455f84310cba25f48b58d308f2b14dcb9a856f2e4e231c46888c5258e230c97085b528822b2a29bc5370f2a5c3c3d78aaa8f2b16d42b79727118e234446292c722b235e229bc56f2e4e230c97088c5258e231c46887950b661fb429b8aca8f2b1fb42b78d210b6a14de3b2877d0f421f2c3ca85370f71161e3328602886315bcb9388c711a2231496388a3118648fcb9a87f30b9216d455f84db0d4619748b58c9d0f724f3c091878126ea16342c383f5183e4df445a907708625e2232ec7af2ca20ee435e87e32d8a4b6229bc6c301921a7432682af0e71057632e88c482b7056c0ae8537056205042b78915118a5c9a48ac79f0cbb4b1c32e48c989e25cba456c4d515cd1aa623980ac8cbb16d4b33443d8af658d2207c50b28c90ebe2da87be82b70ebc0cf815d0ade056c6809727118a231c46792c711a2223c3b2837f0f2e0f3c3dd87071601056e3b2840f0ade056c0ae83af033e0ac43f68d012e4e231c46888c524221dc42b7921915ed103e2b7972702ba0ebc0ad8d01118a067c56c84ed18ae2bda0adc537075e067c0ae840f0ade10f4b9381172cf61d6483b83f51a0218a428485c1118e056c32e8d7729be172c2378d0b02d64c8a32ec4dd124d10f6ba08d0115b1103e2b7972702ba0ebc0cf81172e8259ec83b83ef0a6e232456c840f0af614242e088cf111e197421e89150b9611bc27184a10d525b542d6816902ce58d42ff8029085222b221ed07707ea045c21e4915ac5233e232ec15d075e067c08b974120ee0fbc29b88c915b20fd42bd85c102d658d42ff82fb15de10f6463815b913e15ec2b784d1083a47d421e865d00d2056c54248c9acf61d642b7877d072e533c9c3858329590ebe0ae82b1030a06941d789151a025d1446188c5118e4b8446888c916f62dc44bc876309de4c4c5af48c9ae8a231c4688d0116ae23243b2931296af047c68088c3118a48fc95f8b5716d213bc6754b57918e4c5c6c0810311864b844628d010b8208dc63f84ef16ad24561d78185056206940ae856f1ce624545bd9727118a231c96388d118962d7c32b962c989713bc2029303093e1d6434e96fe922b15bcb93815d023e39cc1d781850562069429b85c10ade230c46288c7119e48fc45392c711a24c5c44792bf1b02040c9b09285046e44b427280f301d231fcba6936f1aee312cb9489152c314a16685874919d544b608f93171cc601a46c0810302d6060c1bb83cf053a03d405d81870b0a1634b334e7382ba34062b7877d072e4cba1d7c56f2e4e0ebc463931711864b84462818505620694278815d16ae2da2647c4d11ce52da6970970318ae25e4b2d8d0096af1704b818c5712f236040818237191d25e6b818c5716e10ebe5ab88c325c2231c0c282b1034a4aec0ae85370b8215bc2da9703225a0ebc26889792ce24c5c4688b6892f34c5c46885c102d625e45b4c11f1cc610e4b16497992f20bec5b4512d918e4c5c46888c5258e4aec27893612606)) (q (ReplayFast.packedGroup 6 0x4e52a23c77d182d51060a380fb023550c6a2387e6a7a315b420e93d0a85339942935423899a54f42c588c2917b0fa445e5249a492054a9dfc50b0a1a16842d195f094fb292c53e806f15a1449e30f8416a0831a0cad95029890210d41ff50238a9a0c5c6cc41bf84ae06fa7f0c63f1b313f2e359849e9b3336640f380630ac13f1e22993be9f6318dc0f595ee9f57094caf24fa79f4e449c7e382f105c63f2a7d3cfa71f56410417690229f570b9417990289f4f3e9c7d582e71f613f1e8938fc705d63f82893c2f505de0ba489354138dfa37b2a07c6fb1bd9500eb5680570332037a22ac4550cf54cbe019932f00e94ff605281cf0186208c42c53f790a2216c9fac1d1000a08d29efc13109624f562d58196a78b0f0c37980dd2a314efe30f8678a77b13bca409361080a2c9c089973b2cbd4ee61c887cea72b04c406e939382ca065a17dc58505f50f461e8833ca6fb0c2416c537583da07dc83c536da6da4dd47d982e520554dd617782e31f994db68218fe305d244a29a8ceb7086e46329a6c7010e0e477a9a3c489249d214eb6c8852a66b135426d8be4a65f57840dc5323971a53745c15315912e23b43108460a6271d94b92448d88d21334351848d0bad48161dd816f278a48142af950280f3182c21b80792afe0ffa929c9ab04ca494a987c91b25ee513297fd2ff221a1bfc88352ff8e061c048e352f18e9e0b6a0c7c16302460e640c752d980a24b4e0168074a50b182c46983ff112a2122912c21d012705540495153ac2e511a124c6970491447e88f9153229148662e78165081d12be45392e1095d481e02181c69f5b1a9c90388ea9dcf016c10180989dc73b9c7d68ee3007a3bd27d6c03500723eb28ffd011206207cc7fe4fa99f520bb481b51f99caa503a3e9c3a72e7d0c1e3c383068b1717142d993f68a7f1424286877489631e3c3f344af896212bc29e93b8831b186c33c418b831a062c29f85410b16163425993350fa547d630e93af0cf147a60168607091245ae21b83fea2b3094ca574fcf9f9e3f641788fa8a25b0e348fc4e7386fe4892731c12129760f326bcc56f29b935de97f92de96930e5c5a44d6d82b62d1a5a4d2e1247e2d2267cccf9073a0e3c6954cf999aa0e5c67c4d31aa9a0cf2680c16b2c75337eae69586897716a425d42d18aca53120b8c17105a114562b28514947f15bc51f4cc58362570a659c577277d32662da961e8ad315a4a5b4c8f8b76584263fd3df0fc9317639f84950e7104f6202948126c215e45938103022648e4a74813c8d3711c434d4c578b6a508cb934c438b6a15c44639317118a4b1c3dc87bf05e64d925b3c16325c248fc3d495fe93530e5c3648c4a8eef048c3bb48ad8bae47b445646a58de625d2122c9a902b609140cf81a116ce1fcc9a585b5154e1a945644b67988626a43d78245033e056cb8785b5154e1a963528b6715e91a96b3d87590d49310e0ad82450342067c56449a9848a06840cf815b13512d9e8f688c3247e47c42c6890893532c0c3d08ac916ce59ec3ac89a8969f4cdc5a74b6f8d66128a5b3c90915e92d260c5818d0b1a14ea550c6b309da12824f0c16b070a4fea4d4c37f25a125f6359823b055e0e1413249758772500a352c37f246d11b676383cd05f71634a3a8888848b091435281a308da0bec0ad8b550fe60dfc9a58b3b067a521c8a5856d0aca05ec5ae936116dd091635281a308da0bec0ad82450f5e2d545b791ed1212230c2c6923f23e25c3c59d424585f61ebc2e0816b0b9a1a9427881a308da103c0ad8b5506fe25d40bd8119022609124bac7af0b9a14242d6846f16ce25d423885b5081e4d845ae956d118a4b1c62e9739093d1a9659c846d8b6a170417d815b2a12231490893cb13c2068c236897d02d634bc3f986a52696330a4bec5b52a12231490893cb0f5e05ac2e08d2f0d4a5c3c661446d93c2068c17d85c102b611b44be838502d61fcc9a580c90d4a3162236c9e103460bec0ad89a912fa05ec27885c10f5e05ac2da9509118a4b1c2e68c5d093e103428485ad119e223c4639317118648fc2b8811f08da050c1e78069053a03d405d81870b1a1ef43ac92650a9620aa236c4710f5e173420789f508d925f62b885c102d625f24d4c16b0ae25d544d442fb95422d2417d8c42989748fc97087cf0fa21634afd42fb95420dfc17d83c70fde2dc41cb8b4902b6312c0bd918307622cea625c5c1046e2cb217dcaa116920bec621c15b16f9241e1cb8887111a241c97092f7299a14ea17dcaa11692056c3d0890905f62dba5b8c7a106fe4b5217dcaa106fe4b443ac8397030a0f1c0d292bb09e22d240b585c102b64c0c5b8817b12ea1fb45ae82fb232e13445b34b71a60616d429489750fda2d742b182fb28ce2d9c6478b3a9693056c2e0816b16920e5c2b89673020608dc64d4b498ae2047c6624aa195422d240ad8b5496d309944d5825e96af0e9ca7e4b4995422d225a7c8c30bad2d260d18b3982b62942573c0fd2dad2a862b885c113c2068cbaa8cb2953f08ec1568264950b0fcc1f784a293c71e843df49e18b8205ac0c281a5070615c44bed755030525e60ad8a9492df143c28682dc8d4b22ec621857107264802122c7af2be60ee415c86e90d4a544c1b8829b048a56a2493d2f72e4d2456593965e917715c4a4346a585721a9241cc46f2d45) (q (ReplayFast.packedGroup 6 0x5e72439c9990ade16d42e988c711a20fbcaa7932b26861d644c58a3f13251b1e0ce85398d8e21cc29c8e47132e066c4ac4e478122256450d8a088d8f21cc72386c6947f15e4a994873945a25c443984d5099a258451992bb141921ce516853910e6288e9878a209293265c0488a088a7314e436389710fe625247d48a23145a288426a930e944717f42f686c70a721fcc4a4876d2dc228fc5119603143928fe4b886c70a721fcc4a48fa909aa28fc2da85d3118a4b1ca2a92ec9f5327fc5198a29143e1344a2687632b8623124a4c971129227fc5198a2909a21e9c2da956b2cd223124a4c971129228b450084d52ad61e9c1bd85b5118a4b1c64787bf141a1a742de8a8492931e9c1bd96e10eca5b948ed9279144524e63d385c508d24b0229cc6c70a7227f47238a008a73252449c89710ada5a3446185b308d21b1c7d48fd90a72401e0cd899c9fb315b47e5d79b2d193ea64a4893912e215b4b4688c5258e5e5c4b04e1b82624e4a49cc9711292386c4a889711292386c2c589389c37134495d85b52ad62314963934f141925264a48a09257625625b7c3c3019e0a6257bc4f11f9526262de96009293256451680910336265a363c6c7129121ce2bc95588d8f27e40cd898902b627ba362c3c127bd162e2e083ef07e62dba283c3c11c7204c49ea43e58aca0f92282cfd92a8e0bac7d4448d8d4648fc2da87a709aa17140b18187017a02fc2c58873091a14142838e1b0d8a1b1c01c946e94370fbc1f985c1200d2866461968c942f447c57b8af2830305e40c04a1189aa2b524f4d2831b1d272e3b592cc93670e444d94905920a0f324d9c7a90d921f3a1aac38d06a9263e2b5837f136525c64c78a1b206e27a4ada8971142e15c4b9388c5258e1e842da96671431263e4c795b512e2286450b85710b6a5c9c46292c714224d3c4e54a11ab6a25c43d795b30b7e5e1c508498f9432285c0ad898e92074d0c3b189032b874b1cb7655b5942e28640ad8199131d24263d08908ab67173c0b7840ea06f285cad98a189fb3551c7ec82e9206d481e10d9206ab670ac40ce898eab53168c2ce85608daf0e0c1b546d58daa177c36b4d0b871e342aa31c6b128c500f630484370079541e1258e74a9b7085ca8f530f8b6a4c3ca2548d9835218dc46c51f78d661cf243ad50711d90e6e9bb892510ea0e6c3c3812123ed50fe2bd81172c6915a63b387810ad10c1e091943f060d47e68fc95bca583536ca7551f9a5825642401c80323f12a2e54684d715154cf6091933ca0f73ff4174907a8a3316e428c55979d0239bc0f58e5cab0f1e2416d516b806645aa437c76b021a21bc9e54567a10a07e483745198ace1462800c1f920014dee020811aa67b0b240b1837d267931e62f9867898eb31d4268937a98eb31e42668c74a6334c64a5a557f86b60b6aab8c44b29d155b631886632a62236aaa9c8bf0da555362bd92f883871cd43f9403d807a070aa9fc0530c6a07d40e9420984124c92a6ec63529b939d60218e74aa7b0114a085537805a120c8b55531a496234aa90c483159954661b195038eaa0b7aa79cd6b02b64afe5f6819b15c946d62b589b298cb04846324c4b872e312a419cec9086e46d2209d64b082514ee49188330f5214ec95f52eb809654da666c12b0ac1331e3df929d0f9d247e3d487ce8b0315bc3be85890b02247a452c8a50f7d31fea798c7e975f066419e4aa5954a331c0cd8ccd175d1a4e34984788a674bac489891b247e4bdc95f85332e4d53fe0b1883a999b056c66654fb836a06c4192516b8c1645aa9fac16f0f5e0eec1b852418c6e1a149fa4153a49649d492085df02a553a610f8676a9bb0744acb86609f333e647c984371c91533e76991d9086e46fa71bc0331c6d53360ad8090a98b186c35b45ab878603743f385a70b56131c2ae8196a7bb1d9c9ee4cb38eca32caa5dc393071e329aa5bc68314ca028c96154af806e52b634180a3016e522e9418234a76706d40d983749b9f143416f487f873221fa43ec05b1b9d0d563d3876506fe0b243c083550b0a599ca4589130a664eca1aac78106aa4cf4b80887ca8ab1d94a2a54a38eca1dac5fd54a1886e564a839d55320e5521e2449592a46748cca41c7670a69515e3b2876b1a5d51563b58a20a80f06c40d98296a41f1d943b58d7e99fb17343eb8cfca3df1df49a1502d8c76489c33d5021a04247bc8c786f9232140868c9919b0e0a46827e7d64123b523c67e788f12dd12bde178902095eb0b9c88f4af3a05a0bac88b4af1842a49da56ec02924ba515a0a4c15702921582568c0312b624b048f241bf842206fa561c2572a912996309958e8a6b2bd429a8ac3033a29940ad8af09567136c2eb4927924e246a548c8a50f81292e907953c916f0b24b1b9376915714c4a03453586fe22ac532853515ee2bc4456c5b5072e241c1e648ab8a6a2bdc57885b50332292c2b89387118e2344b478af4906f0e441e645358a6a2bcc57885b515222acc41b88c5258e4d3c57a48378bae4ca445684db15a21bcc2708adc8a6b2bd457885351c8e2aca29ac53514ca2bd4578819914963284a504535a8aa2bc2259c833106e22dc4558535096551d61c9966aa8d71ea496a54658b6a15c4bbe912ca8bb1e046bc487f8f4e0b241be887ea8ab056c57a4907910e241c48292e1273b14c49ce5395877a) (ReplayFast.packedGroup 6 0x3736a668d1a9aef344468a815b178d35be26b8afa963b2c747a191b7090a46f25ccc4352a412c7658e91cb09063d3a58ec48109123d2257ad4f31add2bce468931726dd285e50b8af3223d285e57a8a1695a318dc5684a39885e5042448c1cd25122242518c6852b7a4a2411a4a278f164a32511c16f285d286e39094e2920f0e5c4834a198abe408a507c7af2f2921ce019928480f300cc03c403f807e21ca4f7c6112051277e076922493ab286c9de43e58b660f924b3c02312cd20be129882e93970c24abf49c580d238da4e1c0431dcd26c63a5938c8977168425d49a38086536a4d0c0ab2e11264e2b2944e930b501c9094105876204124b9c571240125c60b9922a92cf0084a1549458b72512a49ac3971b9924b611381550451243e0f1832c916b17042df841890e718649cd81b89077184c8f240b381664af453240b3806e1214059480583e2565a3e6c2e905da41a23e3c5bd2e951d163a287c7203207cc82a47c783de07ac87f4745a12e41d40fc90048dc71bec8bb46cd8d9a39bc83781fd21091b3636681f103e63a82366ce8103ea43622b3c5670d9a47fa2b3c5671ff91b360f581ef21b11b2eaa58fb28d8f133457546619fe60ba489c46338c2656422dbc5530b5916ae42581cc8b1b47942ed95a28a87207c40a453d85d20bd486492f121bd123609896b6859710bc21642b18bd64dc2085c6f30b5502f61e186f301ba31fc2d587d5286101ae05e810b00d6068c1588958817b0b2c4f782cb091a042c0358091141202f45188527872e59aa246c48d13aa0b2e035815b0217123408582cb13a90fe628591c48217042c0ce82cb021601ac1fc89730aee25c44f7852713861e0429e8543143a4d0c48092e125be28c4b2889b08a870fbc2df852b2b661d643d7858f1aee28c229ec973138604843c085770b8a0fbc2fe85ed02061dbca468a1d147e0cf43b289fd2666380c402452780d60b2c1fc897313de042c0b785fd0bda3054293876f02f61d9447987ed06fe469a293c3ef0bfa17b429385bf2a49149e9d18a1c87ef478c1fb91be8597042c0ce82ca87f71e0409088b48597042c24682cb033625121fcc19902150b2e1fc82cb00d625c4aac85790336259c3be894d09a24c4a1fcc3f907f6145e0cd853487f7289c03543f98596066c4b343f78a263fd2165c7af2b6616fc03587af2b6616bc2b79387118e23440cd882b0ef24d0c29a410b92e201ac08582cb004e005400e802307ee25ec4cb856f07de41dc49a8993289a231c46886e287ef0b2c085899700d625c41fb89a10efa0fbc83b8935132616c43b394a8859725c4035848d130a0b2c08543f7891a2614650810a8597265c4b585b50ade24d42e988c711a20b2c0b583f30a1655642df85470b5a1ebcb4789a085972e644c9410b821625ac1658971132e266426a806b0ade12344c283ef002a009c011801d0b6a174c46188c725c223449dd89a10b9a4d2c4bd8781271e588c985932d132619343ac898b07ee4c0c74a410b859625c44cb899909aa01ac2b7848d130a042c4d085b529964eea085c99907de17ec2fe85ed20ee02f44c986b702161db4b0542cb891a26144b889971332135403582cb0fd600540138023003a04fc4bd878110e50b2e4b88997133213542fd806b091a26142fa86c30dea02f44c682cb10e50fde00a802707e2008c00e897b026a1e04955932d13150f9e2dc837f13950b2e26685b30a6214f42e993e3257104e62b693f1114e2862085c6a3131902fe1c08b1c80d72584803806b091a277c1228a2c817b1ebc2e683f30a1605aca12406b92c2067c5068971091a277c4b08a2d12ee15c40358a012d1a2314908897707de02f473d93cb144102f61f780150bfa009c2f6876f147e046a035c06b144216fc20e842f141a28b426685b312ee15c449683e70346066cb4689f9133a230c463811f247e229c9709317121e4fc405d80bf017a1b0c08583fb07f204e44e2813f14721b2c36683970f9a1e0c3e3929102be200209cca0d0b6615c400a8393296a47c4081858d0a4e52fc2a589751471042e4bb85712d1a230c45393f10d86231c44f88c51146107426685b308d224b41f783e70bfa009c9e8848b087601bc30386f90d0218c44d18a330cc216dc19e82dd11b6271488c82cb0bc901ae20e8a0d145a13342d989770ae211a449685c507ce14041fb819b0a2e5a349e8899d0216041c46188c5118e01ac09c923f114e228c908889f0a86243c9f8848b0a2a10ec3a28633017a1a0430788008a730b1c182448d8d8e14e481b848d0d8e28b429c897102c616d45078977287a20ec51c83991fb1283e1f79077141e288a246c6c7145a1e9c496897107de0f9c2fd85ed1466391c50686b72576058c246897720ee288428085652845123635185b50f4e542408f88c3118a1234b0352bb8d8e40dc29c4e4792e21b1c5168a330a72391c81bc19d1339391e2e084d50b6a1e9c1a285d7287a230c51c923f151227147238977150a1a746214fd999162712507c4d112c2283c50046c78d8e14e47e5c1a312b11b1e0ad86c69d831d8c50f4e478bfa009c19983ad05be3b02363c9711c8e1b1c7e589971fb224d62668935257626327ecc3ef20ee264c98789969f971b1c723897112d615dc49a92bb132e3f2c4c64fa9843253ba723c9710d8e265c4cc84d50ade)))) (q (q (ReplayFast.packedGroup 6 0x42ca525c4db149653aa6efd2cf1549200e0948803065d3776b63940a967b2cf42e947e98fd253c26edc3312871376619896ca99cf058c6734dd786625d1a6eac40d0945374e00880969b9f180c0f196c89b9715eca2d4db7851e42420e3c047038d36ae09880cf032d36a62878dce9b3f0edc9f548ab8f520e441e68c17115622326c8c155013507260e482a49a831bf434084890d4d30d60f9959a8bc301540d4924b0fea1784ad14c3183e65c4cacd476782a620522f1c63724f5142e2f18234837f1a14ad787010c62216c44286d08313206cad74079a4c2100a01dc03b1b6e01e4903803b1b6e01e402181891ba6168428685090a1e164c6ef81bf1bb6367c1728de51bae447c10b8dab1356144c6f084a3091230d40f982ed1b96375418582dc85cb143428494c08127010c10b8092837f142401d8db724fa01e422693e5037e16842c984a104ba486a03cc1bf0312374c01d8db70b42143428485931b22142c09b8c311bbe0b940fe825d1b3e378438380791bb64f9493e84a109da13bca608aff0a6a1d9c6f24079891201e2618c03b1b6e06fc6188dd68a1700ec6db81bf1bae142c618c6210cfa08640e08de524ee225ca77802b1b3e09746ed8dab1bc2122420188e79136207405c450b807636dc0df8d910312374c6ef81fd1b3e0b9412e8de10c0e1c1c2858ddb086e47a4244889911d62384ac086628a1700ec6db85a10a12143c2c993e524fa012c250811b09da13bc6d58a4f07bb043429a42e59bbe00ec6db8d910a9e151490d8ddb08c210dc1ee8e47276237941728daa87bb376c6cf85a10b26378425195de85cb364401d8db71bae486c6ed84370312374c0fe85090a2600f46188893040241d20dfc5a50b46143428781bf06e20dcc16e83091bad070e284850f0086408a0e0c219038d06fe6ec850d0a1e0b7c6ea803b1b6e142417394c11bc9062601d8db7038600ec6db818904ae16942d1850d0a1e375c0df82df05ba0c241b841bf807636dc0c482571bb2375401d8db705ca0b9c6d5976d1bc9062601d8db70312070401d81c31b6d062601d8db71bca06240df81c38422375a0dfc03b2ef636da0c4c03b1b6e16942c98dd70312377c31081bf030506266d5803b1b6e375c10892511bb6144c0c48509033e14d20c4c54f0a8a062432684611b22376c21b85a10a12164c53e80f31b3e377424e84831a8106266eb803b1b6e552401d8db7031216942c982570305062602185090a1e054408d403b8a12143c6eb8189007642146d5403b91ce36a401d81c31bbe142c1ee8dcb03de18d402a931123e10f760c480ed1bae05541ee85a50aa609cc0cb81a48a170bd46f29037036e142a473c2f51bca40dc0db850b1bae40dc2d1855104f20f7413e82af0fce239a285ce4704c50f5e022977e84f718340f786350cc5070e0e18dab0cfa0bd46f241c38312142484b8dd6831316842a785930a8a36440e181891bba0f5c13d861b0c3e378424d8ddb08ba120421a8acc84f7070c6c8827b03da372c31f81b10a16374c81b8de70556378a6f3c7270e3a4efa13dc3d7031237746c8827b1b5201442a785a10982142c6e98dd70386087c01891f114f629fc42184d12ba90f5e81b850b055a374a13dcd910a16374c13a8dcb03da00c41eb41898a16374c6c88031031209d46e581ed07ad06262858dd31bae0f746c88da900a2070c2858dd30e66375c10f80310b42153c2c98de71bc647c44218811238a376c13d842f09fe13f426386392402062213dc0310b4a16842a7855300ee00fc09b847b034a13ec0cb827b098d471639985a10a9e112c30f957109fa18e42634de78a1603cc6e94de39b2207b46e5850b1ba6168c2a8964d11cf1fc46f341c38386377a1ebd1f1107a492c8e241c39bae3644018850b1ba607ec8f888431022239c6ee883d249640dc0db8de323fe099c1eb81c31bcd378e03a8051238a36a2473c43900ea01440298da904ea372a285cd91006207dc8f8883f10be239c6ee850b1bc6484e38182a48a1736444738ddd006207dc8f888451182210c408850b1bbe183438584390cc640a431a8da9051e372a285cd9111ce377401881f723e2210c40885090c72484c28581b10026372c0298075085e10d48938ddaa4270a7481b81b704c5239e6c8803103ee47c441f885f1086204441e924b053a239c217922b1bbe484c9448da900a201c494692251b954a3609b8dd7039a0a8417f83c706794a266c8829d11ce48ac6ef92130e3610bc25c928581d213f2909cd91053a239c9158ddf085e484c6f148e79b2200c40fb91f11086204414e90371bae06dc8148da904c601d40298dcb250a377c30d872511cd4a166e98d9f051e378c38094aaa45740dc0db91ff04c5489638d8dd7041a19ea909c03103ee47c441f885f107a492c6eb97731b96083431f92011bc21bf415252018c361c9433b51ff8a1210bc21b8ddb092a1e728f8d1e50c2e18346f2867d1bbd471613e82751bc656f46e5511f8a12425e287908582a24dea439c43710e519f628685090cf941d6a988dcaa06f142481b87711bc940de284876b2865142e286850b0c3650d2814c05100e9408e0a6811a89bf1514b5c436d87fe0db426f50078b8212827fac5bd09413f6602a84a91dcf56ac74ac84f1046030a723c6230a7d38de284969e9c07427c8ed81f51da9) (q (ReplayFast.packedGroup 6 0x58cb2c40cda3464a0c0668d6b19de2d8447f8d68a5072ffc3518be8819b1a8c0488d8481570694066851f0d7a0ab479c92830caa463401c80aa9c230a148c140ab8d7a0ab48768f391c2238540ba817d254a4a8c9cb861b0c4e16b48cf825f208602ac23c956f263b034c42195c71f194a0e79c86bd1fc600d40c4825f20861a3c35b862305ea469a0c4d5630c4e42ccaba80a30312469229dd2832b5d147eb578e111c2a16fc79c853b02ea536c95293450a3e189c98e453b9fc65acc01a86b70cfe1a3c85980a3291602ba066d1a31906033429d8d870d4635aa29dc7a10a7503368d18c83034a0ab4876826504d208f40668119229607048cf87071a662dcc6818ec517fd4b5e5b08b15134702445ba40cd834a5a0470a843f2dca1d2c8a585bf0306059cb4082ad22de268c1a1833d0376232c9379513019a4b5ca644c918e0e181ca6e453b8a760692641cc910d46320a29dc2ad1e72468c1328269045e4f948c684891a362fa467783970a76058cbc246978d2e1ed2aefd4eb16ce244a732ce650451553e0f89008921f1e4448743d587aa0f4caef513d8af6553c98243d5a2960f5489e55e5873e1ddaaf0d3951a49577e1f0918286e311941b85471870251c2625c1cb1895575637a84b9052557369038eb6ab8734e43518d1ea9831a8c5f54e63975a530473155b591965a5a946c5cf251956ce39c8aa4ab4b1b0c2584d9f86aa2efa0b7c16f1b3d220634280530c6e0744ad286d08f4b567455147a3a82209a23bfc7a50f460e8c3bf87970f7622043039246ab3b0d5455a44af8d9212baa8dd4df16152c261d08b08921b0b1ca7a4799921a1e62a47d75114b50dc6a478370a67b0e6499e4307873e0c1a6f6c4bf2a35286e3038dec816702840594a1981d6286a2a9c553143151b61f8946c86eb1ebc1ba522580624892915c489245536ae1de8daa93df00cc4f74967802e259a25dc59b0975566e0719402932716c44c9556d83ea55b299ec7a726790fee2bb83fa8a770e7429d53dd821a4f72abfc38b053111d63c88474aae348e4231554f8e9e372aaa5ce55273511d62ad878b08e95526157968aaa8f075c1598228aa630f0c3765525855e5c7aa90d723065d042e3c7810aa4e313c493849a788d2269aa36c5ed0bfa51b2370c78f02620f04bba86e096df1ba45b74de7a61a1f9a60bc3f107e6305a376cde70dd954565be943d168d542e202849ea9f313c4b9654f3823e3b1a4d3c4cb134d04be1b5812f06e14ece0b783b727654fae8fe92eea7674ecc9f554db8a125d8495254cb898201aaa64c4f501e9530e0359512a9830e541cb8baca8db1b7c1f9946d00d552fe06e8c9ea92b05bc1db9494a97709bc859548d8d6a5672984c62508bd0226044822891431e3c1e088a098e331c498447e58fe61f929eac7e50fc6157c9ea546f87860a62638c3bb0abe31c21bac3bb02de0dd2537d07b14dd4b269649726a5df1bcc03592eea22f445c84083012279513e04680f499c7338c6818ce319ca338c2698cf4a897076c98654498d661ceaa1cc91313c550d62b78a4aa8675a1427d543181e63d22a17c6ff21cd50ae3c79448a84b0e64b525423a412469a59ec5b50f4e0df459e54198722502e1bd92e6a80f165c2d3849ca7f30a2407a4e0787224b9a370c66d2caa1b842584d65990e159a6b1cecb0b1d312e361968a982f131c03544af89aa12ba5f3c6ad047e099245bc0dd05311fa61ca8571079a1fa496a4801a40a4fd23c2c39d02c61ea43c247e98b065df215bc2b70fd11e161be88b68cbb197428b8be68ed30234703465d9ac6056c6b24161823e0e5c3d08e730ebe1da444388891116305c763923f18964b1c98b85310f0a057c0b0865d13c6050c9b2868100a200bc40052e78ae24b9cb9353f1a7e203d40219252a7e306bca8780f4a7c7010c4d553df89ae55aa83dceb7208607ec8cf4fb5a0f63ed2207c06b0b96103a9ecd11520d207dc76a47938e961e4a9e8d3d1224131e62f58c78a7a340e41759178a77b014c31a94f8a77715242a5864aa15b0fcc85653b1886e47c29cdc6df0529321e81c8c871b6a43849c7c1eb21114dee81c8c87a8323aa2640c82310c512fe1f883f3097e01aa63bc3f107e601ac27593d898eb31d46438c8109ae31da856c3f1215a01aa36fc6eb00d61b7a7b6cf6d01423c2a7abcf571f6a56ac7eb537181ea0a2439e536f83ee44329a1c2d5065d42b627584c0a14b15bc2e94fbb9f7642b417690a4a19340447df82e921913f6e8bc8fdb05ea40e2996c62d092a55d2995c6572dbd4c4e0b58370a623188433a46ef8dde1e344ba52438f561d2c3f34a8186d6490c1b84a799502136c53c530b808e4d142f588eca1b3179c2f895148fbb169c3ee84c6a06343640fb9030a58316d464784db27f14aee2de94089c0f15f470348f5872a52fa386c8f50e194ae63d78374a52352ec5d8838d1785454e2a89152a51b585c0cb528982c60e3c482526182620ef49f54a238776288a6f6c6f91bd948ae308803907fd489630681fb23c947fe02981ed00e947c60fa802d2bf1471630f92270ce544a62de893ea23f16f4404509786261582842c621042a19da83ac06b2a161bd281bc56328b6408ea6194c90aca15ac5ba4de78f561eb497795149bc3460c6f091289bcb1c148b94de3836206cc14a4de1869a) (ReplayFast.packedGroup 6 0x2b3405c9351103a467c403871b1a824692039cf39234612145458acd04d210d4124405d9e7201cc1ea805d0e4e1cb4083919f232e54f43ad918c80bb0f5437b80731e72468c39b919701e21c8427b91a50d02017482188bd231a0114209809b043a452a02ec2130086026c04b805d00ae131c2ca85a9029a060a45ecf39268e07a4449cd9122951cde8d184c91c2a22f40718f8d0142224c8cf873704ee42443ad918d2502410c0f780b28eb710cc3ad48bd9c2a468c45e919f159a10cc8c680450826026c15f8a8c93df09f47c648bd9c2a224e38e9565234a463401c86110feb02e4935940e87ab01cc79c809d07fa465c70a83d487fb03c427f43d581da398a039cf3900e60f548d182b907f91d6e24186cf8c16564a1feceb70e5a465c393919f08722b34241918d250241ec15a8a7687ab1bdc75b83d5232e1ccc390919f234a0ff425384f705860b140758f8d01421af48c6928114dd1af6303848929410ff6340919f0c623adc04e83fd231a4a04821907b0c66554c41e43fd8d0218c4303802d091210dc8f489fb1126226445e88bf11c21b3c32f877d0b6a1d6ca5443d5890a0f5415c8acc87ab121437b802d087210d48cf918d0e3a4a048d290430d02184c7d6407380e6465c104c0f309fd01ce79c83d5020e01cc8cf8eb7013a13246a584390412136c241938115aa46342df92810c4a4adc0c186bd0b5230cc07384c3057a4f82104c02d01622064926925f2a6e463494092252085041e05180a1168101ce75b802d0c361aec10490b32122028c0298073232e13fc27a80eb094e3e340618821102e4ad2039c09d00e6136c26b848315aa463494086bd18660af463d40739d6e186c104909100a61aec85980a3035600b404e80b11032205492f880f1cc601cc8c692810d7a054c0738f8c80e73adc1f4843507fa1fd41ff807500e6041c30a86bd1fc6469c12c94d287ab3adc79c809d23463ae41ea80f3232d0f568d1848507aa467c38284391a890f568d18485005a02e440c924d24be27bc8c692810c3e410c104861307aa563a75cc4ff232e1214731cae109ba2b3270ac4850906468ca9e918c927324e440a4dcd8d6e53149844b41a9763e324cbc4850912465c477c44d23191dde13a90908d7b3adc821907b03da186c10490908a3f0a247c643b38c7e20b2124d281231902ae3d788ee813b02ac0cd851f0156027435e8199033a1ddc88d83b305fe1bdc0f481d7212209244cb842f0ce2467c31a927b10a2230413d86632086182c90d918c932f13dca1d919684930ad4bb7946d292a08ecb4587b10dca1b7ca3182488eef0d0c8a546bd815606640ce92828a3f02ac04e851f0336446c3bb451f813a02ac0cd86bd0eee05ac1db80dd047631bc54040ab813a147c9b980aa8ad715ac9b34939a4ea2332055c0ab28a624e41d891832ede452c6e6899717d230040cf8b150686075cb328bf7173a16fcbbc823701962d0249cd4dd28a6398c6418e151271398e0559453180630040cf8e63162905860b08eb926b239ca9c0c485090650e29b9c1a30155385609187872cc13736a6483971905147e04e816b068a385435e80ab1e7208ec54f94932166189c05188cd10b249a4057802b006a00b401c8fe31d6e463495b865508a222d4a6d40ab8a3e299a04ec0ab03360272645d37921210276055809d033a322c1de9183158a2ad41c88afc991702740558dcd19162ad4551946b15f9322e0ce8c8a9b9b0664055409d9b9a516404e4249837a098204ec0ab02ca373404e86e903320f0c9b980bd0a96156c9ea806b033a03549c082b51bc6452ca9896550e721cfc358862509ee0924230820b052950ee56f8ae909962b4aa12d351233d3576abb8d4909b235726e6cdcd0eee066c0554dcd9b9a02aa979c4d915bd37360ce8199272a4a0a645ccd919622d441cd8d369347059405e477795f213ec8cb963915bd0f560f69090815702ac1ea8c8b033e1ddc9798dcd1345367e66c92cf1961322e28f8776986f30dc6244c839ad602446c447778eee2f3c6018c0126922efa3bbc77725e6058ca2c94c9071e24e40918ec6927332fc0488cc88eef3004a2c8bcf1b3e2eb21eac3d52d3a4bcc0b181a1190636241ce87a90eee24e21eac0ab28764bcc64583d5284a33221eac09107a950ee0d08b15177e2fa460085bb0aee322ca808baca857024456f4ec5821a15aca634dcd9b9a3b1469a4dcd9d8a37324d1c9a316c14a0e19e914a9bbb09dc8484c83a99a35ac67788ff16c124e68c183ab199102ae05592832346377460040ab8156067c28fcadf01222bea055c0ab2d3a147a055c51f127202aa35ec6bd1906468a49cc3c71272359c0058d84927324e4979ccef0122341249cc1a31c1e058c56f80910b7653ac49c8913247e2a246b9942b19910f5665f839907a9323e3b1966c8a3f323ca6e8bbf162a4a0c3d391a30a3e263c5fb4c8fa9ba02aca3b92f316862dcc1c78c8f2306244c91f83bf2d814bcea1d809125e63412a3bccef1d8a2d82979cc8f28ee4bcaa6ecbcf2993346c0488d34a873468c3ce918c9a770e4452d4d0b8b76278a679d4c92872342c69d40cd819a34841c78cf2a9932f446038391178150e61cb839d19b503361cb839d19a502ae05580cd03461a74a1c8ab515fa299caef8adea873361c6b38d0317fe16ec5b39438a72f))) (q (ReplayFast.packedGroup 6 0x7fc44b468783124634316804b1e7200b402e842f256a206440792d903d223b232fc189231a3ce402e81a70c5a012c75b802d085e121405c8819101e23b40f481ff25a6014c84841a79d6e00b42179043034e43b40fb86330a3f210c23fd269102202bc1a7c00500e9069e8218eb7005a10bc0d391970896467c83d9225108649a495a8f8d1432469437c94aa834f410c3098eb7005a12143fa80b9234a206492691e503d241ec30f871d0e8d062602e8189085e069c28f8f3921da22648d1891708b2467c30584c900720fa404e8a6f216606ac05195930b660d3c7c680e50e56469438086850c6256bc0df885711be497c923865f08021e0c3ae94a8869f182c051959308fe16cc01c8e0f1c264ad440c88151096497c93a8c35080208d4ad782312122513434391a511860a3445c834f230529be0219158922f3ce48cb84830072131c05c85dd0c1620548cf92751f56239eabe90b2913310bc44d451f834e062428f91a30eef189c3b0c2591ce9147e0c4805d085e3ce44cb851f232e11648cf922b113223ac3089593143602848d28a191f191cb6050875a8a3f48ac44c88eb0c22564ca0780a301420d9e8d2851f2165069e0c48f390072017421790430c320d9c8d181a721da131c8cb8459233e55bc0fc8843108a49a446092b52b5a3e348d280e50e571c54a7144c78072120ca1380b8834f3ce402e818906ce468c08390430c3210bc04e95930906465c078872d0892116427d919f2d9e42cc39591a50c62069c26381ef0eed131e34292c30371069e8d286850c32069c79c803907d23e3426381cf0b2a16a442b818324be491c08184010ec223ea395ca1904ee3e3484881ef02a620f40dc4367807210bc4cb872a83133ce402e842f06ce43b475b80390312467c0fe860b117a206495a80af1f1a001405180752166204c14488c12b5a469245ec1fd11be203cad6807520524694209c0531b6e3e320c4cf3900ba0d9c2178eb7082622f444d91a300721c940c448bd885e226c8d1803907ea465c22f84830172206440a925f24ea0ffc2ee957d2166558c3389544913700e4244872b91ce48aa209cf3921da00e482181f703724cbc42180050e550d9e02e83670826226c39696d09137096445e44139e7200e402e842f23461224915889b103a104a45ec3f515e2117a209d2b5016e3e3405194ba86cf3adc79c803900ba10bc82186190826468c0838721232e041c1b3919f244a20f4421927524d24ad47c68a1904de4694ad790b286cf041c0578819249a56440f6836721211c8624195928827410c75b8039091248ac01f889b03da207484892b500e709d47c6405d9e7201748768073082646349408917008a5594821964b233e00dcab7884324d24ad445e8f8d232e03949e3441380e601748768f3908261c845468a6e959b028461a80551d292a3602186f7151a465c3928715233e4694566881524d249d44318ad51f1a015c5a08b9981ca025a5a0c1e905492b5631381cf21660a9412981e903892b36318804300724ad47c6805701ca025c0f48203212202bcac182a4951b00e470a88bd1032205492f9275151a467c305843307fd2a363888fab234a2a2e85980a32b5d29be39086f708263ce401c807300ba43b4821882d108620fc934885f117a465c392919f03f20a92416d043037255bc0f481eb233e424430d863f0cf11c862098f3900e601744169563216629bc390919694df028c01c88bd0eb620548cf927507aa56bc8d2482d9e7200e48769043105a210c93492b51f1a22f4ab99196917b385405c482d837255bc0f481eb233e424430d932488273ce4039805d0826465c41688bd01de468c30890ed007213dc5378f8d256a20744038d410dd64692537c04300ae54e410d8096917b104c8cb8f3900ba01cc13480ef23461224546482d8826465c039872181de13fa1eac63907a9104e79c91a30912184402e90ed007201cc38487f50172469440c925f245610cc8cf86390826481c13486eb18e9104e642826907ab086c41640738e42463494083d51d6e01748768721231a4a0482181f70826465c0398f39005a468c319884324d24ad40748f8c8e43104c8cb8eb700ba43b479c88bd234629bc37b87250e2a467c39091a494df3ce402e90ed1d6e104c45e91a3232e01cc01684f5094e29bcab190b3014602bc40a9275103e56bc8d284b91f1a29de02880c294df3ce475b802d21da410c0fb8619263a47924fdcf39005a43b482181f70c32550c05c48bda32e00b430884890172206440a881d24be207c403916b1a82467c8d2871b09ea129c25c8f8d00a20284061441380e63ce475b805d21da027426480f50336104c45e918d2502410c0fb89fb07ab1e7431294110b7e4adc008818302d63f8c1ea904293f7410c37b84c91e72468c39e8485249e0a2434190b2917b10d42418bd702b6351a209c0d31a9501ce02e90ed1e723adc04e80730826465c27f87250e2a1bdc8cf91a503fa1c848c6928120861cdeadb956e8e4307f4a4490b3005a10dc30595ad277a2384848881125b20a047c644139e722e648c692810f3a1894a0890430b7e4adc0088a8b046e3f8c1eac2f528464db20a6ce6309b659fa039cf391d6e0174876809d23463ae437b8073232e05348c69281208607dc124d5b70c65053604e8eb71d7200b41fa84890c22) (q (ReplayFast.packedGroup 6 0x469438a868907aa467c30587612166028c05b9593103210bc4258097212230d47c680e5097213f204bc043035e016c1018645012e0a3427290748ec301c40398367234a0f548cf815f0c4e010c02e8f39092a463401c90ed04a60a240e28f8d04064ad4618909086cf057c039862700e2010c02e8f39092a463401c847b054642cc12981c5042e452a151c0a30a7602da039c15f00ba3ce424a918d007243b423d90430c3201cc40c924d24be325c416407380e646940af805d1e7212548c6803908f64ad405b8f8d01460d9a039c15f00ba410c79c8495231a00e4876847b0546467c0fc956f0c6220f4421924b24d24ad405b8f8d000a028c85981d100e50a8e0af805d20863ce424a918d007201c4876847b08b220b441e8843249649a495a80b71f1a001405190b3050242440f595a082bf43b402e847b23461d848cf87070c0e057c8cb8f390f06469415187f68f07181c50d87f511d6000c2f0d26901690d9e14490b285470d9c8d1415fa3461d848cf860721da1c1c0af807100ba11ec79c8783054646942f087f7a12207cc31a841321660a249bc8f8c8bc3010c02d8203012e13c463e828304c90a8e8d1805d00e2057c3b08f390f0643b48cf870708f61a043188a1b11ca23ac403924b24ea22fc93488650bc242440f98c352482178c36882a31f1a42cc1ca8e108bc3010c02e847b040617847c680a101691e0e038889911dd1d860af8737a40e01c22f0c05717310f5622c83d48bbf00dc918956e88271a0ca3f93f682bf468c876815f232e1c24821861300ba11ec79c803701721fd440c881d234a49344038a650d4e07ac34184132121176e38495ef054a1fdcac04367851e0a0c7c690b30d064914820415fa34643b4821805d08f63ce41b3909102be467c38381f9249e1a0434191a508270a0c8594367806e43b4309805d08f607ac41d883d1086211493a9269100e56e41b3415f80e2116402d8db5041e452c185815f26d90d9e95a941306cd057e0a8956080e3057c2ed8eb721da017423d8071232e3ce401680b910322054425880f24ea17842ef919f03fa10e496986870825177e02e85db02be43b475b80711e7200b423d80b91032212c40a92750bc21cdc859957d0bbe1d84848805303e207423b0c7110c721a2431381af051e0814956875da41a1d1e14690748e6f057c02e85db21da3adc0388f39005a11ec05c88191096205493a85e10e2220ba2f0cf391d6e43b48d2977321222a2c8d2919704a60a047c680f5193e12a4547407180ba11ec24a918d1e7200cc05c8819102a49a4425925f101e49d4431916b233e1784848805303e25dcc8d2807121661b1eabe85df03a1178679c8495231a11ec31f8205240210bc1ff85dd2afa5514859415f8bb63adc87691a31e7200b402e847b0172207440388151032212c407926910c649d4adc90b308f61b1c8d28071903e00b41448f8d00a20284141909103e207342f0807105420304090815f07263b1a363d4132ee6286c308860f2122467c8c691a7040a012ca8f45db9d6e43b402e847b208600c40fb86c71e7227ec8c680b9092a206440a9269232e4934425927510c656442ed85dd24264694473828905063e34ad190908d8f3adc876904303ee00c402e847b234620ec421926901723ce235dc0312b924892304c611290d147e225928087ab1c6c1ea447f8066182c81494f72b590c6618c856087fb1ccc22c83fc834f1b1c5704189ab5a498c152409d8c6a198c46093f680e70a04848405d9e7201742178189231a01cc312809d089a0114ab29197233e069c8ac90b301461d84876870b0e8e0a94430885d11be49d411a85dd0bbe198a0d3d0430312463404e9565233e3ce402e844d232e01140d390ed03f21c2c39b41a78c1a3ce401b8107015e206492691e503de452c848805b13bd027679c805d00e606248c68625034e012c8ac90b301463adc28f90ed0e8e22d40d7802d07de10bc04e91970896467c0578819101e22f403a8609009e469c90e926e813b01cc75b81a703124634025851f21da1d1c79c805d005a10bc04e847f10c61aec40c880f25a626ac029914b040242423a3c1e913551aee05c84db0549147e0c4918d034e01cc12c921a834f3ce475b802d03124634039862500ba10bc82181a721da07dc28f904323ca185c8d3921d26da1d3c91a81830b7e1dd223fc02d08fd1a1e016865fa56a5bc481441a79d6e18942178f39020e410c01680af10322054926880f24ea48948cf81a71f1a09d48ff9090834f1c9c35d90b320863ce496c81cf03da197a039c189231a01742178f392346069c2269565132e465c8cf870500e61a1c3a08ae1011e225a343c213112d02ce05186831fc61a9c01a926c80e7467c8d191970e0a3ce48218687212201cc1348741190901ce05980728d0f07bc13d94a714c902ce01b860701661fd40f7865f9bba46920d3d1a3031246341f7805d085e3ce475b802d034e06bc025862d27ca22d432f90ed0d0e3e343a391970896467c0fe87070c0e4ef4848805f24de597c053826524351d1e75b8f3900ba06248c691a3034e197c3438f8d0c5a012c45a93e5035e00b41f7842f090a02e440c880f11da486c0f4826525a6029c027965f24dd197e0c4918d1e7201740d38eb7085e197c8cb844b233e181c3438f8d1432469437c956d2122) (ReplayFast.packedGroup 6 0x425a4f4c5772c39277eaa38342935b0e7455545c78b8e1e1c9e192de932f1e843be969b266524962dd865c92431df49d6892511a24cea48bc77d26751e663b2879891df16e4a9148eb95ae01bc52848e98c261fd624287f491cf136c55f48e5885e19e245cc78f2ed517762ee88b886330c5c18c41a7834e2be246fcad71ade2b8a3ffc7ff09ae133468747478c8a06c4379874689731bcc03581b3097123366a58d511ace132c6b848bd81fe0b6245cd18f1d5e10dc8c248999a7e3572449cf051e6638d44398f2e90cb010c47648458b8252f241dc3f107e6532a3aec61b0eb920e600882d8905b1704bcc47ff9a22132c692475d98161d723fbc18302ca06923c1c74b087d02ce05990d0813f027c8098e8303f6439a3bbc20508b2010c23e441f8abe107a3b0c40524751d76b2a87de8e6f0164490472780a64b4a38ec59713591c5e2cb93cc8b3316649f946d589fa20e427f46d38b825d3a2f0c6210ffd177e9368a1a8bbb17748c384391d59177621984351d6109ceb2b827321b2079a213c423084e13da25cc2870dd911fe05086bc86cf10dc44d432b99f22f2a153c5cf199904ae095819683930cbc3c586de8173232c19540b581420d9a001c0b5000602e20afc1950349041e93a92408167450c0fe8e98813f027c72f81fd2079027e0fc81f71d61025e18592c480e710bc20a4071886e11fa02ec07100e6027c04b877704b23adc578919f00ba07d46ee405d80e201cc04f809704b22bc48cf87771d6e017423d8f39020e00b413b909100a602cc24a9197087202c4b7880748167017423d807100e6027c04b82590eee3adc578919f04ee177c848409780e601c404f9043012e07a413b909103de556c8cf4097a086027c039807100ba11ec04b8eb702be42cc79c80370972206492691e5037218348c6919f0442114c9564097a08601cc038809f0e2e017423d80972122014c0af90b31e7212e41538819233e203c30d863925a610bca74914a813f01c402e847b2346027c8cf86071e7217740e481e90bc23adc3699197093e1c14316950729de02cc85946d380e601c42f08eb7039207a402e91a31e7211ec078827d04e23e3485980a11b1e21649349259007223bc44941c980e201cc8d1809f0392467a367c6832491178604f919f012e424402e8f39005a11ec2f08f8d014202c440c884b11a51786038827d00e5177e439918c839309dc848863504e242cc341924913dd027e8d1807300e2017438e86391e721774842809f00e201cc13890b30146017423d802d0391177602e8f39234611ec821815f295e42ca0afc07104e201ca04fceb707aa114c24f409780e609dc038407380e2017423d91a5013e01cc3bb8eb702be467c2ee909103ea3ce4083802d012e56f21b3c02d06cd17760af919f00e2027c039877704b2017423d81ff24a23ce48c69351020e1b3a0afc071013e01cc12c8af080e7410c039815f2165163625c92bd2b1d057e8d2868500e2017423d815e854f017423d92250bba210a039d043054e467c30691a500e209bc7c68073212207bcad58849107e563c79c42a7a0864694038805d08f61634153415f9e72041c0af45dda4d212e479c458d80e2027c39390430b1a1a3c97e458d813e4694038805d08f6093c153cf392166041c342815fa91612e204fd1a523461a04038805d08f6057c8cf86310df2286c47288e924ea22fc92f82a70b1a3adc10980430bba42cc0e795af0da63e3404f84a72b3517761099507049618ac31691a7231a100cbbd8fe28b1b469402e847b143623ac93488e52496163446990908b1b01c402e847b04d642cc79c80a3005a02da153d1a500ba11ec50d88e524ea492c0389043054e42cc0e78f8d04ea42440f79240897300dc92c42a780ba11ec50d88e9249a410c039909103de299479c415fa346057cae680711e72017423d802d054e0854125927682bf468c02e847b20863ce401b815f054f52b485941c993d202da0afc05d00e246948d1815f1d6e410c309868108f609bc1358f8d212218dc0e291970df6503c254955311c90716110873328bd057e8218613234a01c40188f3902be424413a80731f1a42ccaec92b482bf07b48fc407384d601c68768073232e12e48cf870b054e07240af807100ba11ec79c81c52166028c05a881524d249d443188cd054a07a40f990912296016c6f5828d061637820e2c6270086094c14481c51f1a080c64544b98e6e0a9e82190ed0972467c02e847b054d12e682190ed00ba01c40af81c90b1a42440f5847b097242cc79c80370172206440a924d24ea47942ee957c8b1b1c4431c861b0d1206c410792ad051e1d7225cc1c921da017423d8f39006e02e440c924d10960a247c68283212207ac2c641c9a34a017423d84b90392057c5378070897342cc3428f392afa028c2f08858839343b402e847b208607248cf82a78bbe3ce20e4d04300e6465c87691a50e0607247c682a71f624242153d043039201c46da82a705320c448a542a7a34a43b47c68073232e12a4381805d08f609fc8c18f39014202d440a9269103e22fc43180c50daa0e5c15341c980e6465c87691a50e06017423d84b9212207ac79c8037039202e225cd1a500ba11ec14090b31e7200dc1514367ab56025eb8980b080e7057c039862700e2017479c8495231a00e4876847b06ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d46658bad166e23fc0488ca3197e05ac5ab89e0906b1fac53387eb07c20684a528307267a1e123f5c56f07c20e840ad946117650f861c0965115750e061d0815b14b10c1e1c383a7070253d43f582c712fa0c1c1f043378d661662168cb05033a068481182d1066e33246bd949d16e90cde0d09023033a2c1416894a5066e2fdc5788b14866f5294584933b2746234419b88351af92c2659b968916ed0b4658485b5270e23149088b1f05a232da58fc5b5270e23149088b1f29462fac58c8ec517f52c7e9c388c524222df49e58d8328ce330a168c9e1048a040ca5182d117f52c260ad8b092f0e0e845d54b05aca206740d08387021a2aec65b877102b6528c584978722920df45de45c98eca1dac6bd43718b924e5caf442d781065a520b9c17308ca4974014836f05ae0dc2486d2cf1a090c16486830491f313b4a8547cb821a51c21c0c10d1add008e1c083a90f5e008a1f0cc8318050cfe3a58560866716cc2d8865c866350ac533410d833a043215bc5b3282904ee4588cc0821b068c19f810d02762cc41998331056e0f845828b9117261df42bb932287c304ec19f8b3106660cc408682b70f9631241f08c228f9716d43e5943d29be31323e5cc25163e23e461342b7866204ec15b87970f962e44a6f8b828f97056c54147858f0a341c6518c731a090cfe0d1833e8f0b2d0c5bb8785166d0cfe3e5833f164629ac57d85b5287a2c0a591c3e10b17537c53343e18342056c1e9cafd11fe293219fc10d07c206840f49459067d0ade1e983e105820e1c2c586b322de09a4b0d8621056d2aee5b48afa9217242c5a347cb821a1f2c09d8ab507c207a409b833f027651642b89727118e234455c891715751f2e09d87cb06662d1c5a1890b82b62c2a3e5c1e903420cfa1cfcd05073e2efa19bc7cb023e2eb2086c19d066e2cc4198810d03462a0a086c33716620ccc09d81a3021a294455c8aff06fa2bec53585710b6a175462b8a4b11d61d649818ae2821b294429a810d1162312a1cfc09119dd0cde0d1833716620e7c09d8b2314ce04ec5918af90eca024408f833114fe2b7cb12890b182254bc6a0810326c22b4a591c15b07bb537c52d439f96620ccc526813b16620ccc19894df0ade2c7c5a297270cb21d941cf433782762cc419983dd066e22c429a4337a9be1e9c19982ff066e2dac5b9865916450f7652083dd177a36445df43dd956a0f7436e4b3183462cc2625cc4b1a092cc65988aa7166229ac09d8b31259e2ae2598c1a3027606846c48b310aee1d9454c8c5715452cc659894df166d36261d0813b16d1312e5a386dd17852c8e1be88ee90eb20e443a433796460cc419b8b3696472c8c1998c1a986f55448984b69956a299c9988aa295bb01243d14a8195ba2a049ba954e95bb2a0473481eb1ced2a067479375203d240624a826882e705cc00f8a808f974a546604797986e2e3209dc3a7055608ec1c0813b2a4e161e11b8b69008e097a29ccf4f0f6e3d4a1cfcecb0f2d0c160908787060a312c3e5430782460e7c98d93208047008c00b800f003e2b7209dc19d2ca214e40d18a6b05760cc42c38d8919921e84183813b039602ec1d397768b0f068c19b83310b0d1b5e2558b028a730cc419b9651057637ac7078b1518062eb4a5285770f4250843b281212d0e4dac1c589010d8621c4b45823b039614e436b4e0f8ade1d941d097272d322eca6f5c3312ca205ac1c0815b294a02446f585772676240448592e11822383c9d69689071632fca7e93fa9c1f05ac1c08d6b2d264fea6f5c33702b6525a6f3c4db279d2c265848b1895bb5dbc56e45d58ae2047c2ea9508996f32dc5354d458d121bd25b3d387118635145b39337194d35165e18d451761374e00c8dd29adf0e9c6b74dddab521f9a6ecc2c128d136de3f5941c96fb2ceca338b7c9b232c2cbc38bc28a87150c0614d8f8df2440a6b8c54b0f12516a6b7c3812d212a061208a809a1f142489447a3a5021e8a60bc1db0506379a50dc28305021b124d6ca1b13591d1e3748746919b0b0c6874899913223325b7c02d256901c60fe807083bb04cc0ee42b985722dba402c29d1009154e2ac85528c031804a36483b90764fc24c2cc171309359e0fa93bc9abb173c8a943ab87563762568c1ed15a120160e588049aa3037403593e8848f1ecc1234c658af231926a5d70f19612af626b8abc920f0e5c4834d45a76a4dda6a0c5772a5134fe0ad8d0c97ab2f540ad8d3c9a772c3cbc78b12920f221c483923f25c216142c195fc938f06d40d98375138d325e2da92c8924f16d44934c7598ea325c0354927924e5432687c4f123ed33e61e08e1a999b4b3c5a34cb795724b3c5534c7f87861bcc06e8c7e992f1bccb2b4c8f9eb23df41748f6499174e8c29a4c7d9e2e31f48884a918b762a442454c859d8638ec2448ed098fb122487e4c7b8f4e23ba63ac3bf0dd924d6a028e36924b337c49a45b98b7224925ccc17b26c111de11e84769207576c14c45418aee5d44481891b0a8250b25a0c9190f7d2bc62dc93dc91df323c4774ae182f2536a56acb852b8a307a547c7a92f1924d649a95bb196d29be56589ad935a297249ac93514dd2a3677482e91e352a2e174913294df56fc5d24a1b872e34ea50cc39702c117c62f885f30f69251694e894482c305842c294f293f70ee495c49ef862a) (ReplayFast.packedGroup 6 0xe0c0d280c90a66003c48685712e4e231490893cb0a2e15ae2df8383105605ec6b845338192003c1c1890d165a0e846078b2481930614486800f070603241a283770ad626d44db8b2f1936103e2b89727119e223c1e688c711a2231496385b526761d94b3383a10efd0ad62b5840f056a14cc0cd8ba08a67003c48685712e4e0e0c46388d103362c7c5cf42b5856a103e486815b120e2cb40078383121a056c06483771176303c62c43b58b6a14ca007c143001e28f4486819b160e056c59642b583362c1a0a1c19f0332295c4bc890c815715bc6b19744801f0ad454a82b50ad6326c055814325160ad44868571173e003c2d785bf270e2a2428b400f828605ac1a289a50f5e02ac1da8137081e28ec00b800f12e253449374a3b828605ac4868245015604fc9a5857119fa142428b91ed118e4c5cb7e9364856b050c055856b121a28ec0ad928b17420ad40a18c0f015528ee0a180ab0ad6243454b935715750ad60ce890d03462aea0a1c14301920ad40ce8a3b172d0ad648694df2886050e0a182b5281624321d4d2e52e4d050e48683a902850ad615a838f147724341d4c15b18c50ad615a819b1526050a15ac143121a537c54a4143972e066c54340ab960a02ac09b81a507522c8c9fa920507865dbc0b28247017a01ac0558b0902422c144868571026e5c9c4639317028601a43f9882b0dd2302c6388281056a4dfc51d8a94856b19b415a8b2b867a08aa591c0ab01922c8c5844a3b921a15c4b9388c728a228ea591c90d28ca0e846314b0987522c24627890d0ae25c9c46388d10156316458fd72126752c2648685712e4e2314963979718b12c16582890d03362e540ad8c58934b06d40d989a50f5e0dca582c19b160a24341d08b9e960b02ac064890d15e30dfc45d43a98ad6316c64d83a1121902ae05581a3033a2bc41d48c59034624346738a8695e3243455dc15b14ad02ae05583a98346067452b40ab921a15c4b9388c524224f2c28b85bf0a1205ac12286dd0206241c2e683a9015635c43524907921a056c64d856b8ad62aec4838a56957724340ad8a95120f2434578857103460324483856b0b6a2aea578c56b120e067c58349078346032448689071ce52aee4cb8b9e95272434a6f8b9e951f044c1c3456b833615ac0cc8a3c8ad706740648a95121a15c42da89968acb15942d89387118e4c5c2b54a89918a48449e54945928a4dda486ca89151e2e744869416951f066c5494a89833e2a4a51dc5170b7e319243fc16310fd24365958a3b121a596c62f4a3b878e061451d8c54921b58cc1e38185121a325251dcb9d019251d4649490d973a03241cb8b2b1242324a47fc321104a36021cec39d151e31a2475c5b506f64a22373c6e70fd91f2ea4092392555145e64487cb0a2e2e6a3e5c15b19190c6614e87cb0fd50196032831890ef4bfc88991d90e16473a438c83521fe442437d910a906b20d438286ff221d20d66c791008fd7470c381870923a51f2e380870b23911ec65e4878582b6347a36bc47109410f761c3829887a7188491e43ad89e251221d5c5b50ba90e9e5bb8d07199621bc6be43a5a7961972013c011004e03f405c438781a6530a011c1a300450c1e1f7930100d50c162749604829b053456992f315f10b0674882e31cb90aee2bd88972a6a547caa642ab8b065792011c305033a008c535410dad2e04b4a40810d0ca611da086d4812b6902fea7d8dce8047008c1828afa804704340118305160616d4a1e8ab9048a2b8c3d0950918861a7435180bf15fd043601185b5060a0f7408681a12a29043616082ab070e04341d2816b0f9653eca76823b0b2e1ec415d81d72a924e6c38c81bd1bb50aee11d858680470e9c18285b52a1223149639211026e043415583ad29f60e1c183878f12c22bfc9e585350b7e0f4c54182bb252e008c55c837d29d62b8c43883aa804716fc08683ad29f6008cb2f823687a716d4a8488c524224f2c29a92c7114604dc36e85d5020623ac9b08e7b24ce2b8c1fa87591bcd0e9e18281a114a10c160ce830507a60cc2182c56f2e4e231c468815b074e067418243a7833a0f4c1d3833087a71e140ce8a670dae1fac3c281a107a62ad236bc6d70fd70aac3f59651021a0eb4a7d8387060e1e14438883515690eae1d6878f252e49cc0eb83ab1bae17cc3a7854d245e31b4982483595f22b4c32b876506fa20d48fd914290e34c0cb7285090f1e17342e09303080a4d8443b817508e64aec2d687ab256520d61be91488fd71e140d08c8b14991e160ce856f02b65c9c46288c7258e23441d387850fd65e5c48b8bc48fd7056c0d0819d2a351e161d386d792fa0f721f0d31711a232ca182c305122e29b21eec2ab070e04346db43a782b659440ce83dc860f04346ec430583420b460ce8a3a8557067441a81a107c20aac1688cc918024b3c3c242d183420f8415587eb106a15c4b9385b511862d9c91f8ccf18122a2468642ab906a0f841558cc9060e3002155c83503420f84168838714a215c4b9388c310e24b841d38c0917621e849d5838b05560c121d3c5712e4e05ac2df8387048a1b5c66787a118861a7415583a729da08ec3d893db04c210fc8f54337866e4fea41ac3e1106a33246009651121920d61f08aa703420f84b2887eb1572339c53547eb9676333458c43e1833a0f843f581a1070e)) (q (ReplayFast.packedGroup 6 0x1ad635a800e837b06f400746b18d62003a12fc25f001d0af615e800e84830904007496995f2068c4b58bff1a6625b45b9965b1a0625a46c29339181e361a4b6c19f15f125ae4b481651b562be24b4c96917fe066c57c4969954a34cc1c9966b1b090cce3cb8b9106663134a1e8c2492c7056c52a49618c7e4c42439ce3b1e863c1c4398f4a820f492c083439d82c60e724a2c6950c0504360868b6b128a2d0a086d6bf073646d467d4015802a043205fc015017d05ce00a81728ca700543294959802a305a139c01504e51d7600a875c905b00544164951802a512a05cc01501710a9e00a82a6825700540954475802a11d24a6c0152a611b8600a86e092930054a464941802a49820b7c01502dd1bb600a86ec927700545134937802a518a497c0152a1d245600a9770921b0054507415d802a0572483c015264d232e00a9706913b0054a88488b802a4e2a443c0152ca91f7600a965e8f8700544654691802a1a423dcc01524b919be00a866e8f330054965477f802a302a3bcc01526191db600a926e8e93005490a4465802a1192365c01524411ae600a921e8c0700543014029802a00a2291c01500361dc429189148cef2fdc0488d7a8c035384868423b8476003a2ffc42f0ced17f63ca8d111a4a134c69945fb8fde51122fac5cd0fde382a2f7c353158900fe81c803f22b917b63f793d08b7b36f470282eb1be516be2d6893f0b9a1bd22c7c17b1fb514668638fbd0a2642e228bc1770b5912fe2de92b30a5512062e584fb034e3882236cfd5223a0bb48b843f9a5e23f6a1f9c2f51fa90fbe6e08dc30b59069e0d3963907de135456f43efac722b6a182c01b02f605b46a8401b8036008c4fa802300360fcc4b683050bde1d942da815b29be22744c389c702061fb41f743f38332008c00d898702b60c121f7c1af036a5bba1f3c5b50ade265a1f2c5712acd0dd60b583e4804359ec29a401b86ea006c18289410336276c0ad898080370c1400d816b07ca258c010819b133d00860ad8a3680370c141bf88ad07de0dfc2da80250026008400d83f3076225ec3f483e7259a25a4b3e899087e706cc0da836a87df06cc0da83b706d700741b543e5836606d44fd437587de0c141ba83e5033624ba1f2c19907dd0dd61bd85b50ae2537c45583a9146e0f941ba43ef860a23ac1f743f182f614121f7c30529be266a1e5c129065d0dd61c6819b12750c160da81b3060a0f2c1f7899506ea27441f289c106aa28aa1f7c1b3036a0fbc4e8816b13f50fbe1c7966b14550f963c781b1036a0f04098832e8797008c4f642a98552003a182c015060a0a7401185ff004a004c4f68a2f06fe0f2c1c58397072a0e444ca89c113a2066409893b32ede5dd40bd85970ef228ac81b8798879728bc182829d004627b41bf87a10796221c9708c6714550e163e686ca860b0c140bd82ac860b28bc01189ed035e06d415a817f14564d24007823713a10ad63f6936c855b45bc007426184c2003a133d0b5001d03464459317110e4b8491f9385273a4d92035c015036651ca00ec385001d005600a8601003a03441f79077056a069200ecc77002b005400e83e5055a03441f790770b7e066c2d7815b12d6262c3a48998803b0344182806a802b03441f7907707ca0ad406887f32ab203441f780150bea17b400e8579012a053433984ff238e46dc1338ecc87cb0ad4068806b07de262498081a501ba03442de83ef00d64c0415a8989034a48640b295590a9a172c1f881970fba0edc1fc42b59f960ab406883ef20ee067415a815b12d50ad606885bf055a0fbc15a88c72dca14ac183c10307c10ad6ba282ad81a216fc1f796e50a56040c516907712ee1b744ce819b12c1099e21b894c81a301ac1f9802301a2099c15a89f913d6279c3b183e513ca311c15642b5a8aa034413382ad0c02120403586eb097e132415a88c5258e228c1f98c470b6a11b43dc85890f42122c18387c2890328340ad898c88db0ab4068802300d61bac1f98c470bfa17b43b6846d0fda0c1e1838a2107ca2802236c3ef238212247a942ad84ce03442da80230bfa17b43b6806b07de17ec35b87f3055a28cc50f8907141615bc0ad91c123c212042e98999118e31fc46891ef14690ab601187f30bda099c2fd86b70bfa1db403583f3055a515488a91e10e0e1a8c8ed895118a25b82156c46d04ce0ab2236c0230fe617b413385fb0d6e17f43b689af0efd0ab62f685fb0d6e17f43b682a9055a5b8c49b896112a214d432c86a30ec64752183c0d10b6a15bc25f84c90ba6231c46888c5258e5c5c2c7830707ca273409f89be860f272409f89bc84cf099c2fd85ed08da1ae434e80d1004601ac1f7801507e64c042e0851727da1324a2a8307144227e44c9891b2dfd0c1e2fe85ed0eda17d433980230fe6476c06885b50ade174c4629211258e0c1c4f88a1f13fe5d4428c908713ad0c1e32b894c81a328744ac8a2d00d60fcc18385af1412034498390ad13fa503451440238046003a483cec114651dfea2a91e08b5f25245164533855a003a28bc06b07de0fcc2e0949889c70a24132446d8b822a121c4d39503490e0eb28800e84cb099400742b58666175a133c06b09c61bac25f414384ce003e0a1800e81930e4c236400f801e03241c4890d0192067415a8c6302b62e5a15ac90d29be507a064c2b5001e) (q (ReplayFast.packedGroup 6 0x244c97087cf2bc60e440cd8aae86e30ddc1b88d6119da16d4234437180de0ddc2d98371096611a63d0846889672eec0cd8ab086e32bbc0cd8bf483170074302803f0d861a741bb802306e2062c6928cf51aea16ecb5f84698722331a1b8c9d303362b7a0c5c605003a1b0c264825b004611a44458d3719b22b14b2185bb03362f3c0b186db06e202ec0c585c509650dc65e780f5033e01a45a883712bd2047c29692029117007434e806f13d61e8444549eb9806066c57e488b80de0ddc685891325c21f3c1c88ab503362efa01fc6050d121acc37a85f3007e00743da44bf958e2adc9dc8b00807f1acc30284bf003a25a434486f50c8a1b0c12a825d04b61a7401193af11160a4401f8ac716020f9c57f488b92d21fbc1bb82930716222cb5885b50f7e244c97087cf1601222e26480f50336067c0bd84d12e623f6a25fc6050d121acc37a80230fde132412e825b097e0a4444580f513d6023c04693af0686163a4f5c19b09a1222e2f985f5077a0edc16d8199275e0f449e844bf8c0a1a2435986f50be6008c12a825b0036240c01f890d0bea173c06c80d502ca222c4f285090fba126425f488b89aa2bb41f38aee8beb243403789cf09aa298a01fc6b304aa1814344825b12061bd432286430c72008c3f7847b0992097400d80cf019613442fa85450a8e00fc22f84070e92126201fc57d085e008c04784510686159c01f45f58196006c22d8463080e023c04683870686143c2fa888b0931181601186e90fe618124f3cb8d00de30aa4f2c01d0046273c0cc8535149a22c455a490d958a13545604747a66a2262390c7210e8e22664e984cf13b51d1e51284d51a311c864b48a251a39181637486f30d12132412e80230c0a17ac35a862313ca22640d3808f011a0d0c9e88fdb01fa007416f46058dd21bcc00d802318ea24344a686050e421d1c6ef8cda8e8f367c26a8cd5259e32b2390cbcf179613545e8460580461bcc374801b129a13443768291121a31d4264825b00de1c843a389cf0c0a03d4046808f06711d1e26484d514c62ea45dd80f5011a51945894721899225a45528bc128ca29a4a2789b689a317f4037872112d22f7c2688bf28e431c844ed84d317b91c8626e84d517b1181637486f30d12095412e825b00363cb485780a30e8e181435a86251132457421787208e8f40e401b8c750dda1d1c6b2829121123e0c0a988152569279635a8dcd1131278612d80f493b72fc40378d2493a72fa40378d1a939f299c0378ac4933342a41748fbc8f9b42a43e68fbc920b0cec9e845658dd20abc14c406f8aca01bc0b1838f06ee16d448242b383ae0acc14b48ad8e461fba2b2c06f071e59ac2b2483186220a5a2b2c06f0aca596c5ba4565833e2bea037c01d00dd0f1e08b8dca80df01bc0cf83c702b62ae21e3c06f033e2ad20b0c6770cb901be00e806e819335c4415406f80de03240b08d6d02b60f1c68486a319e10f1e2ba83c702b60ddc4568c430f3e34340a089da82c305846b680c882c30324037837710620e2c4568565078e006c0ad8d0d0fe6276c67f878f0dda1f8435a840d0e2d03260378b43019259ac68240c9878e047c94a8cfb0192328c0c2838b0db616fc00d87f3073e050437685a70d6a3752037c06f078e266436d8160933301bc4cc83971a7d05861bb8d07139e274c0b08b42933320c46b6406f93b606141e3806f073e17040d2970f0b4e2662037c9db00360ddc0ad8b470ae215942da86dd19fe175408185bf00d25c3c3cf85a70f56325cb1a87590af233a40378ab9184a266444396812a8d276e0648ca302b6329a418c3770ae2047ca4240c986ee00744ed94b31062032445d8b46819320c41bb89db296600741c992e919fe0e4c0918ec70b0a59ec3ac80c893b74b3c00e94751a09275e4eb83c50535275e14b835d05352746157801b04aa2ca449b49cd8eb259eca5148718c0e18d40fa86628fd75bc4393431990e20c6438387ea9393188439d49c78c96180a4e0c60b086e359a4dfcf1f1dda0bb47a949bd847a02b24dac9b503362c5a4dbc9b5162e066c52749a5934a2dec0118b5306f20e0c5a249b592d2056c5bc49afa3da1dacb7c49a5802a008c5a9890912d106863b5801592d200545b681a103322fe20d0c15b1afd005600a819903422694b3d8759135e002c1f392d1180926beb3d87590f425d046ab8c96934b0df41bf819919b6002c1228bd0802b008c5a983e716f1002e68e800b1a71003e00a800e88ef11dc00743ad875a003a4cfcadd001d2676550800e82e705cc007499ba9ea003a19bc337001d161e2c3800e933353e400749019202003a3d1c7a3001d265e60c800e932b549400748cd919a003a4c9d71f001d25264a4800e93235254007498d97ce003a49bc937001d262e57b800e93135a2c0074987aeca003a4c2ca9f001d26064f0800e92fb25f40074237846e003a4bdd3a5001d0c7e18f800e92f326140074977a922003a4b8ccc5001d25b67ee800e92d755a400746ad8d5a003a12ec25d001d096612c800e837706ec007425b84b6003a12bc257001d095612a800e84a7094c007425184a2003a125c24b001d093e127800e847f08fc00742438486003a126c24d001d08f611e800e8d571aac00742c38586003a15fc2bf001d0abe157800e8d671acc007426984d2003a131c263001d) (ReplayFast.packedGroup 6 0x1a7400d80231a3600740b28cef0f4e031428485bf0af2520495194db007e4bd4066801f128232fc1aa8d68819b16fc0b285cf003611e4095817b1c6e0f0cb6a9304807f173c0b285bf0af2536c28492a301ba036406a8479007d03161bb865d0b721dac3e0891b11660e940cc8b60807f1ac42e78165003624d448a400f821a003c066803f0992008c56f89cf0d6625a4a5f8ae909a62b4c5cc89e4801f0434007806f019a008c062818d0bea29843598a68831b0434066869d06ee063400e8aaf0f4e0ebc48d92f70aea0664523418d818a003c03780cd0d3a0ddc0c684d5031d063606686b30d3a0ddc00e8ab70f4e0ebc48d92f70aea06644db40c5821a003c066803f0992095412d80c5278a037414c8c9f076e06645728aaf2832291a062c10d001e01bc066803f031a03142708a60831b0434007806f0d6600745dc94df17d50436007806f019a00fc264869d06ee04340c684db0b66069c9ff920b0b4e29a400e8a5b0f4e0ebc48e888f225a22ac52c970f14d9069e0c684cd001e01bc066869d06ee298c0c7c01d09661e9c1d7891b25ee15d40cc8a48831b043423d800f00de033401f84c90d3a0ddc01189cf241616ec00e81a7156a1e9c3df891325c206344f5962115f5063635886ab019a003c00e8023139e00fc00d877f07862bec3f3959d0f562744551410d819a003c086806f007e095412d8023139e2b4c265801d02ca2ba455a80bd01ba27ac14c8199077a29341cd8aa2821b01bc26484cd09ae2b3c52f801d278a2ab456c819928322912007c0cd004606340078abd1589003e0c68023007e033408686b10d3a2b14011810d099213342d98ac124524ffc05d846700464bd452e801b06ee007455587a7075e244c91f8d4f031e140454d853508ea003a0c6c023007e033408686b3157d04360c6810d0bdd063656284db158d0436086814d09c2239c68e414d921a2b1a086c9691a36138448640cd807e008c066810d029a346c3598ca50bfa008c00d801d13aa067c66c8d2d11622d420a6c0cd021a00fc00d802300de00740cd8be9177e1acc65287a709a227540cf8bf7131e2c52086c0cd007e008c23d810d00de05344b484d90336132444c962717b90536086806f019a00fc264825504b61a7400d8377003a066c5df85bb0f4e05343df891d111e06344f080c7019605dc0cf817b162a22c41e6912d17ee0e2c5d69481122a0f744e887c30e9e04020c6c37701c255fc1e6414d84b61324011803f019a0434037819b08f62f7426589db01a6130c26280f50b2a152400e819b033e05ec5df8b15285222c45fb410d819a00fc264825504b6008c08687ff1a22034c26c80f512d2034c14b84c50c92053439f820f03190436066803f0992008c0868969099e589c692410d819a00fc264825504b61a74011810d0e7e05363f68d35057202445e7410d86ee193469a8765064d033601f80230336033408684d709b61334264814d00de2f7cb138bf2829b135c26d84c9144a589c689410d819a135c266825b0992066c00e869d004604340a6815b1a52034cbc780f5033e01a41d58b4a829b2f2cbc78bc6821b066c1bb806f021a15c4654819b09665e3c5db410d833e34ea066c19b003a1a741bb80cd0d6604345dc87a7075e246c97b8575033e2c42086c0cd0d66008c0378784819b066c00e869d06ee008c066819f136a15c4086806f1952336a086c37719522f02066c01b04b613240cd801d007e095434e802309ba135406680d309a20434037872119aa27540cf8d2311622d32086c4d50036066c00e80230e8e12cc4ea819f17de22c458940cd83360ddc14c819f07160334086806f25ce2c4a086ccd5169a15c465440cd993e48a45ac8bd729fe3382030c77f12e900fe302803f0dd6008c08680cd0fde1bc4264825d04b6006c00e814d08de25242e0849d065611a403040c594be13745344061804600fc375810d04b6132400d86f1129211bc2e0849d06560d4c037850d019a18143f784a704aa09740bb817b127e1d443aa874d27a226fc3e680a30006205440f80c5191e172c03080dd06e111a628685c10b96006c9068421080e036c3a4893f0ea21d543a693d128fa0dc60a481a4865714342e0846f01a64c7c07a84c102ee05ec0228549127e4fbc3a68528829b1bac3619575029a3474473819b0f61053634e806f029a11a45f6414d8c4618940cd814d147e2bd4484865c821b03340118605007e0ddc08689d31ad6346c3d0939525aa32fa086c023099200fc3028377003a1bc4361869d003625240868d372c860cac5e786db0f9e248c96387bb0eca34d2195c19b1589043628685c108de0ddc037832b033603740b28199098224fc9ca85490e9a05ec29489eb021a2a8a195c06f0d861a741bb8bbf18065afc1c887cf12464b1c3dd818b8eca3002066c03f0dd61814066896909b211ec37586890d865314aba85bb0c46189434e83770046007444596bf1a222b143df8769147e066c48d8b511a6a19dc45989e8819b00fc37586050d861a741bb802309b616cc00e96b1075e244c48d92e125ee12fc0cf93870ae226d201fc6050d861a741bb8023007e00740c58371019a13345608d2b2c86342c0cd891306565662066c37106ee334c69087a9157e0ebc0cd891317924b8406687ce86e301bc1b884cd257e11a61bb87a1075e)))) (q (q (ReplayFast.packedGroup 6 0x6440bb819f02f21dbc3b8878b06e238dc25b80a92a2d0646492971a831b055407781a482f320c414c414f878a1dfc4a887de8233003c12d817b0232053c86682e91f81053e08c800f02f62a3408c800f02f603140a786f704aa00dc0bc8843107e49a442f82a5015e07e405190ba82f3096c1bb956f151625b208cc25d001e05ec0628119029e007472386ab0dee095412d90271dee402c6e1901920aa3ebc01a81790e7e1ba4b6a817702fe585c7b092b526f220548029275051a08c41a6904482f3008c38980df0f8a1fb20a7c00f04ba1c8c82e8723001e05ec0c8411984ba003c08c40df9dee402c80c905520b2028c0df40c5801e097401180df018a1fccb6394d8823305ec0c6410d91ae0452062c0df04ba008c08687f32d8e03141d2410d821a053c06f803f04aa097401187f3074e0e9400e838502f2046408983ab0af20cf40e482b309fd0eae2df801b29b6173424083ab070e0aca1d5c3c5124a16fcb8c8e1915c10e9e011825d01be1fccb578c6102f6026a1a9c35316190e96b6393d086570c4419c410d829e096c12a810d052e0a6406f80230fe65b1c12e802327a20c44195410d81be0974011810d0fe60e16b63809a822b279c08a806f18524c3c60f411597164c3c5c1411181d20692086c1110392037c12e801b0046043406380cb0fba5abc08a4353976a22c45e6410d82f25abc27d85cb021a045663087f306864f42088c01b022204541c3865309f50cae3f98904864f1e3c197414faaea188c06f825d0046053c3f993d1254e026e1c2902b013644ea0a7d5750c461a24a6280df007e0974011814f034a05ec07789df0a09053eaba8623064e1bcc3f785ed018b03140a78384864f067c27d4305924a0f148d9904b05d644c20e4d60d09fd037e00e803f04aa097412d802303921fcc06f42b983fa40c206fd6af05be007c00c93451b520ae4b638fdb061e0c2c14982950d125314182848101be12f41b84305833e03844ef42b9877e0c243f796c71fb5072600e96af05b5069e492818fa366412c17a8fe4831b063482d902705da3eba0c6c327226a0ba47f5413b88920a9a01fc5cf001e0974011803f02765abc0c78177271206340cc819b02f613fc0868c61067a14120c6c18d032706649c4833c83233fb41749136831f037406a951704ba003c01f813b019e13ec0c68191032a173c12a825b004600740cc817f02f6063c15c8e470b59063e18280cf01ba13ec06a96af0b9e168c34592a50f6a1894311804d031e0a5467e94d8831f082c1a1418d82f6357a09dc13b007e003c12e817b1abe1ca4a22413b831a096c12a83bd02621ac401f801b004606649c9813b2e460a5209dc28f039100fe12a825b003600fc0c783bd02620c2c14a81930d621b7c286875502fe04ea0c9c18f077a096c12a803f06160a5414980cf0e56064406a80dd0d12003c12e96af2db255d437a8623003a36a49a2817f19fa03320c7c03f031b008c5d7415f8dd622da01fc5cf04aa097412d8023007e007497882d924ae0b6c0b28199033605fc00c80110be617e4b57875529ce1bac06e80bd09ce0a5c04a81e7045a22b47ed403f803a0ef4098890f007e173c007869d00360ddc6d481650332066c0bf817b27264a8c9ca80d508f216b43aa82df0f6a180c49b80112e8e189430d96b309f6500c22f83df135e29f209dc2950526064494640cda0ba474417a8fec818b4f4489d902b029e026e17a8fcc807f06640c680cf007e0f0c1de815e807f03140c6801d02ca033c06e80d50b9e1a7401f8da902fe4a8c23c85ad0f3e2b7c526813b0a6900fe066818f007e03140c6801d02ca033c06e84f70f3a173c007825504ba096c0bf817b0326357c182804d0136082c14a86890976069c15c87d720ba4744193c2eb05ea3f2215cc5ad07de37dc1758e1e834f05940af87b51aba0cba066c18f004600fc0c680cf01ba13dc007825d23fa057c098878b02f603320c7c0c50ee106360b293890336059400e803f001e008c0af83c3017a065c27b88bd158a2ad48958aa282bf00740c640c5807e003c12a825d04b6008c00e8199018a057c1e183bd0336063655a8a4d15460e6c57e415f8b7e05942e78299032e05ec2a68131117a536c19e87151abd031628485cf004605942df92a300360664007825504ba096c06780dd01b2035427b87dd08f25acc71b815f03261adc062854b280a14ac20a80112a0603366af95210679031628492650e9a1ac4aa58936807f0314007825d0046007401f85bb0332173c0b2810d2d5e31840668dab272a13ec3f985c923a103362e78165021a5abc34e82db019a066c05e84fb02f60cf46af410d8b7e15e4a6d403f818a00fc358801d001e1a7401185bb021a06340cc80cc831b006c4a681990e5234c43b885c922c90436011869d04b6095400e85bb021a033c1de8199031a1ba4b7587ab13a10636b5f818d16a204ec696418d949a5afc2dd8377027635f43df891d111e20dc67d413b8b760ddc3b5949f1d8904360b28199021a4e24066c377074e03344f1891325c24b7c651813b166d033666c8b51196221bc696403fa5ea1aac0b2801d018a09542bc9481007e0334056846704b60954086800f003a5afc2bc869d06ee06343ac8a9107ea05ec73d418d8b7616fc34e837725f20fd4452848a821b1ba4a3740c58b9e) (q (ReplayFast.packedGroup 6 0x4f60cc8932823b24cc08e8199126104760ce894712ae15d44639317118a4b1c90888c3114e15c42da81ab12a624cc49583e907d60fb40e180bb274212b4abd894f0992252c17287590a2a4bb429a8943027a4d84a40811d022605ba172c95707d24c0c4af93b70a69070e0ce894712ae15d446189330386250ca328cf91279070e4ab85c30a060fac60a895f07f624f20cec19d126506ae49981ab033a251a0d5c93313462594253893312ae140c1f58199126215c40d585c7072212fa0d5c957033224c42b8896529624e5449e403b8a1200ec9f281c3112e012c0e085930b422674172862d00461434284877503550b962a7854509de4d6a0e1c0230a1200ec9f285a10b2626743f98e088077070c217850d0a1e164c28082e50012094401d823705be118228bc6110a5914062c985a50386060a230c4610a02184428b852d8146521a28bcd9d1b460bb46d045019b5e38941768df888c338746d682ed1be9070e28685090a1e153c2a280470236070c23093150ce218843b98023033e06ae28487f3246638aa0d4c1a9035606b483544ff91e203f450b44e783ca192a214ca7914fd036e21480db0981019e2a4854d00cd1386399872504d113666d4856089a31334457443d8ae24c642ba43df901210f41ef44cf9342545c13044cb8a6625ea261c5b3156512fe4a18933127a446c4a9427783e63242013c01f004d09ce13b8272897b494c12f44b78e06522223bc03313810eb616183ac86df008c4bb43698eaa0da21b1c1b306c5035e06b847685a70ec4bb7846506de091c1698602836b06d43a78602896b006c48844b38362254204ec1f3013909ce0d88272892f1e749f2826889030dfc50c40d1872e03447394475931649f44c3446b8d66127a234c2af04d111263a5876e86d30da434b44319d6e3b543db8ed0884f015c03543f1a452374c6f643ef837609a2116d711067a08b21efc46f0d5e232a1eec0a7036601ac1d5c7c326850e9e49b86030cda1cea1d2c62713910e1602988472ee50db62a5843086c718e44a2436199ba33640ad8bb486b712d4349432b87e2285a18dc0551dcd0ae6076826285670acc381870923bd0ace8e586fd239d09760f99000813310bc04c425b886600e4305848306d9095682784371ccd08c63bc87e682a307a42b388d702a20ce2105c83d2b1d072687e8433220d06fe219860b098d069e0378d77034e34d404889d2834f056c2b68c5719b905e62e687ed1b6505c638887230eb9056682f8fef05ea476a08cd5c923c904368068fbd05ea431a06fd01f1f860bd488a40c59b5237ec6e382eb1c5502fe81882b903f64042044c74b256501e601c8078801f38a43808e22801305ec00486b300461fcc007405f80361dfc3d587d9017e0b6a01fc49724b5003e00486ad0d6a1acc12a825d04b6006c01f84970922017c06292931fb6003c2f9850d0eaa02242d7836129c902261858c7506125752007c009007e125c24a86b50046096c12e8255001e1acc02f80c5252614ac7ed8491003625244e586410c8a18e437886430526037c2e780cf09fa046418681990686043404485610a1e354208cc5cf12de052419e40df81be0b6c19e836106c6137c08c40df8a56037c088811982aa118494240df803604340ac857d009a037c27e8171070d04361a1857f08ae5c42062c491092e031206fc2290219017e004803f0922125c35a825d00be031604d8db31c8e01863b7874d0a2d017e004803f0922125c24a825504ba096c01180610be614343aa874f0ea61f7c7ed80df018a0a5414c818f00be5d8c105804d023234042d6411980460074ae540c5837e173c80d406180121ad412a825d04b6006c01189490ede3f6c06f89cb00c20a5201fc0090d6a003c12e905d1fda0bd417491d1252644da004c00f04ba006c06286b10232002438986df0e2a1d3c0bd80cc8013002408c825504b6037c01f801d24ad037e1858309052900fe08c80df0ea61d3c3aa8009018a1bdc01f800f04aa097412d802306760cf40d3835b037e1f7c61781790e4624b40f4820b051603d49198f47220a42f4a4491cc834f008c08c80df0ea61d3c3aa803f04ba1f9c3f681a6837f0d6c1e241a7803a069a06fc00902320314358825504b6006c011893713964e6c4e8806183b60cea004c119018a1ac49498119018a003c12e80df0e521c4c0a780fd00120b7c8f3835b13a10026004825504b6031406f871304ba003c394814f0232008caf3801d00c1053e8178fd305ea4592030d5d3003603f402080610051037e0048119018a003c12a825d04b6006c7ed8e0b22ce03f402087152ba600a400e934500c31d542869257030202a414c831b052d0026062800f00121c9439191668013046416380c5001e097412d8023045a053c39480090fda0314389872902321ac4355803f001e095412e825b0036008c3e2806101be4a4c86b81f7022a05e4b8783bf0eaa27420bcc5bf05b2495c008846a829f046406286b1252609742c74119818a097408c872902f651140df8119018a1ca438a86b10d5600fc12a825b0036008c088801d05320a5c0bc814f065506fe0bd80c502321ca438a86b10d5600fc12e801b0046026c7238db3003a06fc0cf877f0fbe0dc42138778837f097406281190e5205ec6d9809b1c8e1c5435886ab007e095412d80232daa) (ReplayFast.packedGroup 6 0x1ec00480ff003614141318d5f219255e49c6867d280a1dc49d792430f0a09fc1428fb501ea069c33c8fc71cf5069e0f4808f125e0a94080885f0a9a205ca14847b0006176c76e4195832a0f6c00d8343067a1fb43f98887028106560cf810f821e06541ed81a703490b6601682a2834f0f6c08787ed271a1fcc38c83c3248506561ed87ed0fe61c6403d9405003a0b62087c10f07b600741bb864d034e48cc29a92af032a47b40ce806f118a4b1c0cc948f14d5043e0bd80ff07b6043c3f691fd0b9a1fcc28485bf2cf649946b88343067a15243708370834f03fc1ed810f0fda47f43f9801d06ee193455a89cf158a2bec3d3835511de2a8c29a86e12cf60d0a0cacaab18f62b22087c17b021d060630884890d4e49ac001410f87b61fcc07f810f23fa01ec00d815d0ef20604301415d81fe141437882511f76002423686f70cce225c0ae418181fe14141288fbb02120f6c3f98719001211b4378810f029e1bdcb23869b2d025a9c0aec2cd0ed1053e07f91fd0b9a002400d842f02ba19c43d681810a0a11b41288897029d060608480ff038e00242de82630d3206020a7cfbb0de2145c3b4410f87b61fb203dc17b0c3e1874310801d07b603fc326850502f21fb43f9872f08d619ac336833b068659ec3c781410332168c03d410987b65d4a07fc3db25620424b3d819f2466065495881092cf61fb400e87f30e3203fc39780090a6a05ec0cc89cf11f647b408788c5242214541fa814f240e485c0d3414f829e0fcc3d442d983325bac0d5c5ed00de296c52c835514d5069e4e785350fe61cbc00e927d08d6069c198930f14b5065695881092cf61fcc397801d0fda19340ca833b05b219c4008912708d6066400e82db0ea659ec6d485cd003a01ee0c58149033e069c198841b0a6a297c530807b14d5065695881092cf61fcc38c872f003a1fb400d83090ee606642cb85a70f561eb4b97815d033e062c0d38a5b14d6537c4e7418b939a01bca2b41098fe61c6400e87ed003604241a1833d0612221c3b9410982121fb400e87f30e3203fcba9800906ee066c0c593930d8a0e2c0ce85ed079a223497b85750f4a2bea0c5c719032a06ac3b984b104c504263f6801d00125d4c3f9872f0e320b1c0d2810901ea06ac13181b709621dcc1c5818b0e5601bc5aa815b16a11cae58c8b0b29be2c520c5c18b06c214f4a7f94df17a514f65e792cf1a95062e1bb806f27ae2224446886b25ee0bdc2ba818a896318843d6805e83571c640d587d50f561f6416d82812d9106ae142877282134ac43f6801d00125d4c3f9872f0e3212c4903814f03561ed400e80090962481c0a781a501c21ec400e80090962481c0a782630dee11ac38e84530ee65bac13f82db18f214f40f482a510c2217c42588171eae000c08483f31de506ae3f9872f240e053c00481a50e3200743df87c10e3a5bac0d5806f16161cac58a47c1a5ae2d8c0ad8b108f7f481c00487b588f61ec6ab287b08963495c07e8e932dd50c7666c88b11a5903fe07f88bd063a3a4c25847b19dc61ec41f9c3f322e23cac474917487e7185c17a83f31fae1fd477247b19dc61ea477990352066183c3fa47a99dfa419c83190510c221fd23cec60f15a10c9e1e083268a7b404429e8fbe8f0b48b413147758efe1f9a03cc0a300f10c7618e88bc8ee71f9c25895868ed3456c7e882ed22311d7610289608e8f00b405746f18de23b92193c131064d121e398935e8803170425143ff9e163db486f8fbf21aa436c03cc48900f101de30387070c6a014c019843710e2236c46e88e12496225440895b107fe100403b8121090e4f021b2c30906c91caea6f819f16311c864b18a828e1b25a40ad8a688de33cac1768f188db71d5c33746af8fde026a34bc4b90fbd1a4e3e183268cef0a5c93f829288c30acc88891130df6441a09ec461027918163e1832e8bf3001499745f5a9823012173c5f520920b9c81245f585e20b8c8974261835e06cc13045ed958a2a6c1d08ac88b8f2b242e385ec8bdf171c56445ed959206742bb8ac52e4e231c468819d122e2b2a2e4c70d0fa1171e0cc8a5d02b62b122e2c33d2889170e3298dec8b7326b4ae88a6e8b5f1ec468d4545a58a3f12198c8df066214d48f6815b118a2974963948e8a6f1dfc3ef452fa0ca0bc48f0452d84de050a281d05f201207d47344501a2720bb47f944bfa1523ef417690c6827b04f456543cb86760f2c1a144ad981222ac5e14461827a01bc53643fb97aa34da1f5c3eb25222f4c1cc8cb487db17acb1a43eba5223372172ce831e1a43a48738f6f08fe438a168d01126ba41ba0d5cb0d16664b3c59f419d94a229342b7819d14a606acba282d1118e2904468853685a3537c52841ab85a22ce4526419d833a008c521419d949a05be0ce81ab02dd070e2d287370e9106ae1bf83e700424b44535419d833205be1f38a50827b007409e40218eb21dac010413d82de2ae4011816f027a0f9c555416f804604f40b7819d0efa35e20cec377027a381c564416f827a16d41bb8c0d287a29440cc8a6a827b008c00e8ac5156a4d2457d411d823a255c0ad895e823b255c28183eb07da24cc0d58953033a251c2da811d12ca1e84297895b02de250c09e89310ae215d42e388c3127a229c60a80bb274225f44a7416f833a251c1bd811d12ca0e443d0944712bd))) (q (ReplayFast.packedGroup 6 0x17c30e89b1280a1a5c949820d03220cf2106c02306b605ec128861d252605e42958223041a50144d8805f0d2e09343b88009066a152419781310aca4dc409e4565849a008c38d811105351526004824d0046017c14383bd0e7a04f40bb88cd09d6268471b452b8ee226c41a191f5067641dc094844325550d6e12880a90aca152411f823d04a20024126802300be1ce4a78874105120a0cb6a8567044e1dc40cb814f22a9065e2df801b02ca065c095852b02f615343e3835a8acb09442a7c05f0b1d15261288009049a017c14380a90e7114f69c790388a57173c0b285b7032d0d7e02f93d11fb60d7c92b451782aa0cf228ac05f1e3e3bfc1748eec83570074011833d0332067c0d5435d86ba05ec004805f050e1ce411e827f04a20fe41e2851506120c4c28b8521833e04f228bc01b068608b40bb81a5020224ba28ac00900be1ce4a1b85672d7a145a1fcc05f03320ef41e883f90bf5144e9a691110df21c1c88943df82620c440cb828107bd141602f8dfb1b8e0ba46d845038612026a280c0470381078606581e1052d13de872942f21d511e62a59400881323c402f8fda87ff067c1a143e585861d021efc27504c50f6e004805f02f6265415794f1032306640c8435180be140c736835105d207bc7f7435980be06421a8ce6d05d23edc0fd8e4e82b3017c0ac85031c060bd40fd8e568663402417a909e858f3d3c3838f4a8557430c38390c0832b46f438391b8830f017c280413f89ee411a09dc61d0d2104e61be8cda819343a48cc8701234101ee7bc8f710a263d5202fc3db00f604e4155805f02fe05ec0ca87f30fda34d45aa8bd30b6a047ca8488c3118a48fc90893cb1a5e03241b092cf02c632d40c380bb2ca501ee09c82ab00be05fc0bd8195027601ec1bb806f0fe61fb458c8c010b6a15d41f288c524224f2c5fd8d7110564a4400496530dd2044439d41398fda1fcc155805f02fe069409c82c70b5e04fc46483610b4e537c29e413f8556017c0d287f302720b1c2d784f10fda05fc0bd817700360f7c09f8b5127460324696413f858e16bc3b2817b06ee0914ba2927907422c345e588c30b122e9495788a7027e2f3436193612c3235da163d4cd179e537c00e836082731fb43f982ab00be069409d807b00de04e416389d329be00745dc42c7801213c419841398fda17343f982ab00be05fc0bd8177034a065409d807b08f60b1c09c808f29ae13cc07a835127ca08b21a8d26708120024a0285210e750b1e3f982ab00be11e40d2413980de1d941bb82c72e8a49e4a6f88cf0f3e223c1e6801d0716106c5dd8bb72b4a04e2163c5bb08f601bc58a8bdd13b64e8c5fb8d71058e22a4963934f003a0e7a163c47b134e02ec163882b073d0b1e03783552ca62eb20cac17b032a1fca0f3c02d295906560ca801d04a200240f388970fda04ec02f82ab00f61bdc374873b0686069407480ef0aca0a5c1df887507fe547c9d7941a83cf00740ca88970fda04ec02f807b0012079c3f986e90e7613240bf852b0229079e0ca843f2a3e17cc3a6800d0fe6065412880090fda04ec02f82ab00f61ba4b87873b03ce06940748296832b1fb409d805f055601ec004899304c614543f986e90e760b1c05f819503490b1e26486e9045e00242e6837713ce04542df81a502ee0d441d689a11c6e1e7c3d590370bb2230c43c85490eb214141638765184a2e440b183588a93279c1bb8c968a2f2e3c0378c2c8a2b0aac1a1446d850203d21ffc3ff1f7611b40fe851489ef424c0f590f089b3136419744578ae225cc5e883a9178104ee15787f280bf066c02f82ab0686017c155813b04a2080419e87f3055e0ef43f686e9052904ee00487f3055e0594155801b00f6098c11e84f72712075cb8887ed02820a24193878f1d261cec008813b08ae4f1a27bc05f05560cf20b6c54f0a1a271a09dc0190022143c09d809480bf1fb428b87f30dee01ec0bb817f02f6066c6b8856b00122dfc15780bd07861cec3f387ab0f5a58d42bc84f70e2e146c206805f02d9148628488f908be1484b0b451783361dc4155817b033a48cc83e853488db3a4475382ed1ca505b6004801b02f611b428286f102da094414c8fbb1aa20b3402587688a2b45a479282cd22ad12c62ca85c1286511e6004807b0dce25aa1a8c6eb12d50aae0cc82ab033e273a155c371033e0d443f683f306ee0aac0378a6a86a3067c1a8441b8ade315c0558ba286a301bc52c806f074229aa17bc00900de0ddc1f58bc328f64bb4489891910f221b41a882f7045e06dc13143f38eb259ec0c54371833e17ba198c6e90e750aae97d9278834f34bc66b945d195d0656077815d9d42565472e414f95aa01bc087d5c11705042608487050dfe4182084d0570df2416207fcb4f0b0a0aaa054c17b00f63f6c958944500f705dc0bf817b032a043c084807b00120f6c07f801b0fda1fcc3e285cd0dee1cbc38c81a7240e094407a814f03d219c410281bb0cce221c9df85ad01520574b6980d308f211ec19890dd1d024284440906e86630a94430885f1096205c0018f031c665dcc794415d8012006c23686f123fa3eec30186830d36060420a8768829f0f6c3f9819500f6225c0a78c790cf210fc0ae414f87b61fcc3f68195029e39ec3b841a787b61fcc38c872f0dee1fb42e6817702fe05ec0ca810f0212) (q (ReplayFast.packedGroup 6 0x66c9c982892d8605ec00581650b9e03740048771275e5aec2848e37272a03644d0951d26c2127c216840d0a360cfc3b7400b820200540cc800b01ba017c0378969136e16d42ba88c5258e02a4098939305125b0cb5896671a1250646c540a9802a06641288023015101be00a819904a2008c03780a9867a0d7a037c05f04a2031408080150b9e0374004824d026205ec0cd939301363f6c06f8289061e062c1599395088e13f200ac00b0202037401180a90b6a00540c6818f02761d9403783770959063e037805f1782301c6799419034246ca0c6c0a9001601bc06e818d1782537c602418d831e1e3c080805f0fc21e7c00a80a9001601bc06e80090046006c1bb813b0eca06442b88c13032e06342fa419187e62c6209dc2510012093402f8190802b02a42da818f001601bc08080dd0012017c1bb87590ee216fc00a878f0fc21e7c3d594050f7a0f1c314891b0e2e4bdc2ba89b716162c64a1a8b10802b037400580a90eb21dc4288806f06ee082c09d8015180d04ee1bb800b00de02a43ac820b0202008c290813a841715c44938c970f422f1209dc5b500de0024126805f06ee2c2c58d92ed07224aa448d90f3236214c497b87090ba502a60c7800b00de040406e8969177e082c3ac806f06ee300409d8c03072202a49a0413b8ee214440378c010eb20944004824d0046006c02f96c30f1e1b0c3f087ab0276501447e86290e2e274c58e86a30992419447b932b2379082e005806f01ba25a41288009049a017c6008765032308b48f0418f801601bc080805f03222eb45df838d059244c4a9592f1031d0646005806f02020944011805f03220cf41af91550eb2106c948418f84a2008c02f818f24ae0c120c8c00b00de008c1f9841b0b6a093401182f68153160c2c28009049a08bc02f8377072243cc8d883570dfa21ec491891e8017002c124819101520404004802300be0ddc2da820b19ba32742b7876505b61ef448d92f7265254ec2e98cd119a61324a8542db8f3e4e64b21420b801609242df8509032202a406e8009049a008c02f837705b632d4189831d0416347cae18a4b1c4e158c2b685711a2a2d54b3d9077078e04a4220833e841716d4004802300be082c38b840108ce11bc9c18d292c2634f2105c02300120c4c4fb89f30f4e16d4128824d00be0ddc1fa84051a2a55ac2b688c5118e2cf4963889f0d421a7c3de875f066a1c1c328865b1e2e407c2f2820a866b10ec20e8ac909ca34a218ed10723960acc38395c3238e127c31c87608627132426d84d51a3e447c69442dba9be0642005c2490322037400480231a72002c66d856f2f2e16d448d92f70ba6132488f849f080a1e52124c19101ba0944004824d0046017c3b8945723c208b469c94df19b508b683486131ea6445438386fd0e12476c8f191d105123e8c050811903d2517c9ec41a7814204620c8c02302f22d4466c87a7015232c406e8969045e0ddc69a87650aee064469b839d26d62f3c36495e08323008c69a817916a20c740548cb10202002400d805f0f1e5b0c3f082890a0e2f3c04889d3031b1c5c20686ec82f3008c1b840a9804605e466c80a916a2066469a9331179d05e60bc80a9826e0bfc06e825100120934011805f067a02a41af917321c245b4978870722420b2466d417985fe008c0bc818d167e51745aa418d82020944011801b00be06640d385bf022e59ec89e907706b218a4376417985fe0404128802300be14440bc81990ee2515c8d9819107d654ac2b48103013505e62d8851105fe008c59f876b10fe0d4c0cd85ec82030404128877102f205ec02f85031fb505e6080877101ba008c128824d00be0d7c0bd809b139609fc2f587550ea60a1c34b828507f2275a080c05f050e0404b2b817b004616fc128805f1ae21f7c3d582db1b961712080c023049a0d7413f8287050a08f412880a9031a275c1b28313062a03741288023003605ec0bb86af02f204043e591fa831b06641de83d08317144c8ec91d70dfa443208cc0370231045602f962b26fa1f8206ec18d01ba59ec1ad86f704a20024126802300be0d0c19e81e903ae0bfc08a818b050e0a243758e1b0046017cb3d833d28b20d0c2df8251001209340c9817b02ee026c9328369045a268426f422d89e251e411183e48327008c0d2418b83d21bdc39c82230316444480f8e8f20f21e74889418b831639dc84d82492011062e0c588d50bc5062e7698053253104568f08f5320d2427c0c98a65051220f48f1924b0bc503760c6835b04a20024126802300be03740c582ff032e44548f090690c2608b414482810e721cf48f1909f09922b440f58ed504460452116c05f1ea60944834803700124784309824d00463e8c05080af10324934ac781e927b208360aa8342832f515c03794a283273e8c88a909f00aa4a620c5c35b01ba063411f8009049a008c00d805f06760cf40c5819129e2221c37487df0cda1dfa0c8c05f078a24948d940dd804605940c985cf047e002412680230036017c142828901b20a0406e81990e720d0c19e866d0ce2199c49d81310afe10b426c418d8ee208fc004824d00be0644a7896d50e720a0c14482870e820d6c0bd823d04a2008c2df8197041a0cd489e8343031a08b219ac01b06da516c3a583cb1cca1812106c25100464bc41ed833c83230d6c0bd82510046) (ReplayFast.packedGroup 6 0x1de004801d04ae026c054802f00f2018444b809d012a547c015843f0e9e02dc005805f03e2064403b8de90a5502de00581a900be428c7e18c7d21fa41e486780a324b20fa402980f90ff9018612b80090016017c0f4821900c2027401680b7214631f40669258816f002c02f807720da426484a80a30d7901de005805f032242e403b90c0813b0024037800b00be39f472b8c85006a52b2030c21903760254315825700de002c02f80611cfa395c7478e771d9e1a0c01a86070e0e52b404e847b00e501860dd80950c5622d410c81e90a7e095c005805f005a03146f890a3221a41e4051863514621b3c8898f7b019a02dc23d84bb00c1033602f800b2146002440a92750219031610c800b00be03140c890c0818b002c02f86070e0e03140c8906c818b00b46b3842f031a4a02054c09b003a095c0048079005e01bc005805f1c763c247a78f171e0e1a0c0f880a904320b1c7a586070c6a01dc04e841324aa3d0a054c01d04ae017c78b806f1c76026c78381f100123d3c6d3802f00f2025444b852b1e8601dc7a5409b805e01e400e80950012002c02f8201067610fc17f830b06221d0c04d8f091e9e3bb479f8f1f0d060d3407c82cf10d208ca04dc079003a080419d802f012a0c4418b805f2dee22e4a8f802b112e02a404d828f27260ffc09e40a9801201bc005805f1cfa0374768409b805e01e400e80950402225c004800b00be026c6f490c3217214ac0cb409b814606448ef80658a76056200ec00900f200bc037800b00be040400e90c71daa41a47a9809b23c2031484f81ed296d00760bb8101001201e400e805f019a14146d980a901be019480440df81520404066805f1b6614140bb800900f2007406f8065840e0cec18880f72e320f7c032853304e616e207bc1570685037e02f907f05d23ee2054c101019a1454004805f0396045407b971904f202a406f806f0016017c8068e6902a620545b740f7801201bc005805f01be403473490652056014c1a683011121037e06f94b701ed045602f80cd1b6601e403781e90a560d4207bc05f0cc1037e005805f13310336004806f0016017c066900d1dfe39a4832802d252618a4a56848920a50336004806f0016017c0668e7d1c763b4494980370c52037664294ac819b002c03c801d25e20c2c7fc920901ee0bfc004805f019a41b484d8f070c264a4c30e8629213242540fd84890b19033601880090016017c02981ed019a430c7a780a3039a2124943850b0ff103360f680532bd618ca04ac00900de002c02f90c71daa3d4c0c891e080f301bc005805f1d5242bc004917303223cb2017c02f0016017c857802f00de017c754802f01ba017c004819122e500be00487590016017c0bd81ab005e0c2c066402f82f60254004875900de002c02f802f1cfa395c71d8ed1006a52b423d8c852d024f92017c17b012a095c004800b00be00bc0f4889700f207c48518f1702764442017c1ab02fe05ec04a8759003a002c02f802f0382086400892eb009601e406f84bf0a320c24a8c8115184230a46228391216d037e02981ab05fe05dc0bf817b00121d6400e805f039a21244288817112a05646d289bf1dda3d3c7a1830d0612546408a82df0c1e1a0c1f484031e7e053c3a188d908f64a347a840798012002c02f906d21363ee47838079212900be12b80090eb2002c02f802f23d611ec06f906d20f2426c78390990c1e1a0c0ac87072cb9037e17f80df00a60bfc004800b00be061a017c2ff04ae0024005805f005e014c06f8187a1460aac94c40df80a6002402f80df1092205c943810d02b23d3c7a5876504ed05660518746821b3c5cadc911081bf014c0e640cd897e061c4df80a32b722164934874700de017c72b82ed1d2d00be12b800900de002c02f906d20f239dc84d8fb91e0e426430786830e0e00bc05180af01be20749f288070ff502563ac805f02f6026c0808095018b081c94f40958eb20024080805f02f6026c005810d012a0074062806f031e068417f830d061e079c0ac81ed1b923bfc832802d295a11ec244848520a6033491387330411079e02981cd109220fc94381e70c2e56420f3ceff2b7241920d0c2a90675063e02f818f1f7106360d5847b05fe0634001419786ce430206fc0090eb201bc02f81970c2a037c71d8f071e960b1c23b40df801201bc02f80a3007202bc40c880f01be3b448eb909b086e1c9a0cbcec31e8646f40c8c02d2b72028c40d418f80be0cc20c6d7132a7d04ee63e81e6812b01bc02f8e691cae0bd476a406f812a01bc06e4095812a04c2080c00b02010256005821d042e0402037c00b001201bc1318095043a04c6011820c8153017c647409580de017c054813b02621d3c0bd818d003a06649048019002202543b885792c69063601181a502fe372c3b8413b801600240378263004604ec10e820c827701bc2a74131801201bc00582b88203002413140df89120402037cac3004601bc06f41018d06002402f80031032207492f88070d4e065402f87070d82476a06fc00b00be4384857800904c645cc903916d0e0e037c44b82cd22b9037e8b986070e0e1a0c0f48203211218d404e8413085e11ec940964881bb017c796406f82aa085c1a14015842e2192005c23b002a0664005806f25e20944011805f067a02a60bd944480df017c08080150262))))) (q (q (q (ReplayFast.packedGroup 6 0x20436a40c580121d24aab84b10305030600480b100de030412590b0818300240388f8b1d663cd40e7885924d22dba058c009228a002403780b11d660054004806f00e23e2c87480b11d661b0c0198621233203249bc908f00b6024a058c00900e23e2c8748f3504ca01bc02881fd03e200b48a29199211e188431f827f1f5200247ef81e900e23e2c79a80a100de06bc3618023047608fc30180b1061621d2058c00922fe00cc08e9125035a03e43fc8821018206142dc924323f901c600480e71d6601c487480c504c901c6004806f01ce07a40389145016218841578674816300240378eb304ea423c02980b11e6a17cc1378279216245fc34280a3046a215c42581d505fe0c048929505038101c600480e71d6646640fa807081cf002403781e90066010cb568155228902c6004863700e101be03780b10187002413440b1801214b2038c275211d01be0048f8b207e3cd4134814300e201bc0588eb30e6600240288037014200cc135908f03da0c6cad584a7109e204403a842f09f211ec05a40b1801209a40e2806f8012050c134903f233202c40f7806e816300240a1826904d6002481f91991e6a00dc84795ab109220fc9cf40a980120f8c8d14071801206cc7c58f350d86464425480711d6602a48cc902104b646240589144816f0fc453d40b1808a00cc10e83f1055e2baa054c00900e23acc7c58f35232212a401b80a104d6423c02a80c3228a208440b80a92312120c05840a988a6121c04e407180123e2c79a80a10012464403881ed00dd01c60048f8b1fb201be135908e806714cc0048269001243a4054908f006607c40f98eb3240e4662019c00900de3e2c02a90e900e24684ad58849109e205c4088823016e1c0c8c880ef00123acc8c8806f1f1600cc79a80a1005a4b64061842f094e219c27a40b7801201bc7c58071234218dcaf790e8815300240378f8b21d200cc79a80a1016e03dc07380a918660ecc8cc810d1d66067c4e1410d801200b421b9189250211ecac440e7816e03dc054800900de01c49e9842f1e6a3e2c8d08033187a12a48c880ef01cd03de0048f3500de3e2c8748071234200cc38180c9232208141d9842f08b2039e3438eb2816f00240388033016e1d7406440b7801207a48748033016e0ecc8cc81fd1d6645140aa89c2816f0024132827f22fe01c4874806f00664f4c05b80ef1d6607f43ae9198816f00241328071234201bc7c58033232212a40d18d270476066c67b838f17e502a60048201228901c6004807101ee423a038c009016e3cd40778eb3005a43a40f8806f1f1609a4038803301ce40a421780a90bc1039e406881716dd02de004807100de04f407a409b8c3a06d2038c009233201c475990e900de3e2c61a924b10ba07cc07791910e160a92038c00921d201bc7c58c35109e2044424881703e63cd4134802d01424b649d8842f2312219c940406f81d200240708eb31e6a00b40738265232243a40379189086a02da037c00901c23acc79a802d01ce0994874806f085e04348d080710135043600480e709c501be00480e704ca01bc00480e704ca09a4940847b1e6a0384759919121d2026c381802d03e2037a05bc2810512423c8d0807183e20e12037c289234100ce004806f053a01c4086815d006501c600480b72312043475981152346466439a871f21d2468403880e91f1502de004810d006602dc0ab9199029e0576004846d04c902de00480b709e6468c940817682af0024326803302ae3e2c14782c30e75055e08680bb058603d2086c2af01de0024086873b027b481c134410d801200cc07bc28304c900ce00480b7211e00cc75980f723125594157919921d207cc31a86f72bde043207bc009211e00cc75980f701da00248cc80331d6643a4086800903e6182c31a80331d661bdc61a88511182198c21980ef232103de004815d0012423c01992071d65037eac482a5000a5cdc4304033801200cc0f881f521d204f48cc40338012037c05b803301ee10bc0ab9189250205b48cc84392322468c0bbc73504d105b600480b72502057604e873104d1055e00486f708ee10d48cc8115232100ce00480330062055a07bc00900a6037c37b80751026230407b919908ee09ec0abd189112e40fa07bc0f7029f002409ec731234503de00490e9070a03da06fc009058a037c134413b8012451208ac0090e5e468a06fc009058a43a437b80df1d66080c10d908f23324de4086c0e11f15037e0048f35037a0b141f780b7228a08641009199211e037c8f841018c6a014cac240f7a3421c648d140df801210bc21b8415231102de0048469001206bc4c58997009618b447685c127f649c405b808f00fa1f7423a40b7801211ec79a82c300062064407898b009618b447681e904ca13c48c88eb328f202dc1409199211e10e439340dda11e033646a9772818b00240f8809a817f203440b8002816f0024054c2192289027600491a281370a0484740958036180a03cc55102d901de0ec806680df0abc8744061801211a202fc00912cd00be0fb88051ff9007605f815c80173a8c74e84891c650026011817b00de002c02f8009003a095c04d80a9005e3b448619111213605640f880531032205442592750d8d00be054809b005e01e400e80950016017c0308897013a01dc6e8906d212a14ac05186bd2131) (q (ReplayFast.packedGroup 6 0x2f742b78475161e15d41d488c7176e0c1c11b4475833e297a233c3410332119c6aa846907220e546728cb925162b4a234c92116b5119e1a0819907ce280c502846716bd0d060cc834108d2066c23a94df15a511f601187f300b911d61bf876508da1e7c3d7927919c911b60118e3916fe4f22234c7c519722cd44dd89b908cf15d446292c72f2e0dfc207434180460bfc1d0835519ca0d0419e837f0eca043c0e587f32a5a5ad403044599a9211645ec819b159d11660ad8d4c889b008c0d2816525b6060a21dc7230e4a106a218c2730912068a166c0430185071604981c503f20b32170c16b05c10ad601182b4885b10ac27342f58d66030a104c2f504111036206820c85eb0bd40834429a13210dc84a441d847a031220dc275021a10d4092441580460d94bb4441382ca04aa206c2f105de3fda106d069041a0bcc7d944038e2a0992174c16b05d10da611d83688803306c2008b81033629c2200c15b18390ffe1bf92e68673008c19c43fd80461fb41fcc37f00b90fce8788e85086e43ba004c00909ed0fc600485dc87df002442243eb8012314a172c00905c90986004826087d3002427f43e5801215121f1c00911250f7e00484e087b700241f743d1801210c2169c00905a50f2e00484ce8767002424b43af80124fea1d1c00928490e760048990870b0024400437780121fda15ac00905690dce0048600855b0024156437180123c9a1b7c009133d05ce004817286db00244cd433780120cda1b4c0090b0d0d9e004890086bf00243d142478012091a059c0090165027e004809e86bb0024416412f801204ba1adc009222d0d66004898c86af0024a4d4353801220ea1a8c00909790d360048de084cb002413243418012288a19fc00927e90cee004960e866b00247d3433180124db218fc00913090c76004958c86370024387431780123f12189c009063d0c36004963c860300241b742f780124d5a176c0090ed90ba600486b885b7002447942cf80123c12166c0091ffd0b260048f32858f002484642c58012465215cc0091c190aae004917c854b00248c0428f80123cba13dc0091f0909e6004913e84ef00248bd427580124632139c0091d5909a600490e284bf0024845425b80123e1a12bc009231509460049192849b0024875424980123ad211ac009233508ce0048f36845b00248d2421d8012451a106c0092085082e004903a828700240a1420980123f8a103c0092245060e004818283eb002475541ed8012463a0f5c0091d61079e00490e683ab00248ce41cd8012450a0e5c009229107160049070835b002480941ab801243920d4c0091e61068e0048e34834300248404197801239c20c8c0092281063e0048e82831b00247c4418980123b7a0c3c00906e505fe0048f6a82f700248594177801242aa0b6c0091c8905a60048f7e82bb0024868415780123c820a7c0091d3104f60048f6e8277002479c41258012465a08ec009233d04560049090821f00248a5410d80123ada083c009234d04160048f8c81f3002487640f78012460a073c009262502c697780b081bb2b549d3810e8193049401440c58012097a02ec00900b903060b486a8816f10ac2b080630c9502c63bf87e48153002432793fa813b3b448eb81f52135024e004955d21ce07ac81e408180460cea038c3bf0d2501be33688870ee900060118009234600048d08b7f00121fb48d14035833a05bc0cc8a6c80671e8460940018012024c0008081211d0006004806f013a3acc79a8035232201c401980010496084c8588107102a000c157847b085100060048f35006a464403890e90e060a94430885f1096205cad08001000a02ba04ec0091e6a00d48c8807100de00b404e908f015243a4381838501be10bc21a847b25024622054c00900de092c05890b0813b00240498081810209d487440818012024c14e80808127002479a8035232201c403786c300663e2c05084a90636423c0498eb300a24ff4858824b21d21c0c1528c8114ed024e0d78043040602da01ac009006a4512040c28104c900d600480811d6600d4874807100de1b0c04982190402032406e4093801201c4019802314ea0204759803521d213243618a7f012606940ce818502ca15c42ec88c5119e4b1c44783cd07160d0417f9389013a423cbb9884d110632a41d187c9075d0276004830b050204148538a72812701c401981990e410206004807100de3cd404e908f0c6e04ec0498f8b2b46028442488170101024e019805701250276004806f008600d487480710d8600cc101847d0eee10bc2269199019246243058188806b01bc125800900de42c401a821303fe3acc058908e806b00243428f35014608d442b8859109649a40608eb3006a219c00480a9006602740608eb30d0a3cd4051823510b6221439a83fd09f6466425386310db21f143f84035801201c40198001006a00e4ad08fdf2312423c226887c81030024040806e818300243428f35014608d442c92690162423c13a8b6f1f1502c600480711462028c79a4081815e000c01c847b2b164622038c00900e23e2c058806f1e6a092c85880c123220abc04040c1839e216493480a1095202bc00093fc810300240f480330162030405480711f1601bc12590b1039e215c4258043035e1b0c062804f00b6423c31b81d505fe020419c91448103) (ReplayFast.packedGroup 6 0x6dc06140bb8a162bec1c280bb02de2c0a05dc385033a0d3453580bb15fe2bec28585b506fe00841da8ab9194248dc5534385869a04de09b8192869b142c1bf80bb15fe2bec1a68aa7070a15c41c48ab919422c0c019869d055e08ec1324389869a2a9c57d850b0ae232a4493869d07120904581839109550e263ac834d154e059405d8aff12ba33e423680610b2e036406a92330fba0ebc8f5434d869a0e2455c434d8a162bec1a6838316050e2657d850b28ca0e160cc819c869b1fa40b740bb872a29ac57d83890dee02ec27a83850a0e0f049a5834c872b1bdc05d8afb0a160edc55384f526960e521dbc3890dee0bfc27a838487131bdc57d850b033229ac1c4839591d62ae21c4c38301772c0c57d850b02de2c0c2658afb15fe142c09b838507122bb426a84ad072a4ea455c80bb118630544d48a6a8713132c09b838907090e5626a84af0b090d3655c81650a165b0c71c82890f560dec960834d15c64d141d74385833a142c57d8aa7070a519455c4385954e0edc0c9850b072a0e145814395872a0c6c8aa43b7833a2a9c57d81930b0e0edc55c4587a8ca142a2c2c8c3275109f6144827d0189160e30c81188aeb1acc265456ba6e209922b4c93902b1159611183388a2f0a2413240238046145a058c02301610d9601183648273008c09c44578046115a2b1c0230ced154601185c68a9f008c2d7438980460e222a4c0230bd90fee01183fa86c3008c1b0415180460542088c02302210c160118304829b008c0a64545804617f21bbc02306ed14fe011892481bb008c06e453b804633ca298c023181d14b601194568283008c0a0452b804620aa290c0232bcd146601195ca8a2b008cad34513804630aa288c0231a35142e0118ac88a0b008c54d450380462aaa27fc023158913f60118a5c89f7008c53a44f980462b1a27bc0231a4913d601187f289cf008c5c244e380462d52270c0231665137e0118b2089b3008c66e44cf804633621a1c0230685132e01187f0897f008c5e944bd80462f3a25dc02317a112c60118ba488eb008c5da446980462c321e2c023078911660118d3c8753008c65a439d804634e21cbc0231a690d060118d36867b008c658406380460164031812716550c860da83168637008c19e43038fba0bb217bc31b23a1090601187ec8077142401d927c834b08f413240ad80521ee412080ac811b0234048416388be0242097c7af2e1e0ee411d812e82bf50c478b410b87461ca41f840bd84ca0314055c6270d6d0246048830302ca058c0af810b05ee02f40558ce881230c0c04894df03490c0e0b18be102c60244085847482c702440ad8ad70122042c0b1815b19d1058e0cf809102b60bdc1c7809129fe2d720afc09102c60ea40b18be31ab606645af810b19d60bdca3280ab272a32f2085c2f702160e0c190410b8216058c17b839d0f5e35640af8d5a82170e5c1c1810b06062edc0cd8aad0217024417b84590682042ca328199148911661a0830314bd0d0604883030336042c17b9465033e2c3a085c10b06062e9c0cd810b15390c0e048810b08b20bdc048830308d20d045ae446981222bc417b445982b632ea1cbc09102c62b640b1839703362f8a1cbc163072e067c5af439782c60bdc0858af11979042e085809102c60e5c5f183a982b6356a1cbc10b02c60e5c675928b15b10e5e17b837b0216058c1d4839717c50ea617b88eb01210e5e011810b0dee05940cc8dab08b20e2427e83a8821711a41cb810b05ee11a4055878f096211a4a6f809088d311a40858be089631a945db446980461bdc17b87f3269633a4234838f077e03da085c02303361bdc085845909fa12c43f98124896333e40b282db03362ab41bc82f6895b13544d992e3275111a617b837b19d111660488a11272a11620d2c19b15ad058e17b84ad034a11a45f08ce902c63264048446988d20bda0d2c2f708d21f140d282f6895b0bdc0cd846915ad12ae1de80f685ef008c04882f71a2e12ac0cc8b4b0ae25c9c46388d1122e345217bc0231a2a008c255809129be0e8466882f7195512ae0118d7682bf0e5c05584ab06420edc157823b02bd12ae2558397096112ae0118397015620ac2ad88e314bd0c8619081a508d30f9c048439782b60242190c1a50122056c5f141a59ab606941908341833e2b5a190cbe116ba0e5c04895f70ef624a43e786c3095632ec56b83211a8e59e44618b490176132a0d2cd5b01220dfc0cc8b5d0fd232ec9458ad68123008c688834119ca11a45ee84ad1aa602446a18321034911a6011834119ca11a40c28d531a2212c60b580bd015511a601181851aa634442348cb9272a02aa234c0231aaa34441ca8d55095a11a46a944ad833e2b4a24bc2a901850d06011834117ba34441c7966b1aa50d060118d11092e35540c283411aa5125e0118d112692354a243c1250276120c13a4321848a0c846a94467872e23fa190c15b033e2d6c233965b19ca02446a185c102d6060c0818d81104a0c841c18d5488cf008c1cb838f072635546728c0f19710ea601187ef024902ae23383a917b6008c3b18bdd07ce2f8cba280ab118a2e9c9639751181e2eda1d4c46717ba0f9c5f185cd0a1216fc1d4838b090e59ec08b857b0eb202ac5d3878f227a200a243c467161e119c5ee8575118e0c1c2df823708eb537c5db43a98b7e))) (q (ReplayFast.packedGroup 6 0x1b6076819f04ca001c278805d09de024427284c9035e17040cd847b03aa01b41a1831b040206f40ee841f00ce15540f9848f04ae062c09c816b0486241a09cc37f0271095e34a824d98ea1bd20f9c265002e00342e084a3015211c4081882925f206d4302838b03e60a1c0c541f3934a25a4ab58973118e0f84602406d80da225c037406d84ca08ac141818b134a3aa47968f8322da45cc8bb806d0142177a0eac00d0bce10ac47681dd03be059e18d822a80df0be4754400780de127c35981670b8201bc24e819f093e189c2d4930107de501c076805d04a609640ea854b0ab6112422e953315ce061c0f9800683ab01bca0383ef093e170424e85a901da03d402381af04a607540c380fd070d0756037940707de127c2e0849d02ce03b407a81d504a601742388047260206bc1c380cb01fa001c0f9845f0a461b6a003c007217e3d24186856883ab189ca77416782ce13d20e2d0f5086e43fa0b3c46b00df0714120889701da059c2e084a108e2071412682c328f20c4c0d781d50e320a14037424d89ea071602e85c102ce16640c18103033e1c74076819b112e0af4126826501ea0c7c14482850ad61f8c0e29106849b03b444b82bd01ea059c369819b04ca0a040f485c10b32060c081819f0e3a11ec18f8289050a15ac0f987e3085e071478b8e8f02fe41e20e2c2b3134a25a429d845682cf03b412c80f5033e093402e8253112e012c0d785c103360e1c06580c702ce0bb43ee810315ce03ec0e28da71b3637a46fe834b0ad1071693e82590d5a1acc01d81af0932097c93e804b0c5a06bc12b81d704020a2c0ed84b302e6071466f915484bf19bc3a8922684af0174115847906360cbc1c582910fa621dc4d2845712d1093635984f4849300b40018819101e092483682a3213909260f8872682ff1fac001410183e21c2c08040ed835e010c076889d135605fa0f7c125022a041407c811d0e164de20bfc1af01da22742d485c12ead03b602181af0b82060c07780ed22b2127c250889708e6023c03e87dd24f903b62e0819f01da09940c180e10d5207bc4e1862701de010c00a8353240e1acc08980fd27da105c9f785a7030e05fc0f9856322cd07ce2a2837919c505fe13286b30ac604ec0928275023a05fc3ad41ef8086023c4d541e7868a4d12075c0eb0041068e079802081630ac4265955f016105fe05080a302fd065e276809082471f5c26540d981b20934383823481bf063c09181e68113022439480010e3e1cd406180210dee13c42799281012202ec06a8197031e068c13984310072037a0cbc053014e079c23b8268814f2354ad04089806a0abc01081d5011208a494093e50af20b5c025862d01ea0ab445a8a8f05d9022601a82af0042075407a82ad03de1cec44b80c5014e02241b786550092044c28e957081130abc010803501ea07540f7873b112e0c740cb854b08f2022493283b2832f065c3f3824083df1c4c28b41d5875a1acc9fc8264838b1dc42969178833b030c311806083331ca42654197850a03120bcc63503de4d4a0b7c5cd099505962a687c31fc104de3bf8240825307cc0f54123886e09a2049c093038a0b1a090c279032210cc0e6410b8876042a06cc6fd0df2079a06ac24904ae10dc11a40bb832e097c21b82c6806b117c1f88090806713cc048402181aa067405d8021006a00cc1c0406181865b7406240218066299c01a8aa3024601841c9837f00420bea041c083012100d603080bb006600d453380d90a4e2bf206cc035017600cc0308a67025214c4b8a8ab4806b02ec01980d5025201840ad85b50ade5c9c01a88c5258e4bb42988a5a81ab00cc09b4061817600cc27e815b09fd00ce01982ff0a9200cc06c8061156a0d5405d4061806606640ce812101761e0499f806103320dd4019819d293a035429a40d9833200cc0ce843d020602eca2885350b7e0dda030c03316e22bf41d080ba80670184282837f15460364554803302dd036606c8061154602ec3b2974529be06644638a99033a23441dd91f30dd2255206cc06101b22a8c1c1817915310366282837f039500ce05d8aa32e8a233c4478505079e0a7446388d111864b842b78aa9048252e401992dd0f361a7438386c30c9a56ca06ac1650b9e1ebc19f8e370d3214ac2a583ed0efd0186030855106fe0184120819902ca4e2406c80d50176006c0ce93a30eca14d408387dd089901860b2938905b6075405d81410f560dfc03081d7064e4d1418e41d582ca4e2416d850309fe05e6a6f80ba829b108404841298eb2064cb3d948280c31d94030819902f101860308129029a0a7c38641cb899601720a6c14d02f301841a184f5021d053653f815b03322952030c14d0102072c03087710b7e0aec08b913d062d01860a68081021e072c12086e903260f0c92192b3087e01820a6c2af029a0d0c0e5810f032609044508c6b143654b4132414d833205340bc8ca1156a056c52d417987fa04a20a6c19902520534b8a8a6714da15bc2e8414d83320efcb8785970f560f1c3b882a5071e162a094c551025213fc2b785491942249c28141298a9215443c784fb09f219642e681790572072c0ea83430cf604a42be928f088e0534162417989f613e432c96db039a05e41a142fb9d8e0bec1e641b786fe15dc0818d8107c24d8c4138919053a21ac3dd82fd0d3a) (q (ReplayFast.packedGroup 6 0x9c4135823b02564d149d783c7277602dc3c8878d09960c121e3c049061e0b5c31e82eb288102de02485e70c9602dc0cf83c38fba0c4a1e0c2af0781005e24f8017003e11cc7fa84b487830f0433382db85b6127a1e0c6e5060d0a766cb829d22c6435a0c3c1870af60c4a0e6c31b03990eee31c8ffa87730ee408f43b78706047a1dac23b023d0d8628785a10b4a26f40144127824e0d821d9c0c700510eb60cf809087430df408f439f8e2a4cb21ccc18b0e7204021cac6eb0b850e4e048816304520a949f2438d8c7217fa1b8c38b06920dc408f436b8f8a09021aac25304360c1a19bc2bd02010c6639b8098860f0c6439d810084e70dac08f4177869a0cda0a6c14d05b20bf20a0c59104e5047e08f839f0281047e1cc8355023e066c5d141418732047c1aa8ca6823f0c1c081819b02ee2f0c0a08cf1071a59dc08f4307872a0c1c18e970e860f0e4c0804177823e0e54183817687270e4c1ca4141872a0e4c080834d02821acc38e439f82b6047a1cec897140e5db4a99439587320e740cd8395023d0e761ce8d0d13b227741c6819b09022f0a1cec3e7023d0e4e1ce819b17861e3c37b811f060e0efc1c94307871a15dcb938307118d0e761ce810302ed0e761c686dd023d0e6608f84d90336056c23a411588de0452056c77f01590e5669f8bc4871b0e3408f4393863a13d43f040c1818e03021c6c1050336242a1c4c6f703950e1e391920701850e1601487c322c108960dd822487030d2c32980f486ef00cc0b14375806604021b7c14d098a1bac0804361854615821afc5930b4a060a1aac37f0336047c082835516161fa45e1897f1306103a1aac105023e22eca598b46836f0abc0804177863a050208fc11f020a2d0a08fc4cf02ee133c682819b177e047c1cf834d066e1d940db42db912e030a080c19b020104560a684c0820304040bb81150739008616d802085b30b640104087810e0082019c0330041023e047802080ff01fc010408d811a00821a9c53300410d3627880208697139401041c389d60082074c0e900410396072802081df03bc01040f181e20082042c0850041034e0698020819f033c010407d80fa0082065c0cb0041031e063802081c3038401040e381c600820cdc19b004104ce2cf81c281b3036427340638266018a160c2c1029d0cfe1f28408865f14e409d432786fe1382013c5b309a10096012802684bb164c12e4321855e031218fc42f0afd0c5e2178410862710bc20b430f885e19ea048c46301210bfe22d809085fb117404842fb8816024217cc44b01210bae202809085cf101c04842db89de024216cc4e901210b5e2278090810f021c04842d1888a0242162c44301210b0e2208090857b19c4048408f811e024215dc66901210ae633280908567114c04842b188a2024203fc07f01210a962bc809085471094048419f884602420c9c78b07b902b60d880ac82ef13d41fc411582b625a2080c4f507f212ea003c1050202001c0c94105833e0082080cbe9097a0dfc15f81bb03d2064c080821702ee043a080c2bf0dee07a4151810d021e03e41008219022a047431a95ef020a03a4080812485470afc0dd81e9054605de37b815702ba0a94129871302ee522410e42a582ae000419d848506be13cc0c842a384020864044429f8dee13d2045c08b00410a7638486fb21b90a2e14080f581ea0082139c59f0305097e18796fa84bb168401d849a838b117c048825d04be0714744425f886610e4743425d88be024487f8e8b086a43da12bd1d704173b4421b91bc840f0b9c152820b05d6081a126c23f0189090e333866d06420fa205cc78b0086007c16a8015017108361578403052d082677c8ed7186a3bba0f0c797170e056c61c41d1841a103410441878afa02420afc37d06c1054e1579608827f04fc12e907282733b3c9b7905e805f00bc16840f382d6061a076c38d0732139a06cc37b1705003606c8000800f001c00684f109e901b603681d0815b09fc4ac406f886e3af2006c00d01e6001a016c05500a63932006c00709e213bc04880ed035e170400681e1033e03a401680ad027201bc17681bb02bd01be04880471356080403741398b82502413280a90fba0a0c3b8818b241e3b548e08fa31ea6478423f91da815b00b4003800d01d20784278805d09de06bc2e0848f092a012c93e826505da044c14180ad031604e2016c007001a03a40cf81e101da13c4277809109ca170423d802d02a61254025927d035e074e17681a50fb9054ea6781f302be21cc0018815035e07a40de822b06360bfc0e9862f0c6a095c7cd8153218107ce2148e7683a721cc00188191096074cad880551c9900b6264819f01d200b444b815f868601ba016c1e904560c6c17f815f1ed239dc78390792132028401687012b11057e2f18849102e000c71d815f1e96014c38080a683c3001c27884ef01da11ec310875d0cf60f4c339821903d218bc07481d51d523cb47c180b5211107567d08f51213a568c036d7130005003600384f109de03b423d800d00da094c0ea81c107a63aa479690af05b245da0eac06d000e1254277809101da01bc0cf806d0d5a001c31380ed09e213940d7831b03c2093407481d483c30c6c036825303c101b6065800d000e13c427780ed08f601b43ae81c10cf60f4c0f48ea91e5a3e0c84480b522ed) (ReplayFast.packedGroup 6 0xcd41b284150a7e412c79f8f91235e3afc05086ba80c7068c061862500c100260f680090e161c0c11a404b98ba00ee43b8100802f18b4025801700e6225c031825900760af417c84f5020255d405380839c4237c43818e288077018c12c80170d7e06bc025862d116a4f940398105112e00ec05b8077018e354408880830765031eaba96af052e0a640ec81d70e920b7418092a4816f018c12c80170d7e06bc025862d116a4f9403b8073020a225c05b8029018e00cc060c08f01e902de0ec8083041a354408840a78c5a012c03993e5116a225c01d82bd2d8e4a940ba968081070a8c04181d90725018e44b82a904ca06bc025862d116a005c9f28077014e225c154826500c606bc025862d116a005c9f2807700e6041407a851f058608f401481dd03b2059a03bc01902260bb2031c01727ca18b40258073116a225c0d782130106074a00bc897002e01f403183af0b5202dc00b80190c5a012c44b81af0182062c803802105520e04189811b00ee14a208dc15f09ea099418e869706b204049d786f50235062e12c849501e9057e0ec841e8183032c00b4063802e02dc316804b116a225c0ba82a900fa03ac0d78897055201f400c804b0702041441482eb0a3a11ec316803b092a123c07493e700fa0aa406085ad02be17cc317842b03be158403182a904ca04040f481c106c613d40ea91730dfa43820afc101035e1de491184cb02373fec0c540c1835e157c2ab855b083e077472a86ca816f005c0658897057e005c03e834d01e9005e025862d116a06bc17680b706261f7408d801704a603020a7c14f023d046e0d7804b0c5a22d417680b706261f7424a88970552069205bc021009618b445a81af05da057c23d8897016e096412986ad0236065c2a385cd0aaa172c26580911b4e37c46cd8205028a09220cbc04b0c5a22d40d782ed05d65104082874902be02dc12c811b01ea094c573803b0932065c27a810100ba09441488876832f225c01d81af057647143a889488237023c44b40b7809618b445a81af05da0bac0af8101020a046c44b80b7032e084c10d8203017207fa0cbc101032e08540e0826501ea0a2414e4197855209ba0afc10505d62b9c316804b116a225c0d782bf0d66065c15e82650e820c1c05b871d0d2a04dc42a8756829f0de40af40b7816e1284238809482571c8c42940eb819603d2057c12b22cd029e065806a81371dfc265402b801613d4754400b805639e40a782af0136094c751800b0f6e3a9c05380af0d9a08acbb6819b02ee0782057c6f7001600ac73c809b04a63a8c7198003103a201cac08815117e3aa4157825d1d4a1a041b586d0814f00ac73c8ea9055e029c397828a814f38cc0058003103a201c0158e790136094c7518ea9055e3a04750860728263a9438f828a801700ac73c809b04a63a8c719847b090a002c74f862d009601cc019409b814e026c16040a7855e030c72e8e810dee38cc73795971d521c8c3898ea11d4a183405380050231026e0158e79055e030c3478e331cba00dc740809b108649a495a82811c85026e719814f2ade0bc47508ea70c7e026a015c22f06a600ac06281af04ca189c057864501d6047c232828d01cd03ae139814e815f08bc1a982651c6600ac12e80c51d423a043668e6f1d521c4c080870b1d3e0e7c0748e9d1c861d9caeb40a585d2047a015cea5014a3a7c01582af02021bec37f8ea31d42096413b402b814a3a7c752822f1d0238cc25b80a303d256bc42c9269015e00ac1a840a59d4a0294740822f1c66031413280a30c4e56bc42c9269015e000c015803908f63a7428f80731d4200cc13540a59d4a08bc15780eb0202390c0e78e33014a216493480af000600dc01c847b1cba3a7412c851f1d461be4750427786a608bc74082630e0604043918ea884bb3a0471982771d460994061827b04ba3a7a13dc621029e18e438d82891c8602841438e9b07920a9c13d851f24d23a744318609054207a42ff42a788f6008400185ff24d207a49c8427785b609dc38886890c363a040a78e330c72000c9348863054e00841a585ff028a07a475482a10fb60f2474d42db8e22186c23d9574854f186c388957484f7575c95a8e9d00560f6213bc0f50d120a4474d8711029e0a240698e7906e2051212ec70904ba0402139c349051a3a6a12ec7191d51073e7218e79039e3a920fac10109ea21da0c4c1f5086e09da0c0c001031209ec340818084a3097413941ed801207b4380825084bb097461b4211823e36a4108426b8e02040212ec349068e42a2108cdfb068e385a0ffc31b22bd051e15d831f0c79050e15f81bd018504ae26e916d0cb61c2c32b8c4905524382079c4dd09a6066c5f884f71aea35cc2338b64816f4ebc24f8143016e18e409583c10202085410c829c816f050c09581bb04ba0f0408085e70b82166438e84a1075e166c23982db016e190432181470a3a061c1898ae7056203cc136826481e7092c10880f3023e0c346f2916c828f006c2b082a70f86051ca6a82a900c502de0a1812b04ba06ec2e085990942166c23983af0782179c00d830703fe084c9dd83ad016e0c4cb3d826a85b70f0427a426f84ca0c1c136c28901e909ae08086410f2213d418d91730dc6459a0a1c49702570f0424f889702860b6c2cc85f30036401c1d785a10b3611cc024826d04de)))) (q (q (ReplayFast.packedGroup 6 0x4c02c802f0d6a0112030cf91235e3cfc8d6872d2355017e07082930406016c04c40458206040415684f5008a0a1c14880c501ea00541dd80ae808b13d408081050336099c37680f3029e0492013c03b0026016401786b502020ab40cd8493002e031402f8981050e047c144828301ea0d7402280db00fe01f427a830f0972009c3a280dd2359009e26984dd004e04fc61d405f80c200ba01dc02f164e018402f402f80ae127a009c06b002600ec080802f08c20184593403b8d661cf2017c02f00d6040423086b500f2005c129803b2ba603aa01dc013008e041415687dd06a22b9ca20803a80f3031411d806b0336053c02e403b8b8212742d0940700d60404041801300760414156852300f217cc3ab8ffb0a96156c04782fc80f3051c301401380260fba035c01d08d613d2030c01d00921acc2498625055a170400b841d018a09f4143823b02ea01842d1859d02461bb4056811501b60f0a030c05909ea05d402b868900b2005c0628625055a040413e828704ce1bb414180f500c205146878fe680c307bc10884991be2388c3858e2080b30d34157846b0d66015e00b80c2805f170435686d6804f13dc209838f17e100761a980138066005c0138013003a011408d88d6803b00cc009802703d202dc00b824d005e17cc02b86490c8e078c02c806b00c200740a4833880c3005c0138013005e093402b81e300d607940f48033016e01841588187013101ae0f480811c0101860198013016e009c0f4802f0be6005c126805703c6016432381e50c9217dc2b080c512e203ec0994059802e143c4b880c480af17dc0f48033016e005c6e288d70ace4eec03c80570c96055418c819e80af17dc05b81370075012e39f8100805f00cc009802703d202dc00b824d005e371446b85670096015c19c81870296016400d807880b31584168961500e6034c64f4057802e004c013802f11ae00cc05b824d012a143406280590536015c0c94059802e004c013856711ae37140198307016e0efc088841900e60a9416889ee809702dc04083150f16378c301402f8066004c0fa8033016e005c12681b10c06004c183802703d21cfc359841900e60a940258521005d012e2ad878b1b260242017c03300260c1c359802f016e106403982a5002e09340d886030a1a009c0f485611b320b4400e809f06220c2c1b683a0805f00cc05b841900e60a9400b824d0362180c2868013004e07a42ac855d0abe36640488323025a031421389788027009c0f48033016e005c126801300b2559420c80730a12012c01781b10c06018403585590aa605949bd823d2bba098a035c50903d221042e68d9501020c2c120835680c324ec3a9874b01020caa017c1e9058a0b5c00b824d1b1a2a046df826104c608f401781370ac100be6c6855f0f8600bc09380c8805f07a419c802f0055012e0098033016e016403995650095016601381e9002e016417a830e80b3005c01381e9006602dc02c82f50ce90166159804b802e009c31f82b909ea2a02009c02703d200cc05b80170026011408d80c302be2a0439180b080771cfc01d40278226012c14a8033004e378c00b824d016e08f402c80610efe031c3ba842d0fba0c7202cc04b0066009c05b8de3002e093402c831d0eea0186035806104821cfa035c03302220c1a02cc113009600cc01383071312047c32a86b302de0402013c017049a00cc05b811300960a546f1829b131208f402c80cb0136009c02487dd0f3201ac18994410a1e03f416b82c51bba18142b0853f063637fa013c017049a00cc05b81130096378c14d898900b2032c04d80d301861a7418e87e70266033c2f980270cce132c00881130096262400b82df0661009e1fa80dd01ee0b9c15c802703c21e5c26d810081ef0c3c0bb802701b3078426b8796819f00cc05b804b1bc6044c14d80cb0266038400b824d1312016404d831d0fce0d7c0a080d30186180c067813501ee06d406c8ffb0e46074206cc01701860b5c17d82e704be0364112867481ef005c15a40d9857a1c8c06e81e1066603dca6680d8826b0044082835f063a050441c81350eae158428d831f05ad04ce45a82ec819f0b2c162409b8efe18ec49d95410f2614fc3a9820680b3044c02580cf0535012e0898059002e09340af8017018a06cc01980b7008a3f9c1898419060e01e415886b3060e011405b804b0136132c09985cd0fb2126202cc15f008a16fc00b841d006602dc15680c500ee08ec014811f00b201cc03f4059802e030c359810100b200cc03e816702df0df4004416782020bac2848033016e17fc816816f0105057e0198017018a0a1407a4113802e00cc089811b808a0a2c0624113836200cc05b8017116a0314140811305da016c07a4113802e03141408033016e10740d8811303b21f7418980c08227005c0628281018600cc20e81b101ea041402d809905661f741eb86b309ea012a088c5750095031e3bf8230816f189430f8306815b17c491140a78c82488a031c1b3015900ce00b80a70066008403140a786a6005c1b380c30c4a01cc18b804500920184074831d0b7e08dc0c182ad002e030c062868f0c4a1a741b3819b09920fd40e183df0e2a1ca429b80a7016e2a0411480dd004f1e5c0f085b30bae23144518027091630fc2c08c40816f0cc40da874f03c60b82053c0c50812) (q (ReplayFast.packedGroup 6 0x1cc63780f700c10106033808500fa06dc15681d70082030c0628287047a033c014878b075501060eb8027010a023c04581b704360104132805f00de0ef4021c0e101de04040f7404183ae021403e81b7055a08f40de8029017203b2013c01f001a03bc070808f008206dc042821b042e080c1da826500de189c03980271f0642249bc916c808300340db801f0436080c18386bf052d007e0db83b50189001e07081b700d6001c1dc83b50531001e07080ef033604140a98007008223ac00f404180d606dc15680e101de02d40208043024a08fc1aa80c301e6008c113404384fe080c08a404180d606dc14c829b047e076c03185eb0225007e035801d036e0ab4020805b0032007c1a1809906de010cb7583bf0f1e0e1418e405b80d600740db82ad0272059c021c00d06720dec0ab819102d209e410e848309522f92020c0110086010418e80b106720cfa003c00d02a601ac00e8105033603bc03481b725ae0dec3d3965b17d230042dd854102c2001c3cb805b010e0b34579869d1681016e00687970b7e2fa4243806b036e0ab403b805b020623b202dc00d055a030c20e812b0052016c04940078b7e066c0db82ad000e01f4042841d0605054e006819b0a9e054c006819b0a9e16ec082806902ca057a0b3c3bf12f105960ad85d509c5057ea6f84be82a712f40a8d4cd072d053e006819b0a9d052e00681850a9e57b41fd40dd80da05240cd80dc8293420c7c090d326f2453a0a3d11501f21edc88841458dee35120a1c3450741050637b838c82030d140a7400b8016040209fc6f72b9d04e61ca8100826f1bdc7fd413582860402003c007020104ce1c38100825f0ddc080412d84860402093c6f7033904960a98100817b1bdc05e408981120402085c10b0201048e37b847c823f047c097810081571bdc055411b8dee1d7208ac3210201044e1d3810082230b4c08f4103874a0402073c0e7023d03ee123811e81ef0d1429f40dd868a0372079c171020103b636f810081d71bbc08f40db8dee41d2069c6f7254903461a2848c819f24dc08040cb92ea047a064c6f72989030637b8454816f0d149be40b5aca60402058d70f020102be37b96d8815b0d14b5b40a98dee5aba053c6f72d8d026e9a5811e812b1ecc08f40918f5e047a041c6ab02010206397810080f31ca408040718e3e0402037c713020101b6388810080d71ba408040678dca040202cc6670201013e37b86f4809b1cf408040478d620402022c723020100ee0b5811e805f0d141e2402d9f9e0472010c21b0442030a009ce411ee210dc7ba400d805e004c01981050336068c07480ef00760d34080802108f60034062802d0476047c0228047235209fc02640478742037c38080d4808b0404023865b008a09fc114805906f611f2022c04507e5011e026827f008e0fca026c22911ae01641bd80d503d60b2416380b50319011e75d8f3b1f1e411c05081f70b050116380806e805b004c0d1800d018a00bc0198105033603bc01d8021050608a446b823b050e047c01f837b00b1003601780130066068c077803b069a00840168265020208ec022828707420032022c26504760e8401f402d8026068c074834b069a1a74356882f008a240c009834d01de072c265802f006604140cd85c1034603a401d810106960084264847b074226041b483b1020607a4016856d2ad609144639317008e52d4a588b1a808f0c9c1ff84b0805b0e841d88047005a0c9c19e80d11759011e1bf8340805b1e1c01686c9142a2fc427b8a1309022d92016d4cf0b920a3432881f310e600b4036404587060e84009834d08f900fe0c482aa805f066c2e08013034603bc01d834d004211ec1ac802f0186031424886b5047600fc114971100c614fa01fc23b034600cc0cd82ad01d203bc080803f0506011432d84f50271011608f838b01ba03b406381e3080100fe08f838b03360ab446b829b01ba145407686ed25de048c28685ad06fa05d405d83e3009a000c3a48819009e16aa017c38b002600cc0d180e9005e01141498253015253bc00980330716068c07480450526094c0548047005e08ec985811f047a0a6c1ac810503360ab4077803b06960d342f386f50d260ce4366803e808b004c0d1806704ca189c02240678026068c01d834d04a60a0c27a8398808b004c0d1835907160ab4074834d0696240c27a86ec807f03b4200402f8026068c1ac838b03360ab407481bd037600bc0eb81db03b205cc29f85190ef20d843a48063007e0992017c013069a06ec0de81a306b20e2c0198105055a03a4077803b06960a6c149822b047a08ec12980a9005e13d418d90750f22181201dc04500ce08141a9835900260d2c1a680e900760e0c11d8145052d019e022862106a6004c019834d004217fc1c680e90c7e0a5c12981c701510166273851329fe137a022c3530026031411d834d00770e8423e402f808e06bc07e920915ce00a4033953280270d4c009402783924432009c02707de004c0178047008209f407a402f8b82009c24e846f0b3616841f78175280e00ec0098059005e1ad43448105055a01140358145070613d437684b927060a44062925701825db49f5406b855a058c047807f00520d448ac836901fa0a0c143811f00d601c4053860480d7054419c837d06b61002022c5c1004e127423783ef280e) (ReplayFast.packedGroup 6 0xcc80b8e5b012640747788db91b763d745b7881924be00f47d2802102fa5552010d01f035a017c0cc80910fb2079c80a8347201d0076127801304a6001c07790188027004c12780071e2200740778e30803b093c00980071e2200cc787843703f64cbc02880e91db5004e127864d0042004c0e280550039004e010860d04a6093c32680330052004c306864d0d76046446b959505de0b8c1788e511cfe3a3407e80968027093c01080330142015c00980e91ee1015e129824f0c9a07ec46b82811c81004e05080050c9a093c010803300ae03a40094057849e4cbc0748e408053027c0c780df04d217e408c4021849e094c049860d04a6093c01480a1023207a4010808d06860dca014c24f000e00a409e80e5035500a6003824f005203bc7b94029849e03941789104800f00bc0038029049e1a3c1298041202e09a417882e321f654b48654055849e09b2014c02f000e00ac014805721f100a6003824b04e200a401584c92376020c00082ef05e23fc442a91dc800f00bc01584c9000e015403982891eee1cb478940558c9a0fd4264843302c6001c014802b01c609c47ce872d1e99001e219860b005e00a412784c71e2a094c12781b3051208f414180af015a02bc04980610c9a0fd4264843302c600bc03b80070b9a01fc04383610e921f5c0338e3702fa3b8c03d8f011de23b6c02a817880f70fd401784830e5a01ec01f40af805e3c5c3968f7a815b1bcc12040ab81461d6a020c625008102a61a78118800f051400340a78282001a006c007001a04fa004c009000d026609b80068127001c0068126811f003405e800681170e2400340898246001a042c007001a02aa041c109000d02060ca800680fb046c00340798986001a03bc00d0795003e007800680e720d4003407181b6001a037d2c1000d01b6003800d01a501ae00680c9000d01a6060800680cf003467e4063801a2682030c007001a02ba02fc00d0152001a02dc007001a029a02cc00d2d01013e003800d2b3d0136a75800680971c0400340478e0e001a022c6fd000d010e35180068083003494d8006807f003432e40358e12001a017c70b000d00ae382800680531bfc003402789b6001a012c04f000d008e95080068043196c003401f853e001a00cc00d1471002e25e800d02a21442003c007036e00640cd800b003e00cc1ba802701860084310808111ca0864080810e80430034003801903360414005801f00660dd401080e9003606dc132823f00460404014827f018e04d41a180b306760782011c00d001606dc13280070336041400f803306ea008407484c900460e2c13f802906f200942a783fb0ae653343be82b7097900a61cc82e501aa02ec044818126f207c40f54023801a008c1bc803f01ee0e449b48af506860cea011c00d004a153c1fd94cd097a11a42d985250736139c9b484b0804301c408083a2803f002c00381b701ea008400f801704fa0072010c1b7000e03d4010806d0a2d00860db8007001603d40cd801d004600841428265004f04040854023801604140cd8337068604040ab82791136043c02280008043001c0058019003600740db837d0216106c13280c3048208fc31080c68017041400c8007007606dc1da802104ca011c0888241063642bc796856900150086035811f0f12032a00cc105033600640758067000e06dc00e83b504ca4ebc120869d0042008c1bf817b021a15a409d4023801a153c1fd87a10a5a1d94a998397097e138c1528c4327bd008676a90c70ad23d4a00cc067000e00740cd81010032078c31f831b039a04bc13c8437001500660cd810100ce001c00e81b7004204bc00f80190745008602c834302ba08740d0802b03e2033200fc00701d20df401a4019800e007409781b701ea01e40a1808901760b940f88128800f03840778007004200640118029003e09048b38f2d004e457200fc00d036e005c00e9565018a0a1c141801f0ace0372013cf83014206dc87081bf0072120c8b6958900da36d46438fab052d008e011815500420d0a012c4bf02960e5a011c019008e020c01081b7055a0384011806d1276009414c829b047a078c06788e5010e25e43e182d5065100960068019004601b4010812b077a009c006801901c206dc14b86bf001a008407080ef036e459c01781e10f2e0094266836f1712056c61f402f8a7a4382012c00d01b1008e00c8021000e03bc0db802327c603141438024804f09fc9f1811480470064010802327c606dc00380ef018a0a0c012c2410095008e00c8047036e0ab4070829b05260c9403780ed076a0b5406880428033008400381b7055a038407780c304ca0b340128067050e0a0c0138023076a005c11e87c302621294196855b05fe02b400c8105013100a60aa8338804700840db80e1000e0094033802704ca0a0c14383b5004605240cd80f6804f00341328283050e0b3406182ad2aca18841b188e5076a08f4046807f005231bc05c80f70aca45448a6889b1e4500960db80ef060e04cc026402181de06dc020802500420c1a012c041004e021403e8007036e0ab407080ef0336090404180470096083c111821b0536107401780291276009409640418082085c10d8027011e03bc00b837d024101060068041004e021403e808f000e06dc15680e101de030c062806f00da0a1c11e80470052))) (q (ReplayFast.packedGroup 5 0x1641328069007e0fdc00480a70299004e0ba817d00d90046007801323c2041c030805f00d6186c347868b0021004e007801300c2017c035861b0d1e1a2c02e801180360df405280e70612479c16e840d00220864476401380020bc417990650a023fca007c00f0c3a004c10f93af0045004e007861d275e008c10c8092801f003c154801b020a0c6cb6993af00b6003c00c801f01261e0cb5a820107b60994009802501ae0a1c302401980b6007c1cc40138c5650149c1831a801f0d0c3b88117003e15eca1f839d0e9e0cc2006c00f1be1001e15682650186005c63e8b1d000e02047a191bd0c4201148df828907aa00247ca8c85094e028401e8b6e800f030c00b8b1d18fa099415680071e9e011c0228f4b1ea2188431c800901320b62004c6390d2a0a1c03840078186005c58e8c7d0072122400380e901de3e7c6428b6f00a22064425880f0012475c12b81fd00e90026310800900fa426a004c1f12b421c9c05391de800f12240618007043245ca003c0c3002e2c740778c85091209948eb839904ae0a0c8f8909a800b0ed4006860d002607e400281a70096001c00c8009046606a4019828f037220f49258c3505060b3a00cc253049e024a004c00d0c1a004c0fc8005034e001c00c8f470066002200cc2f100190026006860d002607e400281a705de0b8c7758f2b1e3a3d0407e81b9016e20fc79e885f07920a82002c00901de00240198013001a07e402580e90032001400e8437244a20f4925828311a63d9a00ec009049e03a41298093001a05b41788e4a800b004c025800d03f2002401980e900321834141801d1c5a38fc01b8119000a05e200ec60d244a00c44218811015201d40298ed8803319347248f931f323b842fc86ba8013004c00681f90c1a012c003801d004255bc01b88431022002405480551d910026009804b049e001c004826d10650026009800d0096093c003864d0032012402a800905de3fa2010c00700aa3d1200ec00d04a6093c00380e104b6024c1788f96801b1a3c02080130096094c003801d20b23bdc8268283200a00340148f60801b0384006401d81de0036009804b04a60074010803304aa03a4141800c807b01442a1400d801a129c01e84371c7a38bc5668e58807b400c77a8acd1ebd0086009804b04a6001c010401d8026012c1298007003a008602a9058803b004c129824f006603a400e82831cd6008471e8e611c5e3964014c03918624ad2010c64d138a008476b8f5b27623d7a010d029101620349258817256a082200ec04b209e399c7b18efb007207f432f401384a6093c0038013203200cc80b801d1cb610dc16c806301d2) (q (ReplayFast.packedGroup 4 0x11643d0804300f200140828c4309c5001e0008005004e03fc1db84588003000400f83ea800b066c2dd8027000a429446292c7000600ec0028001003e0ed41db8353018a0ab47058e09000e023c00b862700c2025407d868d014a004c1c58e372d6a4d54b1f8bfc800b009c00f85bb0336041425f8b1900de0ed41db83530ae200ec6048007011e1e8447a80610bd204445d8400386fa0132000c01f06a60034001800f000a14bc00040058012003400780c5000a476c08e82f120bd0036004800f001a00b43138253009e00547a590c123b23b3c0518064801b003c0048003002200643138253010a013c00a867f001a006c07c91151bde004c1798fc28037012c7a8822d218a3b4c0518159102a49d40a182388033004400b8147005e0bdc00c80ef041500661978017237a00e4008801903d2085c10083d12136001c0bf4019865e09941cc82830262027484d83d100a601d400380be8023005c12c824b005a46f419790c30156068c17b40038012003c34e8043005a00ac02382f7028e00cc001824b065e004401c94ad02f61edc8634011a3821edc13a4003801e1a74004802d00560bdc0198047028e010c19780f100060f4440c924d24be48948b590528013003c008869d00860d4c0a38035008a0bdc06180330036188410c8501240e) (ReplayFast.packedGroup 1 0x2053c1bf8003076e022a001c14f06f60222000c0010006066c0054003800a01e446292c70005001600294cd0002007c00383a90136)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38856 : (runProg 6 (evenMask 217) (s38856,get4 s38856 0) p38856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h70 h78 h80 h87 h90 h112 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7403,(R u1 Z3 1)⟩,⟨Z1017,(R Z4612 u124 124),Z1017,Z1017⟩,⟨Z1755,(R (R Z5304 u112 112) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2520 113),(R Z6552 u28 28),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z176,Z3609,(R Z7522 u28 28),Z176⟩,⟨(R u87 Z1186 87),(R Z4795 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1955,(R Z5481 u22 22),Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R Z6819 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3858,Z7674,Z455⟩,⟨Z1371,(R Z4900 u8 8),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5742,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,(R Z6947 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z716 78),Z4210,Z7774,(R u78 Z716 78)⟩,⟨Z1547,Z5196,Z1547,Z1547⟩,⟨(R u45 Z2299 45),Z5859,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3009 43),(R Z7129 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,(R Z7434 u28 28),(R u65 Z29 65)⟩,⟨Z1034,(R Z4684 u124 124),Z1034,Z1034⟩,⟨(R u107 Z1815 107),Z5367,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R Z6672 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,(R Z7568 u28 28),(R u1 Z195 1)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(R Z4843 u8 8),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R Z1993 u70 70),Z5657,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u62 Z2745 62),(R Z6843 u28 28),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u43 Z522 43),Z3881,(R (R Z7696 u28 28) u64 64),(R u43 Z522 43)⟩,⟨Z1401,Z4942,Z1401,Z1401⟩,⟨Z2198,Z5767,Z2198,Z2198⟩,⟨Z2876,(R (R Z6992 u28 28) u70 70),Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4252,Z7791,(R u80 (R u78 Z815 78) 80)⟩,⟨(R Z1594 u23 23),(R Z5221 u22 22),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2322 109),(R Z6058 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7171 u64 64),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,Z7459,(R u65 Z63 65)⟩,⟨Z1076,(R Z4740 u8 8),Z1076,Z1076⟩,⟨Z1864,Z5402,Z1864,Z1864⟩,⟨(R u113 Z2612 113),Z6736,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3756,(R Z7626 u64 64),(R (R Z321 u8 8) u23 23)⟩,⟨Z1242,(R Z4861 u8 8),Z1242,Z1242⟩,⟨Z2044,(R Z5693 u112 112),Z2044,Z2044⟩,⟨(R Z2786 u126 126),Z6863,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4006 u8 8),(R Z7735 u28 28),(R Z589 u28 28)⟩,⟨(R Z1464 u124 124),Z5006,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2224 43),Z5790,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2892,(R Z7020 u70 70),Z2892,Z2892⟩⟩,⟨⟨(R Z930 u90 90),(R Z4494 u112 112),(R Z7832 u64 64),(R Z930 u90 90)⟩,⟨Z1617,Z5264,Z1617,Z1617⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6326,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u62 Z3183 62),Z7232,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3547,Z7483,(R u65 Z127 65)⟩,⟨Z1143,(R Z4776 u8 8),Z1143,Z1143⟩,⟨Z1887,(R Z5460 u22 22),Z1887,Z1887⟩,⟨Z2650,Z6786,Z2650,Z2650⟩⟩,⟨⟨(R u80 Z384 80),Z3799,(R (R Z7651 u28 28) u64 64),(R u80 Z384 80)⟩,⟨Z1306,(R Z4879 u8 8),Z1306,Z1306⟩,⟨Z2076,Z5717,Z2076,Z2076⟩,⟨Z2818,(R Z6898 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4040 u8 8) u124 124),(R Z7755 u28 28),(R u45 Z633 45)⟩,⟨Z1498,(R Z5031 u112 112),Z1498,Z1498⟩,⟨(R u107 Z2241 107),Z5822,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u26 Z2956 26),Z7076,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R u87 Z979 87),Z4549,(R Z7851 u64 64),(R u87 Z979 87)⟩,⟨(R u80 Z1670 80),(R Z5282 u124 124),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2497 49),Z6434,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3260,Z7263,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3339,(R Z7410 u64 64),(R u1 Z14 1)⟩,⟨Z1022,(R Z4632 u112 112),Z1022,Z1022⟩,⟨Z1771,(R Z5311 u124 124),Z1771,Z1771⟩,⟨(R u49 Z2524 49),(R (R Z6566 u28 28) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z183,Z3615,(R (R Z7530 u28 28) u64 64),Z183⟩,⟨(R u87 Z1190 87),(R (R Z4803 u8 8) u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1962,(R (R Z5494 u22 22) u112 112),Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z6823,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u26 Z473 26),Z3862,Z7678,(R u26 Z473 26)⟩,⟨Z1387,Z4925,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5747 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,(R (R Z6970 u64 64) u70 70),Z2856,Z2856⟩⟩,⟨⟨(R Z747 u16 16),Z4216,Z7778,(R Z747 u16 16)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5201,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u45 Z2309 45),(R (R Z5867 u112 112) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3037 107),Z7140,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z7442,(R u65 Z34 65)⟩,⟨Z1038,(R Z4696 u112 112),Z1038,Z1038⟩,⟨(R u107 Z1828 107),Z5376,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z6708 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3682,(R Z7587 u64 64),(R u65 Z233 65)⟩,⟨(R u87 Z1228 87),(R Z4848 u8 8),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2006,Z5662,Z2006,Z2006⟩,⟨Z2763,(R (R Z6847 u28 28) u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z548 107),Z3885,(R Z7704 u64 64),(R u107 Z548 107)⟩,⟨Z1409,(R Z4960 u22 22),Z1409,Z1409⟩,⟨Z2204,(R Z5771 u124 124),Z2204,Z2204⟩,⟨Z2880,(R (R Z6998 u28 28) u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4332 u22 22),Z7798,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1602,Z5251,Z1602,Z1602⟩,⟨(R u109 Z2326 109),Z6118,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3121 45),(R Z7192 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3500,Z7466,(R u65 Z70 65)⟩,⟨Z1093,(R Z4744 u8 8),Z1093,Z1093⟩,⟨Z1870,(R (R Z5409 u112 112) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2617 113),Z6745,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,Z3761,(R Z7633 u28 28),Z330⟩,⟨(R u26 Z1255 26),(R (R Z4865 u8 8) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2049,(R (R Z5699 u112 112) u124 124),Z2049,Z2049⟩,⟨Z2795,Z6871,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z597 80),(R Z4012 u8 8),(R Z7739 u28 28),(R u80 Z597 80)⟩,⟨Z1468,Z5011,Z1468,Z1468⟩,⟨(R u107 Z2228 107),(R Z5797 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,(R (R Z7026 u64 64) u70 70),Z2916,Z2916⟩⟩,⟨⟨(R Z934 u90 90),Z4520,Z7837,(R Z934 u90 90)⟩,⟨Z1627,Z5269,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6348 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3226,Z7242,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z141,Z3557,(R Z7488 u64 64),Z141⟩,⟨(R Z1147 u70 70),(R Z4780 u8 8),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u45 Z1892 45),(R Z5466 u22 22),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,(R Z6792 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u80 Z388 80),Z3813,Z7656,(R u80 Z388 80)⟩,⟨(R u26 Z1315 26),(R (R Z4884 u8 8) u112 112),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2082,(R Z5722 u124 124),Z2082,Z2082⟩,⟨(R u87 Z2822 87),(R Z6911 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4054,(R Z7759 u28 28),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1510,Z5041,Z1510,Z1510⟩,⟨(R u43 Z2245 43),(R (R Z5829 u112 112) u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7094 u64 64),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z989,Z4564,Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5287 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6448 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3299,Z7280,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,(R Z7424 u28 28),(R u65 Z21 65)⟩,⟨Z1026,Z4652,Z1026,Z1026⟩,⟨Z1778,(R Z5319 u22 22),Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z6598 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z187,Z3620,(R Z7538 u64 64),Z187⟩,⟨(R u87 Z1194 87),(R (R Z4807 u8 8) u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1972,(R (R Z5499 u22 22) u112 112),Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R Z6829 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3868,(R Z7684 u64 64),(R u78 Z486 78)⟩,⟨Z1391,Z4929,Z1391,Z1391⟩,⟨Z2155,(R Z5756 u112 112),Z2155,Z2155⟩,⟨Z2867,(R Z6976 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z752 80),Z4230,Z7783,(R u80 Z752 80)⟩,⟨Z1576,(R Z5205 u124 124),Z1576,Z1576⟩,⟨(R u109 Z2313 109),Z5978,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u107 Z3045 107),(R Z7151 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,(R Z7448 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4708 u112 112),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1840,Z5384,Z1840,Z1840⟩,⟨(R u49 Z2576 49),(R Z6719 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3710,Z7601,(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1232 87),(R Z4852 u8 8),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2021,(R Z5667 u112 112),Z2021,Z2021⟩,⟨Z2773,Z6851,Z2773,Z2773⟩⟩,⟨⟨(R u107 Z557 107),(R Z3975 u8 8),(R Z7711 u64 64),(R u107 Z557 107)⟩,⟨Z1444,Z4991,Z1444,Z1444⟩,⟨(R u43 Z2213 43),Z5778,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2884,(R Z7003 u70 70),Z2884,Z2884⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4352 u22 22) u112 112),(R Z7814 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1609 87),(R Z5255 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2330 45),(R Z6230 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3150 109),Z7200,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,Z7472,(R u1 Z89 1)⟩,⟨Z1126,(R (R Z4748 u8 8) u124 124),Z1126,Z1126⟩,⟨Z1878,(R Z5444 u22 22),Z1878,Z1878⟩,⟨Z2634,Z6752,Z2634,Z2634⟩⟩,⟨⟨Z335,Z3765,(R Z7643 u28 28),Z335⟩,⟨Z1292,(R Z4870 u8 8),Z1292,Z1292⟩,⟨Z2054,Z5708,Z2054,Z2054⟩,⟨(R Z2809 u23 23),(R Z6880 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z605,(R Z4020 u8 8),(R Z7744 u28 28),Z605⟩,⟨Z1487,(R Z5016 u112 112),Z1487,Z1487⟩,⟨(R u107 Z2233 107),(R Z5807 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2930 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4534 u112 112),(R Z7842 u64 64),(R Z959 u23 23)⟩,⟨Z1652,Z5273,Z1652,Z1652⟩,⟨(R Z2456 u64 64),(R Z6400 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3236 u64 64),(R Z7250 u28 28),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3572,Z7503,(R Z162 u8 8)⟩,⟨(R u87 Z1178 87),(R Z4787 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 Z1924 109),(R (R Z5470 u22 22) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2673,Z6797,Z2673,Z2673⟩⟩,⟨⟨Z398,Z3823,Z7662,Z398⟩,⟨(R u26 Z1325 26),(R (R Z4889 u8 8) u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2091,(R Z5729 u124 124),Z2091,Z2091⟩,⟨(R u87 Z2832 87),(R Z6934 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z663 109),Z4096,(R Z7764 u28 28),(R u109 Z663 109)⟩,⟨Z1516,Z5046,Z1516,Z1516⟩,⟨(R u43 Z2249 43),(R Z5843 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7111,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z995,Z4576,Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5293 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6492 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3315 u112 112) u124 124),Z7287,(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,Z7428,(R u65 Z25 65)⟩,⟨Z1030,(R Z4664 u124 124),Z1030,Z1030⟩,⟨Z1782,Z5353,Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6628 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z191,Z3639,(R Z7560 u64 64),Z191⟩,⟨(R u87 Z1198 87),(R Z4838 u8 8),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1986,(R Z5505 u22 22),Z1986,Z1986⟩,⟨(R u113 Z2726 113),(R Z6839 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3876,(R Z7690 u28 28),(R u78 Z503 78)⟩,⟨Z1395,(R Z4934 u124 124),Z1395,Z1395⟩,⟨Z2178,Z5761,Z2178,Z2178⟩,⟨Z2871,(R (R Z6982 u28 28) u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4240,Z7787,(R u80 (R u78 Z804 78) 80)⟩,⟨Z1584,(R Z5212 u22 22),Z1584,Z1584⟩,⟨(R u109 Z2317 109),Z6008,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7164,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,(R (R Z7452 u28 28) u64 64),(R u1 Z42 1)⟩,⟨(R Z1068 u23 23),(R Z4728 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1856,(R Z5394 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R Z6725 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3722,(R Z7617 u64 64),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1237 87),(R (R Z4856 u8 8) u124 124),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2032,(R Z5675 u112 112),Z2032,Z2032⟩,⟨(R Z2782 u126 126),Z6857,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z567,(R (R Z3992 u8 8) u22 22),(R Z7729 u64 64),Z567⟩,⟨(R Z1460 u90 90),Z4998,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2218 43),(R Z5783 u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2888,(R (R Z7008 u64 64) u70 70),Z2888,Z2888⟩⟩,⟨⟨(R Z906 u22 22),Z4477,(R Z7826 u64 64),(R Z906 u22 22)⟩,⟨(R u87 Z1613 87),Z5260,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6302,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7214 u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3524,Z7476,(R u65 Z116 65)⟩,⟨Z1134,(R Z4772 u8 8),Z1134,Z1134⟩,⟨Z1882,(R (R Z5451 u22 22) u124 124),Z1882,Z1882⟩,⟨Z2646,Z6779,Z2646,Z2646⟩⟩,⟨⟨(R u87 Z343 87),Z3774,(R Z7647 u28 28),(R u87 Z343 87)⟩,⟨(R Z1301 u90 90),(R Z4875 u8 8),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,(R Z5712 u112 112),Z2061,Z2061⟩,⟨(R Z2813 u23 23),(R Z6887 u70 70),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z611,(R (R Z4032 u8 8) u112 112),(R Z7750 u28 28),Z611⟩,⟨Z1491,Z5021,Z1491,Z1491⟩,⟨(R u107 Z2237 107),Z5813,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,(R Z7052 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z968 87),(R Z4541 u124 124),(R Z7847 u64 64),(R u87 Z968 87)⟩,⟨(R u80 Z1663 80),Z5278,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6414,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3241,(R Z7255 u28 28),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3589,(R Z7511 u64 64),(R Z166 u8 8)⟩,⟨(R u87 Z1182 87),(R Z4791 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1939,(R (R Z5476 u22 22) u112 112),Z1939,Z1939⟩,⟨(R Z2678 u124 124),(R Z6808 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,Z7669,(R u1 Z414 1)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R Z4894 u8 8) u112 112),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2098,Z5737,Z2098,Z2098⟩,⟨Z2841,(R Z6941 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z703 78),Z4118,(R (R Z7768 u28 28) u64 64),(R u78 Z703 78)⟩,⟨(R u26 Z1520 26),(R Z5051 u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2270 107),(R Z5853 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,Z7116,Z2999,Z2999⟩⟩,⟨⟨Z1002,(R Z4580 u124 124),Z1002,Z1002⟩,⟨Z1743,Z5299,Z1743,Z1743⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3319,Z7398,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,Z7404,(R u1 Z4 1)⟩,⟨Z1018,Z4617,Z1018,Z1018⟩,⟨Z1756,(R Z5306 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z6561 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z177,Z3610,(R Z7523 u28 28),Z177⟩,⟨(R u87 Z1187 87),(R (R Z4796 u8 8) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1956,(R (R Z5483 u22 22) u112 112),Z1956,Z1956⟩,⟨(R u49 Z2688 49),Z6820,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,Z3859,Z7675,Z459⟩,⟨(R Z1383 u28 28),(R (R Z4902 u8 8) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5743 u112 112),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2850,(R (R Z6949 u28 28) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4211,(R Z7775 u64 64),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u78 Z1548 78),Z5197,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2300 45),(R Z5861 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3011 43),(R (R Z7136 u28 28) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3388,Z7435,(R u65 Z30 65)⟩,⟨Z1035,Z4692,Z1035,Z1035⟩,⟨(R u107 Z1818 107),(R Z5368 u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R Z6688 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R Z7577 u64 64),(R u1 Z200 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z4844 u8 8) u112 112),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R Z1994 u70 70),(R Z5658 u112 112),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u62 Z2748 62),(R Z6844 u28 28),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u43 Z531 43),Z3882,Z7697,(R u43 Z531 43)⟩,⟨Z1403,(R Z4947 u112 112),Z1403,Z1403⟩,⟨Z2201,Z5768,Z2201,Z2201⟩,⟨Z2877,(R (R Z6993 u28 28) u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4304 u124 124),(R Z7793 u64 64),(R u80 (R u78 Z817 78) 80)⟩,⟨(R Z1598 u23 23),Z5247,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u109 Z2323 109),(R Z6094 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7172 u64 64),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,(R Z7460 u64 64),(R u65 Z64 65)⟩,⟨Z1077,(R Z4741 u8 8),Z1077,Z1077⟩,⟨Z1866,(R Z5403 u112 112),Z1866,Z1866⟩,⟨(R u113 Z2613 113),(R Z6738 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3758,(R Z7629 u64 64),(R (R Z323 u8 8) u23 23)⟩,⟨Z1243,(R Z4862 u8 8),Z1243,Z1243⟩,⟨Z2046,(R Z5695 u124 124),Z2046,Z2046⟩,⟨Z2787,(R Z6868 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4007 u8 8),(R Z7736 u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5007 u112 112),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2225 43),(R Z5791 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2893,(R (R Z7021 u64 64) u70 70),Z2893,Z2893⟩⟩,⟨⟨(R Z931 u90 90),(R Z4496 u112 112),Z7833,(R Z931 u90 90)⟩,⟨(R u87 Z1618 87),(R Z5265 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6328,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7237 u64 64),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3550,Z7484,(R u65 Z128 65)⟩,⟨(R Z1144 u70 70),(R Z4777 u8 8),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1888,(R (R Z5461 u22 22) u124 124),Z1888,Z1888⟩,⟨Z2651,Z6787,Z2651,Z2651⟩⟩,⟨⟨Z385,Z3800,Z7653,Z385⟩,⟨(R u26 Z1312 26),(R (R Z4880 u8 8) u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2078,Z5718,Z2078,Z2078⟩,⟨Z2819,(R Z6902 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u45 Z634 45),(R Z4046 u8 8),(R Z7756 u28 28),(R u45 Z634 45)⟩,⟨Z1499,(R Z5033 u124 124),Z1499,Z1499⟩,⟨Z2242,(R Z5823 u112 112),Z2242,Z2242⟩,⟨(R u62 Z2958 62),Z7079,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u87 Z980 87),Z4551,(R Z7852 u64 64),(R u87 Z980 87)⟩,⟨(R u80 Z1671 80),Z5284,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2500 49),Z6438,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3261,(R Z7264 u64 64),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z7417,(R u1 Z18 1)⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨Z1772,(R Z5315 u22 22),Z1772,Z1772⟩,⟨(R u49 Z2525 49),(R (R Z6568 u28 28) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z184,Z3616,Z7532,Z184⟩,⟨(R u87 Z1191 87),(R (R Z4804 u8 8) u22 22),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1964,(R Z5495 u22 22),Z1964,Z1964⟩,⟨(R u113 Z2712 113),Z6824,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z474,Z3863,Z7679,Z474⟩,⟨Z1388,Z4926,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5749,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,(R (R Z6972 u28 28) u70 70),Z2859,Z2859⟩⟩,⟨⟨(R Z748 u16 16),Z4220,Z7779,(R Z748 u16 16)⟩,⟨Z1572,Z5202,Z1572,Z1572⟩,⟨(R u45 Z2310 45),(R Z5870 u124 124),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3041 107),Z7141,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z35,Z3436,(R Z7443 u64 64),Z35⟩,⟨Z1040,(R (R Z4698 u112 112) u124 124),Z1040,Z1040⟩,⟨(R u107 Z1830 107),(R Z5377 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R Z6710 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3684,(R Z7588 u28 28),(R u65 Z239 65)⟩,⟨(R u87 Z1229 87),(R Z4849 u8 8),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2017,Z5663,Z2017,Z2017⟩,⟨Z2764,Z6848,Z2764,Z2764⟩⟩,⟨⟨(R u107 Z551 107),(R Z3895 u8 8),Z7706,(R u107 Z551 107)⟩,⟨Z1410,(R (R Z4961 u22 22) u112 112),Z1410,Z1410⟩,⟨Z2206,Z5773,Z2206,Z2206⟩,⟨Z2881,(R (R Z6999 u28 28) u70 70),Z2881,Z2881⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4337 u22 22),(R Z7802 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1603 87),Z5252,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),Z6182,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3143 109),Z7193,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3501,(R Z7467 u64 64),(R u65 Z71 65)⟩,⟨Z1122,(R Z4745 u8 8),Z1122,Z1122⟩,⟨Z1875,Z5414,Z1875,Z1875⟩,⟨Z2626,Z6746,Z2626,Z2626⟩⟩,⟨⟨(R u87 Z332 87),Z3762,Z7636,(R u87 Z332 87)⟩,⟨(R u26 Z1258 26),(R Z4867 u8 8),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2050,(R Z5701 u112 112),Z2050,Z2050⟩,⟨Z2801,Z6872,Z2801,Z2801⟩⟩,⟨⟨Z599,(R Z4015 u8 8),(R (R Z7740 u28 28) u64 64),Z599⟩,⟨Z1471,Z5012,Z1471,Z1471⟩,⟨(R u107 Z2229 107),Z5798,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z936,Z4528,(R Z7839 u64 64),Z936⟩,⟨(R (R Z1647 u28 28) u64 64),Z5270,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6350,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3232 u64 64),Z7246,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z150,Z3564,Z7490,Z150⟩,⟨(R u87 Z1175 87),(R (R Z4781 u8 8) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u45 Z1898 45),(R Z5467 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2666,Z6794,Z2666,Z2666⟩⟩,⟨⟨Z389,Z3816,Z7657,Z389⟩,⟨(R u26 Z1316 26),(R Z4885 u8 8),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2085,Z5724,Z2085,Z2085⟩,⟨(R u87 Z2823 87),(R Z6915 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4056,(R Z7761 u28 28),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1513,(R Z5042 u112 112),Z1513,Z1513⟩,⟨(R u43 Z2246 43),(R Z5831 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7098,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z990,Z4568,Z990,Z990⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5289 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6456 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),Z7281,(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7425,(R u65 Z22 65)⟩,⟨Z1027,(R Z4653 u112 112),Z1027,Z1027⟩,⟨Z1779,(R (R Z5322 u22 22) u112 112),Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z6599 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z188,Z3632,Z7541,Z188⟩,⟨(R u87 Z1195 87),(R (R (R Z4808 u8 8) u22 22) u112 112),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1975,(R (R (R Z5500 u22 22) u112 112) u124 124),Z1975,Z1975⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3873,(R Z7686 u64 64),(R u78 Z492 78)⟩,⟨Z1392,Z4930,Z1392,Z1392⟩,⟨Z2175,Z5757,Z2175,Z2175⟩,⟨Z2868,(R Z6978 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z755 80),Z4232,Z7784,(R u80 Z755 80)⟩,⟨Z1578,Z5207,Z1578,Z1578⟩,⟨(R u109 Z2314 109),Z5984,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),Z7155,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,(R Z7449 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4712 u124 124),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1849,Z5386,Z1849,Z1849⟩,⟨(R u49 Z2577 49),(R (R Z6721 u28 28) u70 70),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3713,(R Z7604 u64 64),(R (R Z270 u8 8) u22 22)⟩,⟨(R u87 Z1233 87),(R Z4853 u8 8),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2022,Z5668,Z2022,Z2022⟩,⟨Z2776,Z6852,Z2776,Z2776⟩⟩,⟨⟨(R u107 Z558 107),(R Z3983 u8 8),Z7718,(R u107 Z558 107)⟩,⟨Z1445,Z4992,Z1445,Z1445⟩,⟨(R u43 Z2214 43),(R Z5779 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2885,(R Z7004 u70 70),Z2885,Z2885⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4356 u22 22),(R Z7817 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z5257,Z1610,Z1610⟩,⟨(R u45 Z2331 45),(R Z6232 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3151 109),(R Z7201 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R Z7473 u64 64),(R u1 Z91 1)⟩,⟨Z1128,(R Z4750 u8 8),Z1128,Z1128⟩,⟨Z1879,(R Z5445 u22 22),Z1879,Z1879⟩,⟨Z2639,(R Z6754 u28 28),Z2639,Z2639⟩⟩,⟨⟨(R u87 Z336 87),Z3767,(R Z7644 u28 28),(R u87 Z336 87)⟩,⟨Z1293,(R (R Z4871 u8 8) u112 112),Z1293,Z1293⟩,⟨Z2055,Z5709,Z2055,Z2055⟩,⟨(R Z2810 u23 23),(R Z6882 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z607,(R Z4023 u8 8),(R Z7746 u28 28),Z607⟩,⟨Z1488,Z5017,Z1488,Z1488⟩,⟨(R u107 Z2234 107),(R (R Z5808 u112 112) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z960,(R Z4535 u112 112),Z7843,Z960⟩,⟨(R u80 Z1657 80),(R Z5274 u124 124),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R Z2457 u16 16),Z6402,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3237,(R Z7251 u28 28),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3574,Z7504,(R Z163 u8 8)⟩,⟨(R u87 Z1179 87),(R Z4788 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 Z1925 109),(R Z5472 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2675 u124 124),Z6800,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u80 Z399 80),Z3825,(R Z7666 u64 64),(R u80 Z399 80)⟩,⟨(R u26 Z1326 26),(R Z4890 u8 8),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2094,Z5731,Z2094,Z2094⟩,⟨(R u87 Z2833 87),(R (R Z6936 u28 28) u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4104 u112 112),(R (R Z7765 u28 28) u64 64),(R u109 Z664 109)⟩,⟨Z1517,(R Z5047 u112 112),Z1517,Z1517⟩,⟨(R u43 Z2250 43),(R (R Z5844 u112 112) u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7112,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z996,(R Z4577 u124 124),Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5294,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6494 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R (R Z3316 u112 112) u124 124) u126 126),(R Z7289 u64 64),(R (R (R Z3316 u112 112) u124 124) u126 126),(R (R (R Z3316 u112 112) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,Z7429,(R u65 Z26 65)⟩,⟨Z1031,Z4672,Z1031,Z1031⟩,⟨Z1784,(R Z5358 u112 112),Z1784,Z1784⟩,⟨(R u113 Z2549 113),Z6637,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z192,Z3641,(R Z7563 u64 64),Z192⟩,⟨(R u87 Z1199 87),(R Z4839 u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1990,(R (R Z5507 u22 22) u124 124),Z1990,Z1990⟩,⟨Z2731,(R Z6840 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R Z509 u90 90),Z3878,(R Z7691 u28 28),(R Z509 u90 90)⟩,⟨Z1397,Z4936,Z1397,Z1397⟩,⟨Z2195,(R Z5763 u112 112),Z2195,Z2195⟩,⟨Z2872,(R Z6986 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4242 u124 124),Z7788,(R u80 (R u78 Z805 78) 80)⟩,⟨Z1585,(R Z5216 u22 22),Z1585,Z1585⟩,⟨(R u109 Z2319 109),(R Z6028 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7166 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z7453,(R u1 Z43 1)⟩,⟨(R u87 Z1070 87),(R Z4734 u8 8),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1858,(R Z5398 u112 112),Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R (R Z6730 u64 64) u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z300,Z3733,Z7618,Z300⟩,⟨Z1238,(R Z4858 u8 8),Z1238,Z1238⟩,⟨Z2038,(R Z5677 u124 124),Z2038,Z2038⟩,⟨Z2783,Z6858,Z2783,Z2783⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4002 u8 8),(R Z7732 u64 64),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z4999 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2221 43),Z5785,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2889,(R Z7011 u70 70),Z2889,Z2889⟩⟩,⟨⟨Z921,Z4479,Z7827,Z921⟩,⟨Z1614,Z5261,Z1614,Z1614⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6304,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7217 u28 28),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3525,Z7477,(R u65 Z117 65)⟩,⟨Z1136,(R Z4773 u8 8),Z1136,Z1136⟩,⟨Z1884,(R Z5453 u22 22),Z1884,Z1884⟩,⟨Z2647,Z6781,Z2647,Z2647⟩⟩,⟨⟨(R u87 Z345 87),Z3793,(R Z7648 u28 28),(R u87 Z345 87)⟩,⟨(R Z1302 u90 90),(R Z4876 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2063,Z5713,Z2063,Z2063⟩,⟨Z2815,(R Z6889 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z615,(R Z4035 u8 8),(R Z7752 u28 28),Z615⟩,⟨Z1493,(R Z5024 u112 112),Z1493,Z1493⟩,⟨(R u107 Z2238 107),(R Z5815 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z2947 62),Z7068,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4542 u124 124),(R Z7848 u64 64),(R u87 Z969 87)⟩,⟨(R u80 Z1667 80),Z5279,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u49 Z2490 49),Z6422,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3246,(R (R Z7256 u28 28) u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3591,(R Z7512 u28 28),(R Z167 u8 8)⟩,⟨(R u87 Z1183 87),(R Z4792 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1943,(R Z5477 u22 22),Z1943,Z1943⟩,⟨(R Z2679 u124 124),Z6812,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z7671,(R u65 Z434 65)⟩,⟨(R (R u26 Z1331 26) u28 28),(R (R (R Z4895 u8 8) u112 112) u124 124),(R (R u26 Z1331 26) u28 28),(R (R u26 Z1331 26) u28 28)⟩,⟨(R Z2099 u112 112),(R Z5738 u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2843,(R Z6943 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4206,Z7769,(R u80 (R u78 Z709 78) 80)⟩,⟨(R u62 Z1523 62),Z5053,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u107 Z2272 107),(R (R Z5854 u112 112) u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3002 43),(R Z7117 u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z1005,Z4589,Z1005,Z1005⟩,⟨Z1744,(R Z5300 u124 124),Z1744,Z1744⟩,⟨(R u113 Z2516 113),(R Z6530 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3320,Z7399,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3327,Z7405,(R u1 Z8 1)⟩,⟨Z1019,Z4619,Z1019,Z1019⟩,⟨Z1768,(R Z5307 u124 124),Z1768,Z1768⟩,⟨Z2522,(R Z6562 u28 28),Z2522,Z2522⟩⟩,⟨⟨Z179,Z3613,(R Z7526 u28 28),Z179⟩,⟨(R u87 Z1188 87),(R Z4798 u8 8),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1959,(R Z5484 u22 22),Z1959,Z1959⟩,⟨(R u49 Z2694 49),Z6821,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u26 Z462 26),Z3860,Z7676,(R u26 Z462 26)⟩,⟨(R Z1384 u28 28),Z4921,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5744 u112 112) u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,(R Z6950 u70 70),Z2852,Z2852⟩⟩,⟨⟨Z724,Z4212,Z7776,Z724⟩,⟨(R u78 Z1553 78),Z5198,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u45 Z2301 45),(R (R Z5863 u112 112) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3016 43),Z7138,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,Z7436,(R u65 Z31 65)⟩,⟨Z1036,(R Z4693 u112 112),Z1036,Z1036⟩,⟨(R u107 Z1819 107),(R Z5370 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),Z6694,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3677,(R Z7578 u28 28),(R u1 Z206 1)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(R Z4845 u8 8),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R Z1995 u70 70),Z5659,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u62 Z2751 62),(R Z6845 u28 28),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u107 Z542 107),Z3883,Z7701,(R u107 Z542 107)⟩,⟨Z1407,(R Z4954 u22 22),Z1407,Z1407⟩,⟨Z2202,(R Z5769 u112 112),Z2202,Z2202⟩,⟨Z2878,(R (R Z6996 u28 28) u70 70),Z2878,Z2878⟩⟩,⟨⟨(R (R u80 Z828 80) u112 112),(R Z4326 u22 22),(R Z7795 u64 64),(R (R u80 Z828 80) u112 112)⟩,⟨Z1599,Z5248,Z1599,Z1599⟩,⟨(R u109 Z2324 109),(R (R Z6098 u64 64) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),Z7190,(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3496,Z7462,(R u65 Z65 65)⟩,⟨(R u87 Z1082 87),(R Z4742 u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1867,Z5407,Z1867,Z1867⟩,⟨(R u113 Z2614 113),Z6739,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3759,(R Z7631 u64 64),(R (R Z324 u8 8) u23 23)⟩,⟨Z1246,(R (R Z4863 u8 8) u112 112),Z1246,Z1246⟩,⟨Z2047,Z5697,Z2047,Z2047⟩,⟨Z2790,Z6869,Z2790,Z2790⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4008 u8 8),(R Z7737 u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1466,Z5008,Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z5792,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u49 Z2895 49),(R Z7024 u70 70),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z932,(R Z4504 u124 124),Z7834,Z932⟩,⟨Z1621,Z5267,Z1621,Z1621⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6332,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,(R Z7238 u28 28),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3551,(R Z7485 u64 64),(R u65 Z130 65)⟩,⟨(R Z1145 u70 70),(R Z4778 u8 8),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1889,(R Z5464 u22 22),Z1889,Z1889⟩,⟨Z2660,Z6788,Z2660,Z2660⟩⟩,⟨⟨Z386,Z3810,Z7654,Z386⟩,⟨(R u26 Z1313 26),(R Z4882 u8 8),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2079,(R Z5720 u112 112),Z2079,Z2079⟩,⟨(R u87 Z2820 87),(R (R Z6907 u28 28) u70 70),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4047 u8 8),(R Z7757 u28 28),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1503,(R Z5037 u112 112),Z1503,Z1503⟩,⟨(R u43 Z2243 43),(R Z5825 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u62 (R u26 Z2959 26) 62),(R Z7081 u64 64),(R u62 (R u26 Z2959 26) 62),(R u62 (R u26 Z2959 26) 62)⟩⟩,⟨⟨(R u87 Z981 87),Z4556,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1673,Z5285,Z1673,Z1673⟩,⟨(R u49 Z2505 49),Z6442,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3262,(R Z7271 u64 64),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R Z7422 u64 64),(R u65 Z19 65)⟩,⟨Z1024,(R Z4640 u124 124),Z1024,Z1024⟩,⟨Z1774,(R Z5316 u22 22),Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z6594,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z185,Z3618,Z7534,Z185⟩,⟨(R u87 Z1192 87),(R (R Z4805 u8 8) u22 22),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1967,(R (R Z5496 u22 22) u124 124),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6827,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3864,(R Z7681 u64 64),(R u26 Z475 26)⟩,⟨Z1389,Z4927,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5751 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),(R Z6973 u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4224,(R Z7781 u64 64),(R Z749 u16 16)⟩,⟨Z1573,(R Z5203 u112 112),Z1573,Z1573⟩,⟨(R u45 Z2311 45),Z5972,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3042 107),(R Z7144 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7444 u28 28),(R u1 Z36 1)⟩,⟨Z1041,(R (R Z4700 u112 112) u124 124),Z1041,Z1041⟩,⟨Z1833,Z5378,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R Z6713 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3690,(R Z7595 u28 28),(R Z244 u70 70)⟩,⟨(R u87 Z1230 87),(R Z4850 u8 8),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2018,Z5665,Z2018,Z2018⟩,⟨Z2770,Z6849,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z554 107),(R Z3962 u124 124),Z7708,(R u107 Z554 107)⟩,⟨Z1411,(R (R Z4963 u22 22) u124 124),Z1411,Z1411⟩,⟨(R u43 Z2210 43),(R Z5774 u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2882,(R (R (R Z7000 u28 28) u64 64) u70 70),Z2882,Z2882⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4338 u22 22),(R Z7807 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1605,(R Z5253 u112 112),Z1605,Z1605⟩,⟨(R u109 Z2328 109),Z6206,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3145 109),Z7195,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3503,Z7468,(R Z87 u70 70)⟩,⟨Z1123,(R (R Z4746 u8 8) u112 112),Z1123,Z1123⟩,⟨Z1876,(R Z5416 u124 124),Z1876,Z1876⟩,⟨Z2628,(R Z6747 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z333,Z3763,Z7637,Z333⟩,⟨(R u26 Z1261 26),(R Z4868 u8 8),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2051,(R Z5702 u124 124),Z2051,Z2051⟩,⟨Z2804,(R Z6873 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u80 Z602 80),(R Z4016 u8 8),(R Z7741 u28 28),(R u80 Z602 80)⟩,⟨Z1477,Z5014,Z1477,Z1477⟩,⟨(R u107 Z2230 107),(R Z5799 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),(R Z7031 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z957 u23 23),Z4532,Z7840,(R Z957 u23 23)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5271,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6356,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3234 u64 64),(R Z7247 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z156,Z3566,(R Z7500 u64 64),Z156⟩,⟨(R u87 Z1176 87),(R Z4783 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 Z1899 45),(R (R Z5468 u22 22) u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2667,Z6795,Z2667,Z2667⟩⟩,⟨⟨(R u80 Z396 80),Z3817,(R Z7659 u64 64),(R u80 Z396 80)⟩,⟨(R u26 Z1317 26),(R (R Z4886 u8 8) u124 124),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2087,Z5725,Z2087,Z2087⟩,⟨(R u87 Z2828 87),(R (R Z6916 u64 64) u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4082,(R (R Z7762 u28 28) u64 64),(R u109 Z657 109)⟩,⟨Z1514,Z5043,Z1514,Z1514⟩,⟨(R u43 Z2247 43),Z5834,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7108 u28 28),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z992,(R Z4570 u112 112),Z992,Z992⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5291,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2509 113),Z6476,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R (R Z3313 u112 112) u124 124) u126 126),(R Z7282 u64 64),(R (R (R Z3313 u112 112) u124 124) u126 126),(R (R (R Z3313 u112 112) u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z7426,(R u65 Z23 65)⟩,⟨Z1028,(R Z4655 u112 112),Z1028,Z1028⟩,⟨Z1780,(R (R Z5324 u22 22) u124 124),Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6600 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z189,Z3633,(R Z7551 u64 64),Z189⟩,⟨(R u87 Z1196 87),(R (R (R Z4810 u8 8) u22 22) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1981,(R (R Z5502 u22 22) u112 112),Z1981,Z1981⟩,⟨(R u113 Z2720 113),Z6834,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3874,(R Z7687 u64 64),(R u78 Z496 78)⟩,⟨Z1393,(R Z4932 u112 112),Z1393,Z1393⟩,⟨Z2176,(R Z5758 u124 124),Z2176,Z2176⟩,⟨Z2869,(R Z6979 u70 70),Z2869,Z2869⟩⟩,⟨⟨(R u80 Z758 80),(R Z4234 u112 112),Z7785,(R u80 Z758 80)⟩,⟨Z1579,(R Z5210 u22 22),Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R Z5992 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3073 u64 64),(R Z7157 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,(R Z7450 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4720,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1850,Z5391,Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z6722 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3716,Z7608,(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1234 87),(R (R Z4854 u8 8) u112 112),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2025,(R Z5669 u124 124),Z2025,Z2025⟩,⟨Z2779,Z6853,Z2779,Z2779⟩⟩,⟨⟨Z559,(R Z3984 u8 8),Z7721,Z559⟩,⟨Z1447,Z4993,Z1447,Z1447⟩,⟨(R u43 Z2216 43),(R (R Z5780 u112 112) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2886,(R Z7005 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4365 u22 22),Z7820,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,Z5258,Z1611,Z1611⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6296,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3153 u126 126),(R Z7205 u28 28),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3519,Z7474,(R u1 Z100 1)⟩,⟨Z1130,(R Z4768 u8 8),Z1130,Z1130⟩,⟨Z1880,(R (R Z5449 u22 22) u112 112),Z1880,Z1880⟩,⟨Z2643,Z6758,Z2643,Z2643⟩⟩,⟨⟨(R u87 Z340 87),Z3769,(R Z7645 u28 28),(R u87 Z340 87)⟩,⟨Z1296,(R Z4872 u8 8),Z1296,Z1296⟩,⟨Z2057,Z5710,Z2057,Z2057⟩,⟨(R Z2811 u23 23),(R Z6883 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4030 u8 8) u112 112),(R (R Z7747 u28 28) u64 64),(R u80 Z608 80)⟩,⟨Z1489,(R Z5018 u124 124),Z1489,Z1489⟩,⟨(R u107 Z2235 107),(R Z5810 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),Z7041,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4536 u112 112),Z7844,(R Z962 u23 23)⟩,⟨(R u80 Z1661 80),Z5276,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6406,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3238,(R Z7253 u28 28),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3575,Z7506,(R Z164 u8 8)⟩,⟨(R u87 Z1180 87),(R Z4789 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 Z1930 109),(R Z5473 u22 22),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u124 124),Z6801,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z402 u70 70),Z3826,Z7667,(R Z402 u70 70)⟩,⟨(R u26 Z1327 26),(R (R Z4891 u8 8) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R Z2096 u112 112),(R Z5733 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2834,(R Z6939 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4110 u124 124),(R Z7766 u28 28),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1518,(R (R Z5048 u112 112) u124 124),Z1518,Z1518⟩,⟨(R u43 Z2251 43),(R Z5846 u112 112),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7113,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z999,(R Z4578 u124 124),Z999,Z999⟩,⟨Z1731,Z5297,Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z6506,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3317,(R Z7291 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,Z7432,(R u65 Z27 65)⟩,⟨Z1032,(R Z4676 u112 112),Z1032,Z1032⟩,⟨(R u43 Z1789 43),(R Z5360 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6646,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z193,Z3653,(R Z7565 u64 64),Z193⟩,⟨Z1201,(R Z4840 u8 8),Z1201,Z1201⟩,⟨(R Z1991 u70 70),Z5653,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2734,(R Z6841 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z512,Z3879,(R Z7693 u28 28),Z512⟩,⟨Z1398,(R Z4937 u22 22),Z1398,Z1398⟩,⟨Z2196,Z5764,Z2196,Z2196⟩,⟨Z2873,(R Z6990 u70 70),Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4244 u124 124),Z7789,(R u80 (R u78 Z806 78) 80)⟩,⟨Z1588,(R (R Z5217 u22 22) u112 112),Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R Z6034 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7167,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,Z7456,(R u1 Z44 1)⟩,⟨(R u87 Z1071 87),(R (R Z4736 u8 8) u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1859,Z5399,Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6733,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z315,Z3735,Z7621,Z315⟩,⟨Z1239,(R Z4859 u8 8),Z1239,Z1239⟩,⟨Z2041,Z5679,Z2041,Z2041⟩,⟨(R Z2784 u126 126),Z6860,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4003 u8 8),(R Z7733 u28 28),(R Z587 u16 16)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5001,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),(R Z5787 u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2890,(R Z7014 u70 70),Z2890,Z2890⟩⟩,⟨⟨Z922,Z4480,(R Z7829 u64 64),Z922⟩,⟨(R u87 Z1615 87),Z5262,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2360 109),(R Z6310 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7226 u64 64),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R Z7478 u64 64),(R u65 Z118 65)⟩,⟨Z1139,(R Z4774 u8 8),Z1139,Z1139⟩,⟨Z1885,(R Z5454 u22 22),Z1885,Z1885⟩,⟨Z2648,(R Z6783 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u87 Z346 87),Z3794,(R Z7649 u28 28),(R u87 Z346 87)⟩,⟨(R Z1304 u90 90),(R Z4877 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2066,(R Z5714 u124 124),Z2066,Z2066⟩,⟨Z2816,(R (R Z6891 u28 28) u70 70),Z2816,Z2816⟩⟩,⟨⟨Z618,(R (R Z4038 u8 8) u124 124),(R (R Z7753 u28 28) u64 64),Z618⟩,⟨Z1494,(R Z5026 u124 124),Z1494,Z1494⟩,⟨(R u107 Z2239 107),(R Z5818 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,Z7070,Z2949,Z2949⟩⟩,⟨⟨Z970,(R Z4543 u124 124),Z7849,Z970⟩,⟨(R u80 Z1668 80),(R Z5280 u112 112),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u49 Z2491 49),Z6426,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3252,Z7259,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z173,Z3593,Z7517,Z173⟩,⟨(R u87 Z1184 87),(R Z4793 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1949,(R (R Z5478 u22 22) u124 124),Z1949,Z1949⟩,⟨(R Z2680 u124 124),(R Z6817 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3835,(R Z7672 u64 64),(R u65 Z440 65)⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R Z4897 u8 8) u112 112),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨(R Z2100 u112 112),Z5739,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2844,(R Z6944 u70 70),Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4208,Z7771,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R Z5055 u124 124),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R u107 Z2277 107),(R Z5856 u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3005 43),(R Z7127 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z1008,(R Z4604 u112 112),Z1008,Z1008⟩,⟨Z1753,Z5302,Z1753,Z1753⟩,⟨(R u113 Z2518 113),(R Z6532 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,(R Z7401 u28 28),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3328,Z7406,(R u1 Z11 1)⟩,⟨Z1020,Z4620,Z1020,Z1020⟩,⟨Z1770,Z5309,Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R (R Z6565 u28 28) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z180,Z3614,(R Z7529 u28 28),Z180⟩,⟨(R u87 Z1189 87),(R (R Z4802 u8 8) u22 22),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1960,(R (R Z5489 u22 22) u112 112),Z1960,Z1960⟩,⟨(R u49 Z2699 49),Z6822,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z463,Z3861,(R Z7677 u64 64),Z463⟩,⟨(R Z1385 u28 28),(R Z4922 u22 22),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5746 u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2853,(R (R Z6958 u64 64) u70 70),Z2853,Z2853⟩⟩,⟨⟨(R Z746 u16 16),Z4214,Z7777,(R Z746 u16 16)⟩,⟨(R u78 Z1559 78),Z5200,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2307 45),(R Z5865 u112 112),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),Z7139,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,Z7438,(R u65 Z32 65)⟩,⟨Z1037,(R Z4695 u112 112),Z1037,Z1037⟩,⟨(R u107 Z1827 107),Z5372,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R Z6700 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z7584,(R u65 Z232 65)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R Z4846 u8 8) u124 124),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨Z1996,(R Z5660 u124 124),Z1996,Z1996⟩,⟨(R Z2757 u22 22),(R Z6846 u28 28),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u107 Z547 107),Z3884,Z7703,(R u107 Z547 107)⟩,⟨Z1408,(R Z4956 u22 22),Z1408,Z1408⟩,⟨Z2203,Z5770,Z2203,Z2203⟩,⟨Z2879,(R (R Z6997 u28 28) u70 70),Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4330 u22 22),(R Z7796 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1600 87),Z5249,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2325 109),(R (R Z6100 u64 64) u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7191,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3498,Z7463,(R u65 Z69 65)⟩,⟨(R u87 Z1083 87),(R Z4743 u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1869,(R Z5408 u112 112),Z1869,Z1869⟩,⟨(R u113 Z2616 113),Z6742,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3760,(R Z7632 u64 64),(R u87 Z329 87)⟩,⟨Z1254,(R Z4864 u8 8),Z1254,Z1254⟩,⟨Z2048,(R Z5698 u112 112),Z2048,Z2048⟩,⟨Z2793,Z6870,Z2793,Z2793⟩⟩,⟨⟨(R u80 Z592 80),(R Z4011 u8 8),(R Z7738 u28 28),(R u80 Z592 80)⟩,⟨Z1467,(R Z5009 u124 124),Z1467,Z1467⟩,⟨(R u107 Z2227 107),(R Z5793 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),(R Z7025 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z933 u90 90),Z4514,(R Z7836 u64 64),(R Z933 u90 90)⟩,⟨Z1625,Z5268,Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6346 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3222,Z7239,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z139,Z3555,Z7486,Z139⟩,⟨(R Z1146 u70 70),(R (R Z4779 u8 8) u112 112),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1890,(R Z5465 u22 22),Z1890,Z1890⟩,⟨Z2661,Z6790,Z2661,Z2661⟩⟩,⟨⟨(R u80 Z387 80),Z3811,Z7655,(R u80 Z387 80)⟩,⟨(R u26 Z1314 26),(R Z4883 u8 8),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2081,Z5721,Z2081,Z2081⟩,⟨Z2821,(R Z6910 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4048 u8 8),(R (R Z7758 u28 28) u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1509,(R Z5039 u124 124),Z1509,Z1509⟩,⟨(R u43 Z2244 43),(R Z5828 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u26 Z2962 26),Z7088,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z986,Z4560,Z986,Z986⟩,⟨Z1678,Z5286,Z1678,Z1678⟩,⟨(R u113 Z2506 113),(R Z6446 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,Z7278,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7423,(R u65 Z20 65)⟩,⟨Z1025,Z4648,Z1025,Z1025⟩,⟨Z1775,(R Z5317 u22 22),Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R Z6597 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z186,Z3619,Z7535,Z186⟩,⟨(R u87 Z1193 87),(R (R Z4806 u8 8) u22 22),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1970,(R Z5498 u22 22),Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R Z6828 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u26 Z479 26),Z3866,Z7682,(R u26 Z479 26)⟩,⟨Z1390,Z4928,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5754,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2864 u64 64),(R Z6975 u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z750,Z4228,Z7782,Z750⟩,⟨Z1575,Z5204,Z1575,Z1575⟩,⟨(R u45 Z2312 45),Z5976,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3044 107),Z7147,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R Z7447 u28 28),(R u1 Z37 1)⟩,⟨Z1042,(R Z4706 u112 112),Z1042,Z1042⟩,⟨Z1837,Z5381,Z1837,Z1837⟩,⟨Z2575,(R Z6716 u70 70),Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3708,(R (R Z7596 u28 28) u64 64),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1231 87),(R Z4851 u8 8),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2020,Z5666,Z2020,Z2020⟩,⟨Z2772,Z6850,Z2772,Z2772⟩⟩,⟨⟨(R u107 Z556 107),(R Z3974 u8 8),Z7710,(R u107 Z556 107)⟩,⟨Z1412,(R Z4965 u22 22),Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R Z5776 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2883,(R Z7002 u70 70),Z2883,Z2883⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4340 u22 22),(R Z7811 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1607 87),Z5254,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2329,Z6218,Z2329,Z2329⟩,⟨(R u109 Z3147 109),Z7196,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z88,Z3505,Z7471,Z88⟩,⟨Z1125,(R Z4747 u8 8),Z1125,Z1125⟩,⟨Z1877,(R Z5443 u22 22),Z1877,Z1877⟩,⟨Z2633,Z6750,Z2633,Z2633⟩⟩,⟨⟨(R u87 Z334 87),Z3764,(R Z7642 u64 64),(R u87 Z334 87)⟩,⟨Z1280,(R Z4869 u8 8),Z1280,Z1280⟩,⟨Z2052,(R Z5706 u124 124),Z2052,Z2052⟩,⟨Z2808,(R Z6877 u64 64),Z2808,Z2808⟩⟩,⟨⟨(R u80 Z603 80),(R Z4019 u8 8),(R Z7743 u28 28),(R u80 Z603 80)⟩,⟨Z1480,Z5015,Z1480,Z1480⟩,⟨(R u107 Z2232 107),(R Z5802 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4533 u112 112),(R Z7841 u64 64),(R Z958 u23 23)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5272 u112 112),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6384,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7248 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3569,(R Z7502 u28 28),Z161⟩,⟨(R u87 Z1177 87),(R (R Z4784 u8 8) u22 22),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 Z1918 109),(R Z5469 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,(R Z6796 u28 28),Z2670,Z2670⟩⟩,⟨⟨(R u80 Z397 80),Z3818,Z7660,(R u80 Z397 80)⟩,⟨(R u26 Z1324 26),(R Z4888 u8 8),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2088,(R Z5727 u112 112),Z2088,Z2088⟩,⟨(R u87 Z2831 87),(R Z6932 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 Z660 109),Z4084,(R Z7763 u28 28),(R u109 Z660 109)⟩,⟨Z1515,(R Z5044 u124 124),Z1515,Z1515⟩,⟨(R u43 Z2248 43),(R Z5836 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7109,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z993,(R Z4572 u112 112),Z993,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5292,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6490 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7286 u64 64),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,Z7427,(R u65 Z24 65)⟩,⟨Z1029,(R Z4656 u112 112),Z1029,Z1029⟩,⟨Z1781,(R Z5326 u22 22),Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6626 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z190,Z3635,Z7552,Z190⟩,⟨(R u87 Z1197 87),(R (R Z4812 u8 8) u22 22),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1983,(R (R Z5503 u22 22) u124 124),Z1983,Z1983⟩,⟨(R u113 Z2725 113),(R Z6838 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3875,(R Z7688 u28 28),(R u78 Z498 78)⟩,⟨Z1394,Z4933,Z1394,Z1394⟩,⟨Z2177,Z5760,Z2177,Z2177⟩,⟨Z2870,(R (R Z6981 u64 64) u70 70),Z2870,Z2870⟩⟩,⟨⟨Z776,(R Z4236 u112 112),(R Z7786 u64 64),Z776⟩,⟨Z1582,(R Z5211 u22 22),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z6006,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7161,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,(R Z7451 u28 28),(R u1 Z41 1)⟩,⟨(R Z1067 u22 22),(R Z4726 u124 124),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1853,(R Z5392 u112 112),Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R Z6724 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3719,(R Z7611 u64 64),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1236 87),(R Z4855 u8 8),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2029,Z5671,Z2029,Z2029⟩,⟨(R Z2781 u126 126),(R Z6855 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z565,(R Z3988 u8 8),(R Z7722 u64 64),Z565⟩,⟨Z1456,(R Z4997 u112 112),Z1456,Z1456⟩,⟨(R u43 Z2217 43),(R Z5782 u112 112),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2887,(R Z7006 u70 70),Z2887,Z2887⟩⟩,⟨⟨Z883,(R Z4367 u22 22),(R Z7822 u64 64),Z883⟩,⟨(R u87 Z1612 87),Z5259,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2334 45),Z6298,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 Z3176 62),Z7210,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3521,Z7475,(R u65 Z115 65)⟩,⟨Z1132,(R (R Z4769 u8 8) u22 22),Z1132,Z1132⟩,⟨Z1881,(R Z5450 u22 22),Z1881,Z1881⟩,⟨Z2645,(R Z6763 u64 64),Z2645,Z2645⟩⟩,⟨⟨(R u87 Z342 87),Z3773,(R Z7646 u28 28),(R u87 Z342 87)⟩,⟨Z1299,(R (R Z4873 u8 8) u124 124),Z1299,Z1299⟩,⟨Z2060,Z5711,Z2060,Z2060⟩,⟨(R Z2812 u23 23),(R Z6886 u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4031 u8 8) u112 112),(R Z7749 u28 28),(R u80 Z610 80)⟩,⟨Z1490,Z5020,Z1490,Z1490⟩,⟨(R u107 Z2236 107),(R Z5811 u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R Z7043 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u87 Z967 87),Z4540,(R Z7845 u64 64),(R u87 Z967 87)⟩,⟨Z1662,Z5277,Z1662,Z1662⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6410 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3239,(R Z7254 u28 28),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z165,Z3578,Z7507,Z165⟩,⟨(R u87 Z1181 87),(R Z4790 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1931 109),(R Z5474 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,(R Z6805 u64 64),Z2677,Z2677⟩⟩,⟨⟨Z406,Z3828,Z7668,Z406⟩,⟨(R (R u26 Z1329 26) u28 28),(R Z4893 u8 8),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R Z2097 u112 112),Z5734,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2840,(R Z6940 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z4112 u124 124),(R (R Z7767 u28 28) u64 64),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1519,(R Z5050 u112 112),Z1519,Z1519⟩,⟨(R u43 Z2252 43),Z5849,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7114,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1001,(R Z4579 u124 124),Z1001,Z1001⟩,⟨Z1742,(R Z5298 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2514 113),Z6510,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3318,(R Z7292 u64 64),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,(R Z7433 u64 64),(R u65 Z28 65)⟩,⟨Z1033,Z4680,Z1033,Z1033⟩,⟨(R u43 Z1801 43),Z5363,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2551 113),Z6666,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z3654,(R Z7566 u64 64),Z194⟩,⟨Z1219,(R Z4841 u8 8),Z1219,Z1219⟩,⟨(R Z1992 u70 70),Z5654,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u62 Z2736 62),(R Z6842 u28 28),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u43 Z519 43),Z3880,(R Z7695 u28 28),(R u43 Z519 43)⟩,⟨Z1400,Z4941,Z1400,Z1400⟩,⟨Z2197,(R Z5765 u124 124),Z2197,Z2197⟩,⟨Z2874,(R (R Z6991 u64 64) u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4250,(R Z7790 u64 64),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1591,(R (R Z5219 u22 22) u124 124),Z1591,Z1591⟩,⟨(R u109 Z2321 109),(R Z6050 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,(R Z7169 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,Z7457,(R u1 Z45 1)⟩,⟨(R u87 Z1072 87),(R Z4739 u8 8),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1861,(R Z5400 u124 124),Z1861,Z1861⟩,⟨(R u113 Z2605 113),Z6734,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z318,Z3739,(R Z7622 u64 64),Z318⟩,⟨Z1240,(R Z4860 u8 8),Z1240,Z1240⟩,⟨Z2043,(R Z5682 u112 112),Z2043,Z2043⟩,⟨(R Z2785 u126 126),(R Z6862 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4005 u8 8),(R Z7734 u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5002,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2223 43),Z5789,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2891,(R (R Z7015 u64 64) u70 70),Z2891,Z2891⟩⟩,⟨⟨Z925,Z4492,(R Z7831 u64 64),Z925⟩,⟨(R u87 Z1616 87),(R Z5263 u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6312 u28 28),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7228 u28 28),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,(R Z7482 u64 64),(R u65 Z126 65)⟩,⟨(R Z1142 u70 70),(R Z4775 u8 8),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1886,(R (R Z5459 u22 22) u112 112),Z1886,Z1886⟩,⟨Z2649,Z6784,Z2649,Z2649⟩⟩,⟨⟨Z348,Z3795,(R Z7650 u28 28),Z348⟩,⟨(R Z1305 u90 90),(R (R Z4878 u8 8) u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2072 u8 8),Z5716,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u87 Z2817 87),(R Z6892 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4039 u8 8) u124 124),(R Z7754 u28 28),(R u45 Z631 45)⟩,⟨Z1497,Z5028,Z1497,Z1497⟩,⟨(R u107 Z2240 107),Z5819,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7075,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z972,(R Z4544 u124 124),(R Z7850 u64 64),Z972⟩,⟨Z1669,Z5281,Z1669,Z1669⟩,⟨(R u49 Z2495 49),Z6430,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3258,Z7261,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z174,Z3596,(R Z7521 u64 64),Z174⟩,⟨(R u87 Z1185 87),(R (R Z4794 u8 8) u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1950,(R Z5480 u22 22),Z1950,Z1950⟩,⟨Z2681,Z6818,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z3854,Z7673,(R u65 Z446 65)⟩,⟨Z1360,(R (R Z4898 u8 8) u124 124),Z1360,Z1360⟩,⟨(R Z2101 u112 112),(R Z5740 u124 124),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2846,(R (R Z6945 u64 64) u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4209,Z7772,(R u80 (R u78 Z713 78) 80)⟩,⟨(R u62 (R u26 Z1532 26) 62),(R Z5193 u22 22),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5857 u124 124),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u43 Z3007 43),(R Z7128 u28 28),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z1016,Z4608,Z1016,Z1016⟩,⟨Z1754,(R Z5303 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R Z6540 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3322,Z7402,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38856 ok38856)
