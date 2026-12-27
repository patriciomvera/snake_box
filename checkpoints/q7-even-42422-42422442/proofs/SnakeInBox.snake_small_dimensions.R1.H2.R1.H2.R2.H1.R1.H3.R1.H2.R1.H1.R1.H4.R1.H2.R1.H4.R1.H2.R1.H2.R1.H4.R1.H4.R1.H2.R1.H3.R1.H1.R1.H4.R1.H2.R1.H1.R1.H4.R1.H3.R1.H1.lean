import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s31083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473749) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 116559775957036) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 6936714436824497684488) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 1071950177184907306) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7379454317793297612932) (lf 918828892922937388) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102816619585683) (lf 8265042170506912530496) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192781) (lf 846766893925957644) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 1153052358436831282) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12282175639) (lf 837753101896597528) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393259) (lf 9371954909019137376334) (lf 138001394393259) (lf 138001394393259)) (node (lf 1630359) (lf 1153011674090078222) (lf 1630359) (lf 1630359)) (lf 8523800631)) (node (node (lf 1351717) (lf 8265060166213724373022) (lf 1351717) (lf 1351717)) (node (lf 17248559293) (lf 950357389318963242) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401457348688) (lf 765702099828031524) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293453))) (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 9371810780636921724982) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 882780298319101960) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110232232) (lf 1153035865225297962) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 7852154917) (lf 9371873836529263165504) (lf 7852154917) (lf 7852154917)) (node (lf 132506252353737) (lf 936842186350477324) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 1153049060572987452) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 8855355973274968883224) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 16107143280) (lf 8389107771) (lf 8389107771)) (node (lf 1008925627771322520) (lf 738671705970737172) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1144052310303654074)) (node (node (lf 12282306727) (lf 139648580960286) (lf 12282306727) (lf 12282306727)) (node (lf 125907571875973) (lf 134154579509296) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 140748494602276) (lf 1925351) (lf 1925351)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 7527136375461634375738) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472298815684) (lf 8560145008904202862600) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9224444023324234301610) (lf 1071960072789655600) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435940873) (lf 116561319788628) (lf 5435940873) (lf 5435940873)) (node (lf 105015642841255) (lf 8265060189303468556360) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762089264516544363790356) (lf 846774590507466764) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363565) (lf 1153051260133146692) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1548437) (lf 7084306415907579953182) (lf 1548437) (lf 1548437)) (node (lf 35738356211743) (lf 122606955347980) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 801722100888240148) (lf 1728715) (lf 1728715)) (lf 141304358985919)) (node (node (lf 3288670247) (lf 9371810772940340330536) (lf 3288670247) (lf 3288670247)) (node (lf 13893165191) (lf 1098994320709419076) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 1153025969217847332) (lf 7315693605) (lf 7315693605)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 130854635782310) (lf 8855364999165921312826) (lf 130854635782310) (lf 130854635782310)) (node (lf 8781650092566125297806) (lf 738671705165299724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080994218402152652) (lf 140753058463792) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10268876947) (lf 86871619387416) (lf 10268876947) (lf 10268876947)) (node (lf 532505) (lf 927853681746493516) (lf 532505) (lf 532505)) (node (lf 778263) (lf 140750239547404) (lf 778263) (lf 778263)) (lf 16846332147)) (node (node (lf 1581215) (lf 8855274911780210950174) (lf 1581215) (lf 1581215)) (node (lf 140200551866551) (lf 140752454844436) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843421) (lf 9002857866071852417044) (lf 1843421) (lf 1843421)) (lf 141304291655872)) (node (node (lf 92919941079177) (lf 102266124582956) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455614601) (lf 1062924286097981448) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 8560136018197622521894) (lf 7047274535) (lf 7047274535)) (lf 3293509)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772115115) (lf 11543740460) (lf 15772115115) (lf 15772115115)) (node (lf 15772262603) (lf 1153011673687425032) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960214593576) (lf 9002812842170206535722) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 2885787659) (lf 13087637548) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322978) (lf 9371846814931498893376) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510223433) (lf 1062939679260966924) (lf 6510223433) (lf 6510223433)) (node (lf 16175194343) (lf 7674728343549600366652) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282224791) (lf 7822284261949826400280) (lf 12282224791) (lf 12282224791)) (node (lf 138001260109995) (lf 139651802185806) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288981) (lf 1153019370671587342) (lf 6510288981) (lf 6510288981)) (lf 17114783927)) (node (node (lf 125905692598437) (lf 8265069173412979130398) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 1044951123436044330) (lf 1614019) (lf 1614019)) (node (lf 17248821465) (lf 8707628904894762926116) (lf 17248821465) (lf 17248821465)) (lf 3178773))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 8265060179407863906358) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939109294114897932) (lf 140746615554056) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 846774590507466800) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789794823) (lf 1080973874818842696) (lf 43432789794823) (lf 43432789794823)) (node (lf 958525) (lf 9371900858127027437632) (lf 958525) (lf 958525)) (node (lf 1080987069898670280) (lf 1098971775351734284) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913489) (lf 1153052359107919932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302683) (lf 113259898847256) (lf 1302683) (lf 1302683)) (node (lf 68723839311917) (lf 1004392885984198664) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007691) (lf 7231862348601457147924) (lf 1007691) (lf 1007691)) (lf 14020088513050675216444)) (node (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 1062965522482430002) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 8707664933691781955620) (lf 1925315) (lf 1925315)) (lf 3211559))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 129754989961380) (lf 8855301948771138011194) (lf 129754989961380) (lf 129754989961380)) (node (lf 100948774286038799349235726) (lf 8560226073697495678984) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930637) (lf 140750239547440) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5436219405) (lf 16107724912) (lf 5436219405) (lf 5436219405)) (node (lf 855784546461073558) (lf 8855365006862502707272) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 134705007206549) (lf 1098976173398310924) (lf 134705007206549) (lf 134705007206549)) (node (lf 141303419363537) (lf 1153049061915164752) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 120958896783508) (lf 92369580261406) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216705591) (lf 116011093688332) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 1044916484390125588) (lf 1663131) (lf 1663131)) (lf 140204578824383)) (node (node (lf 7046766631) (lf 918826691282436136) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 140753327874156) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 9002947946860493013028) (lf 15906709733) (lf 15906709733)) (lf 3522875))) (node (node (node (lf 2751668233) (lf 13087473688) (lf 2751668233) (lf 2751668233)) (node (lf 35737416605737) (lf 123157785346106) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 801722100888010764) (lf 44535523156041) (lf 44535523156041)) (node (lf 1067481769849749676) (lf 140753461166128) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295441557) (lf 9371702677753190219800) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399019) (lf 123158993305676) (lf 34638710399019) (lf 34638710399019)) (node (lf 103367511432038938879508502) (lf 1044949469739221004) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846315699)) (node (node (lf 1843353) (lf 7527136360068471586846) (lf 1843353) (lf 1843353)) (node (lf 12819292319) (lf 116009482977316) (lf 12819292319) (lf 12819292319)) (node (lf 794719) (lf 8707800032884510294036) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 92919873962120) (lf 8265042159511796252716) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912455598217) (lf 639585917098639368) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 1153029267886997542) (lf 15638257863) (lf 15638257863)) (lf 3457353)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 33538393350187) (lf 102266795671606) (lf 33538393350187) (lf 33538393350187)) (node (lf 8634004080183119200394) (lf 8560036922513145774088) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 7674692304856976687146) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 100066497888310) (lf 13624270987) (lf 13624270987)) (node (lf 499763) (lf 112163071557696) (lf 499763) (lf 499763)) (node (lf 123709085573325) (lf 801731996492808204) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 1153029269363392572) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1677893641) (lf 864774699660869656) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150619963546) (lf 14228095060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288921) (lf 7674701296663068655630) (lf 6510288921) (lf 6510288921)) (lf 8523849851)) (node (node (lf 8412490009117514285188) (lf 954849990743326750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 122607492284464) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 846766893926055972) (lf 876645) (lf 876645)) (lf 3522841))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723173) (lf 116560447045686) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306155323589) (lf 7231970428395444469768) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 1062947375842476080) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671480967) (lf 1080976073842098252) (lf 10671480967) (lf 10671480967)) (node (lf 4093943829) (lf 9371954901322555981888) (lf 4093943829) (lf 4093943829)) (node (lf 679955) (lf 104457765781516) (lf 679955) (lf 679955)) (node (lf 62129722695729) (lf 8560226103384309628990) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579283) (lf 123155503644696) (lf 10671579283) (lf 10671579283)) (node (lf 12953559227) (lf 950373879711924232) (lf 12953559227) (lf 12953559227)) (node (lf 1827037) (lf 1153011674492731412) (lf 1827037) (lf 1827037)) (lf 2089087)) (node (node (lf 15503515783) (lf 7379562412976084877352) (lf 15503515783) (lf 15503515783)) (node (lf 1630279) (lf 140752455090226) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 7231970443788607258660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 12819193999) (lf 109963645616186) (lf 12819193999) (lf 12819193999)) (node (lf 131405666967755) (lf 1153035862943596552) (lf 131405666967755) (lf 131405666967755)) (node (lf 110016382146554406048989228) (lf 140750642249776) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1543675923) (lf 17046986878) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220062870) (lf 8855446071655795523656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9003002018649834406036) (lf 936852081955274764) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314385) (lf 1153055658985029712) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960982613777399822) (lf 6863008537417445982238) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405495) (lf 17181597708) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321749) (lf 6936777493816350752788) (lf 6510321749) (lf 6510321749)) (lf 9445881521099197104318)) (node (node (lf 57727649128485) (lf 8855446054063609479208) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 639585914816921608) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 1153051257985663012) (lf 16443613413) (lf 16443613413)) (lf 3375425))) (node (node (node (lf 110511187370119) (lf 10603487262) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583703085) (lf 1080966173472718906) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412361) (lf 1044916484389896204) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856897103) (lf 9002857882564526833714) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 13691224140) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023641) (lf 1062977062656868364) (lf 2023641) (lf 2023641)) (lf 8389566549)) (node (node (lf 303139) (lf 8855301933377975222302) (lf 303139) (lf 303139)) (node (lf 9371810785588751548574) (lf 1004406082002976804) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1843423) (lf 9003074038853966594068) (lf 1843423) (lf 1843423)) (lf 3252619)) (node (node (lf 127554691580040) (lf 8855355984270085161004) (lf 127554691580040) (lf 127554691580040)) (node (lf 119311039013001) (lf 7674485120582419595272) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 1153051258119880742) (lf 16040911015) (lf 16040911015)) (lf 3539277)))) (node (node (node (node (lf 1335431) (lf 3490145) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 7600923349557583544374) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 7674611221371986198536) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992019110461640) (lf 9002857878166480322602) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5167489035) (lf 13087752250) (lf 5167489035) (lf 5167489035)) (node (lf 4094058533) (lf 8265069192104676802624) (lf 4094058533) (lf 4094058533)) (node (lf 132506252353743) (lf 801734195516096524) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114718439) (lf 9002947960054632546364) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268876937) (lf 109961363914776) (lf 10268876937) (lf 10268876937)) (node (lf 4362575931) (lf 1080987064193646688) (lf 4362575931) (lf 4362575931)) (node (lf 14564368537) (lf 1153049057485979662) (lf 14564368537) (lf 14564368537)) (lf 17114816747)) (node (node (lf 10846928731713944436742) (lf 131951999451166) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747322053) (lf 116012436029488) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1044925280483147812) (lf 1925349) (lf 1925349)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 131953610063926) (lf 130303739125925) (lf 130303739125925)) (node (lf 990906280989769924) (lf 8781496930589865377800) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040943819) (lf 882808885621522480) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739465) (lf 13825761358) (lf 1006739465) (lf 1006739465)) (node (lf 1499191) (lf 12885917760) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 129749620228108) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510795824) (lf 1153052359242137662) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550627467) (lf 9372026936926361485336) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 116008409006092) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 6936741465019331723284) (lf 1810587) (lf 1810587)) (lf 14093884494345342271550)) (node (node (lf 26940786663461) (lf 8265006128515753967656) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 140750105600060) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 8781496945983028166692) (lf 7047258181) (lf 7047258181)) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 16040583335) (lf 112162668904506) (lf 16040583335) (lf 16040583335)) (node (lf 131405666967695) (lf 846754799297871884) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823949) (lf 1098992666072973360) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7748434236364146507923) (lf 6346391613663047041048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 450585) (lf 139651399532616) (lf 450585) (lf 450585)) (node (lf 974937) (lf 1098981670956531724) (lf 974937) (lf 974937)) (node (lf 1153054011731804368) (lf 1153055660595642472) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12819095703) (lf 819742001921966110) (lf 12819095703) (lf 12819095703)) (node (lf 140200686117047) (lf 950352989795991572) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 9002812830075578630164) (lf 8389369941) (lf 8389369941)) (lf 141304358904001)) (node (node (lf 3288670217) (lf 139649252048936) (lf 3288670217) (lf 3288670217)) (node (lf 99135754527527676485861384) (lf 801715503818178568) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 936839987327270950) (lf 16443547813) (lf 16443547813)) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 89620801880094) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124835161333661736) (lf 1144016568390221882) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7583965263) (lf 747687700647411724) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143666995278) (lf 1153035865762168882) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3691241495) (lf 100065759117336) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648939) (lf 116562057658446) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728663) (lf 140753461166092) (lf 1728663) (lf 1728663)) (lf 134706416615636)) (node (node (lf 1351843) (lf 7527172388865490616350) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 140752454975524) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 6936723459416915230756) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 10994736881380184383522) (lf 8855364991469339918380) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560226109437932765320) (lf 9002677715489687502856) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 882798990016774186) (lf 1908841) (lf 1908841)) (lf 3457359))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 8855446056262632734764) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 7674584199774221926408) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040680) (lf 1098971775351783466) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 900812294652502150) (lf 918841537910636588) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 133603213631667) (lf 8855337980866691924032) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223437) (lf 882795691481792524) (lf 6510223437) (lf 6510223437)) (node (lf 16175194347) (lf 1153055656971763762) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671546515) (lf 7379562404179991855128) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 131955220676686) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 846754799298150414) (lf 2023575) (lf 2023575)) (lf 17114783987)) (node (node (lf 3020234789) (lf 8855355976573503766558) (lf 3020234789) (lf 3020234789)) (node (lf 140750441922748) (lf 950362886877184042) (lf 140750441922748) (lf 140750441922748)) (node (lf 1585320401457315920) (lf 6567806592340562624548) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326221))) (node (node (node (lf 1335443) (lf 3178857) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 7527172402059630149686) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939109294114947140) (lf 936823494652854280) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992018976014504) (lf 9003074050948594499626) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2080497671) (lf 12885450816) (lf 2080497671) (lf 2080497671)) (node (lf 7852154901) (lf 8855392024062220468288) (lf 7852154901) (lf 7852154901)) (node (lf 1008921229322191048) (lf 1044928579017981964) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856946281) (lf 8781713131959281877052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080595987) (lf 112160387203096) (lf 2080595987) (lf 2080595987)) (node (lf 68723570860077) (lf 139654083887216) (lf 68723570860077) (lf 68723570860077)) (node (lf 761931) (lf 6567779561946705330196) (lf 761931) (lf 761931)) (lf 68727329366077)) (node (node (lf 11342766215) (lf 7527046293573482151976) (lf 11342766215) (lf 11342766215)) (node (lf 125908377247941) (lf 17181597744) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 6936777502612443775012) (lf 1990887) (lf 1990887)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 129753983303844) (lf 7600923351756606799930) (lf 129753983303844) (lf 129753983303844)) (node (lf 1695823) (lf 1153025967338799112) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1098981670956531760) (lf 1941613) (lf 1941613))) (node (node (lf 5436219407) (lf 1144030864524427348) (lf 5436219407) (lf 5436219407)) (node (lf 105015642841239) (lf 8855355999663247949896) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 882803388063301644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 1153055658179723332) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1810581) (lf 7379454321087469649950) (lf 1810581) (lf 1810581)) (node (lf 69823350956087) (lf 14160363532) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 846758097833033748) (lf 2056403) (lf 2056403)) (lf 141304358953151)) (node (node (lf 26940786663433) (lf 109962437656616) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777927) (lf 140752455336016) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 1153029267752779812) (lf 7852564549) (lf 7852564549)) (lf 3359035))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130853293572238) (lf 113262180548666) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092566125265038) (lf 747678904554258444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152620) (lf 1071986461069115440) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 117108257235091) (lf 9371657641756916432920) (lf 117108257235091) (lf 117108257235091)) (node (lf 335897) (lf 9371873843126332932172) (lf 335897) (lf 335897)) (node (lf 974919) (lf 936856480001851404) (lf 974919) (lf 974919)) (lf 16443662515)) (node (node (lf 1843359) (lf 102265185058846) (lf 1843359) (lf 1843359)) (node (lf 12819325087) (lf 1004393987374891044) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1153024868632461332) (lf 14832804045) (lf 14832804045)) (lf 1157564758318907584)) (node (node (lf 128104447402149) (lf 105564659515436) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 140746615259144) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 8707709970787567370278) (lf 7449927719) (lf 7449927719)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 8633913990596238000266) (lf 139649520484396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13758980235) (lf 747672308155727880) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 1153019372550635562) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2885804043) (lf 107213927448620) (lf 2885804043) (lf 2885804043)) (node (lf 1089971177395601554) (lf 7600977398250670227520) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7583965257) (lf 1098968476816801804) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 8560172059089269456956) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282159239) (lf 8265006119719660945432) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 123159530176596) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973385289) (lf 7674692289463813898254) (lf 5973385289) (lf 5973385289)) (lf 16577781943)) (node (node (lf 125905424130181) (lf 8855364983772758523934) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 1062965521945559082) (lf 1630403) (lf 1630403)) (node (lf 17248821457) (lf 9002776810074652622884) (lf 17248821457) (lf 17248821457)) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 59927477755949) (lf 112162400469046) (lf 59927477755949) (lf 59927477755949)) (node (lf 114912724082885) (lf 7674647250169005228040) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255299691) (lf 882803388063301680) (lf 8255299691) (lf 8255299691))) (node (node (lf 10671480971) (lf 13423108168) (lf 10671480971) (lf 10671480971)) (node (lf 303125) (lf 8855446067257749012544) (lf 303125) (lf 303125)) (node (lf 1080987069898653896) (lf 140748897206284) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913457) (lf 1153055657642852412) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269907) (lf 927825094444171288) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1004393985495842824) (lf 8389107757) (lf 8389107757)) (node (lf 614427) (lf 7674584206371291693076) (lf 614427) (lf 614427)) (lf 14020088513050138345532)) (node (node (lf 127004935774343) (lf 7084387486198430908456) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412634141899923931268) (lf 1062972119552196658) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 9002812838871671652388) (lf 1925283) (lf 1925283)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 12819194023) (lf 105565599039546) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465358) (lf 8707800026287440527368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 936856480001851440) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5436219401) (lf 131954482577520) (lf 5436219401) (lf 5436219401)) (node (lf 1107989974220161190) (lf 113263120072776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704470204565) (lf 140749434142732) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347177) (lf 8781713142954398154832) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302559) (lf 756691607138664478) (lf 1302559) (lf 1302559)) (node (lf 69823216705567) (lf 122608163454988) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 1062930883168043028) (lf 2056347) (lf 2056347)) (lf 140204310388927)) (node (node (lf 57727112241161) (lf 8265069178910537269288) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 140753462091886) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 1153035864822644772) (lf 16443580645) (lf 16443580645)) (lf 3195197))) (node (node (node (lf 4899151881) (lf 89620399226904) (lf 4899151881) (lf 4899151881)) (node (lf 3288703017) (lf 1008908579434659898) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412365) (lf 846758097832804364) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994217999302828) (lf 140753863868464) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108257235077) (lf 7600833261072361553944) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064487979) (lf 1008918475039309900) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777875) (lf 1062963868517138444) (lf 1777875) (lf 1777875)) (lf 9224480056519836713138)) (node (node (lf 1843393) (lf 7600923336363444011038) (lf 1843393) (lf 1843393)) (node (lf 17114325175) (lf 122606552743972) (lf 17114325175) (lf 17114325175)) (node (lf 778319) (lf 9002947938064399990804) (lf 778319) (lf 778319)) (lf 3187075)) (node (node (lf 127554691580068) (lf 109962706092076) (lf 127554691580068) (lf 127554691580068)) (node (lf 128107668906181) (lf 6567680476157833232392) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 8560226090190170095654) (lf 15638257831) (lf 15638257831)) (lf 3375437)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 837769594571014198) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1153012773199069192) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 8560136020396645777450) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476885643) (lf 12482723875) (lf 11476885643) (lf 11476885643)) (node (lf 417829) (lf 918839885421969472) (lf 417829) (lf 417829)) (node (lf 132505178595533) (lf 846767993437601804) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114718443) (lf 8560226102284798001212) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573011789929414664) (lf 9371810764144247308312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224218816401005428890) (lf 139652204838996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973286937) (lf 1153025967741452302) (lf 5973286937) (lf 5973286937)) (lf 8389615675)) (node (node (lf 1026913085091496068) (lf 8855446048566051340318) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 116011093688368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 855774093315014692) (lf 876647) (lf 876647)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3309933) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 954863184882860086) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960662733) (lf 7674692286165279014920) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 1098976173398310960) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892706439) (lf 13691805772) (lf 13892706439) (lf 13892706439)) (node (lf 7852236837) (lf 131954281152576) (lf 7852236837) (lf 7852236837)) (node (lf 1745107) (lf 107756703318028) (lf 1745107) (lf 1745107)) (node (lf 62129722499121) (lf 1153035866567475262) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671579275) (lf 1008889887736987672) (lf 10671579275) (lf 10671579275)) (node (lf 12685107373) (lf 1004417075240370184) (lf 12685107373) (lf 12685107373)) (node (lf 1810643) (lf 747678905225494548) (lf 1810643) (lf 1810643)) (lf 14093884496544902529118)) (node (node (lf 127005875298439) (lf 7527136365566029725736) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302198343) (lf 1062965523153518652) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 7674692301558441803812) (lf 1876069) (lf 1876069)) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 16040583339) (lf 7600977394952135344186) (lf 16040583339) (lf 16040583339)) (node (lf 114912858300559) (lf 1153051256106614792) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057873101) (lf 1044949469739221040) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 123158724870216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 1044938474622779404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153054011731837160) (lf 8781713156148537688168) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10551960982613777367054) (lf 7084369466302363254814) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575611) (lf 17181696012) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 7010564470111323176980) (lf 6510321741) (lf 6510321741)) (lf 9445881518900173848766)) (node (node (lf 2751766537) (lf 123156577386536) (lf 2751766537) (lf 2751766537)) (node (lf 99135164195684672269221896) (lf 666607512983797768) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1153055656032239652) (lf 15906676933) (lf 15906676933)) (lf 3408193))) (node (node (node (lf 110512261111943) (lf 10940039198) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477609) (lf 9372026955618059157562) (lf 4362477609) (lf 4362477609)) (node (lf 5436465225) (lf 1062930883167813644) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574799) (lf 1153024870645727282) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 2080579607) (lf 9371720692151699734552) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124558541550600218) (lf 139651667968076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777815) (lf 140753058463756) (lf 1777815) (lf 1777815)) (lf 134706416615636)) (node (node (lf 319523) (lf 105563719991326) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 1044957720103157796) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 1153051256911921172) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 127554691563656) (lf 112161729380396) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107132035209) (lf 1152999579059339272) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 801734195516145706) (lf 16577781927) (lf 16577781927)) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 8265006136212335362102) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 1153014972222357512) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461608) (lf 1153024870108856362) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5167489029) (lf 927847087293972544) (lf 5167489029) (lf 5167489029)) (node (lf 4094058517) (lf 8855365002464456196160) (lf 4094058517) (lf 4094058517)) (node (lf 123709085556937) (lf 846770192460890124) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911055) (lf 1153035866433257532) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563877013) (lf 9371846792941266337816) (lf 14563877013) (lf 14563877013)) (node (lf 35738222026797) (lf 9372026976508780085344) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272265) (lf 1153051256509267982) (lf 15101272265) (lf 15101272265)) (lf 17114816699)) (node (node (lf 10847144912192706764834) (lf 1080950780309930014) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125907840344261) (lf 122609505796144) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1062939679261065252) (lf 1990885) (lf 1990885)) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 130304812884139) (lf 12214829110) (lf 130304812884139) (lf 130304812884139)) (node (lf 1062963875027697860) (lf 1153024867827154952) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943787) (lf 936852081955274800) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288457229) (lf 13826023502) (lf 3288457229) (lf 3288457229)) (node (lf 3691405351) (lf 139650862661696) (lf 3691405351) (lf 3691405351)) (node (lf 1744981) (lf 130849266073612) (lf 1744981) (lf 1744981)) (node (lf 13577312605488242360368) (lf 1153055657777070142) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1269909) (lf 10201563160) (lf 1269909) (lf 1269909)) (node (lf 35738356244535) (lf 116009482878988) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827019) (lf 8707628896098669903892) (lf 1827019) (lf 1827019)) (lf 115457101795695841518534718)) (node (node (lf 2751782949) (lf 8855301938875533361192) (lf 2751782949) (lf 2751782949)) (node (lf 15503794375) (lf 140752455172156) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 9002857874867945439268) (lf 7047258149) (lf 7047258149)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 16040386703) (lf 918836586887086138) (lf 16040386703) (lf 16040386703)) (node (lf 131405532717199) (lf 855761998686830604) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823917) (lf 140751447654448) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1220629) (lf 6862900447727854010392) (lf 1220629) (lf 1220629)) (node (lf 4362526745) (lf 8265069198701746569292) (lf 4362526745) (lf 4362526745)) (node (lf 729111) (lf 140750105313292) (lf 729111) (lf 729111)) (node (lf 1153054011597586640) (lf 1153052362329145452) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12819095695) (lf 9371765731446508404766) (lf 12819095695) (lf 12819095695)) (node (lf 17114341567) (lf 116008409235476) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 1153019371074240532) (lf 8389369933) (lf 8389369933)) (lf 141303419248833)) (node (node (lf 7046832169) (lf 1144006672785571880) (lf 7046832169) (lf 7046832169)) (node (lf 114912455614661) (lf 846751500762972168) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 1044926379994775590) (lf 15369543845) (lf 15369543845)) (lf 3178821))) (node (node (node (lf 756688309476966532) (lf 107212987924510) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466419) (lf 7527172407557188288576) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 765702099425329164) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541573198) (lf 1153049059901898802) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10268893331) (lf 819738703387082776) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648923) (lf 8855446074954330406990) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023647) (lf 140753863868428) (lf 2023647) (lf 2023647)) (lf 134706416615636)) (node (node (lf 1368227) (lf 8265042151815214858270) (lf 1368227) (lf 1368227)) (node (lf 12953575613) (lf 122606686961702) (lf 12953575613) (lf 12953575613)) (node (lf 12986944728738600517712) (lf 7674593222366639472676) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178765)) (node (node (lf 10994736873683535806474) (lf 113261241024556) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 1153002877594271752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129454243913) (lf 936842186350526506) (lf 62129454243913) (lf 62129454243913)) (lf 3539279))))) (node (node (node (node (node (lf 155655) (lf 3539285) (lf 155655) (lf 155655)) (node (lf 102815948431499) (lf 123156845821996) (lf 102815948431499) (lf 102815948431499)) (node (lf 7181295691) (lf 8560027915313891016712) (lf 7181295691) (lf 7181295691)) (node (lf 108807456308923179341512744) (lf 140748897255466) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812294652502148) (lf 1080971124496269356) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 133602945163411) (lf 109964048269376) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965261) (lf 936838887815544844) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735783) (lf 8707718990081450033212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282159251) (lf 7527136356769936703512) (lf 12282159251) (lf 12282159251)) (node (lf 138001528610987) (lf 1080977168588996686) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 936826793187737614) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577880247)) (node (node (lf 88255274378863047984037892) (lf 112160789856286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 1004406082405629994) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 6936741473815424745508) (lf 17248821469) (lf 17248821469)) (lf 3457297))) (node (node (node (lf 1597587) (lf 3211625) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 8265042165009354391606) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827885064449117683724) (lf 1044909887320358920) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 1153051258388316202) (lf 1925227) (lf 1925227))) (node (node (lf 5301854223) (lf 13087801408) (lf 5301854223) (lf 5301854223)) (node (lf 499749) (lf 116561118134336) (lf 499749) (lf 499749)) (node (lf 1080978823360118984) (lf 1062942977795899404) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856946257) (lf 9003074060844199149628) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080595979) (lf 918817895189413912) (lf 2080595979) (lf 2080595979)) (node (lf 4362575917) (lf 1144046255204171888) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 6936714443421567451156) (lf 1007709) (lf 1007709)) (lf 14020088513050675347548)) (node (node (lf 15503532199) (lf 94569274638376) (lf 15503532199) (lf 15503532199)) (node (lf 117111747289221) (lf 17181696048) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 7010564478907416199204) (lf 1892547) (lf 1892547)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 129754989961386) (lf 7822284280641524072506) (lf 129754989961386) (lf 129754989961386)) (node (lf 61028197556295) (lf 7674728314962298044424) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930667) (lf 140750105313328) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3288440841) (lf 15033720928) (lf 3288440841) (lf 3288440841)) (node (lf 135802505322675) (lf 112163608428616) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704738771141) (lf 1044932977064558604) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419363561) (lf 8707908152260916215888) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1810621) (lf 7822176178857304195102) (lf 1810621) (lf 1810621)) (node (lf 69823350956063) (lf 14965669900) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 882786895388868628) (lf 1728667) (lf 1728667)) (lf 141304358887615)) (node (node (lf 57727649128487) (lf 9371846801737359360040) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486430125394151096454) (lf 1099008065611399276) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 8560226089090658467876) (lf 7852564517) (lf 7852564517)) (lf 3391803))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (node (lf 130854635782286) (lf 116560715481146) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092016033906830) (lf 765693303332175884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855504637150434525356) (lf 1099008059235991600) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408787) (lf 7084306412609045069848) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 116561923440716) (lf 1531963) (lf 1531963)) (node (lf 581655) (lf 1062957271447273484) (lf 581655) (lf 581655)) (lf 16846348531)) (node (node (lf 15100797081) (lf 837756400431480862) (lf 15100797081) (lf 15100797081)) (node (lf 17114325179) (lf 950352990869733412) (lf 17114325179) (lf 17114325179)) (node (lf 1810645) (lf 1153025968144105492) (lf 1810645) (lf 1810645)) (lf 1157564758318907584)) (node (node (lf 128104447402121) (lf 7527172396562072010796) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013061) (lf 5460875831733246869512) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 1153024869840420902) (lf 16040927463) (lf 16040927463)) (lf 3375433)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 7084387493895012302902) (lf 1417261) (lf 1417261)) (node (lf 15772278987) (lf 6936723444023752441864) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404841) (lf 7010609518202224869418) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403045515) (lf 12215148598) (lf 10403045515) (lf 10403045515)) (node (lf 1089973376418857106) (lf 8265060184905422045248) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7584096337) (lf 140748494503948) (lf 7584096337) (lf 7584096337)) (node (lf 17114734831) (lf 8707746011679214305340) (lf 17114734831) (lf 17114734831))) (node (node (lf 6715326495144419672198) (lf 8855301930079440338968) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150620029098) (lf 131955623329876) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 5973385241) (lf 8707709957593427836942) (lf 5973385241) (lf 5973385241)) (lf 1144050111280365750)) (node (node (lf 774711505958748292) (lf 113260301500446) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663171) (lf 1098994318964588586) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 1153014974101405732) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 918834387863830582) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323595) (lf 1153019370268934152) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 936846584397054000) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955787) (lf 13423370312) (lf 113810124955787) (lf 113810124955787)) (node (lf 958501) (lf 123158187999296) (lf 958501) (lf 958501)) (node (lf 696403) (lf 97859890708492) (lf 696403) (lf 696403)) (node (lf 62129856716849) (lf 7674728344649111994430) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 116558433779736) (lf 1269899) (lf 1269899)) (node (lf 11658900736126696767532) (lf 950352988990685192) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1007643) (lf 8707601874500905631764) (lf 1007643) (lf 1007643)) (lf 114852565098911132447113276)) (node (node (lf 12282290311) (lf 102265856147496) (lf 12282290311) (lf 12282290311)) (node (lf 8412670170696942895236) (lf 1098994319501459506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1153019372147982372) (lf 1990851) (lf 1990851)) (lf 3326247))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 11476983951) (lf 864793391358541882) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929432590) (lf 8781587002582412951560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 1044942872669356080) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225023082331226124) (lf 1335420) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 1107989974220161174) (lf 116561655005256) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9003002018649834406084) (lf 855787287454646284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 1153051260938453072) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960965571011592206) (lf 9371702681051725103134) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216672799) (lf 129756532932620) (lf 69823216672799) (lf 69823216672799)) (node (lf 9224371956932425629850) (lf 1098959680723877908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099734106334)) (node (node (lf 3288670245) (lf 113260972589096) (lf 3288670245) (lf 3288670245)) (node (lf 44535120437257) (lf 140753864646772) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 1153049058962374692) (lf 15638241477) (lf 15638241477)) (lf 3244351))) (node (node (node (lf 4899282953) (lf 107212585271320) (lf 4899282953) (lf 4899282953)) (node (lf 62125695672361) (lf 9371954898024021098554) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434573) (lf 882786895388639244) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 7010609522600271380530) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 7822194189957278826520) (lf 14295408773) (lf 14295408773)) (node (lf 67624059232299) (lf 9371954907919625748556) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827033) (lf 1098992666072973324) (lf 1827033) (lf 1827033)) (lf 2007157)) (node (node (lf 15101075609) (lf 7822284265248361283614) (lf 15101075609) (lf 15101075609)) (node (lf 140200551833759) (lf 950357388916310052) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 1153035863748902932) (lf 1040479) (lf 1040479)) (lf 3219847)) (node (node (lf 1044928033423917192) (lf 7600977387255553949740) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502109321) (lf 6936615357632695353352) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 1153035864956862502) (lf 16577847527) (lf 16577847527)) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 59926672416811) (lf 9371783759039157452854) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710789) (lf 765686706665242632) (lf 59928551710789) (lf 59928551710789)) (node (lf 128108474212521) (lf 8707709972986590625834) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624500363) (lf 12483584058) (lf 13624500363) (lf 13624500363)) (node (lf 417813) (lf 9371864829330008408128) (lf 417813) (lf 417813)) (node (lf 123709085573321) (lf 140748628738060) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943823) (lf 8707800054874742849596) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893333) (lf 7527172385566955733016) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 1144030862041382996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 7674728318260832927758) (lf 15101272277) (lf 15101272277)) (lf 8523833403)) (node (node (lf 1026915284114751620) (lf 123155906297886) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 122608163455024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 882795691481890852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3342701) (lf 2483200005) (lf 2483200005)) (node (lf 59927477723149) (lf 123157516910646) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306960629957) (lf 8560136001704948105224) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 140749434142768) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892837519) (lf 112161125793868) (lf 13892837519) (lf 13892837519)) (node (lf 7852236821) (lf 1080969472007602240) (lf 7852236821) (lf 7852236821)) (node (lf 1728707) (lf 114354578391052) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 1153049060707205182) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550660251) (lf 131951596797976) (lf 12550660251) (lf 12550660251)) (node (lf 12953559213) (lf 140751649439752) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 765693303735009300) (lf 1810635) (lf 1810635)) (lf 14093884496544902398014)) (node (node (lf 8486322021408760414342) (lf 7600923341861002149928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912811079) (lf 140750105501756) (lf 6912811079) (lf 6912811079)) (node (lf 7315726437) (lf 8560136017098110894116) (lf 7315726437) (lf 7315726437)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 16040419471) (lf 8265060181606887161914) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967751) (lf 1153055654153191432) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873069) (lf 1062963868517138480) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 139648916504700) (lf 12013707411) (lf 12013707411)) (node (lf 532535) (lf 131954818023496) (lf 532535) (lf 532535)) (node (lf 729171) (lf 1062952873400696844) (lf 729171) (lf 729171)) (node (lf 1085498367919587536) (lf 1153051262549065832) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572064459407374) (lf 8264961087021922041886) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117051) (lf 950373880114577422) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389402717) (lf 7674647256766074994708) (lf 8389402717) (lf 8389402717)) (lf 9408965512754617893054)) (node (node (lf 7046766629) (lf 131952670539816) (lf 7046766629) (lf 7046766629)) (node (lf 99135754491495030974873608) (lf 765686706262343688) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15906676901) (lf 801731996492890150) (lf 15906676901) (lf 15906676901)) (lf 3506497))) (node (node (node (lf 92919001325701) (lf 10603749406) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583703081) (lf 12483264570) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 1098959680723648524) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438291535) (lf 1153025970157371442) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3691192343) (lf 7084369463003828371480) (lf 3691192343) (lf 3691192343)) (node (lf 105016045559987) (lf 8265096221399022469198) (lf 105016045559987) (lf 105016045559987)) (node (lf 1728711) (lf 1099008059235991564) (lf 1728711) (lf 1728711)) (lf 16443654372)) (node (node (lf 352291) (lf 864777998195752990) (lf 352291) (lf 352291)) (node (lf 4362592305) (lf 1062972118612672548) (lf 4362592305) (lf 4362592305)) (node (lf 2089183) (lf 1153055654958497812) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 1400875) (lf 7822347323339725979692) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 666607514862911496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 846770192460939306) (lf 15503777959) (lf 15503777959)) (lf 3408207)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 33538124898317) (lf 105565330604086) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928820162573) (lf 801715503818473480) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855486620552901755048) (lf 1153025969620500522) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5167751181) (lf 1008911880586788928) (lf 5167751181) (lf 5167751181)) (node (lf 7852236851) (lf 113262583201856) (lf 7852236851) (lf 7852236851)) (node (lf 132505178579145) (lf 855777391849848844) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718415) (lf 8707908141265799938108) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877001) (lf 7600977376260437671960) (lf 14563877001) (lf 14563877001)) (node (lf 68723839311931) (lf 15033401440) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272217) (lf 1153055654555844622) (lf 15101272217) (lf 15101272217)) (lf 16846315707)) (node (node (lf 10847144904496058220550) (lf 9372026940224896368670) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377215173) (lf 127558314950704) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1071946878650023972) (lf 1876163) (lf 1876163)) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 139650191573046) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472298815690) (lf 7231979435594699227144) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846250155) (lf 1044938474622779440) (lf 16846250155) (lf 16846250155))) (node (node (lf 5435940877) (lf 14228414548) (lf 5435940877) (lf 5435940877)) (node (lf 4228309031) (lf 1144019866925105216) (lf 4228309031) (lf 4228309031)) (node (lf 64327135043605) (lf 134148203610124) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312604388730732592) (lf 1153035866970128452) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1548443) (lf 139648178307096) (lf 1548443) (lf 1548443)) (node (lf 35738356244511) (lf 122606552645644) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 9002776801278559600660) (lf 2056415) (lf 2056415)) (lf 141304358985975)) (node (node (lf 22542605918217) (lf 105564391079976) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512007) (lf 140751649882174) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 1153024869706203172) (lf 7852630117) (lf 7852630117)) (lf 3326257))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 16040583311) (lf 9371864826031473524794) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125297862) (lf 936826793187459084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057627309) (lf 1062977062656868400) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704458261) (lf 7084261376612771282968) (lf 5704458261) (lf 5704458261)) (node (lf 3691323417) (lf 8855365009061525962828) (lf 3691323417) (lf 3691323417)) (node (lf 680007) (lf 936853181466918924) (lf 680007) (lf 680007)) (node (lf 1990771) (lf 1153055660864077932) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140077751713934) (lf 7084387480700872769566) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325111) (lf 950367283447365652) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 7010609506107596963860) (lf 15101305045) (lf 15101305045)) (lf 141304291786976)) (node (node (lf 57727649128457) (lf 100067101294636) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595147973) (lf 855758700151930888) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892455) (lf 1062940778772693030) (lf 1892455) (lf 1892455)) (lf 3195205))) (node (node (node (lf 900803497552822404) (lf 13087604776) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3959873587) (lf 7600959383852160712768) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 90163174998028) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584177088541540430) (lf 9003074055346641010738) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10671562903) (lf 7084387477402337886232) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393267) (lf 123159127523406) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826967) (lf 738668407435853838) (lf 1826967) (lf 1826967)) (lf 16443539668)) (node (node (lf 1400995) (lf 8855337962174994251806) (lf 1400995) (lf 1400995)) (node (lf 141300197744829) (lf 116009885630506) (lf 141300197744829) (lf 141300197744829)) (node (lf 12986944728738600517712) (lf 8560036937906308562980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149)) (node (node (lf 90068884532266470469812234) (lf 8265096202707324796972) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 6125057697579801018376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129454227529) (lf 1044928579018031146) (lf 62129454227529) (lf 62129454227529)) (lf 3391829))))) (node (node (node (node (node (lf 548871) (lf 3359063) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 131952938975276) (lf 12550758539) (lf 12550758539)) (node (lf 13893214411) (lf 8707601867903835865096) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960348811304) (lf 6936777505910978658346) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1006739467) (lf 11544059948) (lf 1006739467) (lf 1006739467)) (node (lf 837769598262853778) (lf 900825486912454720) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62128917192777) (lf 1044925280483049484) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 1153025970828460092) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10671546503) (lf 7600923333064909127704) (lf 10671546503) (lf 10671546503)) (node (lf 102816351084699) (lf 13825441870) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777753) (lf 140747018207246) (lf 1777753) (lf 1777753)) (lf 17114783975)) (node (node (lf 95119098552453) (lf 918821193724297246) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 950367284923760682) (lf 565315) (lf 565315)) (node (lf 15101272273) (lf 7674611236765148987428) (lf 15101272273) (lf 15101272273)) (lf 3522833))) (node (node (node (lf 7158066364012550996100) (lf 3228009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 109963377180726) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 1062924286098276360) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1153055656434892842) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794827) (lf 107215269625920) (lf 43432789794827) (lf 43432789794827)) (node (lf 499733) (lf 954868682440998976) (lf 499733) (lf 499733)) (node (lf 1080987069898670284) (lf 1071950177184858124) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946225) (lf 1153051259596275772) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3959676955) (lf 8265069170114444247064) (lf 3959676955) (lf 3959676955)) (node (lf 8389140541) (lf 17046683772) (lf 8389140541) (lf 8389140541)) (node (lf 761883) (lf 7010501419716539875348) (lf 761883) (lf 761883)) (lf 14020088513050675347516)) (node (node (lf 100616656707719) (lf 7084369471799921393704) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 950367285460631602) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 7674647265562168016932) (lf 1990891) (lf 1990891)) (lf 3162407))) (node (node (node (lf 882795696851320965) (lf 3449251) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1062952877763674276) (lf 8265006138411358617658) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465414) (lf 1153029265873731592) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930661) (lf 1062953972912341040) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5435924489) (lf 15033983072) (lf 5435924489) (lf 5435924489)) (node (lf 105015642742935) (lf 8265069196502723313736) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307415701) (lf 1062947375842476044) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 8781695128555888640080) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832607381) (lf 8264898036627138740254) (lf 14832607381) (lf 14832607381)) (node (lf 34638576148511) (lf 116010422517772) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 936830091722620948) (lf 2056395) (lf 2056395)) (lf 140204578889919)) (node (node (lf 2751782921) (lf 112161460944936) (lf 2751782921) (lf 2751782921)) (node (lf 1646665) (lf 140753327775852) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 8781587017975575740452) (lf 6778560549) (lf 6778560549)) (lf 3506491))) (node (node (node (lf 1677795333) (lf 10939990040) (lf 1677795333) (lf 1677795333)) (node (lf 130854635749518) (lf 8855446063959214129210) (lf 130854635749518) (lf 130854635749518)) (node (lf 1712209) (lf 81367081844748) (lf 1712209) (lf 1712209)) (node (lf 1080994218401956012) (lf 140753326932016) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10268876933) (lf 92369177608216) (lf 10268876933) (lf 10268876933)) (node (lf 34638710399027) (lf 8855446073854818779212) (lf 34638710399027) (lf 34638710399027)) (node (lf 974871) (lf 140750642249740) (lf 974871) (lf 974871)) (lf 16577880243)) (node (node (lf 1581209) (lf 9371783745845017919518) (lf 1581209) (lf 1581209)) (node (lf 140200551866527) (lf 1004396186398179364) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810637) (lf 1153029266679037972) (lf 1810637) (lf 1810637)) (lf 141303352131776)) (node (node (lf 128104447385737) (lf 7600959372857044434988) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107132035269) (lf 6051171642093026263048) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1153025969352065062) (lf 16577798375) (lf 16577798375)) (lf 3424585)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 8264979114614571089974) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 7674593206973476683784) (lf 13893197963) (lf 13893197963)) (node (lf 128108608430249) (lf 7231970447087142141994) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11476787339) (lf 13087719478) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 8855355995265201438784) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 91262686642188) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 9002893916859104002108) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 1080980467123880020) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288969) (lf 1153024868229808142) (lf 6510288969) (lf 6510288969)) (lf 2056315)) (node (node (lf 1026915284316102818) (lf 116558836432926) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1613893) (lf 140752455024682) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 801730896981262372) (lf 843877) (lf 843877)) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3195245) (lf 1409392645) (lf 1409392645)) (node (lf 33538124849165) (lf 113261912113206) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886871749) (lf 7010609499510527197192) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 1044932977064558640) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892706443) (lf 109964250021960) (lf 13892706443) (lf 13892706443)) (node (lf 958485) (lf 1008911877969543232) (lf 958485) (lf 958485)) (node (lf 942163) (lf 103358119936012) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 8560172060188781084734) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1532059) (lf 8855446045267516456984) (lf 1532059) (lf 1532059)) (node (lf 106115557187757) (lf 122604673695752) (lf 106115557187757) (lf 106115557187757)) (node (lf 104576584825608356753915930) (lf 9002749779680795328532) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14020088509751603462204)) (node (node (lf 15503646887) (lf 9371783751342576058408) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172895966150788) (lf 140751649783858) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 7010609514903689986084) (lf 1990819) (lf 1990819)) (lf 3162411))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (node (lf 16040419495) (lf 9371810782835944980538) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644899552838074382) (lf 9002947931467330224136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 1062957271447273520) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1225023082331226120) (lf 1597564) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1107986125593821334) (lf 954873080487510088) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8117540287063797563540) (lf 882808885621522444) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419347153) (lf 1153052360450097232) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960982613777399830) (lf 94568603549726) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11732696719620923932726) (lf 134154579509260) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1810525) (lf 140747420860436) (lf 1810525) (lf 1810525)) (lf 9445881521099733975230)) (node (node (lf 26940786647049) (lf 116559507521576) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 140753864745076) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 9003074047650059616292) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 92919001325703) (lf 1144003925751349272) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477613) (lf 131953878499386) (lf 4362477613) (lf 4362477613)) (node (lf 5436465229) (lf 936830091722391564) (lf 5436465229) (lf 5436465229)) (node (lf 62129856929871) (lf 7674692309255023198258) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 954846693886673028) (lf 8264916047727113371672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 9372026965513663807564) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777863) (lf 140751447654412) (lf 1777863) (lf 1777863)) (lf 8389566579)) (node (node (lf 123158188507288) (lf 8265006123018195828766) (lf 123158188507288) (lf 123158188507288)) (node (lf 17114325151) (lf 950362886474530852) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 1153049057888632852) (lf 778271) (lf 778271)) (lf 3227907)) (node (node (lf 1044928033423917192) (lf 8265060173910305767468) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 7010402333927667777544) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 1153049059096592422) (lf 16040911047) (lf 16040911047)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 33538124898341) (lf 7527136373262611120182) (lf 33538124898341) (lf 33538124898341)) (node (lf 42336231399437) (lf 6936741458422261956616) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789159081) (lf 8781496949281563050026) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 909820593553129611) (lf 12482797626) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 958515) (lf 7822347334334842257472) (lf 958515) (lf 958515)) (node (lf 132505178595529) (lf 93461709930508) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452495) (lf 8781587031169715273788) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893321) (lf 8265042148516679974936) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1153035863346249742) (lf 14564368585) (lf 14564368585)) (lf 17114816755)) (node (node (lf 1368103) (lf 9371954882630858309662) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 114354779979824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 936838887815643172) (lf 1892581) (lf 1892581)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 103915460059301) (lf 9371954895824997842998) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132676) (lf 8707709954294892953608) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846282987) (lf 855787287454646320) (lf 16846282987) (lf 16846282987))) (node (node (lf 927828394254614662) (lf 112163273277516) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852040213) (lf 9372026958916594040896) (lf 7852040213) (lf 7852040213)) (node (lf 1990867) (lf 127550328537100) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 1153051259730493502) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550627475) (lf 1080947481775046680) (lf 12550627475) (lf 12550627475)) (node (lf 105565801365676) (lf 140752454746120) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056413) (lf 6567806583544469602324) (lf 2056413) (lf 2056413)) (lf 14093884496544365527102)) (node (node (lf 1384489) (lf 7822284270745919422504) (lf 1384489) (lf 1384489)) (node (lf 5302181895) (lf 140751649865788) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 8707709969688055742500) (lf 7852597349) (lf 7852597349)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 12819161231) (lf 8855355991966666555450) (lf 12819161231) (lf 12819161231)) (node (lf 114912858267791) (lf 78068546912268) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307900154029) (lf 1071971067906097200) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013756563) (lf 6198817661073102192664) (lf 12013756563) (lf 12013756563)) (node (lf 450601) (lf 13422788680) (lf 450601) (lf 450601)) (node (lf 729159) (lf 1071960072789655564) (lf 729159) (lf 729159)) (node (lf 1153054011731837136) (lf 1153052362060709992) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10671546511) (lf 100066161770526) (lf 10671546511) (lf 10671546511)) (node (lf 12953575607) (lf 140751649488910) (lf 12953575607) (lf 12953575607)) (node (lf 6241820749) (lf 8707664924895688933396) (lf 6241820749) (lf 6241820749)) (lf 141304358904033)) (node (node (lf 57727112224777) (lf 11275305000) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 74770012012552) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 846767993437683750) (lf 16443547845) (lf 16443547845)) (lf 3522881))) (node (node (node (lf 110511187370117) (lf 13087522846) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583834161) (lf 139650460008506) (lf 7583834161) (lf 7583834161)) (node (lf 6510223439) (lf 140747420631052) (lf 6510223439) (lf 6510223439)) (node (lf 13503584177088541573222) (lf 9002947954557074407474) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080563219) (lf 7527091320773662916632) (lf 2080563219) (lf 2080563219)) (node (lf 105016045559979) (lf 8855392031758801862734) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023635) (lf 140753326931980) (lf 2023635) (lf 2023635)) (lf 16443654356)) (node (node (lf 417827) (lf 9371810767442782191646) (lf 417827) (lf 417827)) (node (lf 4362575921) (lf 1098994318561935396) (lf 4362575921) (lf 4362575921)) (node (lf 1826975) (lf 747687701318516772) (lf 1826975) (lf 1826975)) (lf 3350935)) (node (node (lf 10994520700901422022666) (lf 8265069181109560524844) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7969930299079227113608) (lf 7674512142180183867400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 855777391849898026) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440975)))) (node (node (node (node (lf 1335435) (lf 3162467) (lf 1335435) (lf 1335435)) (node (lf 59927477723179) (lf 864791192335286326) (lf 59927477723179) (lf 59927477723179)) (node (lf 51132458639373) (lf 846751500763267080) (lf 51132458639373) (lf 51132458639373)) (node (lf 1049465172316979368) (lf 8707800044979138199594) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9887797121270128132100) (lf 12885426211) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3422855189) (lf 927847084676726848) (lf 3422855189) (lf 3422855189)) (node (lf 132506252353741) (lf 882798990016725004) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 8781695117560772362300) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972861642219094152) (lf 8265060162915189489688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124077) (lf 139653010145376) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 6272631656766815633428) (lf 14564270233) (lf 14564270233)) (lf 16846250171)) (node (node (lf 88859811120682653817520134) (lf 10604216350) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 129756532932656) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 1098968476816900132) (lf 1876131) (lf 1876131)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 103365704237220) (lf 7379562422871689527354) (lf 103365704237220) (lf 103365704237220)) (node (lf 1062970472097464516) (lf 7674701293364533772296) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15772246187) (lf 1062952873400696880) (lf 15772246187) (lf 15772246187))) (node (node (lf 3288457225) (lf 14228676692) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730988573316399126) (lf 7600977402648716738632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400632900) (lf 17180262412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 1153049061109858372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12684845205) (lf 6862945487022662680606) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956091) (lf 116009885581324) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 1153014973027663892) (lf 1826971) (lf 1826971)) (lf 141304358985967)) (node (node (lf 57727112241189) (lf 864783495753891880) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503843527) (lf 1062957271447396420) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 8707718976887310499876) (lf 7315693637) (lf 7315693637)) (lf 3227955))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 104465014505614) (lf 8265069188806141919290) (lf 104465014505614) (lf 104465014505614)) (node (lf 8191291231262545068174) (lf 140747017928716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307497500845) (lf 1071984262045827120) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182981044251920580612) (lf 7379409281792660979736) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 532521) (lf 113263388508236) (lf 532521) (lf 532521)) (node (lf 679959) (lf 1062953972912341004) (lf 679959) (lf 679959)) (node (lf 16577896691) (lf 1153055660998295662) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302681) (lf 8264979101420431556638) (lf 1302681) (lf 1302681)) (node (lf 105015911309471) (lf 1062965520469164052) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305037) (lf 8707709960891962720276) (lf 15101305037) (lf 15101305037)) (lf 141304291786944)) (node (node (lf 7046766601) (lf 8855274919476792344620) (lf 7046766601) (lf 7046766601)) (node (lf 110514274869385) (lf 936823494652559368) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944167) (lf 140748628820006) (lf 7449944167) (lf 7449944167)) (lf 3227973))) (node (node (node (lf 900812293645844612) (lf 918828887084204067) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 92487031319406406267060242) (lf 7822320312737077985344) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5436448841) (lf 801730896981164044) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735787) (lf 1153051258925187122) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893319) (lf 102264782405656) (lf 10268893319) (lf 10268893319)) (node (lf 103916399583387) (lf 1008919574550937678) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023623) (lf 9002749776382260445198) (lf 2023623) (lf 2023623)) (lf 2023543)) (node (node (lf 1466531) (lf 109961766567966) (lf 1466531) (lf 1466531)) (node (lf 17248559295) (lf 122606955397162) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348696) (lf 1153012775078117412) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244301)) (node (node (lf 12550774955) (lf 8855392013067104190508) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443753096) (lf 738665108900970504) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 1062942977795948586) (lf 62129453998121) (lf 62129453998121)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p31083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8340c785d5189619ae1168bde84b700140bc825b0baa063c0c9823d008230cc5fb82b50536313c7c08c2a84b700140c68c4502f2312c0038c4f0dba062c13f8c1904b6064c0148bdf011210847b0425b800a001c627818b04fe306436e8c4b0b7a06346228c230b9e31243588bdf03fb02242108f4d03f906360bc80450bb6064a0c5cc4b184605e47aa818f031a31142e78c4917be10ec358842113e219ac0c5825b0da91b766258c230c4e18a46268c1904aa19aa13fc179046e30cc14e82b518562fdc02080d50326166c0ff828c800f312c0bc85d9031e064c0078029008a01045ef8c4517ee09fc0038629183208dc619829b18560aee0ff8f5884ff312c61186a10d623bac62485e50c35001e62585bf08420e1c2ec8651106220cc3b887750fbe1e041cb84bb013e022460c823718660a6c79e8c2a800b308c0db800718560a4414a829706ee0cb46198bf7189e30641068189030e08f45998bdf18961ebc3d887b30c521dac3b687710f6e20b43d487bf0bba001413c865105aa163c2da819b1892078c6074005836e308c3588c4903c61bd460786dd057609fc00281988f7320b432847ab8ee21eaa196c179052a0a5c5fb832d189d177620984211e3e31121bbc17905220a5414b8c3317ee313c11b832d808217640ca4007984605e42ee8bf70082035400381950b36173c2ea85d9051a31246258c4f0d620ddc19682150456220460c432d836e09e43db87b90ed61db43d787cb1662306417c8c330e460cb2598c62903f10dde2ee8bf702f2010400381950b36176462780d5051a308c1548c3305ea0dd461f4007966217745fb8179000e3b8c3718c4f05520dda003cb3103120a0c003823d18660aa437a8c4e8fb719841cac6310c661532003cf9118322ccc3d8876d0f521ebc3b587db0f6e0ae459885dd17ee001c1bbc3331865001e6258189041a06dc61182a906ee313c13c86a10d623bac62485e503c6303c77b8f3d0332066c1e384bb09960004003858f072a3112599cf8718452cc67c88c19041a17745fb80d502f23d6462782a9186608f45ef8c4b011218a40fe808d8f5e1ec43b5876d0f6e1ea406a8179051a1ba42d68287008206dc611808d03c60b046248c3f0d620dd413c408d85722cc45998c0f03320124026802717e202440468f93828e15327c8c5dd17ee03540bc8237186607fc7c7cf590552313a7c6c7a710921eda7c5c5b1004e06cc2d880270e163e0e08582d08bbb177460c8f85046e06247c14f8582f23e142cc859b0bb2313c15a8c3305f20a3400e820a9f0b05e40ca800d001e3e1414685a704153e1606d82f9060e30cc15a8c4f1e7a15940a445dd8bba0ae47c28f89055e313a7c4c1790bb21b8c0ca800f05153e0e61982b51f0517767c285dc9f0f07dc5ef4f8583120abc7c1cc4f1f031b8c37a45dd855e177462741f78112084c0fb45dd836e308c0bc85d90dc606540078013005201141458bdf188a022410981f70f5e1ec43b5876d0f5217740d08c0e8bbb066c2ee85e31e9e16c462684210c5e312a7bfc12f061d3df60bc81949ef73dc43bd4f79871201142ed83aa9eef0e2402285db07593dd60b9819a9ee705e42e7818e9ee321243d74f6f8c6a1992220c4f305a110ee220853508753db61c483af004e159c205843c9ed73c5c0a44f69813e20cc7b3c80f0f013d9628b8f638aca13427b0c1fd1ebf1ebc3b58f4e9ebb1dfc7adc8450fbd3d66371828c9eaf05e40c64f5582f201142ed81909ea720c43d0c8450f413d4631f80950415268e06a86e305f20a32440c2f9186521fe2ec86e3051a003c0ca418b981e17e40e289a30bc221fc440800f0052062c5ef866b1ea2306412a8c4d0d5627c436a86350cd13d460448f4f0ed61e9c3d7819b03ee0ae413e82e5050e30aa7a7c77b013d3d363288f4b8f5e2124416466b97be02ec5f846678cce16643354f4982ea01340ce4f47814a2a727a2c85b0f253d0e2e686189e8326640528b029e7b1b8c37c4abf9e7a2afc561846f15912afe2428479157d3cfe0bf812b025e0a3279ec48b08fe11cc56e4f3b809617840ce4f39950a3cde17089189e6b07c40f485cf0c313cce0968f31812a1532797c5cb0de51fa62b885890b0e1d342a3845c8c47210c3f446218c46165c3104f2d8ae212cc28a85049e5715c4248840708bd3ca62b98f0a9e4f0fac1ee85049e4b18dc34f4f238a0a153437285b10e321c32790c31307ff1c7c38e85b082673be40ae8133004d0fe61ff84ef07f13c7e1c484cb0bae0eba78ec1790bb6065231bc6390c6e153278dc40d0a9a18dc2324f198a3e047a78bc12b025a009a78ac8130c1321443fe46078c12163c3034f138266025a788c85110253c3e20784648e8f15d428287470a99138627384e10e693c362b983b9080e123c22f4f0b8772118a784c3b90ae2125422f4f078e361d42782c5710936157c2c64f03880e10da780c5750e121c6c3aa825506213bfe38d86e905193bf62b781270e2a054477dc735061b1e6c40d886085ff0bfc049820a86170c342a5830a9df3040c098815c9def172c30c4ef580f20fea779c5690a1215442bf4ef19de20b8416c8a1c9de3243c777c2d511f13bb607c814e9dd7313462586a718453ba62b4848d0a22160a773c5530ad2120c288857a9dcb01040ca4ee381aa0a2a770c1710309) (ReplayFast.packedGroup 6 0xa2a143c17f050d0a260bf82889dc705fc771474f8aea1d3a3a9c5750ea53fd61af8ff49f731c0c7dc4f5182fa3d42782c51b1e093be62bb8ef8a04700fc21c50218252407e084836902bb15dc0ae501d8776141280dc14d0a56112280cc01701dd405e203843ca02b168c30d50138ae60ee4282501190aa1fbe40d87eea01f200c42a4fc58ae23f12806c5cf0c393e1e2ba871b1f0d15fe2b4857ea017157c2488436a01315bc079814e9fff11c47ff48478fa20de23f3c8470fcd401e3478f0aa00b11a44f74fc18aea3f02801c7150ada0d2438087349f1f3e3c26d84d91df53c2e2bb80b51e15130625684c0a00317fc6124fff87660f5a407c2751cc11dce004880f0ee53eae2b78faa9ddb15bc1a68eec9ecb15d47b24fd387723f4a401c81b10051e1e3ec87868fe7216c3f944cd896613327a4c4b31e91210642188409ffb125c7944ffb9f3e1f4a7fcc361026a3c047fa4ff786963bee2b68efa9feb15dc084813502b93c9e38485751e4d3fce203854c9e4f0d847934ff18a9210fa793cf270e361d54165c68d0ecd0b26164850305953bee77d814e9fdf14dc29c830e9ecb0d84793480789663d923e2c8510f891f0642d87c08d271a4c7f644e990b6201c2744fed8e061c1c2d84f6389663d8a7f5c52d1f5d3fa62b884a10a3616323ebc7d90fad3f9e42f87f990861fe2186c56f069a0c327f2c0dd02253f7e1ff8fde9fc70abc089457b8a1e121c2bd4fe1896e15327efc35d061e0c441418fac9fbb01ac43f4fc58abe127c2c6430d8e220c3477648198a1e12242be47938fa21f5442d881b0f2620647e2814e9f573eac079881d029e1e763ec879c9fb70acc6d64fd9902a1e3e423878e9faf15847e7485990b62162186c30d1f5d213e428884f0e553f563e887d510b6206c3c98819029e149c2bf4fd38d1611727dfcfbf0f253f4638c87170b613ee625b87170dd51e6e3cd8fb906f11346259856309a13f3e25984d0899b0e642664fcd8b92198a7e5c4b309993f2640d88189f8f0354143408581e63e72041c083001602127e2c4db0afd3f0e34986990b613f06346874c8d0b1c4c18e87288cff19fc34285b09f330c9c7cc4f8f8ada3e3a7dfc85b102121662b688589f7b0c843944f8f8afe204442d88598f2621647c74fbb90323ee640d87d49f6f0c9c7af4fb590223ece42d88589f6315b438083430e693ebe2b68701069a1cd27d6c2090b613eae288857e9f530d142b785551ebe3e4442784d910a2204c2bf4fa7824e1c4c2b780f904fa0d1c17887c510a21e540a74fa581ce03840134fa387720ff27d0cf110e513e7e428884e9f2b143425685511f293e762b7833d024e053a7cac0dd1f293e6e401881b10aa1ca27ccc7291e223bca3ffc8470ffd3e5e25685091f2b130c78a8ef29f2315b43888f5f0e6a1ff6427885110b91e363fe88510f193e3e0a784e70e693e1e1b2874e9e233c444274f858dda1ca27b0c81b0f353d7e3888728830b00e40c24f4d8a2e15942674f498ac60e642674f3f8bea17cc2824f278e361c243a74f1f981e1b8c01285b08f5f05ec2fa87ae8f63175c3d84eeb8b92186a772c5cd1e4e187a601c5d10cd1024e049854c90ff001460182a51866001460182ab10fd313679f854c9893169c33142bb82fe0aea622c0590a091fa627784f10fd130ae04581fa98333dc43cf4c0f82fe1b8c1454bf782fe1ba414547e1901e1f82599c27f0f3d22062e886f490ff05045fb48358bce16c2413c3bd004d1f7e35086608f97172c7c047bf8a2e14123d8c4cb0df91ebe03081b48f4f010c78f4791908a209a3c0c62f0cc51df609c8137004d1de636086628eef212c3be47758f661eac7a447698ed200223b6c5d50cc51dae2ef86dd8d56180a335c3870b8612f41cb45dd82f23b9221ac435085e15321d7c7790f210dde2a3843c832705e42e78192865b175412dc1790325065602e8504831f0e241d7418b80c214120bbc62902ea0652046c5d9000f05e40c7400582f205dc00282e5011a062c106825b0326003c1968c4f000e3d6411c823d185630641758c32865b02340bc825b032601045fb8bdf0052062c106818d188a05dc15a8c33046e08f460c8c4b0dba02242108f5f03f5096e5ef818b041a02342ea825b1832308c2e78c4918961ac436e85b3031a31140bb8195811210843b5418b811a308c0bc818f0baa312c335818a811b05dc00282e502f202341968c2b0336313c1578194833705e443f419597ee010406a81950b360a32046c19b185605dc00282e502f20234625823d18660a9c1548bf7189e0aee06a8f58811b066c6158377183208340bb800505ca18a415d8c3317be02242ee8c4f055e2fdc04681fa8bbb066c61581891f01066e14b8c4f052a2fdc0bb820d06ee001413e8c1905d630cc5ef8089047a312c31482ef187e061c61185dd0336078c62485b50d621dae328882d0ed61ebc0fd419b983218a40db8c0f03f61ec43b687a9033606642f1804d189a09745f84377846e30cc15d837718551dc63bb883485770aec06a82a717ed0aee0bb800505ca05e47c7427f90921e9a0bbc17902ea05dc60c8c2b04fe08dc61982a705522fdc62780d5057509fe0bb8c2b02ea30640bc8f8517ee010406a81950b3617641468c4f05f20aa4619425b800e062c13f8c4e800b308c0bc800504b6)) (q (ReplayFast.packedGroup 6 0x245a89ac92d0a222c2a899c25d08b944c62ec86f8a2571fb42134fdb82ea083c0c24b15962a44ac7ed8e72a2570a741508dbc962b374c8958eaa946728cc4c8834d162944be593834d133d13061c884c0a25b03cc4ab512b85323a0a894c353224f07fc188512583fe0c4a891c48d0b01448609790dc9e9b0e7c0768f4ca207440c1fa511f8ee219427a5c6511e9607ea7dfcfbf21e5447605a8f0ca2370e6c32c8436a2333e7c3ca5117801a01f288ac08f004d1dce1a883828b87170c3b95113816a11923b6c6350ed9444624c868f0db1443e38490fea21b41b4226510b8d1a1d42884c5350b19441e7f58810a20b124c2305103807e063a880c38d0a9943fe3468752a1fb1d641aa90fb8d1a3c1a87cc38f087143de19890f586a60e0a879c5510af943c6345845ca1df3efc77948ed93c605ac47650ed8de23ef2875c50302b943a60d68026a1cf3f443a650e5868e049c4088f452055438e093834b0e2a3e3a870c1a103d5185630786150b6141fe0d181e891db280450488ed20fe23c27dec7131f7941fe83f8a04a1bf18541cd83f4a1b7003486d50dd8e360c3a86dc5671ed542560529095089543660a681210291435e0b0894ea1ab082418850d3814a0532846c127211927f62048567087123be1ab838291db23bc476851113f923be286850911dd41fe83f8ef28d2f1f8c3d246918d2e1a442d850d18ba60eaa867c3c50a0940ce07c9032a19b213439250cb814a414a864c00b016d431e3898808a18b1fec3ce8150a137426c0a64f2b878202cc79547c985e21f2442b50c3881610fa860c6e10de942fe38d875483df06840f750bd8772117285dc529084d42e642a8fc90b0142de2018808a16b152421e50b3814a0542858c3b31ed9410682084c2a15f0eb42e9843ca15b0574855c0ab0162009a838c3b320e13c0e2498f028f7316543dc50a986c21d52853c1a300c542967df857ca1470a0c37550a18d3a119284fc5db031d42763fc8816a13713942245099868e049c8155097889a112c27290958a560532849cfb30fe61c44339873309c61132848c05503d5423e27f8464a11b0d2c804508b8dd23b8a807d00f0e49422620390878d1e11723fbc0f3014a044c3c787f6a1070ecc05290830fed421634e8f98a1071f9c1eb4fd381ba3f4c83b50818fce0f4a83fc8130c1241de2ac80dd20ed41f62a3843ea0f706a438585f6a0f300fc03e50778de2130a819c127206541d6028807ca0e703cc838c0a5109541be25d839120a23b02836c7f90f3141ae01f843aa0d314a439950678a5a15b2832c20706213fae7a28fb31ddb3fac77650638e120dac3a74b318a2a2cc2830c5b120bf1034340845ca0bb0c242a6505b807601f282cc5a30de51fde3cb87f710953f962868fe4a0970d348258faea0af0e3c27283d288b718dc22d8410a0ab102c21c505387661122828c03f0751413e2e88662a09b10242a6485b8216216a825c8611ec2054a824c68f08c13c5678a84bea08f20447a2814ca08b3ed42bf50438982410630488130afd40fe2a587549def172c77b903d8b461bd2081c103004d40ee388856ca073192435c50378a22160a81ac5d707551bf6203845c8def1bf42cd86f6a0671c541a38efaa06314ac224501b8afa3c54261480b820603623b9c77310153f56384874e9fa71e340894f998342099a7c1c1a105a1069e0d38f829f2f17e43c4c1a103e11da63b487889e3b011478e4f6d8806111a79dc04307553c7e0d082c89e3710b42a64f0187720fd277ec03b007e133a615c0570a092cc62ae858c90b70414013485180863db2425c56b203507f62df81fc909315547cc45698ad23f523c9c5690f2504ce2bb8132908b15447cb484382fe3c7a0bbc22102ed20e62b98f1a906f0d74780482f86963bf2415c4971fa520662b48818830b171c0c2481b82e630aa3ecc1cb1e7507de0ba81f68e6b05d459841518ade05420ccc1730331160e2b48582833b05cc0ce41fb82ea07ea0fcc17503f10e4e1c38392872f0e1c1cb44498ad61122261c4ad098512fe25684be8b0315a42c0456d8ada1cd20aac56f02a905362b7814c82a715bc0a947378ada1cda399c56d0e651cee2b6873a889f15ac227444d8ad61132223c56b088d112e2b5844a8f931f643e4452f903614ba004c84500111f7642587dc9043212c417478590861e123b7c8510edd1fb642887ec9013216c40447c390b61f0a3e7c7cf1071207e3e7882a8fc71f3c3f14595909216523b4c8490ed1203642488368b2b207c2ca480b90421652297c80d0a5d2026404852e8edf202c29740098ede00227fbc715024e3fda817c5e1033f05cc0cf457b8ad215ea816c5cb0de940ae07c814f8ade053a814c5110afb15a42be5027803a0a32266c5170ac6133239cc56d0e71401e24b90069f8f05fc7e34f4d89663d32335c0370cd540962ec8f3c9eb305fc7ac4f078aea3c1a787c5731e1d3bfe0bf8efe874f0e241d343ad87120eb2375c4b70dd50bfe0be82fe81b312e406c419182f206420dac17b036916362b8858c89a712cc26944cf8966133a208c38d08210ea61c483a887570e241d5445f8ae6117a1e2c38b0789082e0be820a88c315cc230445d8ae61172231c57308c511962b984648eab15d43aa474d8aea1d323a8c5750ea10a360bf828c851f05fc147428b82fe) (ReplayFast.packedGroup 6 0x3f2a925c3910c9e3392924c3890b5a167428c91c38dea3f2a763c50b117d3b167628e530d4e3b1a608d1ad052634ba0ebc1d7182147068e191c0a48f049c922c34b0adb15b4921c4e7029d49060c08d85046246fa181c3030a99403e384900ea1670d2c85951af8a3246ba91fc565099d403e08085049f7f3efc0a744c38ab2403c2615039890a40e291ec4971e0148ee2ae84cea47306841ae82d08e5f132c1d646b984e21ae2393c7270a4a1cba35cc64b0d7148de07c814ca46b14942968faaa467059c47649a7938225041a689a6a46311fc54046838d121a0c2d8522f83420b3a916c17f02fa0c4a320c6410b611f660b987d8a457015403d522982fa082c2d4802683f318b40fc4b7196e22d145a5822316792dc69148b6b04522dc2914c225045e2e525c7cba516a6084c5c75009824e4022913c5750ae21d8290fc5cf243d48960a0811ea43f079c0c8c03d0321483e1018201243e483c0da52238bd62cba775c25f0be21a7a597c6cb1dd52ca65948b6b03a62cba594c1d9039a2ca2910c3f300fd487e2d281b1004d487602a805104c543a610090e896f7481c4bb4a0d869628320bbc5bf02ed2d8e02a81b496572cac5bd8b2f037a2daa595cb2b0372070c5944b2b9656073c5b1521b8c4e1942819c701206548663558278a42f093c1695215834a07aa909c55521c525461a28343067e2542908c5750ae21d8a892c53f0a7a15d42bb912506e1483e00d85b0a41b0d2c4e0520b867e25324aec34d06922572904c04b23f9481e1a38a4ea40b0af47ba408b811607ea0cfc04b033d480e31681faa4031aac2ef8604a3ff01348fe49af868a26ba8fec5e3033947ee32b85b0a3f301348fbc5e1033943ce28490f2a3eb138c2b651f38c0a47c640f87aca3df014405b4c19983207ea5cec2a7055636ea5b9cb73173a07545b54b73839a076c5b9406180c2016c22f51ed8baa08e43344f538b8247ac7a98650a2d7177c2dd916b23d700c477051e987d23de28f3c58f0b2619428f2c08903f5478e1d984710891478605a8ff49b4f47846aa82ab1b4d478614982951a55477e31786608d0f1a1c1df845ca3bb158c20384930cb20e8c21b40ad815a3c4a8edc3b10cda11928ecc3ef0b9a00fc1d651d78a1e11c42be51d58a1e46328e9c50f0b0547462b38148a13b11d4339885f0e661364271857d213a111a42fc85f10c21fe47e4844709ae15f28e7ccaf1b2208cc71f51cd807e17341f783aaa3970b5c16c88e6a39324c416c8a34a35f03a42674c11982235f40e38c04982306ec0e98c109817210440b41dd878e18620ebc1d703a207140ee8bfc83af46bc0eb81bf181547168e291c91c8946be8d78bfea39336841178cbea38f367c1178cbca38b47146de822519b547161118229191936d68e28db519a6089471e51c5a38a32dc1118c86a38b08bc1148d98a3730f1c1c94217842e3634655822f1c35085e8dc821d042e32328dcd1b91b79470e8e18db3043233428e1c21d042e32128e0ce11194208bc6c34d85a382361464d821b190136161108d84a38333546db82191c2946fe8df821d045e36228dfcca5042e3222723c11900f536fe00c801b1fd9364e6c98e471b7e08ac6d74e478446089c7424d939b26391c1188e36806b00d401c803118d946f61758e1ca037142480d4fbf8a123efa8ddc4910b1946e666d82191c3546de6d98cd1044a38ea6c2c2331b0946d671a8297052a0a4c7358d4f228e36826e7cc8b1b9e08b46cf51b3854235d28d8cda1191a08b46e851af839635da8d6d1ad1b560abc69151ad855a0aac6ac51aba35631fc1078caca35708641098d8e9b0732646f982251b0546a62ea8006a34f179c38651a58906123449051a388964686291857ca33f1d443a987071fa146762a9857ca3371bb426651998db6116436951978082134a8cac041008a133a8c9c5651f95464619c866d1e0d441e883857ea31f04bc0a4512ba256204a8c6c5550af9462e3718880a3130a2437486e70e9d461e61d80bf1a1d461637a85d7099d460e29b8539062146062548f49094d45fe77c917f02ba04cc2a483c108bd45fe280810708be45f620780269e93145c7a4517b8c661042845c31121160c2a8bccfed0ea545de3898728a2eb3f44349c74f0d261d428b9c725013a42ea8b8c5110afd45be72d80c519dd45b62cd8288a2d718148b4c81f0f4943be279850107f540ae877902a8df3169c37c4fa786423e9a820c6f11089202e2a89040826304c4405516783fe09128b2c2250466352a8b1c459094d45860ff830aa25b151c3a84137826e0a2a07ac0f52259040e0838102a2bf1bc451d4d538532354a8aec68d0da544a61979128a2b71924389872aa2b301941fb510d825610442a64155a21a05528abc35b0ea514be29788548fef0ecc3fb4f9b9f36130a8aaccbd0432380a8a9ced11cf20a846e551518a1a156437890770ffe214c7de514f8c9e1caa8a6d14d22a2453c6fa822f192d454610782250446326a8a7c217043232ba8a6d14d1b2231f410e8d80a29b453463d82291b09453610982111901452e1078225195145267218cbd043a380a80cc00b2031451e02091458bb23df28a1c00d003a03ba8a0c043031d1fde03587f6a27f14942bf513d8aae130a89dc5e90bce1412899d13308bd44e62a884c2a26f44d4284850d0a16))) (q (q (ReplayFast.packedGroup 6 0x3c9a9bbc6c1217d4dd67938760941b0d34506535788064d5a3dfc0ff0f7d4dce65f8c290172341a9b8c35d1f314076385901ca6bf0294201935e93a309cc4e8536f98aa33ec0628e6aa6db0ccc0a4536b8ec21b249b4c70906c242fa9b3c35d24f5453e2ad8329229d4d962ad8684a6c70dc473a8d65053e37029a1c403014a4d5a066c485013a03349a153618a3612542c6535f82a641b49ab53458e120dac9a2535d8c7e10429adc3ff0a99137e05284030ab615bc093833d0e26054426e879509be1dba9acc3270e4d4d5e2378448a19711fc20190caa6ab1d5c87dc36521f53f5e28a8fd6a6a7146c1dc849507ed209e1c588268fe33e7c39340cd819a1e1c3f85351825e15840a4534f876641ca9a6c09d19ed4d2e3ab8f64a20712541dc851b22063e8a9a4c70906d61d529a3c70906d643fa4efc64f13bd497e1dc925ea68b1d5c87f5343890a027432684268fd31d5c34584990fd2163226ec56f08060294237928f029a13749a0c76f0f29404e38485610ae2404c1dc84950216216c2c68f17081e153439f845ca67f1d5c7f4533d871e1bb4926533b8942185c36a533981ba221299bc70906d61d4a99ac7110e26293a999c5c90c314cc629b9324909f1f4c296884ea65f15240a442cb8e9e0b2c3aa532d878617da995c12d0a99202620187f3101213747b64ab19562291c1a28a6c95630cf41a58ab0a653167c2d786f4a64f1c2434681a10eaa1c5c96e53258a960522991c14b02dd40f62cb903ca643216c3df47c98f923ef298fc59d0b5a1bd297bc59725ed4c762ce85a50c314c6e23286c908bd2ec616882c90e0a0a325b0cb7916c20a7c5d8509f808a427a98cc5990b42186a98bc04125354c562cc859b0e414c4e06a828ca623424403981f2a61f14547eb903524754c361f48efd07554c2e3268271013a32e23dfc3bd0f7d4c267a8854ca60f18d4105530582f205f411f4429866a199a212c4250a4610a2981d30306960d1c51b530394da0d34507530189e213cc16752bda5a24af297fc0bb02994bf6097871b06214bee34e90bea5f318d433052f78b42198297ac04101dd4bce27884f305994bc63708720a5df068c0f652ed8b32169c37a52eb814a1122974d2cf11014b9e37087210b324302972c05100f53f561ac8fd4a5c7068c0f852e18e124b7e0d092dd85920b44082828ca5b706b416850d381e6434a96cc7130e2229ca161c2c505861412866c7090ea5431e38990c721994b5e389871114d94b560d0825ea5a71b8c95152d18ba2174c26952cf8b36169c33050c78ade431a966c3bd07f94b2e235919ca5931c0c771529b8baa3df27c5cf8b0c2618347ef4f8b83423e2c94d81ea9b2309ac0c18d909f1748e40d08fcb059207ac14185db1f161a0c13052c78c9e0cac39345d98bb2096a962c5652533201c94c52c38ba21bca960c35b1d0d4afe1e08464a57b201c1d584d2a57715942a652b983fe099295bc1ff04c14ad62b29185a30a3d8a959c08f04cd497e92f8463256302cc013518f8662463a94dc5d92535424684881f2a55302840d092a8a55f3c447de525b892e496a956c6170f11495692a90fea4af0d6492b52ab8caa16c2220c4f108814246848807ca1d3099c8748264a5531a3c133510f86b21d6488752a78c9e02742135261892e4982952c5d322813c5623d83911e2a15f2951c5d90de94a8634e87550a8e118423283b909554a762a6863725393cc62ba871b1e620c4294fc75d07054a7634e8410a2e73e7c3f6855b0c9e45ca94dd0c10dea0a0c18752999ef2134a94bc6ed24bb146492e529581e6036c86c4f8b82fa08241038f8aa47313c42799238942b03cc7fb495b86820cf450a495192a2256c4b352939ff60de27d1c51b092a3e8a948c27304de2692947c403014a05348368448a177149485d528d851a0b4a945c0e501da009a944ce450b1638ea943cea70b163a52942c64d0c9e29c2941c4211c954a0630686131fa149fe1b2871b24f549f60d0885b0402097a93dc12f0666449a93cc20b0b323df2886c01d0972443293bd1af0a3240d492e5275997a12f463352738b32168430f527181f60362937c12d081e025a936cc7318c2089c633526b82fe05ec167526989ee12dc14682cea4cf38e472184bd1a85256e19e895aa4cb0d947c382cb217d498e7108e7905d63a6a930c68f2179431e09390c69f070dac38481011f05497e0578f0ea4bb03a47b146f98b321be292dc68f1e5147b63848703051513062ab84c092b70cec19f895a9ea708cc7a9515b8ab6456a7e9c50d1fa5412e07c904a90931bc4424495d868625728f2c21323c9391e01d8e46a037154480d51bb8c6a47b25cec2af17391cbe2eb872ea0ef157c8dd40ad881e02b282ac56720a920ae2869076830b15d4415417182e206124d1c17f134548ee28a923aa48f1c441a28f8e8f8f0bc43e387c51ec2217492352598f3605428bec46308c20f048be52578eb20e0a92ac7070e063f4433f87508f7f12cc3df445b896615942a6809108b5470e02b83df078942761c485ad0b3a15948e14f9b8e2a427270fc31d22b522c670f8e5504223a52445c883111622dc32688ca910b1bc47cd4883910619243278884910722c43258882a4a70cc4097835521b949467cf8724a35f15948d7524f9f3e3d7a805c389071a402a926c5150aba) (ReplayFast.packedGroup 6 0x3642a3fc0d525e951f62e785dca8f706940f84fd99fb2044aa3ccee916414f362888a27145e01ac9e680a525294ea617a82d0a31f159c8c75391a28a4ea47be529f829615e40b7833127220d4c94f5477871a0e2421f54758e4a0aa439554738c9651be388872aa89f12345814d0591422a948ee8a9c98bb31740628d04a723052c2bc816f06621444097856706a64efca27939128da2c1c05284770b06517494a89d700ca01ac3c4861715ad51b6593870114754e462b3812f029615e40b7833106a64efca27851101e64e0c40988150c121e3c41593910292036c08982e321ea51b4a38946f08ee2be445d89cd01da0a02a38c65d22cd51be0978331029251c447680ed28dd51c61958cd11c7608941168db3262e3a52a37c8ed11120a044d2546d80ca1274368878928bf01ac4e153918ace04bc0a5857902de0cc41a993bf289e4e4416c8a2ea7230b6428893831026182441588150f1e20442b3812f029615e40b7833106a64efca2780f30292036c08982e300ca28c4a2f847727224d3aa35c4b9096e0a2aa34cfc92705519e82a928aa46b101c95f510b8aaa15445884efb8eb2442a380c51101e60d343809107246a149c77d54658e023beaa31c64b0e55502e2b3940b022550f69c1943ca8c351442468934a52b03cc40a878f10223d1494a545d814a5172a2fcfb31e8a26a477689d8a8bb144407988150f1e20447a280692529516e052904aa8b34f948ee8acca8af1c7c3409392a0631fcc7a280a502a605442729030a8ab03cc0a9544f8d1e513c9c954538a224e0aa28c5830b0214442aa893aa89f151c24986fd0d0e0e2c1ff8659086e173436a544d960e24a45848a2f0aaa144488353938ae6101c24993930df94d3e3f98f45144e23e49a78a2e9f7712347dd50ef80f243ba7ddcfbb0b05512e28082d0a1df147c877811ea8931c1437182cc884f193c213544781fe047aa22c40b012d510e2b3865f087a10fc1cd84a8a20312d48805441843a3812a1fc5550e5550f67798583091a2c3a53ec47714f950ee5538489150f46bc1cc8a86a87312242468a82a86f11dc54b5435887e10ec20384a8a86736346e88221191950c67528e19042a390aa17c101245d50b618f8a4ca8570a9c6ba54298bae10faa13c68b0ecd509618b91d0a847101c2305421891a160aa0bc407282d4db6097936ca83f1c4ca0ec5552706506e788872aa833101c9c98464a82f2e8c2a653af8e26192c9d7539d86364e72a0ac407092610f2a09c57924c93e2e0d7826085030d449df81a11f160a041644bb181ca03b442d8bb0a8230284882c407220947762598573080e124c34391dca81f190ca06c33122cd3fce2b98ff2a13711dc05285298fe63d1429685292135502e06d8148a723127430b93909e0715cc20384930d0e3c0c32c86531fc15026203848f27b9501e3ae88eea80b036c80c914301aa044c0138065008207a2958c0af25613fc62b38ff0a80706bc1335401a7ea4fea9ffc60507264ff63ee882482174484141871b21521c242b3812f062248b42ba84b31e6215341c6824f05a213cc085928b25694fee23b9094a7f3029484b53f786b242129fac4e508994a5694a8112a7e709c435e52e1a6921c5c97053f18ace197c12485db087d408e8118148a7df02dc00e8efea7db1a749f5532588ca13fc9928754a7d7101c24790bca7d30d9434951a180d6033a224c7991e8a1fe440891a108914f9e2b986871fc14d6e34e90cca3bb47749ad53e58926101c34385730772417c7f0865907363c0a7f0c5b107fe3f829f1c5270af946460528f450fe6054c8c89094a7c31c241ac8752a7bf029484d5049814241229eec567073210e29edc14d212a149c3f988112051455e87884ff22ad468e3cc8f450ff220448d151578d16455a878c407092643c2997c49d07f906162038184a3af4cbc21c508188e242048eb53d98a8e4d229e5c1a1279541963be9065004d4f5e0d081e8a7ab1f1417953d38ba6063a9e8c12f2459481e5069207144142a638490a88e5f010c39753cf8f260de29e6c4870b054f2e0f881e90c263df29e4c7cf0f594f1e0808370935f0cf44d75035899e40d47e752b986ba4ae29e2c0411ead4f0e07c834102a5256e1a2895a9817302c35d53c183864822403d28b100d4efe0bf817d06154ef602085d8a7770d9478353b98ba617447e553b78ff61e740a653b58ba6198a9d9d1190e5519fe38483610cfe42fa87cc5a10cc512fe7e488030afa12fc23390f8a047159c2a490231e2d4ec62d58662a7370cac9cd53af86461caa99cc5592671311602e8c449f5715547d553ad81e603e447d50afa15e10e29d5c59d004d0b2e384836b05954ea61d184d2a74f1c6c9c047f18fe2204a9d2c7d706f14e8e13b8378a743049c859539f86524e761378378808f0e94023539b8c961c9a99ec423267a1c923cdc39f008f3bf48ca8046829f1e6c0a747e98fd21a2c24c85350a6e117427f874ca16311a4858539983421c241b582d0a72f0e648d75395863229aa9c9c4f50a994e461cc83f8a71f0d94890538d84ee029492c5081a1022052990cf4d26424a2a9c5c6f7270b151c29b90c107464e129c4c337270f197421e53858ba210da9c1c5550afd4dae7b2936b0ecd4e063469348a6ff1154282537d8d3a4d229bdc64f013a42ec8a753798af2)) (q (ReplayFast.packedGroup 6 0x4644079851102254226249938509a213bc84450718966101c24985671fe604b421c843d074a194c32e820b2536470447889e1211a282a186d0a9024e41c47a28811253e289c56b830d15b141c684c88f9211a28f27dfc10b0ace3efc87e847728a220444098f450fe63e7c85988ff14ea29dc0798555249e41c418b814114a23d7c7a492ad8de22992927c8ff0a22029494a945d00ca464495689aca167029409390b3029a48de079893ca323294403588fea1fb298c5849213160d3efe085944d08ee51444088f451f7e442c85490e3213228f2854c8ff14221c0453b4fbfa89a042c6c8852b08023efc24e93dc9f7f029423b945110223d1491b934e9b23029423b945110223d143f992eb09ca053409388ff05b22842607c0f928c927d69cb8aca939f029423b919b0b06149c29184d702a241b4975468789b61a1a45ecaa5272e2a12443c5270b011a1e05293b70895184634e835482171a1c08581670c22221a446c0a508ee466c2c0833910221d547a287f30cda5002443c71b0aea04bc2b385790ece3d944438b21157228ec24690fd01f20d044088f4525f6054c58380a10d3a5062443c5790ece3d9438d812f0ace221c4e7888d13ea03e41a088bd289e2be47df852d248527d67b2871b0aea04bc2b38a39145e09dca0b49cf8af21d9c38d8a9d117b3fcc27b8f86910f15542bc87670e36029423b919b0b020ce440887510fe6464433693f48c231a1c08581670c22159c097871b181e2c1c55c8477110e0d044e746118aaa27d4343871b0216059c9c085550ace04bc38d8c0f0c22223451788bd068220743eb939f24fe27ea607c68b2725223638d812f0ace12cc7f982d5145d18462b3812f0aea1c6c88085792336029423b83410b022234408881d24fe49943f9878713ba13c427b84ff04de15340678401081201948f18fed144e184499749f58d0e1c6c085816713ea4e0450e49f58216059c4508567025e1a1c2ba871b220215e407c9265181e13dc3818707153a15341408409150a16c424e8659073610ea343c10b02ce1a1c4fa85790ec604bc2b38b23164e2aec24682770aaa160440888131f3e3644387909b16122e8c7f94d91964e15546c888491625364692e86ed064e1ca24fac9f521522c8455c8b07091a09dc1a290fd103a1f5c1bc8d9123a72c44405c509054e0aa440550fd9de6474c588939715ad42a64fa90a921fa0d1438888490aaa2c3413b9123064e49269d2881ca487212457c50fda4ba1bb487e50a98aaa04bc5598a9d091a16044098f9f215236460978567096649748d78ff307464302682cfeb1b2127d668289f48d0f1a1c9218b2688930ecc2245243a4861a1c0978567119e233458384070926515c9f386590879490e343810b02ce27d2916c65d087d27d655c8477068a221e8cd92fb221620449cb91d315ad1a1e991810b02ce221c4fa812f0ace234c4688b090ae6101c24994570d0e47749f28f031fc22c4c56c85d709121bc476849f58aaa2aec23b85811022204c84d8f9f1dda282c19487290dda49743788b12910f042c0b38d050e2204bc2b38887117a204c7cf89f50aaa059c854caa5248648b2682c4430aaa04bc68290a9068a466a854c555154a42a4820881301b63e7c9164d058aaa04bc2b3925d01d211dc37685810292204c18b924e93eb21244fa48bd9de64e0c45f88bd15f2143ca2c4887825e159c25d925d01d24924376913f1a0a3ea419489fb110e4772991c10b02ce15e43b04859868a216297dc47720614b260a881530a5a138294fc48923a527d677683450e22204440e8f451f661f5c270873713ea054c3369410a487036c820522d8de250947af519b88ee16048188810a2bf1b44365843a93eb4e7c4fa513f825e0ccc8e850fd864e3ea2854cef3286e1602776c65d03fe0ccc1224c0f8d1e4e4a425c69b08c91f5616c8a1e850311dc052850f10320ecc40884490fe6212a085c7d512761444079810b181e1f54140871b287a2c4440880dd1e8a1fcc40582d922be42a4336869d27f62c1a085c7d5021624ea1aac365217d042e07982810e36159c0978575096615342038401181e1f542bc814b02de0cc41aa912128f22c1c40880a51e8a1fcc9fd91e30cda2b5c08590bf25923d22607c2810af2052c87e816e939f4e0451d47d58faa159c09782810e3615d42bc814b02de0d5487e893528c220444098f9f139e24a4203854d09ee4bea4e7c555213651c493f88f08fab15548b888130c1220ac40a878f0a2203cc2b3812f05021c6c2ba91010af2052c0b7833106aa48b4890831121fa1f548e882d905c628c44e790a9049e50123ead1210aaa45c438d8575025e159c259854d0802101c3ea8c0f10263e7c40887f30aaa052c7a08b032136478c394919b15a91f5638d8567025e15d4259854d080e448419587d5181f052406a82d902164f3460784cc8fab49fc50342818af20a041b993228e733d147d987370e7214b49214569868a1f443ea85691f663f2489f84e085034a7c487929f05023bb2a40c245065a08faa38c32b28c54e6e1168c80a31f1bc49cd4eed866224f42bc875d28c220447a28fb31dda23bc47c4281a53e0a026c8c8110b010a0649d893d231e036c140904112590a06198893b0e22219c434812f0ace47740768929014a412ca3888f911e20a0419588e71eae) (q (ReplayFast.packedGroup 6 0x151c2a18f83137a1c2408088a1114a0ce405285751022205440e8f450fe61f9c3c3812509b61394226866d0ea61d9c3a88a850a3e407424e911b1fa11d4603680cf07a609ac1c7922d13c50b360d680f10216298c05284770216059c5258a750aaa466c2c0834110222074508909b0f0e3e0c4d68273019e01b45289397109229920d6c0f102ce042c44b81ad08ee0b320d6c0f102ce042c44b81ad024e2a7458487151f1e21642a8881115f24a7c4fa42cd82ce06b41668750912f29dc5258a6311270d14446c4770f9b40c43a8c811139d06b61a581ac859b3d149d09031035b0cf455d4125824e05347ce8f4681e300244948477021623fc1868579029605bc49d80f1024a151c38b81ad0aaa21a4433857906b643fc3a989351f86510c2c088f110263e7c3a841ad8e123e9c47c4125801224ec08588ff061a15e40a5816f0aaa0d6c3a7870923360d1c47c40f18aaa002449480a508ee042c47f812710d2219c1868579029605bc3ac838106fe16048cd89351022204c1a38f451f3e23e40a693af0e1203c4478888d059a0b4439f81ad27de04923a8c555275d002608780088d77256c4a8450b86b63bea268c5092271130638290a28893142c260444582f6483a1dbc3c720dd0d3e0198f4e85bb155492341fd82ea07f2140c55b1c3d044e24684891591019e9da843880131444079830d029615e40b78009024e019c08994091e1a44dc050814d1e8a2044a1e411380120c340a5857902de044c14082dd069e11dca27434f9e8a204428890290aaa2c1c05291a30cda0d6c16c87530e1228ea16ec30d0012044c1408f4510221e5c3c780670a2203cc0a5857902de127416e857d08ee22ec45c835b1df61a3487f87190dae19647f642dd8a22155488588cd21250a06093851101e615e40a590992012053416e8339014a3d0458388bb1172513c51785550e1215f43a78753102e151c38b87190cda1a6442085b10d72510c4fd411380ce0024093851101e60c340a5857902de0dfc3ac838111da20444098815102e3d147cf878f108242640a680a1014a3d0458388bb1172513c5178555275e27ec092866d0502044c06d8f4921da2be2140c06500d202fc4e68f970d7504969a482670a8e1c5c38c81af27e216c2033c0090a2203cc186814b0af205bc0928067226e0a041a787971e8a1e3c40890290aaa442c56b806b0226036c1ad869d0ea21d4c38b84f125690d3e203812701e640240a6833901424562033c12701e60d3c84c9009029a0b7419c80a1014a019a1a7cf4510220d3c5658b070aaa20621a7cf451022144423b84492052155456b42dd824e42640a680a5268e28ba092c009024e03cc186814b0af205bc1bf8759050251444088f452132053405080a5024a019a140c48d09122b52092c38106fe1444a2888150f1e049434e90852692152ca05806b00d2270a092c4070a22289c035869d0226119406d84ff207e4742091c2e313a9019e2bc84a91596513c517806b0e1221fc04181a7034241c403e82670bca4ccc83540098a220c340858a750aaa0a0400493ed14c6019c23b90a480cf226444a851101e615d42b3857914c6029423b814d02a615f40908339102220743f9878720e642541d8866d0ea21d4c2a185470e2e1c6427885030e121c1c7918a1107360b744d690df0c2a12741fd8a6f288601944f08271019d00260858a750aaa0a041868731029615e40b783730eb20e042688a6f00124fb4531400990221fcc7a2848d14ea155444b88930a2203cc2b380a5233641cc84a814d252a0edc22281250246019c00487cd069e0ae46c842818a2203cc186814b0af205bc085856714a2464424488190502204440a881d14c63d143c78787080e42a406d913714de455c90990d9019e0cd413889e0a42702841ad91598d3a423e8478752a2af101c2b3837f07024a54050869d264944de3ac9156a1fb1b6421886d2a167143c224509387323d347a4851720aa036c072882722b2044a848c4e30e75112624480a5089142262aa92af27053d7e7f18f5ea0e30d5c8708789034e00f403e50498aaa204c7dfcf9f28e92c0e3788f5e91db14447748583107311dc58144d191fe3ba453743a5824e3ecc7a2871524890c367df830d22160e94408917128c10e96186910b02163efc82490fd1e8a0e9478680a1246e23fc53a8a6522e2204c304882a874b442c0a5857902de0dcc89b943d10263e7c8388317066a23b41d290e3164e2c8c3899462874b29d453b947314dd0c360858fbf209243f4a04830d1022518494f8ee915a90c360858fbf209243f4a04830d096615e40a5816f0ace3d148448335028204f41bd8ff3262a430426884d309de13c427983a5059a4e4437487210b4220e430c80a1212248dc4d682e311fd42260858fbf209243f4a049071861a15e43ae814b11de05ba824c0a508ee51444088f45216629d453b909314dd3efe0858fbf080e124c8389261221615e489b857f10223d1482488ff14ea464453280f31fa541c67df810b281241c47a28811253e2b5c56c921314a141c67df94090926101c0a5857902de042c2b39089091241c41c08e5b22de33bc21c8c5101760e9403e80511a2d422656c8919211a2942838c10b1f7e5024249840728a220543c790712112036c8549049a09248de0938151029a0d2c91b50a991fe) (ReplayFast.packedGroup 6 0x6b281dd38309b240ea8b6d16d04b5020601e8080a0cb4f4483247e98eae1fa29dac51901d24ad2859c16713c5211e1d288468a5f11e41a28152889714bc8ad41538ce6112c052815292b746548a2418b8316256a40cc0a521664bec40c53afa75e365c0e08d7aa75f06ec0e68dd89f5b3eb413253ab8e060a223c6c78d089147762b191dca74b125c85e50058b46187a4f4c9e908e240124f4c9e908d62792300c5b907961aa41c993fd0c014e6e4068678a72714647e551f3839617841e7802d0b7e1f743ec864d23e54e461068f1ca70b083401e8f569a2b178468a534fa5da19a2999c5d50bba4b12997c5a70cd14c961e3807ca6471ba414653158a1a4ce239cc3450e714b8693b83a888971e7443187990ff20294339844aa593146c24a91092179138642e87950e2a13847ce46978d2e05c28cbc045232d4b1e0818504a5670d141d2831d108d4abe093831d029d4ab60748519023d109604e864f08494a761d9847308991ff639587fd0e6d4a5620192a6a25b04d42a6505d860e4172847d12d211d4a4e2af84910871493e23990528f931a743e446398c721042923cfbd109a21547a28fc91f3a136c9c15245824e3eaa8f8c17f02f60b22842c5e30c5a421268ac19d23e2180a5f8cbf1079e3452921c5c90cc148de2b18399086d484e2b985672831483e1b780b50eaa151c2a584650a020572902cf510c6a024c10551cf86820cf450850df852639f260cc62921be022460c51bfa55a29d28d1c319064e25928d0c17f02fa0c528cec4b70519109e963809d2022109a3c9c3470f25466e3a2826293774a444f1826b04e226ea8c8c99f0de2263a8acc2911c653d767ae809ea01f15d48074d818442360287cc59721f1455e37c904ea2732ae43788aa4a26f0f8402b83c4a25722fc37888cea23705ec0be8262a20b15d439f929ca1e318dc2288410a1d70a5c1568da296670354771835105191a0634090bc82ab0ecc23980a502a9067e23c87cc805700ac0cf8b331dc1437e2e0823323d53db63f98fb31eda138c39949ff8c9e19244ff50d9a8d22152867cf1123391f1e38a812706961f1a833c0b50821413682685b08f931244a1147938e2609f419087c88ad31f442b487931f661364833506986d241a285bc11501a603ba854d0eb0ea942969498280a14719642d850818a1e0ecc840509b9dfa40d2738c46b233a221c408481b86a6082a3bac7751035190625a84b70a82150c320408b8c52022a332c20d0cc936ae2f587af8f5e06d402f850495032a042398a989ab336ac738909b05660a646ac4daba14636ac6dd82a31b4536ae14d82b51b55428e6918d25053a34ba84dce711aa20a846b04e71856e0ac414f8e709b0b36148df8235043e31ea84bc6a724354256972805102be02da849c7ad0f6a42160ce800303f541ce08484e70a960572838c5cd0c3d41be28d858c904f147c413802700e20fda834c109016a40fe094815c832f065c133501d85560a4c6ad501b837a073c6ef5001a002406c698829b1b59406e15882991ab540066de8d63053e39ca7f3cc3b079e3a427cbc40d08c93e3e35586b11db53e160c6825b0b9e0fea7a7cf9f22b53d1e201846b0c9244ac2c04f419f0a3f5a786c8551f9243ca77dc1792756096a70fce1f1cc21aa472d4e1f8d5a1aac7644d918dc60a224e7c567080e124c9c347dd8b721f641c987a98fba1ea24e6c9cf139934a6959820a8f37145c3cd4af983824812564c63d04152a265448dab054a39c2544c291052636ea089c47702252a1e2bb8129220128fe2b0858c93eb08dc17c88ed051a007493c49d5807a064a01bc1d123d500d602a81e1010100be01a802f18c200dc641402f805e00cc69449cf939e2754111822519a927564e78cb9045e473a4e7c2310466089c65749cd939a273c63e8235239d273e115939a939b366c64482291b6d256e79f90ce8ed30dcc77840df8ed2037a4a8c55309061602443c56b0aa642da39dcd750556374a296c4b3096e1bea295c4892341139e38487548897113422584e320d1113e2e4861e859b11dc3e68811110e0b320a9c15302a21394273852b0a5a113c7f3873a9033204440c48ed801e003417c82370416169c146434f88420d3a45ec2392535225ea1c8a8109162aaa442c88509b23e4242cc127067a05423a8c34510b10c363a8830d02ce042c94f8ef3117a23b487185551de650ec44b48ed95124e5c55448bd947e4e5c52248b98de2406a3a8c8b902ce20743c388150fce20447a280f1080e042c2bc85671496426450e88bd0e121a747c1836b27d61d4c4de8a850912143c3b3910521e202841d88750917b042c52583a5157522e64088f4501e200240858579029605bc18688b921320d6c89b88f9126a1a749f5891925c2239c041862104ea01b480048b98012042c47f4897a1e6160494f8555150e2a9a42ccfb31e8a4b2240cc15302a2136c9f147cd8fe63d149fc46878f32468c3fc84d708990b362c085830a461a1a0d6c5550b0104960528f450fe640c419c87530cda425a078c2cd01e2059c092847709122a745838acb0e264e5c9214125859a049c0d680f102ce049454e8b07067a155418e87930b020de440882731e8a273484c8f83145d04963e682cd035a03c40b385790ace0cf455c8555024a43cc40c88bc824b0cf41a38a1d0596))))) (q (q (q (ReplayFast.packedGroup 6 0x1dde15690de8987143426140019046209413f8777205e000404f50158ba214b2561c489091a2b0a809c4b32575403e2b390aea01712142468ac09ac30b8449a474b89fe1d2c22e44198832339c75e841d1d81106620c8ecd083633da20cc419084233ba697cd2f173a34941568d609fff11fc5414c1b9a7e044460d4d2f973a0a941548d2e860b005400f80211ed500ae2f1802a86070c1418148358e0a20d27ddd2751965160e2c1855528353eae09a90dc8ad30d142b447dd8e364fa2016c02d0fb93b1e9d38ec690bf156c42f456b8a2615aa01bc225006d170e2a985c29bd712e46f54dd9804237620fec22103f900e62e3803881170854045476d84721db2340c40d0d0100d601e80349f1b1b7c8164095812a4d72798d00b010912fe28484be9e2b146c8094ee1a23643a2066c27101993b1e1b593269cef002c98843b788260eda738c1391e6137ae27c92689bb3007c86d41fd8c5207f2506c345141900e601c83969ba30cf49574d7b84ee053c1bc84db1f7531a60938555063a4f3a5f8c1af05a1130638e84c0950f34d410c8c66925f159c2b2818e85f7170477040d785f6035c7ac41d5853e0a8c6e940478ac6011a0e0c1c103aa365c0e28dc483ab06fc0dc8e52838337ac6ec81d11af506ee0ea81bb038207246cc41d5925e07340ea8dda925f35dc0ed8d7c91a718d460148bba36634c2447d1a5125e121448f4007800e3d5c2cc800d0415222673b82951ad521f6241847f122d21ee63a829718d121b67188d9b053e352a432c4f90a99217e2379294903309e47c68f748fef166c80a47cd8d3a483a343c36f0d3a02d4847920f0e7a42a22b5c4730fed054e23c81528a9f027467544ad83b607545ff43858aa6100c42f8f6d0e66204426c857c814f1b0c3608cef0176396a042c08502d60e12042c385010a22640538869114a4fd438788cf110e4ce445f4385870a21dc053886905c205844524385814e22ec04288990042006c0a580b710d2231c256866d02960e140b744ad81e6029423b868727b50e16434838511a602941a9826503fe222425693710e02223a256c8690026006c43e807b00d209ac5f44385825e11dc2ba871b2202233c2a78567205222cc40984030fda4a9c93f8888814f021444c88bb071200940af8877014a05a44638477235e22fc87988111e8a1f3497d866d0672029c447834d2786234c4528355066247b489040a78cda4da4469834502ce2292042c08510f6029c2b588c7119e021445d81270aaa0e1443490e31f56234c1a38818870b0e248d784771e1a22fa053c56b118e233c389886511760e241c285a90b3a232443688b30cc22a1c09380a710d246bc45f84ad0a1239c2053c6490aaa1c4c8b880f31022204c0539250950f21ec042486d917615ac46388c910da233a43dc16110ed21b62b384750aaa1c4c2c094770c86412240cd10f111d1e162ad84dc8ad705ac042452b8a2e464a0aac51f201d021604288c7117611dc04288c702aa3c5445f8f0d119d0216042847182d221a2042c8a502aa22ec78a88bf119e1564238884d1e8a02140b1887688e31584467831d0e260e241c6872b0c86058c295849b086d05560aa8471114a22ec2b588c9118e233c45f84751e1915ae46488bb07120e3446388ad119e11d48ea8713063a15544098f9f05021cac45986430ac612a421b444b8e2615ac201844a82ab22b42388155114912c66e88cf7043238920aac16302d222ec4438ec710d221dc04287990f0a03cc093833d08e601ac05281552106033c35588c888e322ec010801b08e222b40b180b702d221a44438ec70026006c0b4807d071221dc258847300d603cc052849f17e2420a295c8b3119e137c43b44b1876622cc43b84690cdd11c645688c70a5622ec20988a50946143c96588110fe642c433688150fce204c7cf8553080611c41d984b10e260c74395864310321b542fc815f1ffe01ac43444b18026006c975887b02be01f4258887e9013042481f452b91662294463867120e6222418d82e50b520084338820b117611c42878583103a1f5c40488bb0d1a008400d82650a5602da404c339273914ae346815f06de09942b38a870e1e11c42878583103a1e1c4098f9f10221fcc05091e30a4614ac404872a8a5721b4137852aa0e70b94338876111120c6c19b85a9004219c41058e1b19b6084c7224f479c36391410a8ea69033231c43b88ad08ee0cf440c4f158a2e4272608d23b228e49325dfc36d20e5221e28a909c9013190ca3b46718ace0e241c6922c8cdf049c079928e8b87142478a44b190da01ac457444d814a1c5423c844c895f049c86940a998220a5c8d640a78c923d142aa871308ea15ac093814d014e02a444388091e8e12bc2588bbf0cde19c401985c2a1230d6c1c14d85a4823612544ca89055243aa7c9c13f1f251f0e37690c689bb03cc26e444d8f3a218c3cc87f90ce60d2c848844c85e34fec26d93831022204c3e182f0a7f7155418e8713067a049c7ce87950f8a0bc67cf82f1052e1a129fcc71b27eb15c42b0812f22014ce6286832726714fbe3888848982346b414a8c1093ab079c4ea53e58a8614f42824fff8a1e3ffa33ec331061519ee33d85930cf94f8e19e8a72a7bb157c2c652ab8cb64aaa9e6c3951f99479631491e4a1db02ec6874f0d8aaa3c3487653b79f92) (ReplayFast.packedGroup 6 0x1a5aa26c4831a093eb63418faca0a711a482953f386e21aec74340eb81d6011a09bc30b026e0c424ffd3f313fe28227eec48b1fb9274613b89d0a34304d41b191a09f733ee47e151a1a34242b2826c3ff2099510e25993b90fb549c60719270a883117c04245838e26160aa1ec17b02fa097aa1dc3950cc550e617088e0a70f157c9c354378d1e508294ec33f068a258a889c2511d09211e1a28846941f0d0c19f8a0e8b7b1a0c1c691130109101623983b320a64a749ab84050b795096725858b1ca1508624886fca83702d4a115127826a0d8c89354198de22c72a0bc7571f8947ee32f91faa82328d419d8a68a8170dd474354098abe501624890168ea71d9c3a9540186de099a300c5df0c013e867d093829f871a740428fc2a70f127c9c353fd80d611cc0674f879f0e13c49ee53a1909a51ba01cc0391d7941b6865906d27414fee65f8c5f018633ba9fac64d14114fce4ff864d161d4fa62a38549061d4f6e22693a0a76f20ec9f9533d8d5238f2960c347258146762aa8713064246727fbd0e52841136e1d288112842136c26c8ff6a023404489146758a6e151c21c45bd8cea16f2851c65321454c0e2328084a4934edc42a51c78cae080c122501184ee49227dfc85f2022453a7d7c249047e4ee497c4f6d812a0c0a42ec7111f5e3efc42e47eb8ce61c442ad864908063db43f5884d26791a5e2af8ff280731a5c01c47798b56167c3bc512d8aee0a2c143946b0dd244b26acc17f02f235628d5c2e105be239a6ddcdbb2356088c1128cd8a357471c7214dbb9b76367c1148c8aa2931b7c3864777a29236a41138776a2930a4c14b8dce9ba7374c6d682ad1d05401615b8e329b5331fc6c7822d1b5138662cd90049b0746ac6c14e1599ea0a8c6634df589de13c42fb49e993d23914a208cbe9b1314d429c8096970b37f465b821d1c7927de71c8cb3043a37e24f6c2130452384a4f4cb851c3608a465549e78d0609820e9c1d31b42076460441d383a60734614499787160e3422e808486934c0c4aa895f0692265a23dc9e913ee27b423d89e68d071a3c0428682995345246548cd904263862654c229042232a25cacb95054e0a547144b959a860a446a04b858426084466d4b4b96962e545a2821d16fd2d2e5a58b8504522d025a5c21304222d2a652cd8927b632941098df4994b4f6c70a822919494f6e115822d042a326a946c5af0e0a009c14286ea992f168c385928c98f731ec64b4f57842638266a082971a9934f601e81e11ead34de69b8d3d052a382269bc2af052e34da9d3ce03195208b471151e3a3c6084c1108d4aa3c7319c10a8c72a03b16644768f7c9bff256c7e54d8b841e08946554d81a74e368264bcdff192e08cc6c04c9798fa086c64b4b919916084c6c54b7596ea2e4459e4baba03a478c6984b919722089c1498baa97230a4c5c84b75a7b62dd41168b6aa7b70a4c1198baaa79f3cfc89d81baa74f381410c8cbea73b399c9aec233197d2db614b8b6ca64f32346d082131b19409e1c0873b8e760ab41578d308b3316642cd902704154c460f18f72a61345bc62852eb85120a1c2d3801d04154b2e06580bf18b94aee8d88227044a33da82cc59720b14abe1c08e66a54f04bc188494380d6250a6ccc7170dbe1d525fbc30b17ee0c423a4c5470e9211923dcc1d303b236622dec5bd0f714a562aa8281090242e2823c56321853b9e77380f3208d0c5638d83149bff31ec6cd8dff043232e281dcfb31f9240ea947cccb1b5a08647055275a39e255c19d89629ba70a4c14b8dd285ff0bfc9845269a4d238cc1498d9ea4d30ab414b8d8ea4a332b414b8cbc9f5704241b490ac86cf0d9c7d5521b8d46486a920c5bf00660e4a916c5631fe548662b19016a0971c448255175810a45d434f520f8baa08f42ee5135a26a14242868930a2f31c5c38c8fc322f139ce697931315110bbe74382ef1ce547e60bd817d04c10bbe1778e1aa3c70a546d650cf8902433c8ad51b39f4e28e28d6d3b90cc14676a0d857ca23712347865101a7721b4c2e685cb1f9543ce2d881af25b943a628a9184a1bb14648c250db8de228c25d9c0410325019e0338666971b12e48ce4b8b87d241425c4c22d17652e1e2df8b838d4e189c2108650970315042598533213e3ddc1f3843c896b05f425b84b50c6a17542d846dd838a47e22dbc5df0b6e076c36e4b7d8bc63dd25b2c58b0ec12d6631692030d56177c3da87cf0ced2cfe0ed92188cd73d743354b2d96b22d9459689d517022d645b28b8916fa076c59f90dd170e150429985d5171610fc1168421138e06244f94b8196b22d945c18b2d21be2e3401e825b03c2436c14b8b80a1bf12dc2599130a1bb12cc5ac8b651eee2cb41f4909f17061504299843d047a3c72596cb3f165a03145be50db896e12e427b84f9051a4ea41454b8396fa2d645b28b3f170642a40628b2ca15312cc25c803d2151434e0208148a18f00fc9e950b18b7606fc2f08604a15f0f1c041402d879e00b2797c4b709663cba5c1c5450a6605225acc2a505562d645c150a9823203ba5acc14116b1423e2b3843ca107158c21e50738bc647fc817d3c90cf137d61088cd49b1336246fa8c97043e32ba6fac235044237d26c4ccb91bfe087471f4c7b98f6089411682131b1131ee63d8c89041e329263dc215044e31ea814c26f2271)) (q (ReplayFast.packedGroup 6 0x24a4491906d127920be24c868f1d3616342778463014249640648cda9033240c03688e48cdf15847f48169121e2a445258a850cde11fc24c8e9a8feb1fd44b947858f0a237c03688d68feb05a4a1c47c59032027466d44a5894a4d14179478580d2250a252c78505034fcc25282808f0b0bcc3f485611fd205a43e287f50f0a23fc16d8a108f0b049c417945905b61c4c5158785145d20be494892309be24ea3fac90f149619be5488a850cde2a723e2c9730f8a0b6c4ab47c582d22382270ca4714363e9c55742f382de23d43fa8101132a2ac45348aad024e2c7c42384e10e2a1f1c13987c504f60bcc0fa89d3034248bc37f882f0142030c05f82631d3630ec3478079094523d69a3884f955a0b5451a47f5a7e612944b7466f876619ba3f2c1d11b79022e0b587e5132a29a40938b1f06961c54607808a8fcb05ac026899514d2443c9608a34894b0dc49038e868897049ca27428192ee0dc44a9895d1d0d096606e850d2279022e74383571469013604581670099022e026808b02d22652045c04d02d2022c58b8aad163a29a413b833d2149022e546825915cd013604590910099053e33389ef1d4d04962538adb08f23a6a045c04d0116049412c8998824b04940a78937094a29c20a7c14f067a29ba0a7ca6f1d0e3e9c22541258fca04940a7833d14e9053e743814f12020dac16d8a12829f049c13b814f06d64eb2092c28106720cf48e78709219a09dc242866d0d3a40e4531812510750a062ad8649050223fc07982772746213c0a742818502215c3eb93a28fcb09644908a57094b0cf416d8e8708970dac51c425984ee3912045c97302de2a44559856101162ae419c8bb504b2112c525834726b62872225cabf094a3a6a12cd3611496156c093844b1539022e55c8e871496456c4268f45201242641b588f4809b2c644c98e4504b2258413b8e45009a3a9c12c896119b615840458a5d16364cd42ad872b109a3d143f28a4f1226049c07992fe8fcb0d2c5254259809a09643f289990fea2bbc49c8b2514e6402496c855b27651fd63fa8a6f074a213420a82e1126d1fd617089208fcb2a3c55b8a4912e24e8455a4259809a3a9c722825904ee1584045c969090a3a6c2c3808a84b3391413b8cdb04b22a545278913157a299c8044259952209644268ab9082b156ca3742599e8a0e9447e80bb28a9022e9678bbb25d23aac89c944302764612026ce45009a25840458277033325a43248974811729743248a4d14f20cf455e404d9c8a3a1c026808b13322ed45dc8199164629bc3218e45024e1c5427087c505e607d410a8245140d0666547890d156e29245418ab51ffe156c2898a152012049c1d2871500d6138c3ca87e507a610543b7408b9c8a3a1c02689990ac2146c2c6846726c239145da808b1646190c0cc825914ae277c5384259824e1c5427087c505e6085450489f109be27e20ccca6f0e2a049c27087c505e607d4122408b951e2adc5248ab51536049c38a855b08061fd2026c37105721a9c754825d04b2094c6878de51c36013404587b30f5609d40cc496192c244649f18ab69637293455e4a5d96362a5419e8a5c92c325c44ce833f12c144661a2834b149129361a5834514992c6e1a2834b14812c660b5899294cf44648ad4993a7ea190c722899319b6032405d80c51d36343c61d84ab22c60fcc75486ab1d41264e58d8ae714ce264c58c93a18ab60e949d05489824e4d029facea7163a2ba43248b1693df27bc58c93f515d53dee1288e8694073dec90149efa912280c32489eea7ab138409393d49893166c62453df8c7a1c823fac56f0ede1e543fa93de903710247a8881b27d15226325864f15cd35fe9dc943a99fb1c4498a426d838635fa0c1c18304da33f2075c20d01d54cbe2cd932e92b7146478e895b27252fc63858bf0924b249449b864f12412496325864d1249521e378893a991332241508cc69edf3dbc325864d15253dbe55a864f151d03ae4e6914d27723dba071c0eb01c552163278cf6a90709ec1718f1f13a5500e28c94031f9d0d361a68c0e8ee701ac03489b0865f0cbc3b954798e221c4c53b47eb88da1faaa24c51902024374a248fcea8eb116412f54739566192454854718c922612a35ce35053e3682a34cc1f0172340a9e4c5e3033a4f2433b50d1a1a20922634c4211d4d1fe60d289e68f331fe43cc48e980d601b4474446b867a31a21c2c46b070919e62f18678a1e31504878517d932e45f290dc5b52435306610d8c18860b003418245bd871616f2920c4212481234e11d88d2806f16ec01b4dd9802a3762075c51901d51a0624b8680976347c45d844278ab6109a25fc551097d43c629a90f0a4bf265c92f466f88de19ba9a7c5d1269d13861a584e0a0c31c2c83054038dc643727d6c68328063eb20d4c1a90591418627f870520c104e609c840b1fc11fe63fc905297e702ec5f95287a5124a1c3588ea0a8cb3c7460854638e063f02a30c36f0d25517621a924ca343040c8d0529d85c224ea882cf65220a4da23e6c7090f99344e72480bb1a2548de170893c904f4a744d040e3893a48dc2058f49073212740718826a0a7100c82945bd8b3a16b42de545992760b6c51d54579fa21d52981c277108d45e61c5838d26051a4e8bc8692a8a324f487188fea89f0cf40a74f2b873210ea3becf2b0efa) (ReplayFast.packedGroup 6 0x3a9c02682f3006213a466d81731c8a08b475086b10826189c2ef921b105a1dc413f8f71101a1ef403f8de5038a1b748428b7d0cee09e46878e1b06863dea03fc03d00aa078403f417385e639140b981f889d300c44ea82f285f70fcc27441e58c52022e88f909280633a9c7228dbd009a104c66d8249006237940f28ea10d6207447a986270c523aa41278e1a806300c472282270b82013420981b905f61e7c3d28f710ee2479404541e585e636f4722822703ca07344d2408b8176425c045462b9c8a502c1c189e28b7b0f9c7bc44e98d8e16f21dac4831585021e2f08605103e424a027c24d1bc901360268e91009e336c17983e9076901360278cdb05e6021c01e8e4502e63a9c068804f05e60f1c0438cdb1c8a05cc753861f07e63a842dc804d0af218ac70d80890176343c2748ea924061ecc3c881db240118ae01e88bc8c3f39140feccdb01923a6a0b9c3c703fa16fc920822d0fc203241e480bb10663a6c0448d0f02e6386a045cea90116386a043c2f319b6013c1e3804d0af236f42e380871d4e39140648e9b07e63a8401b81d10f4a207c05d92011a1e3aa4274c6c322c50f260198f5d0725021e6de8033078e07f492082330fc21f8c4198783013e02240438e1b1a1e05cc1dac62d1d3505ce1f982551d42486c754404f99b63914179804f1d22414401f9277017641d4687404f85e6391466d83b50e6a187c01e804f01a3083494d404f8d42032474d86cd0d863a8475485b9009e1dfc3c88ea10bbe00f405d8d0f00a201fc0db8602809f00f402685790176343c028907500fe128c0db81e10886115c6f2810f006616e40268bb7176a2ee45dd8119023a045c6b185050dfe19bc04c895110223ecc02792011046207c13f880d0f7a2df433c867b167e18ac7d8404f82e60e1c28783c9072213a402780d101bd19be04f80031a29187e39a86a1076a336c7228dbd238a171c0b887a5103e032474d86cd0d863a8475481d10bbe180a0b8cdbd02e200dc0db81b91d4237942e485eb0c3d0ed666d82f30cde3a6c39a83b51c8a01342bc84a321da00f4028919903ce01fa1dac7350cde336c1798065009a092475384211c8a08b44f2850f0d423a6c2df8579094602ec94f84431a1e205422c91990fce3aa42fc862717060f5c41683b527351cd63378e9b009a15e425545bd8bca16f2337ccdb0c5b032472245bd83ce403223dc20d0ccd07f620e84211d3607e61f48e9081170954687404d811601340fc81fd02d215847f4808305e730ec72280c519b507f60fe816b137639120fed16703fe15840978bb717761f6c2ea823e83f3022c2b0804d025e2edc5dd847b02d607e40fe89e30b7a3d1c10b839505e516f60b589e31c8a08242de8ea705e647122dec22d19b507f6026808b08f607e472281b70ac204bc1728bb7177607f41ca862d1c3619a42e985d51d2236f47ed85bd0f3d18b62b0812f176e2eec1ca82f30ac204bc5db8bbb072a19a430985d1222202542a6830916290bce2ea866883fb022c026847b1c8a15847f486a1036e0b9475381fd05e6502a0fecea71c3618b46de8f791d2207f466d462d9832336a179cbb717763db422182f283f3391435081b705ca08340ff8e1b03f209e43db85bd9ee207dc66d447b811601340b581f9036e158409782e5176e2eec2de820d03fe49fc70d8e450c5a11ec75382410e6a3dc43db82790d4e1acc9438ea91d36078c2f294751e4918b60ff856105ca18b423d8ea68c5b391470d820d036e190c39a82411ee21edc13c86b10d4e3a8475481e704ba461a2dec9e30cce3dbc75341f99c8a18b40fc447b825e2edc5dd87db031208fa179c25104a6343c75486a704a6092c7548de50c4e41ca0fcc1690ed1022e04581f9009a0bcc0af8ff502c2478405887c5235647841af82b90d4206dc0d08e451bca16f423d83c70c2e3a842f08f750f5a207c85886051b7a16e478e8e9088f7128c74d826f08f516f69df85bd224e07fc95b871d0d121a0c95588f485e70bcc0fc44a5878e128a179c15f02c20bcc0a7c15f0cdd022e0fc804d029e4784045414f809a07e40a7808b025e0d8c05a81ff1df22fda0fcc04d03f243ec87b89950f9e0d7425247cfa1ee213a316c35d281512967438aad068a2c7a0fcc04d1c8a43d40b781f928162ab20fcce450fca06dc026814f03fe386c0458443041a0b943fa8d0f04ba095c7548de50c5a07e42f190930f661f3c3d5867927821ab425247f59c8a1f9406180bf09491f964e88aab04ea26e2252ce9b187601e4255404d809a058c02684a50fea0da40af816120d20424094815d01621f14a058e448f8b0ae43508a8d153211bc74d84a31c8a1f940db81a10c2e379475085e10f891f9648589b900d230ec1f9807b1d4200f43f247f591be0134481890d0fea3a1c0ad89219a1e391405d8cda921b0584179490382be013246fc4a5268e237a47ac1890481237e026815f06de3a1c0b0941105e5235e12a86d28d171a2c3a4874c908f3f9c750482f9d2231a466d44a5809a058c04584a500991fd650787f514d912960b084a502be41a4337c66f12611fd619d8a368cdf0b6c51a44a582be41a4179ca1b05b2242a092c1290d0d022e2538e9b01162b9c2378afa8117129c74d848502490136026808b05e612943fa866f05c215847f4816911fe049c19e882f1232))) (q (q (ReplayFast.packedGroup 6 0x50409e816302d216242c583810ac2291c4368571062e3bc438484e3066616ac9b489e30cda243c4b9819f28ca28dc7eb8f4903063bdc0f7419fa2722a543258727109a21540cf880314f1138e48784e309661a5a271c9ef1529044662581111ad1054e48988dd09c6054a223c44712ee2a8455480a508f2463c98a85291099111e22384791499148e2ad812709b9138e99a890711ba1cdc4308f6109c625ac8468a4289c729b44b684af1489111e388864b120e1ae441d883d0fe63ecc7cf873328de138c2918559088e2a5a0a9cabd12ea054c54f4a95a2721bdc55380dd18ea2fe40638d6a93df292c4f78aa4950733b462780c51cb129e64158a96920f19cc4834a4d99fa2a5a3eac7d5122128864a0920d1355060e4f182710ae228847b7864b0876501421e8975153e26fc78e8541081602940b281829443395465c80c7184d241e4838a9719fa2a7a4a9c95316f6288251bc4b31afd28361c08a3692272af45548a6d1225237646e8a0d14da29344ba4a6da66a4c52506c96d069629124a9ca0d12a5237647e834b11b92576035897e889b1134846495392ba254a523c16302d2291c4f8837310da0c5c3af8a6d05c229c4539d4390f9309dc47f8127067a49649c680a10f9224a2538c3730ebe0ccc2d5943914df23c449484790ed24da433686b9033e20ea536c9f110da291c18b858b05c209dc533833328721f4e47f833d06f2248c7a787d294cf199c478854f1245291e0b48a668b5704bc2b085710922101c80b843900ce0e242d58a4694cf21b46b04a638c92105252ec2772565293e1068336948f101c80b8439189243e403385d3209a18bc27a86fc8a9f1214326854e946f21b43af444b81e6112a517c40b270d286e360899690db27fc3ad886d02c625ca436c9ff0eb621b4509c169121d21b64ff875b0eae2aec55c8a1b14262a9428a8ab91522156c3888561062e05047eb923b1e820e3c4268855074a1fbc525833313c651949a791850c9e027421286e310da032c5f04a1b9572127c5098aa5096604f40a086979fae3d24542806b27161a5c54e847310fd284e3888317262927fe0b4875713fe48da501c8e1124624a47df84df11e20ccc47f49ff93e205a40b18141140627fc1708711062e238449187d70ab63d02507d14f1ff64e7a501c14102c605a450182e11fae1bb47a487110ac20c5c4708919068a1f5c7a087270a4e148c321941512520294862924e9407058c0b489ff85c2215a4fcc0a514c5215e18b88e1125a156458187d7868a213442b83a50fae23fc9cf833311e127c60b4929c93df1c4c98a49e58ab62b924efc0c301922f424e8c0c718ad2716542847f152126eea2f88e6932723a44e248338c3e20ca49cc5971271250e278910092731684334493788de120c54c44e98d3a02140be84e8909f42dc28248339d2630cc1e78e888fcb20cc3f2884e921b084c66849038ace475a47ac38b071a5102419c83318b11e0e2e4878291bf05f4128919e909f340c05e8e3a906732bc0618cd0905b005488b47f5801e0a1a229c45301291f9606480bb1a151f8e2b390228f9f2dbc5c9822516911f166358ccf097a33620b8c171183e32bc0638e3a8f5331ac14a8cc08e9711743a583bf21cd06767f6819c8f073fb43c147a58dbe4a8a03fc07f1c7a077c60f42fb82da0bea3d1c62727911e861cc8f428f074a043a6477f878e12aa3bdc05318551dd601e85d886ef14dc1bb47358a6e41f233dc539216919e62b38ff28cdf0ab474c462d8916402a30fc61f1d160f44618462b81120f2230fc3cb079a30d2301c5c71b460a5469245c785260aac6a845c1a3560b8c48745bb8bc216ec301916923d5164e74a8db304663342274c2530d250eae4ff8ae4872f178430142fba8d232ba179c6e50e19045e08e81170a0907e67bc92191eed05c60fc8170851f15dc9634281820605720fec7a9072d07e606580c519a107de372872083cb0c24374828e83b3216c16741d1a84213bc83b4195808a10fa0b2c0b702ca06520cec5f721cd05ce84f83e7166105c65ed80c9000905b60b68bdb01762fb20b6c0bf018a31620b2c059016d027e0ad816e80ff076c0ec8c34809f0f1c1d5404d8bc640bc904403782fa0ffc56440318c5208843ba40038c3e0bcc0018031007a034401880030baa0bcc01e8179009a336c2188e910066391420980371d521b0c17d8ea10b72013c70d8089013e0f243bf877b078e1eac7b881fb03ee164c172807f1bca071436e8f751a1e0ae422c9075010a12a40b2816d05020974349404f806e3aa466d85c11c8900de0188003009a336c2188e910066391420980371c3608e4315825121d900de0448a03013d000e018804d19b610c474880331c8a104c6de91c50b8e000c3bf87a11eb646e40b8400380063aa4018804d238a336c2188e910066391420980bb013e343c0448172800700c402691c51b7a336c2188e910066391420981e51d42074401b85df0f3e1e8c13f8f670176027c68780030112386c0ce804e83cb00c402691c51b7a336c2188e9100660bcc722841307e605c43cf87a304fe3d9c05d809f1a1e000c0448e1b049a37940dc91fc8063391401881fc82e7095470d40319d4e13a475085b51c8a1ac401882f3009a104c66d822d02e607e4754807f1bca07142f081e51c36170612a90ec83f3) (ReplayFast.packedGroup 6 0x29ce8de8e7484db152429c8438837306e4539901b04d929e67248c43018a33820dcca73181206e46094a739852406c6d04a7188620922536ca6d26d929be8e88a6da902010411f4a679b5e0a7c7364a63927a23e4a26892294bb51b449d4a4d85162a22523c51101e63f648b8495392a6298a522c22d1c7528de317869e8fff15fc40887ff074a3fac50847ff92c61ffc4ab498393ba441c5054487891a260a1ebc48d04ea01b42ff848723b60f5a509c7592121283647c91071279280e75982e91c4115ee23b8a9a890f15ec24385ff181527fe01e8efa93df1a8c72b49e589e21c0c8c24977896648b24b6cf7921a1254e2409248928708bc64745bb834a093ca2b41bf837e16ea2e0c1b70b81206e205881a92274c345c548f591ea45fa2e3c2a50b8d05ce0b98f78920f03643b348dd845a2e1a09cd43d1f59007e00f813890db45e4770486386ae4b7a42bc5ad2519214e8a58b90805706f4015455d8aba43a2404c0d92511201605a808521551c7e38f90d49007453498389cc9003020c03f4379868a0de23ffd04520051f5e23b8a8a8fa746c495d935d255d1f2695d939d23611e5e6c08d8b264d1e36426903b10a915b665582331b1915a61128c6486f30de43e885691e8a3ecc29385250ad91e2e6a58e4f097a3992396c5551f411c562aa8714888f111c1d780848e2b43648bb462392a23c444a8848310261fb49bd45578912120c53d436d86da2022297c68d06b647e43ac868d0a160d6c87f86930a6e250a294cfa711fd144e378892c81b305ac06c450d80d603cc06e878d1fc90ebe34e933682a72f9c5f2829f17d50366286856101b205a41d781530ae212cc598851502c604f40a092b5247e169c38187170e9a1d3c2a6845121e2443400a800d206a0f6c796836b0219143606c8169075e054c18b850d0a2644e45528ab315722a4448785571056192416c87ff143a214c7b2872d0e26292a289c16301b205a428683af02a60c5c2898f651de1144e94e8d6105c2238413b87d28a1b05a41d793451de11396170892287a732fc1e98e6689bb2fcc5f14449813a52121e9c4211ca10ebe0b5816902a60364294852f121e2aec525871509ba2714542806b075e144c0b1814112e648ec846834b071e1e5c3ce87e710c647d41e943af8a5e243c06c852909ba2a140358153138a2a44552850d072203742248801100a188c1d783d309ca3f9226ec5611fd24d840b18ab309ba2a72297c52905c223fc49e871502a6036449d81631406238442b8a5d1662126449a45298a52054c548890f15760ccc55c89e3013a054c54889e30c9e036418b88dd028233dc9a78fd68a530ccc0a9929d05c2248c49e88f10e22453c3eb816311c113765258abb27b625ca0a9c16902d613740a9890e89bb14a40a983170a5e058c26e893b11c21f241998a6e8a5f14a413b815301b23c140b1852f1232122c49480d90922396a297c8e10a5e24f2294c1530f1614a449a478b82a624a40a9886102c61e2c401849f1269200e23980d91e0a45bc401486182c650e23c5c0d91e0a2462223c36b0d25054e0b182e10f160364782890700d6122c223815310da1bdc89c8c55105a47bc42ecd1d10ba33ea223c55f01b23c1424884071662314421c803f201d054e3c582e102c62ae418b844702a621840a092e71fad111e18b833313c6111c2af886102821c74874490781b23c14542486d8abe21840a0871721d1218606c85711662145409e8141202610ac91f478b8f160b8455944dd81b2137242fd0c12025217605d8e6a907b02ec0648d168f1703643c5849f1f8a13c47c3855f271220ee2a38fc0900702942398c511a2e20b48f7478b8f163584559478b8f16036424f8b3110060c5c17088dc90070b8455d46bb8d76254a3c5c2e115711ae66708eb301923922333c0f300d63f4a294c0d920ee13bca1b44dd8d3a0742088c06b0916314206cc0d910060e0450940d9907a043c40185610702044403280d90f1614a407986b915662a442ad88a1114a3f4c55284b30a2a3bf43338a4b0e26049c7d384dd143a2a743848f151075199e19988030702278c33388608d73036435c47ef8ab227923c5c0d9021e15841c081110ebe1e2c28a8efd082a01f427187091de11e2e29480f3107a200c1c0811100ca3f4c552452982c6200c1c08972882b05047a440d9907a200c1c0811100ca0c5c3ab81630a522aec483897301e62a442ad80d9149621b450a878b109a13647af40d990060e04548855b1142158428a81111dfa0c5c097833313c6193c42e8415143a21543f7885f153a1264347814121363f5c95a925f0dc6041406c4529821e1d5c41e880307020c5c29489079576237667e8aa490db0e9452548618b16153a41ec3811572200e41e816302d227fc18b827710060b8449d88e10fa60ccc2c58a669007200c41e816302d227fc17089f114e20c5c539483d82d227fc6b0483b89c601f2401c9ff0d7114a6088851502823f5c91f92b51e9214a483c47378c96193c4c14733840249ba35cc3810ebd1a5e77582648b572d0c10c8b688a531b7c271c05300ae3cb20c1d1c3022d04460888a4710da0e045594111828204f40b485890b160e042b08a4710da15c418b81831572243c271833328e62a444f7848528860442271c9e30cce153c548419f8d3a4f6422e4183941a)) (q (ReplayFast.packedGroup 6 0xb844f1480182d628123c9c1270f251ffe3768fb688970c74225479b9586438a3c7d4270ec1160e561857e872f160c2e341c983920e5a395c6a30d4a3b22338ce1f1cd23b5c35a8ece8c5b18b47298e5d0d4a397a316c62d0d5e1aa4731462d93de39522e3cec50d5a1acc76945838d561ad476545298422319425e8c9e8a4b08a410e8d35097a37e226dc4090879101611a8e66876b08746fb4385844238121abcf1d1bfd0d362888555148e0a9c157872c866b14448c641d9801e009406a81d885c70b8c4d442918b8e0a9c1488d22861b122c72d42598a3206348ca85d92725069e8ca8248824714941a640f5876a136a01ac16b024605844cf803502c2048c4ca4035824603d40b081a7066a0d5c01a898512a2204c304816711c21444241925713421c4412c8565070a258c844919d0dda190c18692991a5d0c3643b82e3048a2524100830c870b0cd407a835702ce048c0b0898512a2204c30482590906238443b91f124ae1cac29484a3070a257443f866d105a47bc95c403581ea069c0b383350cba092412289cf0ce2159c2aa92570d42048c0b0820d06ae3bb4100896328f221c443a89a1131a2384190915108ee14443968583131e06b437686ef0f3620444bf895d0fe64204202838f0142134c17d80351761069e07a8335280e05840918995133212340b388e10a2249fc4b181a7155626120d3c1610246059c470927f12c6159c4ca89991dd220543c787e70a2212348ce8f0d2112190c4c786ed099a25fc4ae943520ae3f8a091c1a702462c7226ec351254d136e3168ad108fe2b9a22dd1f121e5069e19a80f511de069c3ae8123163e0d5c22d80f309b61374534832129061f1a26ec33501ea231c462852915a61cac57e856b01b61372395c35722c20a0c34792b7035e2c3a294c33506ae458414181ff1e9a5034a40865b0342279a26dcb0b1fa60b8c032806b13a61e2430b8ad2834f048c22d927f14d20cd407a9257118e2314087915106422c2c2b284db0a52069c17189d289b71ffc310880113a5116e09181671261048e07a812308b6218c3958a7521c6136c1a585531642223457889cf160d1cae4668731066a0d4447781ff22c21d7414182e30e56275a431c45b024603d419a8b270e120d6492b8b211dd220447a2800915e249fc53a8127095e3b9c58380a12541116e091832f82ce24ea186c1a11761048e197812301ea0cd4186845b10c60d5c2aa917110223d14a3c88130c1220ac82482e30c862ac40d08f1f1316271c871889904920914969820117624b124e3c0f314ee049c257814d25522c224c5c55514ca438c55f4863865e03d41a8927b0e1e15548b8940f209113762b2936c861b048c186445b82461372197c1230aaa1374197816728a10cbe07a833506a204bc19791f1225207fc29b871d08b61cae0d092b713ce1b140c490e088b707fc536430d86e60c32091c72b021e0cd407a92570012262c93f81a70246144424682e3138d069e2b280f506b247c419a92570e1215d40d3886327321ffc2d687171e9a1d5478b845b24f9271e4d68aab138d262e3958009066a03d492b855522e2204c304851124fe20ac5868aa114c91cae19a80f524ae15540b38935091a06b44098f9f24fe2a6c47f85650e260c847de915b0e561bb44918643099a0924a1a87ff031925e604890128fff0d6438481a71e3e068443193990b461b8c2798f3520b63f3a294c4b30e1215d42b384cd07323d24990813b0816411c2a687171101137607a8335280d1346241848912f103d60b580f489871bc406e84c286a7120c2448a22848311dc4c540bfa6e6137405f80c518bd03d60b082411632059c120852901ea14445b793830aaa20443ff8f45147a268484c8a768483059c8e480f502ce13445b785551426090416c8956848314449c1812f0aca0cd408582d9147a1c44824864306a644a40ff871d211609049519298942723840858a62941b28348e845298a5224ea07ac0f5146a2c744ca927f162903d60b38ab702ce49fc19a85550a52144407a93831022204c40a8f451f3e1e3c50989571422049c7de8321029a3f8c050806505f5284e0b3927f05b214a647c852911c1283632e867a89a3284c0b08167226a4724885857f1026182450684d1152e1ffc5bd893c941b442c2bf88130c1209645068a5c84b346444c288e104b2263a506c57f10261824506882b1626441c51844d1a27e042c06d919109a2263a509c16716fa472493f816102ce44d419a8ac30afe204c3048a13226a2a5454d882b161a263c5328ff714612df693f816102ce0cd458c8a1316f92c6651a8b1916392df689a910b0afe204c3048a9515362dee4158009131d2a5653a8a3b152a267a55fcaf316262afc53b4b6f94ba267a1c2c9a1130a0e144c64b3fa8322c2a54bca75152e28ea592c56f29124022591c0d30a092c6e03992cc9633265458acfa714d104ce58a8501078204ca58acf0f08ca1524140479b893a3caa041c08325ca391c3cd4b0fa5565032512c2d914492c0e71a82eb1c092bbe36f85049587154c2a88ae4957f120c7864ab792760b6451d4ab18aaa26b487189d8955719248ce4aa985b228b2550d15106422c2c8678ae4953723fc49a892d223624c254bc99f20662c9a54ac127068e3fdc8158b0e890f120c2434a7ba65235623fac7f522d9) (q (ReplayFast.packedGroup 6 0x66c73f40dd87020dec2c08429006a03cc198814102ce0d2c49282d90f1a3f549f087090e2e4b749518d3d049e4b1460d80dd23c50d2e01a80f302ce0e04198872302c204f40a2814106f6160478e8429069608541168b5316a232ac63b8f5101ba153497392c486970f4c724898506962bca400d1e31a751ffe6b882971aad1f066d48e31044a331a3c6ca390c9a192c51647799b221cea3bbd16524d916a62d482331cca08942d44581885216021d5c03518f603ca06ec03501e6249406e83aa8e474a1452b864b14b5186601a80f31b520a546984611933619344c34603844a08cc73282a11c6116be2d48c89054216b61138cac8b5333d41138cbc8b4b1ddc93444718b3a11c4237847715cd167623c8485091a2b6a238cafb09062b721c5c85322aa367a1c4c389048f091c45043898b5216942d781790b3e05fc238817f02f20e2c466859d07120c5c30188d10b5a2252301cfa90dda02a22d6c5ad02fe05f4097831506c2091c77845ad8aca16bc86e45a982820e22238c6fb01510e262d781790b3e05fc53d838905c221ac07486fb15110e261c4838b08e21696439815f05c2219a238c17902fe167444a438987160e2423893bf067205f40bc85a510f2042c45a8553090634141ae88908b4b0c9c2d24471a7a21c3c23888d510920b8453d88c301d221ba2d2c78d0aaa51bc321814c8b3b0c740cb86ed21d612fe0a080a887170e2c46244718e364f421c6d0c124990e2e06c833287130d8c9df41d583aa22ea1bec14106650d663b0900085230a44301433382fa05e4982914d01e5091e123833306fa00d40be817b06b21de41304359806a03cc0be817918f50cce01a80f302fa05e43cb4247806a03cc2d7817d02f205fc6c288811511021693d80f2804b004c0be9114804346a41eb401b866603ca009c8cf0026221c4638555213a145c4568389235e21a42b2931f09a6036c00d88a502c221dc0358a468037004c1c491af05c221a2009c01b0026233a00dc359010a00842b093611159004e00d86111192122c0358012803711c40104013804a0214010835902d2004c00d856126c201f430880d90b5216746288c3b09221c8c3308c52804b0214010835902d2004c00d856126c201f42ce85a50c22186412385ad0de60e2476c8c551d860f3c01288a886b30084042838b06b2126450d4359871616742d483590cc10e2e0108f310c220e2c25f931c87170084798859d010a440c45680211e62184412383730ebe22cc9fc88cf048e008406c838911320c7446486491d1a0e4445f4247804202141c485a90b3a1f0445388c1006a03cc1238669116e0e2c3ad88cb111602742a78ce5092a0e444574247804216a42ce8f31048e198a1c5c021010a0e341c587ff0932421a3ffc7c1114e00d401085a90b3a198c798888b10011f064528611004200d42d4859d0cc63cc445988c901e602143ff854f092a22b2308c24700410d661ac8020897f16742d4866100420364042838d092a3c244cb82bf84aa0f5a010c021114a44ac46382bf097e22cc042838d24c222fc2e188ac897f232401087670b3a16b4379912b00490afe3e08643118e00841c68567225622fc46788a5097e21549ac402584ee39aa010c0350b52167415f8663119e00843ae802511062002012c5a90b3a198c3e04021806a0afc01080130b52167433185ad010a009400d861124521a749299369051520062d6859d0de644ac76e42bf919e02141c69261057e22b401a80f30b52167433487ff871222fc459809d2495091e0428499048d160601a858101e51f4e1e58c408f83159ca3b4611806a03cc009859d1efa31ea2c0c3810fa5124e93f80f287af3294122c24501e50d660428389071a4a4a1a6cd8f1b3e0a8c69043379586160215fc0850926091e3478996829b091c6c280f381e642cc16a89dd069a282c400814d06e64de419b40f3829a0afc19b88f1141203cc1ac87ff21ad0d6615f89e081e70afc07989e0857f0afc478814d141220042889383102618242bc882b1402159419892650282279215fc14d0662278c1a682e111e5065e2aa9246829b05340af83d6829b0534400882d0c22065c38493690cda0afc3e082cd02ce0d623e0c16711b10afe308882d032e1c24a098800832f20044a789dd105a184443889e3068222344fd80f90af2042c4f9895110223d143e093c301420d94932869d22421bfc13d8197057d21c60a6816711e118464a7861113c228243ffcfa713b918461eb89e1020220b4504816713c62004235939925210f5e0a688f086b31844475414d905a053409787ff10020d847fc83590966159473891050012253a1acc80110e228020a6c9e10ffe0b844f180f3905a20042888a09270620543f388111e8a435c07984af024e0534050910f100228242aa870906b215e44fd8a0725424fdc9f68407134a0f5c4f5482d869a282a3ffc2d913b90d36416894f14121ffc4f1816710021554871871110ea28042b2873113c223c4004812f066214441a6917113e605244c1806500d2412432480ed134a4f2c50347ff900215544168875140215e41b9834502de1e343ff482d905a057c478482d82c220b23ffc7ff24b921d643a89e310024fbc504487589760dcc91948718aa245c4409860910562822431cf4528a92006502880113c605a417088f0905b) (ReplayFast.packedGroup 6 0x1d8418b81410f8e09ec14a8bab285e1e946ba487581b20b7c4e982e112620b547c18a348ab31bb492e8874862b4da43848b9106290de65e889ad06f20dcc5ea4379935a006c1bc8bcf06e6036418b876117ca1bdc43a8b1d163e2c2c1a285591d760a5417a8e8297cb05140a0895b28062eaa1bcc9ad17ca0de25f3d3a9059d0de64d68bd106e603649ba89ad17a20c5c1bc801b1eca042c5798623164d2f4616a80d9146a26b416a801b1476188c0858a2a94ef03a486e49ad935a29dc5e782d51f0628424d6c2df135929de53b831717a22f3c53a93ef1f524a5c5324be584de006a5eac0d91e4d2f4e1ca85d30cd12f4606c8a68979f052c1b98bbb81b205ba5dccd8307160a8c1508d20976f0e2411d8f8b119d2ed6976820a9763278421f4bad8dda49748c84b918202485a5c5d2cb18ba02e465a4b878baa198a5c1c5d50f0118b65db8b5104522e8a2e3d3a71cca088465e43978c5a0e5c35885c696ff094c1404b7d8b9e1b525bdc5f70ad92de671b8ccd042638325bbc5b90796177c9ff4b6f999631dc1518cfa96db353c71a82a31cd52dae100809696cf4ee43344b419b0e32141098d968fe33bcc37887f0967b1bc44cbc997162e2c360b48934932f2c3449a8b2102be059c4cb925d0dda2acc7d48998932f0c9c559420d841a265a003c20d000d2c66106901c8f0308343c04733841a4cba2cfc20d0b3d113e106844e81e71ccc0794803841a200a0d3c1a701e50d5e1068356962b45840794a0d941a03ca536ca6d01e529be53780f294e329c40794035806a03ca4b6c96d01e524e610689389627083487c4a2f945e03ca0c8c20d0321206e106881a961f0834624495b841a256a01bc20d006d23c647880f295f70834a1d4ae7a24e03ca56ed38701e52b468e380f28b3308342cc4ac9841a304255fc20d28f92ade10693109563083497542ff841a0bfa555c20d24092a861068fcc80cf08340334a9b841a4c1a54bc20d2799233e46780f2952b08349e24a7b841a3dca531c20d26652976106934e94b70834601408d841a023252bc20d22ad291e1068ac8939f273c0794a39a56e03ca518c20d1a5128b61069144944708348274a1ba27e03ca509ceed01e5282e9b680f294134fc40794a07841a4c5a436c86d01e5281610692789403083490f49fba24a03ca222c44501e527ce10691b493df08348d449eb841a451a2eec20d0bb9278e1068f5493c308347a8419b841a066a4eec20d1f11195e32b80f2847b08f40794187830e03ca4e3c20d1ef908ee11d80f2847308e40794237846e03ca101c20301e5080610080f28cab1954079465d8cba03ca334c20d0cd1082e106820a849309240794243848603ca32fc65f01e506260c480f28cb7196c079423f847e03ca331c20d0cc5081610280f281d703ac7d780f2934b00d4079832b00050d6e1ad8692932f34a4130498da6ce03ca4c5c40b004d22161ae88cd06ba4b6a2acc5590de20d143888884930f05a43b347c5845633c23e0c603053634d410e8c668f170a6c63246038c0632b41088c988c0708a410e8df28b5b16b4114821117a916b65eb821d182900b66368c6317a600b463845298b5a14a4114822b19ca33d425e8c728a4b32a429292670f8a084c69c84bd1c1d14a63c582351f75149629285291f7516b693387c5045a357c74684bd1d4908ce14f87c1046616b22d7c6030b5d260e01a898301e50b8e8e582e311f1260e3bb8d308027004c8d0445b8026116a4aec013256104ce00981328b77004c2dd452f802614ba3c1c0130f05237e00988de833b004c0ce474b80261d2a3f1c0130fc5253e009919e806f004c01b428f80260a3a140c0130501038e00980e2925b004c826492580264182479c01328c104e60098138803f004c00f477d80261df2478c01323f523be00990a291d7004c7d548d9802642b246ac01324a91a4e0098692906b004c41a48cf80264aaa081c0130205201e00988068fbb004c3ee48cd80264192465c0131e0523260098fe0918f004c9f348c58026477233fc0130cfd230e009928a90b7004c42d461580261852348c0130d2123060098fa4917f004c7ef48bb80263fb245bc0131fa122d60098f6a9167004c78b43ff80260ffa457c0131e4516c60098f208adb004c2d840278026009a258c01307121bdc2659466843712c4a19821b0ad922b638884c28b3f167c9d848a99cba38f411a8cb68b5316a46e7444f9272113a010d0db1475001e00380208cdf03643b142d785ae28720ffc1ff01e50a96152866f1b650a9615282a91b9118761e3861c914f0cac19289be914b1d8c5d548a18026141414781571e2522662e88f3c912b46ac4de48918ece3c1a445c88b16da2dda445c293055a2eb2443cb79055a2f3a441cdcb055a3b42319c3810c6515a62b48d34905b20b459e487996c606ea43bcd37055e1ffa43ac0d9167d21ce14982ad199118ce01a8c49110218cc438c1410e7521be5bc8b53044a2e92319c03501ba1db42ea86630c6218cc01a80f310d22e3c2b3886b827a1532434cb2d1746084c5a848678ac62204269482d84262daa3ffcf5710f51cdea43892c8e4715cc2538471178518465a08b67044a2dfa2c0cd1f04263182214c87d123d0dee39b861086971ffc15782951cf903762c0842901ba0e0401a8331028235cc15782951dba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35041508d4c853f0a7c802445b878222ca219cda11a9e0adc735441181b2242448888fd1e1a242a160cb8d1115090636f8880847b00cc33541138ae64dfa07ac1410226197401a890701e908ee1c488bb0e2e1d0422d8288839f10cc78d40f5822603d421684330cbe08f40e781d516c2405437a86e110d5073e11e81cf0dc61cea0e7c1130cbe08f437a873a81eb044c32f80f5047a372c6b682b7053e3b447c08e7882270904208865b1f02090420880f5047a0b0436786c1082a0354089828d1dc60bd45db4113822608ec20882c10d8208f407a86cf082a090401a92270036073a20ac4151a560abc6e4441585560ab46b541cfa43a0e2406a803b039e009a160c1130482104407a823b047a0e2439d88871106035401d86c3243a009c00d9313039f1ba425b8fc71f26024413282c104c5044e120841101ea08f408986cd0d96220c32d8f808227104407a823d01b200d40f987230d9e21fc3b084110d821b3c120865b0caa044c07a823b047a0e2401a8731029e12ac7c08415039e10a43e1938106d61ba45db47c38aca0a1c7e3800f25791c8e12084110cb63e0411e887084830904208469b82822eaa343d46b1a9d19be35d936289c3115c89b83bb094512ae6428d871b2e37146e3808916b1104607a823d006a1044255890725d2454a255c411047a036401a89070cde138409f86870a2e12aa343c56501b21c8ca21466f806a08f42088907259e4b0c2bdc14103a9138697481d48853251c2148373137e26dc78689aa8853252c4a28f0d127d07560ea8dad08523a0a243c6bb06e23aec6e082a11ce9104600d823d006a241c967931325d21cea0dacebb1b820adc6b241138aee03d411e80d9036a1044967813d090e05042558113258602a2243c1411b4d10460da824181ea08f40a08da70d9e2eaa0dac577047608f401a8241003636441438fc7051204a40af8145002e003c2d185a7259e1ba4886868f016a1a1c92d826300fa06d40f988750e75090600d836902122fc42bb80f5047a0e2406c8b8d025205140a0903f072a41a405584110a9a1ba414687210ada233c00793990ba2129c84a887f04821052214c2b71ab510566cb82ad1cb1090654180c5190a0adc63741138aca145ca2140f58476036401a80f5048215ec089841512ae2bac00d8a550e2610a456d847108e619545608487016202ac20884e115ca4ce40af891e89c3196c2bb81290712217c403448781b209940af8369123e0b64514442992ae03642338f0b016a09940af836912de10a220ac11304820dcc07a846701b200d432e8b17091611e420a89ad27d625ea20ac0d928362b1c00d841502be249a089c57b090e190c18b848d08ee19bc32e811309c21fc400d8af714c24e5ca0f8511126919be23b8ade890f15ec12080f508ce08ec2438f0b016a0994a11836902be12241a982db1229121e120837301ea19bc34d93eb090d19be2bd824106e619744c2457b890603642428b1708de2bf42bd824106e6036480389948af709041b980f504760364241847f08de25ec56380b504ca057c1b48a25122d135624192308483090401a80d909062ab2120c03501b203d4120865d08ce190c1c4831715262a342aa855708ee2a2c79490bd200e02cc057840112d2006c3f88a4115ca507c40384d50f85090634b8897048215ec9f5888e8af71f742bd4241962e2a349f587dc829f22ec1aa40f58482053c01a88390fae19bc07a469b891a12244be466f806a053c34783890d3623c42b384b7048219bc09e81411fe61ba43708b6f01922db207ac68f23be03d4447c48d151d03d61b984870ba2174c06c815f01ea4694834852b15522bcc9f78ae490731f5c01a814f0d1e036441c8957151a057c447906912df0b6c5144839806a119c0a780d90482101c2b38439155a101c347866f0ffa447405a815f08be0f0483c80be8ffb0dcc06c89948faf053c34780d90d2f120c2428b16829f09043368643006a1a5c00d814f09061f5c23b831709062b845718a530aaa1c443fe414f8036090434b88390cda190c06c8317006a2c5c360814f08de2a6457f8a5f1602156c96b87fd867e1ff20a7c46701b2255c5768a55151a0cfc35c8369029d20e631786a125ee1a7a34bc2410c5e197434f85a30d2e006c39046978cba1a5c06c8839162d1a5e120862f0cba1a7c06c80350ec608f434b85a315620da41b18289207a374a34bc2410c5e197434f85a3006a08ec1c48697156215dc05880ab025212344b784b3118610d44334241806a1a344838240928f03644a38373137125be00d8035135a057c23c892781b22bfc52f8af522a2249a3eec48d08f22a62270c47716090906346869d01b2090432f847084831a3434e838901b200d422387dd11e609044b784e1149246cc55a44e181b2138423a8a9f14863e9c50c496f92de25ac23a8970848300d434e868d071223cc06c837304822ac624689ad88f22622120c241162d262606c898906e62a624abc0d913020dcc546455985f22ac21bdcf6f06e60dea1bcc2d512ad0dce1b9855905aa28ea1b9cbcf17a20de41b98559062e2c9c3e38b1f052e26b25e8c5591f062c7a5c8c68d04c92c7e16f89d68ab315641bc8127067a0c5c178c7130aaa0bc243ac6cb0cdd156606c82d5146a0de41b982e105be24c44e9887501b22c7c2ac89ad81b2) (ReplayFast.packedGroup 6 0x2b7421c8037272245320f7c16902d607bca1c897283df05a40b5834d03de48dc55d41ef82d205ac142844f01b21c441cd81f5153a243c25580a5048a157c24f80d90656342c98a8e9b154a16241ab859323821b2c04791ef03dd091624f816902d6243c06c8a0d01b6091423041f583ea1c44266439b889e1c440b4816b073612ac266c2e11252516c47c44ab953a516c50e439b8e22127c0b4828502d603640fa8a9d121e11cc542851b0c2e2c6c122832b262a2a9426684b11e91091624f8169050a146c30b8b1b0712036432e8a2f141a0a6499d81bd06ee1ec41cd88570d0507d6388834509561974509824503ea184c18e93d48c270b8447f44ab868a09bc19492b31c6e0d744fc834504de4e7c95987d110c623fa230c56b1509113e0b589f11571110e038906b004d11061eb8a0722990d36a0b84f1093e1d5c598855f267e03641a684410886113c807804326623f02227c42f1399110e24f8757282e147414289fd07121a3436b87830db1110624f855f267e1d5c598941709e23ddc41d8438869b197414c8f7704910a6632e843a850b05ac2e0423193c627bc21d42278ee620620fcc30927bd07a663a80c91a99071e028802481870744002887301862fa20dec187049101360e8887f0186217c5f4403781b200dc92d84990d1e118c1e084610a6a15240b481c7009a223c3ad840f0c7e0efc27f8501037a27849b88ef0837b05f40de86f883a312ac1a641c7a0b605220decef127ae48bc0c38285004d0136026868f093200dc447875b02d222520c9c8c3261d013624c868f006e05a40db888f0eb6170201bc499049a00dc026816b275e1a3c01b81930ac206f4059891703a2013424c887f016a0934128808f03d2158424c817d24e6082c09781c70dfa07e446541d181b23fa436589cc838f05a43f480d90f0a264c2278d93068a26f20dec04d093205a43478193006e0934059808f0daa44440e08a9b112e07b47d189bb10fd01362b084990d1e064c01b824d0166023c06c817d009a1b54888863515361d6c097889703da075c7d181bd0cd2174c0e389c308fe187c19489c8838f26c423f89b2837b101c32c88c6809b064c01b80b30d1e036448b81c7009a088c11381d1019630da026c1c70d1e064c22081d10d1e02cc01b8193122e023c24c844301b21b5c3ad81bd009a309c1188c1e837b39041188e62809b06f4350817d009a1894313820b1c7e04bc45382b3053218343098e651c6222fc42141c78d1e02cc01b8193122e110422186a112162ffc6ce8da10d96366c31381c70099242e34780b3006e064c48b844108860364350890b180236e40e1804d0c4e36dc3658dbc922f15840b4808f01b2200c4e6812f0d960524964905a921708ac0e880cb180d074631a86cb0b9207443344441832600dc12680d90882242c48b8d791aee08a463c491781b2245c6eb82311bba1b2c6ef491781b2088c1138de30d963792485cddb1afa088c6f0444189321a3c0c98037049a02cc04785f90daa444454d8441112f18d40b4889720f2174c9f58668912f04bc2b0849902d203640a4905b0b123c02220c0d908822ff40658d76888311044a18dd68883088c1128c9285a31724334419383260b44101868f093205f444b86f90e0a0944126944b04a2093424c868f006e117429a890b093203642208248922b031c614490b85a200dc12681ea912f0efc34046f9919e15b430986d48d03183483d42d1806e093412880b3011e1a3c24c817d03260b4432d892502d2158434088cf077e17dc220c6cb08821632340c4990cb62494a2580350d1e158424c865d01b211742a481491c8e230c95293531c32075c44a42d181b209220fcc3bf20e1064e01a8680806f0934128808f0d1e126406c803711aa1b5c36a875b05a2117429a854903f2434c0c941f98d1e12640598251049a225c01b808f11aa1b5c36a875b03f2080c0be81870c1a00942b68681050a0b22168c4ff0a020b44340c1691de107e624c868f011e00dc46a86d70eb61b541268251041a2804340808f11aa07e456486f90ac2023c46a94091216281246aca9b047100de24c868f112e023c0ff8209006e19a424c868f0dae16140ff868f09321b5450086d70eb6023c01b8209112e094406c817d11aa4fa4969877d121703640208045232e14a49a98ae502e2027447e847f159e0ca453f48fd99d608ac65a48d5893204bc46348978baa2df23bec9c701a22df201bc17d0dfa157ca04840709ea0efc2ea8439006e01143be488f88c61184277910891171834a3d487390be4b2c002408da72227ac96986f7011a222c439888b070227cc44382131a7e0a54705408da72227ac37b923f25a602340d09300911746bc778488799960a5463b48839a8a34cc8f98d4890eb32ac10a8cf690e728b40068331176921ae3b09265149d217e96589de88d311a475e445188a218e22e0c5c111291f7643987dc907312fc5444775a77a1dd408f4807900e1ab43598eda900f3b343538ece8fe34ddc46a41bf9b8206fc75a47dd98fe0a5c6454601883618023ebc8b70ea91e7e3cf91ea8f8739441e58e5a837f379c0df8ce0839b0734612472395ca120c2378af48cd703641b98a85155a143c52590891571054e0a984ab10fe030e06180bd17ad12ae0608b8a82a7054c1a6cc5d0196274214fc34d053e)) (q (ReplayFast.packedGroup 6 0x1fe465a486392ba4afc013486181b22292421c7831085089e1138245132623a4034891a90a74cc4953482d92ba45f2413c12911d520661b292fc8fff26bc41347dd926e2a423e8d3311efd1f3e3e88a4c8f8307bc2378af3048a2a420a7c17d0412053a221c02708861dec28c83ac8ad30c942b4478b86860d044a6475b86c6460a16bc2d705be0b544d442d785ae26f23acc5032449155e17c8a4e89ab0e2406c84d50e6623142ab89568e672a042448a7c8d8f39fc1518d728c8303643b046018c0249d44b98347143918b62cd92b48c0349d45254569865650b2275c327063224020f9c1f30f9e08a41178b68896b15143bd88b2870712cc25c92f480f30e0c0c684eb09660e0c84f8079272203d425a407980f213ac1c184b3213e12d625a8b8103e112d62a085330c8101e62758383008a12cc84f81790a8a12dc25c84b50cae18540f8807901de474225ac4f509ee1494300876d096a17dc360862c89d70e0c2759391006913ae2598383213e13d427581e303c20ff424e856909660e0c84f84f509d6078c0f083fd093601140bc8545097205bc4758ef08c830fa421e462b85522f32300c38313c6149430784b48b7f16fc5a48b4d04562d0a2dfc5bf17122e4a2dfc229046a2e7a1c1c601070600f42df8a2d01a2180e3ac873316720abc5a745bf8c020f1c25b84b90a66180c86f80f5046e2cb4505828d0c821c0436385bf084218aa301c5330a8a18040a4438389d613d41fd86010706151427b84f90a6605243018a7b156e185c78c80dd1de22f9c6f5475996be0abc5e24733845a2d6c1578ba08e032ce45a782a3168d1b1e5af8bc505462ea2320cbc116ba0a8c5d3460382f213ac27a83fb07ee173c29985450c02052407a82370c82282c01a86030ad21702320c6c70c161902301c4f903c63c646f58ef08c0312cc25c84f509d6010407790a907f63e1430b85cf138e00d42b4c98709bb2d445d180c516690e0e1c1813f093612742a08533087e1374319846889bb13743b68b2c8a4b2cb426ec4dd169208445a144dd843a084c5c944698eda1d9c434438382f215142a08533087e03d411c865723a201042a291d1096e12cc25c84f509d629bc07786151de904fe2a08533087100a609f8029066200d431a86690b321754469883883e720643e74029827e18d401a873308f619a42ea85d11a5e11a41c1816b02ce05840a186c10eb21b3c73986350cd217542e88dbb0b9236d469787d10ba624e40f984dd05520ab41528029190236e43008db089bb18d433485d50ba234bc3e880ef15122d9c0fc84f109e622120f9c17d09ba07cc73b82070076009a26ec4dd10f2077a26ec8e713b2274c4a48701135111a63ad8d2e833712cc01a8aab0a5e4f7a09fc13f047e11a401a89eb2662066c292860309ba1e2c01a852508d204fc11f89eb2662066c11487c08a4b137409f823f08d200d44f593310336326c703829510e5137609f823f08d200d44f593310336149426e886304220a5463544dd8a4a04fc11f8469006a27ac998819b0f8232ba0cdc035033613744ee4525827e00d411f846913d64cc410e82131c8a0dfc953819b17290dee01986cf0d961b04292856904521e64709837b1c2d15a60198dfb1bfa0dec70045258066087410987991c820dec71e4469806a04fc220813f006a32a411f8a63213e1494572809d08c30aa413dc2af18d504fe01a83310e6604fc2ea920f011a271c007828d043321dc69b87ff10c2084c0a3c2951c6504fe01a8469071604fc0a08147056e15a20a3c2af1a3d04fe01a813f0426086439983310716051c6c19313055e34820a3c035027e084c13d8141177104fe10c80350c221ccc1988b3b105a051c09f9313072a11843ee482d98fa00d42348c61055e214a10cc0350e660cc410c820f105a11a454382b7197920b65a18611028e04fc98983951b0611841508cbc8c2318444168219041e2d12439cd390426350a3c1c9f7042608a470743b58f060ed2431c6031981218643b885f90f6214614a8cc8908727dc1088c9e907720ec653468399461a0c669483b9976084466b481b96f21e0c65848199686088c59d47f99c7608bc6cb47d19a5e0354544437b88360dea3e3c22319051e66708890d1c751e1658e893116160cac98a47838452084464e44ad836217da0efc1df09591dce1c0823e8eb72ccc544474b8c6a198a38fca470a991b5e31a85d50cd11a0e1088cb6880b39142028cbe8ccb29ec4f786d28c7f1b3412446259de23b1c2e0461f8c6a1992309c35d25a9164e0b1897e86f71aa45bb436181ba0dea18ac3610629076600e81d8888f05f422344e5903600d2266c03513f507e637481f881e72c6411b40af815e03ca255cc7b0485127e51180f488d3297407a446194b603d211fd14d047d0a0e1ae93bf07fe0c3c38f82830ad9113e0bf86e30ad90e961c48850810f0714043439b8e96253a09cc35d02710d361c88468850b1e64a2a424593e209141a2871107360d341428a0f03fd09264e6824887370d3414280d9048a0d141c4816913e21c4419382d505c223e4507835d131a38dc38e827311ce07d60d081f513ce233c0c4814c869b05a43098245050a05a418c929d0f8e0e94426829726c90a160f7816909c909160b4886083df058c0f741f58b46165c3fc41ef83de127c203855f01b2) (ReplayFast.packedGroup 6 0x153406e80e300360554548855b05e9055628c91af0966273c215840b030605940e8887e81c704f42598575028a050486e87170a9a1004a0191af023e109c4ad8da708562a4206ec13d096603643b08575028a050486e87170a9a500c93889e50ece0e2406e8a4f09aa4e5c7a687bf0fba103c01340dd88ce03643b380dd01ea038c3c786d4823f1bb492e836081c70e2406c87dd01c61cca08ec145028203643b0811d0dee437438b82ca823b057c0a28141027a07a452780f501b21d8438485750ece03740aa811d0d1a1b5208ed25d1496050410780a908ce04045c6811f023a045c1f0913703164f3c0f58428823f040406c8317023e141c38a8aac82ab057c0a28141027a07a452780f501b2292c3b0876701ba1a3436a8155041f125c335897282ab119c11b925d01ea036418b836b1f064d245c8818d0a86028439a8a910fde128c8bb8155109a21541d887f31f924d5c19b898883d303643b0876700364da418a86c128060be40f482a10dee083c2e342f5949625cc3c98a1c856f2a9406c8aad1e1a292a079c2f901e50a8e4c78373154909665108373241624fa091cd050a4e048a104c25516fd054e0a0815283d3500c1b0415381ba1cec3e58bab01bb04f406e82090dee0bd48d780e901b20e043b0902d0ece1b146cc86d10aea15947c682b721823cbc07a81e90712153493882590546090c12882cb02a60b5c03a8443239909668d785650712275412c8045255a185c97080ff13150bd61c080d902de0e0406e80d90ec240b43b386c506de3662098c251009903760a081e9070203640a381310ece1b4406480dc856f05042e585cf03d202a2104c1e90412023455f81310432051c116834b05331b2c3b64209870208243658906847704bc2b3892c84130e040f480d90b4a3e34435402d856e0abc0168d2083d30e0406c864103d2082417c82f50ece1b4436286cb217e47b4007877d0955082652781e98f96082492e81e902be0d820f4c0d90ece006c320823b0c2e1f2c104925d0da2057c0f489d51eee2a0c14c866b09a2265211dc641003603643b381e904764e043fa41e982821b4407a801b0f96090c20a830103d20bf21b0cbad06e644e2104cbbb0c82006c06c87670d8a03d41048bbf1de10826362815b06020824255823b8b9e1c6411d43018d8a0c0439e87170e820a2412692dc8603094410441e9855a0aac0f442fd991602f467f42b7856e1dda151cf33048508ce45d875481fb03f49e342098eaa139c9d541d5869604c41168146826304c443d40dd91120abc14b8d5481af159c21f402fa576035c43a8cf70456336c0468cfb005e271c2cd89f5052e332a06bc22d0452084c7538e25011a3b7406b804111da1b1a06bc22d04523a9c0468edd042638944e3859b13ea0a5c73f402f808223b45b7401381b200bc0098209005e004c06b838102821864119898281af0754009802f01b2035c37182a101ba0e0463d89a305f215644f085990ace111c21e86fb03f225dc8c042a1949e0be463d42098ece1f220eac1d5002600bc9348c7b028208220eac141002600bc0ea8c7b0413004c17c9027149d07562d485af1b520a8c016d26d045a34b2009c02f002603740168208828f38241578146805b4e440468141005a07542e382af23c634d214fc4f106ad0826017801304120e0443a8cbe8413004c06e9391005e00b2098c2af10a100b619881451761004e046802f01b2293c0978141028a09a417b82f9060204c438082090aea22442a6830105f24e440468389040e217c7dc824f0d3a18e4209843b0b9e4e44009802d053e0a8c6624013a7220e2406c9385007a12a400990ef02dd0a7e0168e150546330c64891f317b1082606c876316dd04c6527802f0282023413482f9053e08b40988e33052a3532098ca4f028200bc134829f045a0be417b80d90262093c448876313e504c65278141005e09a414f82f905ee04c453d8f1f04123dbc16a878c8413293c0178141011a05149c8826905ee0be453d8f1f0c0627541048301025e10ec7f98895071203640b784a90a3e1d6437586148263293c0178141011a05149c88269025e0c0414f822d040e0be41c480d905424e1401e860300260d8421d8ff302de43bc25440138262004a150c2a10546220c5fa42a19c56375460e91f31c5d0a7e527802f0282023413482f9069509a6046820f0b8e09a414f82af10010a7e046820f0b8e08841578d3484d3023410785c7055e319a107c08d03aa083c8f18215055e33d2107c08d03aa4e9c1578c6483ab084c1168878805f03643198a4f005e04bc0a2876d170e0754234839483ab15d43b18b8e805f11ec2098a4f025e05040a2849f0a5a07541c585ab152e2bec2d985d325a20a7c17e81cf005e083c4838da0841f0adc543402f828200bc112820f056e3192017c141005e2d040648c611906321c25e83cb07261ad43f08aa3105209a4303429f87160a7c6c182a1054616020eaca4f028204bc0a2849f120e0be40ea452d949e03642ba86110ec60be45b0449f88f614b42e8849f15f618d4308489582be3bc243cce23055e050469d470b8e1617dc2808c968fe3174445d857514462aac1b287f089d313a43a6452d8a8214b480a94288b572cb42d5820f04262cea390c6310e4121dea38899890e70aa414b8e28829b05e40be814c90d3))) (q (q (ReplayFast.packedGroup 6 0xa2208fc37301ba26744b082e1167a3aea023c0e306e600b44cc81550e12054c06e874f0e1e09f40ae825901c60dcc016801301ea00d41c48317036a047c288941d008e06fc43b411f823e23820dac01301ea03740da427d82ba09642aa815501c60dcc0a980dd062e1bb437b856504fa1c243a7870f0e2e1ca453b88551f92514c470427d805a038c0ae82590dda1bdc25d8373062e0bdc13e8997133909f618b80e306e6057412c86ed05ee054c0aa86f70aca09f4074944885ef144438a872d0e22259a13ec55506e6004c07a80dd062e236c4718685067e3e4442a8e491d6e13647e486b30af909663fe80e2836b096476e415581c60dcc0a980dd01b205544aa895f067609f473a91891b2206d20aac0e302aa1da20dac013046e00d406e81b51f8e121a0aac15d01c6004c01a811f002600d40aa415d81c60dcc0ae82f705aa256217bc0e305c2038c0ae815f05aa23ea0aec0e306e600b40ae899b02be35820aec15305ee042481f814104aa057217bc0e306e6267a144c3172021057606e80e3002608dc07a808d04ee10cc3e5868681c7004c01a8ab9002600d452582f70512159425980e302ba00b400980f5006a037418b8a1d05f20bfc1988a9128e6433c5e485070a1e1444542890f24ba46bc53b810107b62bba198c555002603d401a80dd06621cd406b8401080e418c54e8f9b15750cc6009803501ea0be4451889f0e26155411b80dd062e0e3c1cc8a8523aa143c4098815233a3e7c3f386470c8a1ca437686ef24ba243c19886b10bf617fc65f8da10b2a1e7a198c06b07b10bfe72d8ecd100e1ac4a398ec9087617943d042f988ce120423a8a9124322a7217bc02d002600d45594289805a004c07a803501ba1bdc89c8edd1566096673586a71dbe095442e41bf8e6a0e8c34940e3802600d4071415d802600d406c8aad05b20ae4009803502ba243c0a98013046e00d41c480dd02be2a942b280e924ba500c8d783510bae1a4a0aec2b902a6004c01a80dd097605740af86f72272180475d415d897600b40098035126a1234208415382a6004c11b86f701e5054e06e825302a64cdc0a080130aca08dc06e89e50e9a1c5c1448baa82a7004c01a82f7046e054a046c3b51dae3b543538e60808f44e41b99190805b004c11b815305820234009820304021a8411b80f5006a0374369915d0db6095412792f1037607ac37b802d04b206fa016c565071204a40ae8281005a0504279804708a10b06009823701e70374438408d802608dc07a80dd04a6054c369402d8aee04a40164013828203cc04680dd1756004c2ab40f380260be45274013802600a41c480dd0c6619641ad80f300260cc454d800d117a18d40fc92f1097d03ce00980290c660cc454d800d117a159c31a80dd0a1603cc80a886f012503ce00983311536003445e80290ace18d406e82c110de0bfa016c86502b9004e01683310dee4bb42598565041600747ac80f3012614bc00940f3811a2dd2016c14101e600b42d442f982821054202823727220be406e814509a62db401780d1007a40a40628c54882b0be406e8b6e880b037417c857a85ef0bdc0a080f501ba094c36982370aca10141b880f501ba1b4c870886128061702202c0dd06d21de443043b59f1e399c35186b11cd10ec66a182a91a990e4e71d933d1c81024e10592f113c2024a1c5c02f08090e061148cf286f739441148ce686c334bc06e873a86a30374337434b99ee1ac467943159d821ac475f430984aa02fa183c307000a3ab41e78eb0860f0c1c61e83d11d5d0c1e1e687d28603278438f42fd9c8608b466c42f584522f82171c22b046a2f5a10fcdfb043e38ea150c22b043e34d214cc2a105310ade69d82111a950a8e71f8e9d0d563a8a14cd43105323992150d431045608447114299843e380a134cdfb043a32d2107c68313da2e120f4c1a3243a07c20eac6cb0d824cb447741d196f20ed440d41ad806a061401481d101ba4e4450389ef036e075458781e9035a47420f4c03501ba32a4230837b0f0507560c2803501a2003c50380dd051a0a2c1a88853006a034401e89ef05321e220e8c9eb0dc644c49c88866830b03740c2823f049218d42e8903d089d066e43e8922830b1dcc0c28029006a03740cd8309148e1ba49898dd88337066c06e80d51a5d066e01a8185035a066c014856702ce03740b081f316e205247f981cf2286406407780b7007601320cdc1850052159c0b3803501ba12cc3b986350336134c7e580d501da13b427884f306fe07545558885119a00d401481d11cee0b8a0eaceff03f1066e01a81ad0c6a00a42b184b301ba10bc2188b710a9a0c24374819b00cd07468af8aa0835b152c29f85450a720c1c555418ba25e28ea0c2c0dd049103ce04681d501e609a206ec38101b9060e01e80d0827b0804461411d89ea12dc5bd40dd81b21d84483862502be036406e8373132a037409e811d01b21d84793811f02ab15541b9831712c61c5434285090a1e2154151897f1f924e5c4a88984827b0dcc1bc411d81b21d843b3837305aa256416f8ec71295037655c80d90ec21d9c0af811f023a037409e8aad0912120c23b8a8515220614078896a827b0adc00d80e3035a204c8b98a91021625ca071c0d9155903760af811f027a05040a280d90ec215d43b384b324ba43744f2903d0e2e) (ReplayFast.packedGroup 6 0x5040b880308007000c0a38161000200d44b2831f041705040b8c20b047e271c516859b0b320a6498982af0429051e0188003800605844b24003800200d418f8147000600a4329803506fe06b436086cf012605c41184147806a0584587899b041a06b404985d5140e09c437a8146841b08340b0899a841b000401a8271063e39120b8c00102e20784106421580020a240a08d39042a350a144c2a1056d078e0f189e284fb0b8c613425b84b6000413e8a4519a109f611a88fc84b7050472a822919d5096600085be849300046668cb10456337a121c00119a608b4454423f841628b4000811f10e60a5c1168cc084170004006800f00820f5c10585a7051a2e5411687a8812700041488093151108f60008920846f00d45c3863117060dfc3aa829f14ad088e78f83488443000409a83630621086e205932a837f3f0c0df42178ffe288207dc0fb004d07ee000823e83b7000400141c9825a51120e2c001038a299c6ae41c5838a349c14d8da4838b0ac46a941c38786141402f85f6837f22ec3a941b580023fc48e841778002085c31a82d102bb00048e2865c82ab1c5ca314145916e1d820a0c00102823a8c15f8001028905060008e3f02823a540648cd48283000471f8141186e031466a414180020f5c00081550282378a0aac00119aa38fc05d824d1a1905060008cd51c7e050405d8d0c82830004018815502ba09fc3db8e3f007a0504336805104a23a141ba82790546079c910415d800238fc2f1814115f247fc74282511a1905560008031007a38fc5008e9d0bbe05540f08de302ba34340bb8ea50b6e208c13f8af9222505de018803d1459057600080310dba1eb440f85b7145a3a920aad385006105060008141028b343471f80bb19a905060008145186e38fc0a083d6828b00c40008e3f07ae09346f181c50289054e1e3872e828b275474e41418002070c1268de2823f000417e8ea4823b1b5c0f7876c81e7000419386f11d31037600080dd236d038e3e08a9c812700042e889eb047e2dc40f986350cd2038c07980931132139408e83030002226496186e11efd047600089eb01c6024c8e28001035a0dfc7f74093800203cc4f5823f0c6a174433481f316e20ccc2b3809281eb00048e240f3800227ac11f86351446174433480e3099613248e280010d9e06b42728438812718d42e88aab0126416445b40e3800227ac11f91c503e60ccc31a85d10cd2159c51181ef0dea1d8437087f081bb000443482230452321206cc3890ad9022e2d18880810f13dc08e40478656193c85d943e806300041244013871600060a08031008e000406e936f25a603744438087000203740098bfa810f031406e8d4f052a38d2023c00101ba011c157814117f5011e0a080e301ba0abc0628d4e80370f1c79d40138002037414a8c2c8003021c000801301ba32ac00d803d13aa32fc0238cf301ea33dc1a5808b192a07842ec8cfb01c604642e0408b8b6a18a40ed85e12126207c0e4401b800203740098c8d055a0aac1498cfb18ee332c06a8f592316086c00d40878002004c06e8035010e32341d582ad052633ec8c5928e810f00d401e80468063004c06e87970061000600080dd0d36022c04386e30282036400d815f1eb2005c007807d0dee145c95a40d9806a03640b7814521ba1bda045c00101e5021e06e800100261e5a018c0f50485000601880890002063401e85d9008e275406e8141010e022c0a9811f0d621084735823d1a9d054e06e8ed9055e35ba045c031010e18a4044803d0002096c2d9818d008e00d40a94087807a011c0a080010bb203d406e8edd055e35ca018c01301ba00f400085d91c4e05041578d3e8003004c06e8001028234fc15782951c4e4b4c705400183c206dc01e804701ea275406e8001006239846ef8e670bc218a40ae85b5010e022a023c0d1008d00c635081e101ba00046ef89d51cc2178404481b701b203d4733808d0b6a00c43578d071cb611648b184a908260f1c1f483c91ca100064ea80dd042603d400086a1011a055435886b51d9a03d406e80d90176346c0a084591ae6460415782951dba409473f41558d42084c07a808901ba036476a91e50d663dc476480bb1a321164254834f07d20c52000c177042603d404481b713aa037406c81b51daa02ec2f08d1b044207ec90185911db6000420981bf0832116425183c70c0a208c40f827f0f7a0552110c7b31ee21eac3db81559eea0b5413c4001800209e40aa87ba80030b5400081c8837f03d44ea80dd01b2104c8f486db0d2e3b320dac177042607840db89d501ba05748f287b30f6a3dc43d587710f6e09e416a8f750b1e021c8f34177842603d404481e113aa03746f78df10d6216d4314815d1e96021e3148221082610747bc91e9078e3b246f680871cb505764ea80dd03c205dc7288ebf1bd216d48f287b302ab1e440e44153807a17042ec8119023e00cc2108f690ca1047e06e8ec3055e359a071c0dd055e31da023c01301ba00bc7338385197d00b645d84e88027004c0ff82c1005a3644009823701ba1a6a016c0dd02a6011c06c8013021240fc12a90cd02820b040948577005a03d437b903d25ce12cc8099069016202548c08f4908760f141d184c515de1bd2023c15d01c6054c0168013046e00d406e825904fa011c08f815506ea050421941558aaa)) (q (ReplayFast.packedGroup 6 0x1d8203cc4b300f23dda290c0030fa9089e00182268a1f08041a4432986520502285c3f90215137e00187670012004c3b680f488d709340fd41378e364e041b281ff026d0db6203836ba17a042a16ec34903f60b462ea86608217149479b810b02be25fa085c2d105ba0db408542dd8a4a042c19e82dd15a60dac56b888d08d62b2c1378273139e270c5628f8312a24394513410b821629421b6cad70a4a0cf416e8ad3248a246216ec10b14a20dac3f48acb03de149456b84df1589042e085850f12fd042e16e852506da2b4c56b862302162b1216ec2dd05a30b4456a42dd85ba4d5456c436d85ba124c56c42d18a4a0b5451382d106d70b7456c42d186d6164c168897e86d70dac0b4850a86d7000c35085250ece3d945288529067a0dac00342d186da149435085210f9a12a409482d104ee14a40e8452b9f6a40da294c52515ae0c74528452195a611dc8348aca85bb1494287852112fe2944093852915a60b7456b45298a4a148452883190a1e25fc122930315a91486292852115a605a479b45218a1e25fc39885250af2042c2908ac515ae2b5419389528a4f0914586452580062a12290cad315b2143c4bf88931596148440887510e723fac050866d144e4dc416f89c28a4304bc4558ef312a22b344628ac48a1f057c285c0031e7113de001876703b513d601e8030895b000c38d876101e90d66001835887870f0c25644ed8cba00c2274c025018a051a273c00f1eb22eaa272c20103f51366154942a82df000c0b740ab8156080478944d58aca0e248ca88bd1166009c4bc826289a3051c40480c50069133636183488997000c3ee44c9864e4e521b9c1ff06e510860018ef085af000c16b441b8842106c85c8726868b000c1a28761164e12fe19381da897b0e2400a800d22860be2251c5490291024e07380e1015e257495f88c08007000c049449f8d3e19c20b5c6590dea20e2001c16b0005087610e8e00872710b44f08348800300041c94487800220ca23ac001120511a6000882e843f000410f43b180020ec2230c0011075083e000820e829b00040a641f3800207ca228c0010ff1111e0008798888700043ad444180021492219c001108510a600087ce884f00045a5441d80024d4220cc0011efd105600088188823000431f41bd800206f2141c00105051016000844083eb00040fa4401800245321ebc00123a10f160008846876b000457343ab800222a21d1c001271d0d660008358854b0004152438b8002200a0d3c001034d0e160008b1486ff00045064373800229b21b3c00114e10d6e000896c86a700043f2407f800201fa17dc00105f50d4600087e2826f000409b434f80024fa21a5c00115a103ae00080ea85df0004177430580020c121a4c00107ad0cfe0008366866f00048e0433380022332198c00117390cbe0009330863f0004504431780024efa148c00105210c560009262862700045b84311800222c2187c00109990c2e0008db485ff000484542fd8002460a17cc00111690bde00085b085a3000441b42c18002324a15fc00119a50ade0008cd88563000474c42ad80023a3a155c001199d0a8e0008c308543000471c429f80023a5a14dc0011c810a660008c38852b000474f42938002335a144c0011d5109ee0008db084b300046004249800239ba11fc0011ac505260008148846f0004188423180020c3a111c001185d08660008e92842b000461a420d8002390a105c0011bad07460008e3a835b0004668419b80022f6a0c5c001181906160008cae82e3000460f416d80020c4a0b3c001061505860008c16828f000466d411f80023a6a068c0011d4100d60008c3a80530004755402580023912003c0011d0d000e0008035000604bc014838b02ce0dfc0688143028e27ac0038025008f08a41168140804b00044399159023d001e00080350006001c09780290716059c1bf80d10286051c54a8f7f272205849c793e9004a3c7c387843f01b609240b6817108ce1e1419b88130fda3e7c0c28ae5008e28ca0c2d041031505c600080350006001c09780290716059c1bf80d10286051c54a8f7f0a7a09649c88161271e4fa40128f1f22861c3c21f85dd0b9e166c2cb825b00021d743c2870d02e248f40b2818482db000401a8003025e00a41c5837f01a227ac00381670286051c9288249152a3dfc0209391271e4fa40128f1f22864064387843f09de05b412d875d0f0a1df48438255030b1c8c40587e482db05840b3803500021d743c2852124c20fc405b816d0656202c51940258002050c21f89eb00820e2c1ab80e50a5613bc979875d02e2096c36484a308ca02cc012417183360b641a98a34828f17742cd8a9500823b8c06a80ef24720d5a068c001025e4e440a487d10ace1594812852915ca027406882a7055231d2068c00104f6047a014c001006a00a450391d0800f000401a89e907ae06b41bf867c8007000401a800301a2024c9c8800702c2076c1bf81470052281c0d681710ace240c0e886cf044608dc10c414781a2051a0b8c001006a00a45038dd91535024e000803501264712068c32b063e29aa004c00113d1000e0018009000200d404993910656051c01481ad01a2281c006890315361b3c10c8b0f2545051e000820a812700d40c280930061002600089a500070cbc0018a75000200d418f80090052) (q (ReplayFast.packedGroup 6 0x9a629f8148827b04f417c4211888e09a4114821119410a862a08079086d09ee12680be837f0fe4085827b054206fc61142a187960f44610427b87f20d1c085422fa33605aa112c225045e1f1c6594225855609ec11282a0866700ec12580550832035419942f5805e0dec1e782f4868f394c61283cd1c990c6e730838101a10bd6614822917c509f613e802e85c710c49e942359d920f3c75e422b863600ba023c22b046a011c15042bf8756011c3e282be84fb09f417182f4846b08ac02382351c9d08ae6598ce504560aaa188cce317be33a41fc8618843f087c18843439e0a042a19dc49502150b0610181fa854713341314285814a432c14287fb06ea1e1c9fe429b806e1d5c5844297881e091449e4249806e0b84154829700060922117c229045e365214cc0f50dae004a149c4e90069095e6168e35018a332a0aac69302aa1a342b688bb077e3f04345854704ae0e6c366819c84ff147c085427986e20c8429641df860e19c20e6c1df0f7207346024259825e05b2121c551208508b619d83470a39088e4a5831d127d084e12585ba84170be428788c283971db400441bf9c960f3c729419b85ca4c4a0c5c7f705ee4c640df41718a8614f42a58afa82c30fec085402f82c213a40178171030a082c2c584f682e306140e5858b05f60d24126818b0ab100be0c28171033600bc2c584de839713a40b0402f805e00920cdc2fb02e20d240b084e9049a062e0c5814102c20614368804b0396090a0b8c47b02c2061436784e882c306140b8819b045a0894109814104b2058436b876d041710c436686cf0415085624e810a841712741e2810a835b1cfc17b404b830a1b3c0a086c908ce1a841a480310416062c0d682230536202402582148447012c06282930b1608563d187310a4906b617d86a102e2085414c85b50bc2189c0d6804505460d6c1e3920104a2208c40f822304fe20343de8f750cee0d0c13c42a38c4e16d43508413054619420d6c2990b6a05c40d682a390621e443b5420b830a1b3c0a086c90416042c151822d82e208b40cd42a38d9e050412183cf0546031418982aa85470c4c150420b8282090c2da86a1078e0c4c0c585e10c0a208c412827f10421f640d6c1710546066c46e82988317062c10580c50581061632281ad03a2031c0c241ad819603140d6464582e221fc064819a8c8300c42e886108c7f1a4423242d38eaa0b4c2ee46398d9e0bda319cdbf060d17060b485c08c631d0c292461f8d96172430f462989e6216c6d5462591761492243c3f9090e042a30cc3cf02151856259945c8c2300c497c81fa80e701cc08543b98772042a2dbc0d523da16da303c2f703b5180e9a485248c03051432e43298c960ca228dc51b021517ee837810a8bef09540fd40e38cba0c1a053d3fb014e02f40648d06814f029c68b40038006038a0dfc003037d03f600180fc8ad3000c2b445e38006269a2e0c0030b81177e00189868bbb000c35d42178006085a0ccc0030331027e001809e8bb3000c7b745cb80062d922e3c003227116fe001936a8597000c16545b7800649922d9c003242116c600192268b5f000c44d45ad800626e22d5c003113916a60018a1e8b4b000c4d9459b80062a2a2ccc003152116560018a168b27000c546459180062a722c7c003136916160018a188b03000c54c457d800624222bdc0031549156600187668aaf000c54f453980062aba297c003154d14b60018ab88a53000c549451d80062502256c0031379126600189be88b7000c4e0443380062412207c003121d10060018910872b000c47243718006292a183c0030ebd0bde0018764844f000c55e41f3800625ca0c9c00312e905ae00183708167000c55d40818006287203ec003156501860018aac80bf014c02f81f0806f018401b834880c3126403086cb0d7e223c96480b300fa15842c6816b0a3a079c040407d82d601f432a849900c21b2c35f8b3102f215842c684ef09e2147422e85470a92052437b8bb328fe222c37586f880fb126403086cb0b9207bc334905f09de28fa030d11102d601f403081f1000607bc7d1816902161fa424c822703260012030c07d1f460184001816902161fa424c81ef044e21fc0c9c47f15e609144e2406183de126403e8fa303e617543348389030e064c2a480611165064e00181ef093201f47d181f30baa19a40c3823902c615840b483890d821fa42b881490706030c0d288cf032611742a6850109fe1ba49178ef08327000c02d8fa31ef205a40858547081e064ca3f811d04ae0bdc35d830683e7042c31a865503f6083c7bc84870b5a0f3c219411d8dee215a03ed111023a196c24c81ef0d820e240b5803d02d2158403e8ffd22064e94028840f11860be203ec07d20ea0f04231411da222161408e8037080104761c4849903de15c42ea803d023a19a4220905f08b60e520b5c03703f505160a285390a8a14fc2a58313272207ec0978aaa828b4e4400183130a520e2436086530ba605ac0f781f3080205142568761034a1d045184529a72203d21c5cd07017a396a189d391006105ae4f1816b086200c20b5c9e302d607ce189803103e610d20b5c9e306ee174c0f7838b000607ec103801d07120ddc2a1853d0a6e0e540f780f50d821d840a287170e8228c40d781e502d505de3658176871712b41c545258006) (ReplayFast.packedGroup 6 0x1f40ed80b504aa07fc126869301e607dc15d81f9050e2e3415c81cf005611e4246822904ee1602003c00702be40fc01a80f3053a051c1548166828f07fc0098a0701e900d614e825705d209541548289016213a40128147006a070c99283f1042a0c5406842e9853a0aa41774257853a095c1748e1d05d60aa473a42e984aa3ae40588a790d72392499283f1042a0c5475a4257853a0b9c17482550552332c74080b104ae38d499280c903860fc410a8e7b062b1aac03e42e985ce0ba414e8e0b05530354402429d82fe05f418b80f305de0a74150c2e905ce382a14ec17f02fa0c5c0798a7305dd001e81f80b5000d06a65d782e71779001e81f81a9000e0752120cce11b823ae48b58eb48453245465f41f794f20b9c12b41d586fa2012003c1ab0286058c81f8577097203540ea81c3094a07f407981f714f239d400383f109c20fb4175829d0a0a387475d824111ad07de2bb812902c6007425c903f03fa08a407981d503861294150820304aa44340fb825705ce0a4a0fbc3f109c20fb436993e50cb6237c0fb42a185de0c6417386f70b8e3a0a114c301001107f60b382990709070e0e186b883ab132c0a38325063206ca0a3c147019200920e1ccef023e396c73c822905ce06ce1c280f28353058c2538471023e3acc0d481b301aa39e417380f3070a11ec12d41a982fe05f418b81a88367201481f41ab82520394076838911b106a618a80f281170c6419085208067061c0198601007101263bd804c807300cc2638399011603a407284b3030e00e42d98559060e058c383813b088e1cfc38d87411dfe01241fe81a9084101260e180490e161082024cf3f035e043201cc0330732022c03e848b1da20aa408f4033811603b42b184bb030e0e24209924d20aa3f2c46183cd009200e40d58df50d1201f42ac848b1d9237b46778ebd0bfe17f48fb803303f906ae2d181ab03660cb4214403987124154461856301163f2c1e684f1249a12ec0c385a10b2e104c0ea807d0cc615641fe82a1036e275424580391b9507562f285eb0b46075432e815d0c1a1992150c07d0ab2122c984402b9da237b46288ecf0056372a045c08b030f40f421d80310bde12a41c483f90b2e4e441508187075a497433d908f08420f5c29d840b098e216c89d45ef80624e4425481870542165c2b3867b087a0f5c29d840b0ca60e5c2f885ed0bde19dc263865128fe4c04210467787124f74282828f0cdf04540b74653872e194c34c83068cd7146c28a83ac8cd310ec00a801d0816420c1d246538ca61834254c4a90875194e34483968ca309fc28c83ac87770eec1fc81608c8b01dc322436586ca03ca325c49301e5191e01b807c870b0d8c1c2464580e2009a313c3750a1518860ff80f2896b02d425a41118b1a044428d4545897215042a28b6b004d186612984aa899b03fc26646178bb60eb21a3c51b0ac2091414d858c817b02f41a3461586420c64296460f8776042a11ac48b0469182e19583250aad13ae07984eb06421002302c24d0691180e04686d300f917ee279850107e91786085850b03da0f3484f45c5877a042a2ddc71b0a4916d636d807c8b4b0fec03e449986320c8424c45358b4a07bc2d6425984b20bac0794397872e1b5403e453182ce03ca134c53104d1128e29a84a28ad34d1403e45518ac21d5c2a1c3750bf50dc606085fa833f0ee419d819e81e70dc417080f2896b101c1e243a9807e0ea2079c8ff01e605a4534410183de01f2079c8ff020203ca03ac07500de159c1d542cf81d21272080c4b50202150c92e80e90aca146495a94030e0a0b3c14881e10ee9150e25a83710af21bdc5328a7510921bc4193870f00520b2c29244b586e20b5450840f391fe0dc416a8a1101e604049568a6481e703cc53a84b506e215e40af832709ee29644b189cf01e103ce241857909760dc437b854314ea212419380f30e1e13dc01486c90c05150e25d91be8a7b0f5c299c12902dd148e35086068a3f1a3c03e45178cba01f2266c3bd0a0912d62b4802e88af14cc2a2814885f70bec0c2805d08ae02da254c18d006112861dd83f4893b15940a4449b8772118a24bc103004e0ef4853445f816a407a015c5c500550b1616286e705150aae20580aa80fb0aac03e43c58772117a155cb2105560f1224ac7130a45075600c81d4891f14fc25a422384461472223c5710c2908260be820884872c0c012421b8a12090a0b8c53702e107662b3821a8047008c0ec42a18a660a821e3c3c709510e9e1e383a6875b0f1c1d643a9878e0ea21fec3c70c41042e1fe810a87eb0fd408543f787ee042a1cfc39f021510de247810a8833125c08543e787ce042a1f4c3e902150e661cc810a87d70fac08543e187c2042a1efc3df02150f761ee810a87b70f6c08543fb8c2e042a1fcc60f02150fce305810a873b0e7408543a18742042a1f1c3e302150fbe1f7810a87e30fcc08543e587ca042a1f6c3f102150f461f6810a80e301c4085407780ee042a1e6c51702150ef61de810a87770eec085408380a2020a109c17b04250f162ac84be855705a415543bf877e212a1d5c11905f10e6e0ff816c846b08d462843818a8e152404a823686f71a842ac43758942042a1adc6430061030624d810a817b03045ee80bd17dd030606080c718b50d1e6888cdd017230fa155cd6100f9))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec26385db008a24bc03c817902de05fc2c6803304260a240f28c4501850a26015801f0bb601e40bc84090212311402642138b1a05e427181e5081204220f2d08f053215320bfc1f102de025409d801f2032131c015807d0bb60114497818d00f205e4218842b0b1615340bf81e709c602340e4c6e503c905fe0bc83490c7a02fc62286e5117607fc9ef402b803e07c40bf901900560e620bfc1ef0a7900ae2ed8045075a19741a481ef003e005c0f8802b038e08d40b7402b8cba063400f81f1098e0d240f780150bb60114497807902f204ec01581e700ae014c04a816f0a0a05fc06c84090856189436d40d98a0a15341818747011500ae0f7804502f2030c0b780bf020600ac1b785ca803f176c022892f02f20be406c83ad1186007c32e850e803f01142ed892f02f20be406c83ad118607c410993250cd208e40e4865700fa08d40b78571091606140198005003e01ac275423582ae0a2210cc23501e5084e0bc80450bb624bc17c80d9075a230c218850e823b0dbc17b40d9808a176c497817905f207c41cc90b70426036406083e902de156414480be81b307c404a80450bb624bc0bc82f9073242dc0f888b30426036432b811d28fe12f403c821908690a6637288f0843301142ed81790432030a144c15b005508661cc892f0dee0a24335816306e2086405b830707ba3ee4a10428980fa1564103421980fa183c08588b707720c1c24f411d80fa06342ed807902f2079c1e883df012a10d428286e503ca22ec0ef40958aee025206cc0450bb624bc1cc81f1097a03641bb811d0841084e0f8839928fe176c022892f031a05e40f7865d042a0fec1a486db072e03641bb863b0c4a1ec437541f1808a176c0bc892f03e2084c32e821911660be416780e1075a08541d2421982f20634109807503e2176c022865100f2005407f8219075a03a492e815f143609a407987a50a0a0bec11ac31904f1086610a83fb0b89084e2ed8045125e194403c821283e3176c022892f0ca201e40f88213a13e013c074925d02f209a417c87a5099907c62ed8045125e19440c6817900ea07c41d680e9288e0be20f8c179031a01d41cc807d0bbe02fc103843107ce0d2412681f0840f1bdc9848235045209dc2e340d9830e10f420480d8840b106403e41fd888603ca0f2c6370bda15b20d6c533029106a61ea84d707b1051e12a808c821322ec18340ab86ea01f204ac57102dd022e37293de800f001c280808b02c602ac07981f5028e025419f834f26360bda04ac14703ea050c04a817d02c6022c003810901a6140427c857703ca3ccc08180410ab206a40184147815603cc04a817d000e140c28084f909e6051c103828e828f07d401d80be8157022c05a80070212051c1728fc70155051e04580070a0213e40a180ad012a058c28184f302fa15dc0188041051e23d40998f330d9206b2056c09502fa022c00381070a02057c05a80ad028e02fc0d4c6c10d9e118a0a3c03b264a106447a40ad800e022c04a80b502fa058c3b6812505ee03d405f82010076040a055c23d04260b9c12b40958116001c1c480ad0352040a045c09502fe001c281850109f213cc0948577071207ec020828f0116055c0fd83490baa36243ed408b812a07ec1a48041071205fc00381090a06140427c84f302be15dc0ab88a107023f1c04581470479022e07986cf01160d4a04ac00702ae05fc04a80070212034c281850109f213cc0948577028615340f280ab02fa08f405f821304ae00ec173828f01e60a6410240ab8252050c0be816302fe025400381070a06140427c84f302be15dc055803b264a0a3c10081fd0062187c23d8bd30d9e17ea0fec03b02be001c083807b264a058c0f081e72722099c2fd86c909bd02ae02684a5094e1b3c368803102c201049c880ab051d05fe003810901a613e42bb81fd02fe058c0ab82890206010401d8219017d0a260ec81e5039107f600385030a0213e427981fd053a055c0ed8147017e084c12b803b05ce0a3c143c20701e5095e6898ce08427342471a80bb1995051e0a3853083fb001c281850109f213cc2bb81f502c60df40fe8043051e07640e4863d0556051417b873f280208c40188a950bb6084a118c5d30cc507f60b185670462430c0fe9054846307d41be8163000e040c020803b043300c402681fd8d9e15620fcc1790b3e12aa0fac157000d070e00082190d560a7a003c00703ea070a003d03f005601440af803b264a4b94003816307f615620fad03f0056057c01d92e503c211aa0e1c15f038606aca3f82c90841070e81f802b02be00ec0f592e4806b02548bd8348805700d4015407f8712050c04281ff06e61c740fa82fe806b06ac0af8163000e04a40e1803501e60c8403f4035806a16dc29241c386320c9407985bb010901fe20085390a5e171c7ca40358b7608c2015c00702c640fc0c285590da201fc36786050095001e0ed800700761374094903f0286001c006800f008200ec0158035035615dc0e181f908a641740fe41f983f20acc37b823599f631540638ed083f3323460480c71b95070e00381a9808207ea0b3c2350a1500d62bb816703b600d40ae854d051a169c8334167a6460a4c0aec1f701e5051e1508a728057001c01d8041001e058c81f8129005607ea01ac0f3171a06a2015c29d0aee00c407a815d0cbe) (ReplayFast.packedGroup 6 0xc160805309ca011403781310966041c01f91cd009e0e5c1e683df0cc21b640b183890c4a0a3a037c565096604a400184e50aee006c0fd838907ae05640ad8031009a230c263842f00ae0362029c05500a6011600182c10262000c0fd817d0036041c01f91d9125e0eb40c78397010e0f441ef865d008a15c42c68109091e141485b8148808b0e5c01f8107008a042417b848f0aea1d0421a405380de04c401f85650006139400d810705820e240fd803303fe094401380f3034a4734027805309320d4a0d2c389000600c400d81070cba05bc598819d8212138a0c6c499009101be098803f0aca000c272801b020e05a40748651071200cc16782f90c8a123c037804f0c620dfc1fe80448263006c001813103f50156001801b017a0154069c24b03f502f601f80b983f609340264055817205ec00d8107000624bc0fd824d017a0be402a804c817b000c0fd824d0062006c083892f09ca05ec0c681a50346230c01388b30a8a23041d692a501a610bc05e809507be0f440f28504831b000c0fd824d003602f408c922a82e7038c02240b9867202e400d80030252001c1eb803103f605241268565218e013205cc173035e06944d4822d017203ca0b9c33902f6006c08380030582051c0aa81a10bba07fc0fd41558672085c1ff8084828f22ec3eb41078ba617341cb40b98926063200dc091001e006c06085d306ea069c10186608163340460480b9191902a63178f968097159409482350291003e00d83db07ca000c0d38203040207fc0588367020e012c2e982e3254a051c005800f04d205540ab850501521b7c37940a981521b9c1464155816e1064330404b8006006c1f483e7034e041c12681ed04aa07fc07981730c06012c2ac41338a4a180a083c003003602c41b3810705c600c2083c3e9074200c405f86cf0c2102c600d83990162129c00183e507d20f9c0b981a7040207fc1cf81ab02fa0f6c099856502aa00cc0a4895d0f4e041a099c01b073202c4253800307d20f9c0b981a703fe0e7c0d5817d07b609341258465026615240a9c2cf02dd02c600d8399073e0e740d3817307ce0f6c1f480030d42080c10081ff035605f42b2803100661b3c0138153033a02fc97780b104a2085c120404b8932012a0d5c24f03da06ac3618030835703cc253869d0932181a083cfcf1186018c083866e834f000c0fd418d8f16178a0b9c00300360fa41f381cc82a709ec0fd41478966450422b40979df244b200dc14702e6054c2b28097000600c450585d30035054e00183a70cb600c204bc15324ba025a0aac5490256218a04bc09702e612940a380030062174c367804f007e02fc05a816e82a7159404b8173094a051c00185d702a613140278149034e244c20881fb071204a432a86cf017e0554128824d14f2075c0f68216830f04bc2b282cf141605fe003816e82e7000c1b34147812e000c1b3877e827b2d4459a80b916ad040e01b80f30af2088c0818245063a276a081c53508b641b42c740978122174c218858b009e15840218a0b0006013c1d385150086139c7b14091800600c203cc40306b6108a039c3f90c1d01260e180010d6a1ab414a4045a1fa00ae338807c8007176c022801f009e0634015800300e60fec1f3855900fa477c0248bc3174a1ab45e54073800600ac00f91bb02f201142ed892f213e07c40c6807900e600cc04891df259e098c13281a3034222cc145830f0fb501ce001802b003e46ec0bc80450bb624bc84f8033009e07c40c68095020622cc17c8027027a025c2a3814723d201ca0a3c3cd0186078426a80a78d82029a09ec1d502dd040e0d1805305460246402816e80e71b3c0b7805f846a02fa001c02b003e15c400180498bb60114027909f125e063403c83fb25d21f6c09d92c4800715c40158179008a176c497801f213e00cc02783cd031a01e402483750a861b0402988b305f2009c0018547012213540f080c28007007c3d385db008a24bc027854303e21d5c14b802b0d820dd432a909f0ae20f340c6807902f2153402f83df00061a0421040038caa15c446788c90dd203cc30a8073006e0b84001407384920ac202fc60f030a232410c4053877a01cc0d185e0809315c496787db02761572019c01701ca0be2015c02b003e427c2ed8045009e0f3449781f1031a05e41a48033002a005c1de805300fa012408180c30b7a162c046824f00be018a081c57100fa007c84f85db008a013c1e6807902f23114101810902e6051a024c015002e0122029c3fb02160dd4024c1ad02de08d424b40338692007c84f85db008a24bc0bc813c8057007c84f85db008a013c497818d02f201cc105401f83e2063402285db003e00cc1eb8129005601cc02b805302de0eb479687a51fad00ae01580490862030a024c03307ae04a40f8816f00560f5c2a4908f0073162c05f402b80660f5c09482690056007c2ed8045125e07c403c817902de19ac6228039075a1e947b1403981820dc433d8657021100ce09d801f03e240641cc84c7005600542ed8045125e01e40bc80950066058c08181ab02b600e421583c70a9a0f0491a81c90a0900e6015807d003e07c480c83990916131c2ed8045125e01e40bc8039080e10242178187009201f431288bb1d9a3c940ee872b1d9d00e60bc80c30ef600e40f240338056007c0f89019012a)) (q (ReplayFast.packedGroup 6 0x1d3202cc12d008e0f1c02f8459002a181c05084070126057c1eb8a1b024203cc02c8063067a09e2031c0f302a23d14408929f0642132429c405f8ace011c00d812d078e101c21f8639002a057c32f807d00be0a7405f807504ae0efc0aa861d0bfe203a02fc567008e006c09683c7080e10fc31c80150cae197c2b9805f143604bc099811b0232039c070811524de0e2409e802711920f0479f806280bf159c023801b025a0f1c203843f0c7200540af865f01e605ac07e80af077e0e2447884b70e0a017c1eb812b022648d443180bf047a045c03a803d049618740dd8498822f02fc0fd807513fd044e2b98455022e02fa02fc0930236044a00ac0470ace006c09683c7080e10fc32f805f02de04a41eb80070076056c9928019078204c431c8015028e03cc190823c828f05bc09483d7000e04d61af8420802b159c023801b025a0f1c203843f0cbe05bc09483d7000e056c02f803b264a00641e081310c7248d41b1801482670c0c05dcb5116ae02ec5d14015802e005403e80f30412117c896824304ee1482098c4070e9218fc25b867880bf159c023801b025a0f1c203843f02de04a41eb800702b6017c31c87410e8a484a02fc16f0252017c1eb412d808e006c32e81b5142604b40b78119026208641494131808e006c32e81b502de159c86183891182046439a86d125c614949c082d6825b011c00d865d036a00c402083490ace430c7f8815f000e08240ad836f025a149405f412d8cba00c485781e70265011e2b38131026a04b40a4814702ae051421f8047072604640b78363000d055e0a381310062159c0968149008204d400982f7078e101c092843f02a6185a0a3c135042a137a096c13100620d242b38549025a04bc0ca8a04826b04c42c58012826304c409a858b0262137a09ac1cb01e904c6218838903de085436786590d9a03d4004831b05ea064401e8075264a05bc00a805101a62a6a023c27d008e004c1e786d1057d041e1d882af0419041632e809082072a84118850a81f7087423040e381ba1db410840d1804a034435a811e81a70d8c09a943d05010246048843a817b1f0c73040878432076a041c0dd044a0f2c185405d862610ea02cc2e523460c840c940558d96457c0a2809080a7006401f819d0759013e2b3865709b5012e3bd9324808b166c170891c806b107407940338036000c0198011006a00fc05e81d6806b00440198003039a000c019801116e6006c0088107006606dc01a85a3008a06bc02585f3036217d408b807a8097000c25c844503f5011600181ba806f1b6403e4035802200cc00181bb0006006c008803500fa041c160817b01a6051c0ef40358036041c00182c102f615b40088397006606dc36c865d031e013c1e680370b6200d201bc4ff0e0a2d8c0854035803600441cb865d006a041c0c7804f079a000c160817b0ada12dc019850507be073201ac01b020e063c02783cd00060b040bd856d096e004401981b709fa140428187af02160b1c08281fb038e21b2008c033036e006c0838003058200d40088045239a063c02784b3006e012c0bd856d00a6015427e862903a6080491184aa80ab12cc0db8b291dc9014e37386df1071012e0db83dd07d6000c1608b2b03722cbc0a684ab0402012c312850480972cac281885b0842133407d40378022006c0838045009e473401b4045806606dc001804509da0ff2022c003006606dc00d8107008a13b430d404587de00de0018035006617ac1f985590371004601a8033036e006c0838003002200fc05e8031026206e4365818a806b00cc0db85c080571b64015403380aa0114130801b006647e400182c1020e012c1008a3904ce00d4029805d006e01643084037806e1b6202ec8bb028e08cc1e188c3065d00de2b2852502d2145401b8083016e061402e81030215014e02a804504c2006c019810723f2099c10080030582012c029832f046601640c7800b0c221b642928037016d016600d8173072d014e02a8045003600cc1cb8035147203cc952865d031a01f201ac00303d500ce0258055008a09841008a3904ce47e400d810700060b040ab808707ba014c259856507320e7c0198027105a016401a80e309f6179c41a81a7115e04ec7b140e380b212cc7968c450a7e054a029c01b07de06141ee810702ae000c01880f3034a4a9432e86fd016e016402993e50eaa000c01892a50cba01f400d80e3040d014e45d8835234e042402941a5803606140838157000600c413484570946117405b800b188a063c45d8835234e038c0294087800600c40258055008a098410082670036041c0d283a7010e19742f481dc834b006c0838055008a099c13082010096055c0018031147247e41608565034a09a41978f63029215240d380b708ba140427f85e9089e0b4c0e241a789660164622913b117620d48a441a58966006c02188c3027603a4027805900ba054c04a865d0a0a0424598415789de0fac0378087874e0eb437e90c880df145428c816e809701540228a3901e6099c8fc801b020e000c160857703ea04a40b183d702ae01bc04391cd07d6012c1d3408787ae006c08383971bea051c33085250db101be1eb801b020e000c24e818f074e00fc018818508ae198403781ed093101be00d8185000600c489d83dd0d96233c28280538dce07da022c0550036) (q (ReplayFast.packedGroup 6 0x128c0378087018f16241bd4087823200ec084804b002a0f8c461884e80df002c026807106f616240b2405580160244009800b069202bc847400980260154086800b038a031c28b905503020022009c06f001601f40378145025e018c07a808700250436005801300f9031e0bb8516810f281c1eb406f80de17940ab80c7010e122c005815b0ae6101c34a83b9226603040868063063e044a0adc0c702ae01bc0c885e50016013c045406f82ae031c0058033087601bc0fd4157818e188208dc00b000608e421d40c7810e046c08a848b001610ec1cc91d904e2002c018827d0186031c12a8cb90d4a32ea08dc1d3069217240ab81590882109c0da40878016021c1388b9b1732046c19b821f02f2173c0ab81590369046e043800b04b604562e481a4810f077c03781e480e3056c003406f8ace0454031800b02f208e400f8041087204fc33a90550a76021c03889d501aa030c01382c5046a311408d806f28fd079631081fa83bf002c21d80030c4212aa082c51b07e900563508014803b1a8400e41038d4228da03ec10500f903ce350810281c71a8407140d381a603ca02ac05500f9014e3508052830f061c07941098d4204220eec6a12359076e350877e83af0d1c03e41d58aa201f20e9c6a103f1073e35084a680ff03cc03f807c839b0ccc07941cb870203ca0e4c39b01e5071e35081dc838b180403e41c38c4e01f20dec6a10c8106e6172822e836f0a6c03e41718d4205c20dac23b01e506c63508610814f029c03e41af8d420b720a2c14500f906b635084f6826f03cc09b807c83571a8416841a7844203ca0bbc17700f90696350874a833b0b94180414f829e03ca0cad3bb01e5064620a80f2831f091403e418d8c2603ca0c5c28301e5060617288d482f71a845c14173876a03ca0b6c6a108f505ae350878082bb0e8c07941598d422c4a0abc6a1161d055635085d8827303cc09c807c82a31a84a2140eb8d4203aa0a3c6a11541019e3508066827b1a843ed413585ca2a6a099c6a10ed904c626080f2825f457c03e412d8d422a5a095c8cf00f904861aa80f2823b1a84921411781e643ec03e4115941603ca089c8c901e5043618b80f281ff4e0403e40fd80fa4d2c07940e781e619fc03e40e18b7e03ca06cc07d26aa03ca06bc6a1259d021604280f281830bf407940bb9fea03ca058cf6501e502be17289e0813f1c7407940958e3603ca049c75700f9023e360807c811b1a3403e408b8d421a7a044c65900f9021e11b80f280e305b40794063825e03ca02fc6a1060d011e35082f680730d74079402d86c603ca00cc35f01e5005600c81090ef5002e005858b008e002c0608169002a42bc1a583890922058c00681ef0ae202ec2c3802d069207ec32f803d03ce4c9402581e9117617b451b402d801603040b48015215e011c2488163001a161c05d834b071207bc2b8802d006206f40f381890096180c12985ed22e900b602381ff001603040b480150922058c006858701760d2c1c4842d0cbe00e402f854b005900e6023801b00160054060816907120d2c2488163001a02ec0ff8567087e0c7c02f813b0256152c11c80630072168c05d8571189a2eaa01cc00b018212440b18169002a00348578047017615c43bd834b03de1a7c89b8505021a00e47cc4063a15e018c382842080c723c42f3921480bf05a4060857107ae073c2c3803b009622ec045400d80a24c9400680b6802b002c00a85c080730b0c0e7813b0521007605b863302c90056005858b002a002c0b1849103f602fc047907f016d0056005804708ce162c00a8a1b01e6185426840158082002c2c380c103de15c4023801b002a035c2a0801d0b9e077489d903d232642da00ec0150692002c2c581ef00fa0c2404640158016058c2488015002e007405b8039001500560058571027605a40238383039e197c020801b071a03ba005c00b0a7a017c00a821502de02540038159013e01c41f683e1010e02ec00a8063001614f40b780950276001c0ac809f00e20fb41f0836f0a0a0d240e786e5026a1c82043c2f70e860e0c2824071817e085408e405f80c6017c005853d002a12ac0b78007013e01c404380b080e30854023801b08260fc42ac8dc3191a36346e680890b720f22031c00b0a7a005410a856702de025409d800702b2027c1b7825300c60bdc05f83f10c05017e005816f00be002c29e8007013e05640948577002a159c0388063885a018c043c36f0c7101c60c0803080c702fc1f683e10176036202fc18103f5002e1c4805f002a01640af8437042a002c00680b70ab202fa02fc01500b209fc023801b00c60ef407f816100e2076c02f80d70a8214ec2048505227601dc2b686e7069202fc0ff825102b901de2e7803080bf018c00a827f00b203fc023801b077a058403881db235e1bdc03b813b0c56017c02386570cbe14140e7913b106a36fc179407794360862038c015042a1562031c015042a177c023801b0ace0be446090c30cae197c20588b3002a016413f808706e60eec464805f96a62cdc0628ba480b3159c038807707120eaa00ac567008e006c09683c7080e10fc00a83890cae197c02c88bb00be046c08a83890ae6018c1e08505096e1a440494063871202bc460405f825a0f1c00a838900b21a7402385670036101c21f865f0712195c45d832f0bbe) (ReplayFast.packedGroup 6 0x47c62883a9069a264418e80d8802b000400986470b222b7c0c781d7036e2c2423f811f022e0c74583401382d2191c00980151251004e009816902c6238400ac2e10029004e05583b3002a063c052801326860a143fd879d10b24f0c0b4893d01fa23e2009c001002a063c055816915e60074009856911ed00760008015031e2bcc16d85691455005600085990c8e16440b180ab002a432c0f94015815605a43fd879d002e103c2578014802f058c0f940158ad6036c01a401380020ecc1a080f926be248a008c00115e1002e1ab80028013023409b870302410016000821101ba46ec12d4001802605a401380010012002c0088003002a122c00b8005037e03141884017802a0044009800b0002000c23a80410876197c09f804f002d0056008801f0026002c000800308ea010421d865f0cea157c09f826d1fe6415408d8179009e15c401380090686146c28585fb0212005400e802b11860784011947f04be06e40e4401180160004009804f0ae2009c0fd817d002200dc019803f0bee024432f866b27ba042424783d700760f7c01e806f0a8a2c8a01ec03700760e640008013002200fc00581fb0122197c335817d009e009c9ee8109091e40641eb403b8026002c01b8011007e0004048865f0cd64f74027802700a64c9200bd325002e00ec28a80ee8077004c2b88027001600549ee40378026002c0088475007600040fd843b0cbe04fc33a817d009e15c40138009006e0d0c28d84a102120054478806f01aa12c43754037801611d4008803b264a002485781a303d5004601380010012002c01b80330a16122c00881bf0172070413b81ed072900de00585f7009900ae015800b0002004c0278571004e04fc02a84748057004c2af802700160dc424590af002221fc03688e68027007c0b7802b004e00040058037000600cc2fb804d27f60164009830c806f00ac01380090016015c0b3402b86f6009e000800b00f9007e00080270066000c00f815f02c600f401b85170c31009e00f8001001610ec28b8163008e0dbc0568474803f0004013811b0016000c33a81a7003e002c004800100fa0344015848b017a33bc501825d0025007e00580090002009c0158179000610ec32f88f300fa12d408185a30002009c08d800b000619d40d3801f08ea4fec0cd80130485009e000801f02be058c15581290a7a02fc01d8027041207ea013c009001600aa011c02324d6009a01ec17f0a7900de3a280468003002c000814500124154080803d00ba022409a8049006e053c2924049807a002c000805d04aa029a01ec00b00020024080803d072e16d40468524807b00040a28009001600f40df818303f500f60008101001609bc01e817902fa05342d580f5066e023c244847706da16ba01ec04900020514004800b007a0cac243403d80ce002c000814520aa00f402880b7025201c4033800b0002051482a803d00a202dc09485770ace201425c8075033a101423a407580020514005802d00f500f601e800b0002051482a8049020211d402c835300760c8c045403d80ce09bc135800b0002051482a808700ea122401e90af02be03c428e4075801600040a2905500ce021c137826b020216b42c08473007b002c01e8001028a41540808009010610ec03a82110302022e069816e807b00f406e408780a202dc094815f264a01c601d83d680cf002c00081450ace101c21c404980020404024806704de14e423b8489010e155a033c00100e2019c080853905c224ca043c00b0002021a038c00b000201242448071010f147c1b64071809211dc033855705c224aa033c001028a002c004806680930124000810100e2021c0058cb5001600040a28009037e11440c1843a810f09bc29c836f005a0da40af82270b5210042959002809301240008101001605bc0a28009037e074408c82a71a8d01ee003847480e3001c0008145001611d2033c1bf00af046423a404984de14b2000c2710012002c02e80e3000207ec107817b0d5203ec024400180160174071848d091611e40ac8567001204cc0d286350ba603cc03390550cea11d420380af039a00ec00081bb03d6015c08289ca80bb002c02e4001871209c4004800b004e0354305815d01160002037c4e5004d015601d801500f5007e094807107ad00460058fdc8013159c004800b0022007c02a8371091601bc1388e5a80df002c2b3858d09de0dc4245816302d202442e481c70bca1bf4006930880ab007c008800900160e2402a806f261201441a88071023205ba037c27704ea123406580c90d5a16b45f18cf903ce17da02ac00b1cb6122c11483ef00b211d4038816e803f004400593fb0716004e005883c8023004c00480550b92004408a814702d6002c0fd826303c627f2009c009003e015400881150882004a00fc5710aea011a009c055001217240088171022a05ac3218567002617e4005812d03b204a400f836d0916038a00fc0b700a2016c130822b005e0ce419181930aae11e481893b6802301542e485670012002c0278389021200440fd801f04da415409f8675087211d47f9853b018e021c061807102c90046086800b0ace01bc21c801104aa0132086c00b0ace01bc21c838f00aa190c00485f900ca0fbc24581a90fce20fc35b866d006501be00480550b920e24005804f0212150429d840b080e)))) (q (q (ReplayFast.packedGroup 6 0xe601c816900750016093833d00b50006002800103b9027600081db0009024e0028001039d02460888004811f00041d4408d800a00040de408b800a00040d84089800206bc00240878a460012041c1ad000901fe0028001035501f6000816d000901ee4a9800480f3113400240778a9e001203ad30b000901ce0008199000901c6002800102a901be002800102a101b63f5800480d340440024067800a0004075405fa52a001202ec005000204f202dcd7b000901669c6800480af033400240558002244a029c00101ae0012028c1330009013e8ad8004809b448c002404984ee0012023c67300090116326800480871924002404180021f7c002403f80022bb201ec001130900ee00088f680730004514403588da0012019c47d000900be2408004805712140024029891a0012013c00115b500761bd80048033017c002400f8d7a0012004c00500021214004816d001e0554294801386560502007c00500020024006848515e10036000800502da0ca2004c00500021214246800d02d2164c13b800f1452057c4c080f900122bac6e8864a801b00140008009001a1674092816e801b001400080090916119c28d801307721a74019836b093604141fb840d023a01dc00c800d04a227542554019871222ea006c00d0ea9003e00280090916003c0b4819f002700140008479090a0112007c00900020014233848b0b3a1a749be800d8a8e0daa005c00506f60eba004c005000212342428ae9000a122c23385610a36017c2c640058016043c002816f0002003400e8013000200342cc801d0aa6002c81b88131f3e0024376800d0a5a3ef48b98027000a003c00c8186804f1bdc004c009003b0034002806080130024007c00b021e1082004c0270016003c0068511003a15fc40887f3001241a481080a120a61642013c001001a14a4004812906d2001c0a485650055003e000800d001e004e2418598801f003c009800b0a22003400e857f1026182408780290a41004e000800f00161444006801d0afe204c3f683cd23260e3c16c85a90b2a1094009800300f21612007c0270712003c015c00d003a003400585110afe204c3048029905615ea013c00d0a59003e005810f000a0f348c98f6300860394413816e801b0b84005c00b0002009c39880050a4a003c283800d001224ec20789230e220c9c24182d5023e1cb447c851320d212941e6400f800200a401586ed2326002c0138731000a1494006893b081e248c19384830c46003c08f402b8002002c013800d1276103c49185551f6e3c444a840298002002c0138731000a14940068ac30dee00ac4098f9f0e6e00a40178433080215f424182a7117100be39b8fb7127500ae0008005226a160c00640278016103c005893b127a0034011895110263e7c311800d0aaa192c3428eef0dda0234019800906de001c00282cb0a6e134c28940238002248a00ac007065d003600289310017057c004c00d004e005400583270011002e00580098012267a005c0090046263c8d7856501d21464a01800b0521008e0048bad002a0e2400284bb0a12410437b9089005e00a4198837905be149409889490312039a004c001002a00ac00481270f360cf418c82df05aa0bc44eb8b271f0628ea004c035002a00ac01186f7005e00140048525006f00a4157823e806b005401580230dee00bc002803709b1008e011832723a5008e00080db006a1bdc561811900460adc42282ad15ca106c5884023800a0b5401080230a4a0a4a011c023030900de3258524805f09bc192802f0232041a01ac0010dee427c01a8325005e04641b040358dee001400780350002427c1c780db04362b9424182a4806b000484f86f706c100ae00a8005235e497428c86ed25da00ac03181528057159419e8197111a2c1c0158012804f003401386ed24ba001459f4027801a005401382d5000a28d2015c00106ae2d9c0184027800a009c8d7925d0aca03a428c862d218203fca01800b06b1009e00a8005163a1bdc1938029041a14941398f8313a50056002801500c1008e00280e0802b07cc002802300c6054c00a801f0af6171c2e14015802a09fc01380130a3e08141dc83f708ba04642514027803e25444088015004616443108063059a4bec336833904c20304132805b016e01fc1824023800216642a990e3016600540468033235e120c2968f0d0af500560008599090614b404e895110261fb432790bb1f3e005200fc0010b31007600085550aa614a200ac32b287d004e28f8032801b05bc002c16900260054002840f0a4e24f40ea809308e6047c06c831d12750016002800d031e14b2006c005001a2c9a002c00d004e063c00282db147900160068013003a008c013818f11a20054142846f092a0294002887f003e01a44ec40278026007400a802308de125400680a50166091c8258081000a21fc0358069095a007e031851b0026007a011c001001a2bcc0c78598803f01cc0d085a5031607b42ed81c2800b000432380390396018c00981690ac215c400f8b550a9a027c00281390b2e00e4310812b031a097c27a922a803f00e403180130ac2058c3238051016e0a1c182821100fd003600a801d014a004c0b481630c8e0754049847300d631440068d16803b00040b18985002e058c0c789a100020054237801302c60754049806b1662) (ReplayFast.packedGroup 5 0x5e0028001009200ac0098b990baa15cc02e40158002001401580491bf6074412c8e2c80270014000802b0092365c0e8808d013d001e002802b0002001c0248809064e0002003c007000900460b980b50a8e02ec310802d036607f404b4009800a4a0c72a4001801200440098001016600542c583ae8027000405980150022067c296800502d2103c03585610056000405980150e1200442b980430016004c2bd84b30a2a005c09d80ed00de012c62540178a2a158431684cf0006022a009c01302d2199c207400b80fa002a00ac00902d2103c16c80808027001400b8007032600140038011000204941134011802600240008011016605a40f9852d0b22103c00284030ab612540528057012a0212009c015002207cc002852d001205a4009840e802b00041b280b2802712542c8401182c60022000c001001205a4207400180020022006c10b00360582005c07700090006002856102c615c43988019001a002c0088bc700020cec29681f30b22004c02380791db6018c3108637011100060b181f3000a002c2c38731003200340088bc7000215c40878561076e15ec77e804b0dfe285429680130c420d22008c005008614b2005c005001a1cc400c802b0ac2058c2c68ecd1662146c039800b0af500360008731003200342bd8643115a14b2006c0530ac2145459893b900aa1bd40534001800a1584398801100d614b400c8091002a010c00685870036314c1c8857b014e4bb4000401580fa01c46294011800a004419d852d00861c442c8806d098615ea008c5610e620064048400d800a162c009801b188d002e286800480130014003852c800b004400f832700120014006864b010d002600f83270012007c0248808800b001400581630079002e00f831d0105001600f831d067a049c00a810f02d2001402d805905aa00fc013800b00710056011801f0092112a003c007003a12fa003c061000e25444098f9f009d001e00a801d0042020405880b30e22010c2ad895110263e7c39286ed000e052c0b7925d0b8d008600a8007005e007402181230166192c1b28191032a01f41278eb7057a37c200ac04312a2204c7cf8015064e0b5421081410e4e008402993b4802b001c00e80b1068a156c1938068800f001c0f9800d00be192c4d0832700f5001e00e8006802701f42244007800e003402f8173005a0052003c02f0ab6010c00980ad10263e7c0278173005a1c3c00387250dda00da056c33502be103a027c615009d004e03e8012815739ac1598da0814f464c926809d0799017609d814300b901062e88040806f136401b409f8566396202dc0492566004201dc1250a49)) (q (ReplayFast.packedGroup 4 0x40118014800b004c0028169003d001600280070002024c00a4009801200c2003c029004a001a002c00b001a0cec002803b00390016005833b001a001400781250c710016005801b001a00640088469000900ae1e98004804f0e44002400180920002012c0350009008e0198004800f001c57f4021800e2c4200fc0071275004e1708000801f0004002800d016a002c00d804907720f4c01280a9008201fc055400d8002002c19d80130a4a00740078049077200940b7827f001a04641538d4e803b001403e80452699004e002801300020014003800b07720cec007801d0092119c58e8951103a1e1c06780a102de09fc00681190946428200ec065001a09fc0b740118c2a0042007c00b07ce119c19d8007000200142fc8049003a2c742a9804d102e2104007864307a50066005833b0039005e002801380fa01d2005c0070026267c002802b024a058c292811f0c2a002c0084015803a396a009c001000a01240158013002a01dc004c003001232d200ac001000a004c01580490ade15cc03e8051000607445cb8e4b196a37ec1c380990136107c20b8175002e351c19784a3002a007c19e812705da00643b78b250142028c3ca83c51f3a0e4407b80de803f128c1978d4703a2018c8099025056a396200cc0010ade049c42c82ed2681) (q (ReplayFast.packedGroup 1 0x6c001887f011e145403340018012000400380050046008401394248013001400080070ac215c40118515247604ec03780090b1600aa003c005013a) (ReplayFast.packedGroup 0 0x17000e05a400f80070ac20014011806b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31083 : (runProg 6 (evenMask 217) (s31083,get4 s31083 0) p31083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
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
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h28 h60 h64 h70 h78 h80 h87 h88 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3712,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1071 87),(R (R Z5496 u60 60) u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1890,Z6784,Z1890,Z1890⟩,⟨(R Z2649 u60 60),(R Z7575 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z191,Z4338,Z191,Z191⟩,⟨Z1292,Z5756,Z1292,Z1292⟩,⟨Z2063,(R Z6937 u70 70),Z2063,Z2063⟩,⟨Z2816,(R Z7731 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z548 107),(R Z5010 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1501,Z5846,Z1501,Z1501⟩,⟨(R u107 Z2239 107),(R Z7081 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z883,Z5287,Z883,Z883⟩,⟨(R u80 Z1667 80),Z6406,(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7411 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5671,Z1105,Z1105⟩,⟨Z1962,(R Z6822 u88 88),Z1962,Z1962⟩,⟨(R Z2679 u124 124),(R Z7622 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z300,(R (R Z4578 u60 60) u124 124),Z300,Z300⟩,⟨(R u26 Z1316 26),Z5773,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2092,(R Z6965 u70 70),Z2092,Z2092⟩,⟨Z2840,(R Z7790 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z618,Z5032,Z618,Z618⟩,⟨(R u26 Z1526 26),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R Z2294 u124 124),(R Z7190 u88 88),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u87 Z967 87),(R (R Z5311 u60 60) u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1773,(R Z6486 u88 88),Z1773,Z1773⟩,⟨(R u113 Z2511 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),Z5709,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1995 u70 70),Z6858,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2731,(R Z7657 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z360 8),(R Z4688 u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1397,Z5791,Z1397,Z1397⟩,⟨Z2177,(R Z6983 u70 70),Z2177,Z2177⟩,⟨Z2868,(R Z7829 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5198,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1578,(R Z6052 u70 70),Z1578,Z1578⟩,⟨(R u109 Z2322 109),(R Z7227 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3241⟩,⟨⟨(R u28 Z994 28),Z5381,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u107 Z1828 107),Z6646,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z7467 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5734,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2046,(R Z6902 u70 70),Z2046,Z2046⟩,⟨(R Z2781 u126 126),(R (R Z7681 u64 64) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4934 u60 60) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R Z5821 u126 126),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u43 Z2221 43),(R (R Z7015 u64 64) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5264,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1611,(R Z6232 u64 64),Z1611,Z1611⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7263,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z1018,(R (R Z5461 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1870,(R Z6727 u70 70),Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z7534,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1083 87),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1924 109),(R Z6792 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2654 u60 60),Z7586,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4360 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1302 u90 90),Z5760,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2067 8),(R Z6942 u70 70),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u87 Z2820 87),Z7776,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z557 107),Z5015,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1510,(R (R Z5851 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u43 Z2243 43),(R Z7127 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z922,Z5293,Z922,Z922⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6430,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u80 Z2480 80),Z7419,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3412⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z1109,Z5682,Z1109,Z1109⟩,⟨Z1969,(R (R Z6828 u64 64) u88 88),Z1969,Z1969⟩,⟨(R u49 Z2688 49),(R Z7634 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z318,Z4608,Z318,Z318⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5778,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R Z2100 u72 72),(R Z6969 u70 70),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2846,(R Z7795 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5039 u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1534,Z5972,Z1534,Z1534⟩,⟨(R u45 Z2309 45),Z7195,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3181 u64 64)⟩,⟨⟨Z971,(R (R Z5360 u60 60) u124 124),Z971,Z971⟩,⟨Z1779,Z6518,Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z7440,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3500⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R (R Z1147 u70 70) u88 88),Z5713,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2018,Z6869,Z2018,Z2018⟩,⟨Z2748,(R (R Z7666 u64 64) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4712 u60 60) u124 124),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1407 u92 92),Z5798,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2200,(R Z6990 u70 70),Z2200,Z2200⟩,⟨Z2874,(R Z7836 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R (R Z5205 u60 60) u124 124),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1585,(R Z6066 u70 70),Z1585,Z1585⟩,⟨(R u109 Z2326 109),(R Z7233 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3252⟩,⟨⟨(R u28 Z998 28),(R Z5395 u126 126),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1840,(R Z6700 u64 64),Z1840,Z1840⟩,⟨(R u113 Z2549 113),Z7477,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z4112 u60 60) u124 124),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1212,(R (R Z5744 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2050,(R Z6906 u70 70),Z2050,Z2050⟩,⟨(R Z2785 u126 126),(R (R Z7686 u64 64) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z498 78),Z4951,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1468,(R (R Z5829 u60 60) u124 124),Z1468,Z1468⟩,⟨(R u43 Z2225 43),(R Z7022 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5269,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u87 Z1615 87),(R Z6302 u88 88),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7279,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3317⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z5476,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1876,(R Z6736 u88 88),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z7551 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1097,(R (R Z5660 u60 60) u124 124),Z1097,Z1097⟩,⟨Z1939,Z6801,Z1939,Z1939⟩,⟨Z2666,Z7599,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),(R Z4506 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R Z5765 u60 60) u124 124),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2077,(R Z6948 u70 70),Z2077,Z2077⟩,⟨Z2827,(R Z7781 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R u28 Z579 28),(R Z5019 u126 126),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1516,(R (R (R Z5860 u60 60) u124 124) u126 126),Z1516,Z1516⟩,⟨(R u43 Z2249 43),Z7146,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z932,(R Z5301 u126 126),Z932,Z932⟩,⟨Z1742,(R Z6452 u88 88),Z1742,Z1742⟩,⟨(R u49 Z2491 49),(R Z7425 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,(R (R Z5695 u60 60) u124 124),Z1113,Z1113⟩,⟨Z1981,Z6849,Z1981,Z1981⟩,⟨(R u113 Z2712 113),(R Z7639 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4636,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1324 26),Z5782,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6974 u70 70) u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2853,Z7803,Z2853,Z2853⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z5048 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1548 78),Z6006,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2313 109),(R Z7201 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3211⟩,⟨⟨(R u87 Z981 87),Z5373,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1784,(R Z6532 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z7454,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1188 87),(R (R Z5722 u60 60) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2025,(R Z6873 u64 64),Z2025,Z2025⟩,⟨Z2757,(R (R Z7672 u64 64) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4726 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1411 u92 92),Z5807,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2204,(R Z7003 u70 70),Z2204,Z2204⟩,⟨Z2883,(R Z7842 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R Z748 u16 16),Z5247,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1599,(R (R Z6098 u64 64) u70 70),Z1599,Z1599⟩,⟨(R u45 Z2330 45),Z7239,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3261⟩,⟨⟨Z1002,Z5408,Z1002,Z1002⟩,⟨Z1856,(R Z6713 u70 70),Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R Z7485 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3614⟩⟩,⟨⟨⟨Z176,(R (R Z4241 u60 60) u124 124),Z176,Z176⟩,⟨(R u8 Z1217 8),(R Z5748 u126 126),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2054,(R Z6912 u70 70),Z2054,Z2054⟩,⟨Z2793,Z7703,Z2793,Z2793⟩⟩,⟨⟨Z512,(R (R Z4963 u60 60) u124 124),Z512,Z512⟩,⟨Z1489,(R (R (R Z5835 u60 60) u124 124) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2229 107),(R Z7027 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u26 Z2965 26)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5273,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1621,Z6316,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7288,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3322⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5484,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1881,Z6742,Z1881,Z1881⟩,⟨(R u113 Z2614 113),(R Z7563 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z5665,Z1101,Z1101⟩,⟨Z1955,Z6812,Z1955,Z1955⟩,⟨(R Z2675 u124 124),Z7603,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4544 u60 60) u124 124),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u26 Z1312 26),Z5769,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2083,(R Z6960 u70 70),Z2083,Z2083⟩,⟨(R u87 Z2831 87),Z7785,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z5026 u60 60) u124 124),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u26 Z1520 26),(R Z5864 u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2272 107),(R Z7166 u64 64),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z957 u23 23),(R (R Z5307 u60 60) u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1768,(R Z6470 u88 88),Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z7429 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1128,(R (R Z5702 u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z1991 u70 70),Z6853,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2719 113),(R Z7653 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4662 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1360,(R (R (R Z5786 u60 60) u124 124) u126 126),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6978 u70 70) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7816 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z5053,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,(R Z6034 u70 70),Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z7218,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z990,Z5377,Z990,Z990⟩,⟨(R u107 Z1815 107),(R Z6599 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),Z7458,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1192 87),(R (R Z5729 u60 60) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2032,(R Z6892 u70 70),Z2032,Z2032⟩,⟨Z2772,(R Z7676 u88 88),Z2772,Z2772⟩⟩,⟨⟨Z455,Z4922,Z455,Z455⟩,⟨(R u28 (R u26 Z1416 26) 28),(R (R Z5815 u60 60) u124 124),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u43 Z2213 43),(R Z7007 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2891 u88 88),(R Z7848 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u80 Z756 80),(R Z5256 u126 126),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1605,Z6182,Z1605,Z1605⟩,⟨(R u45 Z2335 45),Z7246,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3299⟩,⟨⟨(R u28 Z1006 28),(R (R Z5416 u60 60) u124 124),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1863,(R Z6720 u70 70),Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z7506 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3620⟩⟩,⟨⟨⟨Z187,(R Z4246 u126 126),Z187,Z187⟩,⟨(R Z1223 u23 23),(R Z5752 u126 126),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u8 Z2059 8),(R Z6932 u70 70),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2810 u23 23),(R Z7722 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4999 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1497,(R (R Z5840 u60 60) u124 124),Z1497,Z1497⟩,⟨(R u107 Z2234 107),(R (R Z7035 u64 64) u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5277,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6348 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2435,Z7402,Z2435,Z2435⟩,Z3339⟩,⟨⟨(R Z1064 u23 23),Z5490,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1886,Z6762,Z1886,Z1886⟩,⟨Z2628,(R Z7571 u88 88),Z2628,Z2628⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1072 87),Z5499,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1892 45),Z6787,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2650 u60 60),(R Z7576 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z192 u72 72),Z4340,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1293,Z5757,Z1293,Z1293⟩,⟨(R u8 Z2064 8),(R Z6939 u70 70),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u87 Z2817 87),(R Z7732 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z551 107),Z5012,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1506,(R (R Z5847 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2240 107),(R Z7109 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u26 Z894 26),Z5288,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R (R Z1673 u88 88) u92 92),Z6414,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7412,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z5672,Z1106,Z1106⟩,⟨Z1964,(R Z6823 u88 88),Z1964,Z1964⟩,⟨(R Z2680 u124 124),Z7628,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4579 u60 60) u124 124),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u26 Z1317 26),Z5775,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2097 u72 72),(R Z6966 u70 70),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2841,Z7791,Z2841,Z2841⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z5033 u60 60) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1528,(R (R Z5870 u60 60) u124 124),Z1528,Z1528⟩,⟨(R u45 Z2299 45),Z7191,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3176⟩,⟨⟨(R u87 Z968 87),Z5319,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1774,(R (R Z6490 u64 64) u88 88),Z1774,Z1774⟩,⟨(R u113 Z2512 113),Z7435,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z5710,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1996,(R Z6862 u64 64),Z1996,Z1996⟩,⟨Z2734,(R Z7658 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u8 Z363 8),Z4690,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1398,Z5792,Z1398,Z1398⟩,⟨Z2178,(R Z6985 u70 70),Z2178,Z2178⟩,⟨Z2869,(R Z7832 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z5199,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1579,(R (R Z6054 u70 70) u88 88),Z1579,Z1579⟩,⟨(R u109 Z2323 109),(R Z7229 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3244⟩,⟨⟨Z995,(R (R Z5387 u60 60) u124 124),Z995,Z995⟩,⟨(R u107 Z1830 107),(R Z6672 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z7473 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3589⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5735 u60 60) u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2047,(R Z6903 u70 70),Z2047,Z2047⟩,⟨(R Z2782 u126 126),(R Z7682 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z489,Z4936,Z489,Z489⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5822,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u43 Z2222 43),(R Z7016 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z5265 u60 60) u124 124),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u87 Z1612 87),Z6296,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2360 109),(R Z7264 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z1019,(R (R Z5470 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1873,(R (R Z6730 u64 64) u70 70),Z1873,Z1873⟩,⟨(R u49 Z2588 49),Z7535,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1093,(R (R Z5507 u60 60) u124 124),Z1093,Z1093⟩,⟨(R u109 Z1925 109),(R Z6794 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2660,(R Z7587 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),(R Z4364 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1304 u90 90),Z5761,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u8 Z2068 8),(R Z6944 u70 70),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2821,Z7777,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z558 107),Z5016,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1513,(R (R Z5854 u60 60) u124 124),Z1513,Z1513⟩,⟨(R u43 Z2244 43),Z7139,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z925,Z5294,Z925,Z925⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6434,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u80 Z2481 80),Z7421,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,(R (R Z5684 u60 60) u124 124),Z1110,Z1110⟩,⟨Z1970,Z6833,Z1970,Z1970⟩,⟨(R u49 Z2692 49),(R Z7636 u88 88),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4610 u60 60) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5779,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R Z2101 u72 72),(R (R Z6970 u64 64) u70 70),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2847,(R Z7796 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5040 u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1537 26),Z5976,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2310 45),Z7196,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z972,Z5363,Z972,Z972⟩,⟨Z1780,Z6520,Z1780,Z1780⟩,⟨(R u113 Z2517 113),Z7442,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1185 87),(R (R Z5714 u60 60) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2020,Z6870,Z2020,Z2020⟩,⟨Z2749,(R Z7667 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u8 Z372 8),(R Z4716 u126 126),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1408 u92 92),(R (R Z5799 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2201,(R (R Z6991 u64 64) u70 70),Z2201,Z2201⟩,⟨Z2877,Z7837,Z2877,Z2877⟩⟩,⟨⟨Z724,(R Z5206 u126 126),Z724,Z724⟩,⟨Z1588,(R Z6068 u70 70),Z1588,Z1588⟩,⟨(R u109 Z2327 109),(R Z7234 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3255⟩,⟨⟨Z999,Z5398,Z999,Z999⟩,⟨Z1849,(R Z6708 u64 64),Z1849,Z1849⟩,⟨(R u113 Z2550 113),(R Z7478 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3599⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4114 u126 126),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1213 8),(R Z5745 u126 126),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2051,(R Z6908 u70 70),Z2051,Z2051⟩,⟨(R Z2786 u126 126),(R (R Z7687 u64 64) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z500,Z4959,Z500,Z500⟩,⟨Z1471,(R Z5830 u126 126),Z1471,Z1471⟩,⟨(R u107 Z2226 107),(R Z7023 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2942⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5270,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u87 Z1616 87),(R Z6304 u88 88),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7281,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3318⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5478 u60 60) u124 124),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1877,Z6737,Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z7552,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1098,(R Z5661 u126 126),Z1098,Z1098⟩,⟨Z1943,(R Z6805 u64 64),Z1943,Z1943⟩,⟨Z2667,Z7600,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4541 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5766 u126 126),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2078,(R Z6950 u70 70),Z2078,Z2078⟩,⟨(R u87 Z2828 87),Z7782,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z587 u16 16),Z5020,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1517,(R (R Z5861 u60 60) u124 124),Z1517,Z1517⟩,⟨(R u43 Z2251 43),(R Z7151 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z933 u90 90),Z5303,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1754,(R Z6458 u88 88),Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R Z7426 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R Z5696 u126 126),Z1114,Z1114⟩,⟨Z1983,Z6850,Z1983,Z1983⟩,⟨(R u113 Z2713 113),(R Z7641 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4640 u60 60) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1325 26),(R (R Z5783 u60 60) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6975 u70 70) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2856,(R Z7807 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u109 Z659 109),(R Z5049 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u78 Z1553 78),Z6008,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2314 109),(R Z7203 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z982,Z5374,Z982,Z982⟩,⟨(R u43 Z1789 43),Z6586,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z7455,Z2522,Z2522⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1189 87),Z5725,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2026,(R Z6880 u64 64),Z2026,Z2026⟩,⟨Z2763,(R Z7673 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4728 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R (R Z5808 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2206,(R Z7004 u70 70),Z2206,Z2206⟩,⟨(R Z2888 u88 88),Z7843,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z749 u16 16),Z5248,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1600 87),(R (R Z6100 u64 64) u70 70),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2331 45),Z7240,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3262⟩,⟨⟨(R u28 Z1003 28),(R (R Z5409 u60 60) u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1859,(R Z6714 u70 70),Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z7488 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3615⟩⟩,⟨⟨⟨Z177,(R (R Z4242 u60 60) u124 124),Z177,Z177⟩,⟨(R u8 Z1218 8),Z5749,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2056 8),(R Z6913 u70 70),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2795,(R Z7704 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u43 Z519 43),Z4965,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1490,(R (R Z5836 u60 60) u124 124),Z1490,Z1490⟩,⟨(R u107 Z2230 107),(R (R Z7030 u64 64) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1625,Z6332,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7289 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5485 u60 60) u124 124),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1882,(R Z6747 u64 64),Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R Z7567 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,Z5667,Z1102,Z1102⟩,⟨Z1956,(R Z6817 u64 64),Z1956,Z1956⟩,⟨(R Z2676 u124 124),(R Z7604 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z260 8),Z4562,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u26 Z1313 26),Z5770,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2086,(R Z6962 u70 70),Z2086,Z2086⟩,⟨(R u87 Z2832 87),(R Z7786 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u80 Z604 80),Z5028,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1521,Z5865,Z1521,Z1521⟩,⟨(R u107 Z2273 107),(R Z7169 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z958 u23 23),(R Z5308 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1769,(R Z6472 u88 88),Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R Z7430 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1130,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1130,Z1130⟩,⟨(R Z1992 u70 70),(R Z6855 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2720 113),(R Z7654 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4664 u60 60) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u28 Z1362 28),(R (R Z5787 u60 60) u124 124),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2155,(R (R Z6979 u70 70) u88 88),Z2155,Z2155⟩,⟨(R Z2865 u64 64),(R Z7817 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1573,(R Z6042 u70 70),Z1573,Z1573⟩,⟨(R u109 Z2319 109),Z7223,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3237⟩,⟨⟨(R u28 Z991 28),Z5378,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u107 Z1818 107),(R Z6600 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),Z7459,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1193 87),(R Z5730 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2038,(R Z6893 u70 70),Z2038,Z2038⟩,⟨Z2773,(R (R Z7677 u64 64) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z459,Z4926,Z459,Z459⟩,⟨(R u28 Z1419 28),Z5818,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2214 43),(R (R Z7008 u64 64) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2892 u88 88),(R Z7850 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u80 Z758 80),Z5257,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u87 Z1607 87),(R Z6186 u88 88),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2337 45),(R Z7247 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3310⟩,⟨⟨(R u28 Z1007 28),(R Z5417 u126 126),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1864,(R Z6722 u70 70),Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z7507 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3632⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z4248 u126 126),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1254,Z5753,Z1254,Z1254⟩,⟨Z2060,(R Z6933 u70 70),Z2060,Z2060⟩,⟨(R Z2811 u23 23),(R Z7726 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u107 Z542 107),(R Z5000 u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1498,Z5843,Z1498,Z1498⟩,⟨(R u107 Z2236 107),(R (R Z7036 u64 64) u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5280,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1654 80),(R Z6356 u88 88),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R Z2456 u64 64),Z7405,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3372⟩,⟨⟨(R Z1065 u23 23),(R (R Z5491 u60 60) u124 124),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,(R Z6763 u64 64),Z1887,Z1887⟩,⟨Z2634,(R Z7572 u88 88),Z2634,Z2634⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3715,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,(R (R Z5500 u60 60) u124 124),Z1076,Z1076⟩,⟨(R u45 Z1904 45),Z6788,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2651,(R (R Z7577 u64 64) u88 88),Z2651,Z2651⟩⟩,⟨⟨(R Z193 u72 72),Z4356,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1296,(R (R Z5758 u60 60) u124 124),Z1296,Z1296⟩,⟨(R u8 Z2065 8),(R Z6940 u70 70),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2818,Z7772,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z554 107),Z5013,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1507,(R Z5848 u126 126),Z1507,Z1507⟩,⟨(R u107 Z2241 107),(R Z7112 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z906,(R (R Z5289 u60 60) u124 124),Z906,Z906⟩,⟨Z1678,Z6416,Z1678,Z1678⟩,⟨(R u80 Z2477 80),Z7414,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z5675,Z1107,Z1107⟩,⟨Z1966,(R Z6824 u88 88),Z1966,Z1966⟩,⟨Z2681,(R Z7629 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4580 u60 60) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (R Z5776 u60 60) u124 124),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R Z2098 u72 72),(R Z6967 u70 70),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2843,Z7792,Z2843,Z2843⟩⟩,⟨⟨(R u45 Z633 45),(R Z5034 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u26 Z1530 26),(R Z5871 u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2300 45),Z7193,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u87 Z969 87),(R (R Z5324 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1775,(R (R Z6492 u64 64) u88 88),Z1775,Z1775⟩,⟨(R u113 Z2513 113),Z7436,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z5711,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2008,Z6863,Z2008,Z2008⟩,⟨Z2736,(R (R Z7659 u64 64) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4698 u60 60) u124 124),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1399,(R (R Z5793 u60 60) u124 124),Z1399,Z1399⟩,⟨Z2195,(R Z6987 u70 70),Z2195,Z2195⟩,⟨Z2871,Z7833,Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z5202,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1582,(R (R Z6056 u70 70) u88 88),Z1582,Z1582⟩,⟨(R u109 Z2324 109),(R Z7231 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩,⟨⟨Z996,Z5389,Z996,Z996⟩,⟨Z1833,Z6694,Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z7474,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3591⟩⟩,⟨⟨⟨Z141,(R (R Z3962 u60 60) u124 124),Z141,Z141⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5740 u60 60) u124 124),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2048,(R Z6904 u70 70),Z2048,Z2048⟩,⟨Z2783,(R Z7683 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z492 78),Z4942,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1466,(R (R Z5825 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u43 Z2223 43),(R Z7018 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u80 Z810 80),(R Z5266 u126 126),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u87 Z1613 87),Z6298,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7271 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3315 u124 124)⟩,⟨⟨Z1025,Z5473,Z1025,Z1025⟩,⟨Z1874,Z6731,Z1874,Z1874⟩,⟨(R u113 Z2602 113),(R Z7538 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z5653,Z1095,Z1095⟩,⟨(R u109 Z1930 109),Z6797,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2661,Z7597,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4502 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1305 u90 90),Z5763,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2069 8),(R (R Z6945 u64 64) u70 70),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u87 Z2822 87),Z7778,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z559,Z5017,Z559,Z559⟩,⟨Z1514,(R (R Z5857 u60 60) u124 124),Z1514,Z1514⟩,⟨(R u43 Z2246 43),Z7141,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z930 u90 90),(R (R Z5295 u60 60) u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6442,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,(R Z7422 u64 64),Z2482,Z2482⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,(R Z5685 u126 126),Z1111,Z1111⟩,⟨Z1972,(R Z6838 u64 64),Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R Z7637 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z341,(R (R Z4612 u60 60) u124 124),Z341,Z341⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (R Z5780 u60 60) u124 124),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6971 u70 70) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2850,Z7797,Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5044 u60 60) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1543 u14 14),Z5978,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u45 Z2311 45),Z7198,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3183⟩,⟨⟨(R u87 Z979 87),(R (R Z5370 u60 60) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1781,Z6526,Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R Z7443 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1186 87),(R Z5715 u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2021,Z6871,Z2021,Z2021⟩,⟨Z2750,(R Z7668 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R Z4722 u60 60) u124 124) u126 126),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R Z1409 u92 92),(R (R Z5804 u60 60) u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2202,(R Z7001 u70 70),Z2202,Z2202⟩,⟨Z2878,(R Z7839 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z746 u16 16),Z5207,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1591,(R Z6086 u70 70),Z1591,Z1591⟩,⟨(R u109 Z2328 109),(R Z7236 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3258⟩,⟨⟨(R u28 Z1000 28),(R (R Z5400 u60 60) u124 124),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1850,(R Z6710 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2551 113),(R Z7482 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3609⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4116 u126 126),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1214,Z5746,Z1214,Z1214⟩,⟨Z2052,(R Z6910 u70 70),Z2052,Z2052⟩,⟨Z2787,Z7697,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z503 78),Z4960,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1475,Z5831,Z1475,Z1475⟩,⟨(R u107 Z2227 107),(R Z7025 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2946⟩,⟨⟨(R u80 Z822 80),Z5271,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1617,Z6306,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7282 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3320⟩,⟨⟨(R Z1038 u88 88),Z5481,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1878,Z6739,Z1878,Z1878⟩,⟨(R u113 Z2612 113),(R Z7556 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1099,Z5662,Z1099,Z1099⟩,⟨Z1949,(R Z6806 u88 88),Z1949,Z1949⟩,⟨Z2670,Z7601,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4542 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5767,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2080,(R (R Z6958 u64 64) u70 70),Z2080,Z2080⟩,⟨(R u87 Z2829 87),Z7783,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u80 Z592 80),Z5021,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1518,(R Z5862 u126 126),Z1518,Z1518⟩,⟨(R u107 Z2269 107),Z7152,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z934 u90 90),(R (R Z5304 u60 60) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1755,(R Z6460 u88 88),Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z7427 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,(R (R Z5699 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1986,Z6851,Z1986,Z1986⟩,⟨(R u113 Z2714 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4642 u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u26 Z1326 26),(R Z5784 u126 126),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6976 u70 70) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,(R Z7811 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z5051 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u78 Z1559 78),(R Z6026 u64 64),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2315 109),(R Z7215 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z986,Z5375,Z986,Z986⟩,⟨(R u43 Z1792 43),(R Z6597 u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2523 49),Z7456,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1190 87),Z5727,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2028,(R Z6883 u64 64),Z2028,Z2028⟩,⟨Z2764,(R Z7674 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),(R Z4730 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (R Z5811 u60 60) u124 124),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u43 Z2210 43),(R Z7005 u70 70),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2889 u88 88),(R Z7845 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z750,Z5253,Z750,Z750⟩,⟨Z1602,Z6146,Z1602,Z1602⟩,⟨(R u45 Z2332 45),Z7242,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3263⟩,⟨⟨(R u28 Z1004 28),(R (R Z5412 u60 60) u124 124),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1860,(R Z6718 u70 70),Z1860,Z1860⟩,⟨(R u113 Z2555 113),(R Z7501 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3618⟩⟩,⟨⟨⟨Z181,(R (R Z4243 u60 60) u124 124),Z181,Z181⟩,⟨(R u8 Z1220 8),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2057,(R Z6915 u70 70),Z2057,Z2057⟩,⟨Z2804,(R Z7711 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u43 Z522 43),Z4992,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1493,Z5838,Z1493,Z1493⟩,⟨(R u107 Z2232 107),(R Z7032 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5275 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u28 Z1630 28),Z6336,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7292 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3326⟩,⟨⟨Z1042,Z5488,Z1042,Z1042⟩,⟨Z1884,(R Z6752 u88 88),Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R Z7569 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R (R Z5669 u60 60) u124 124),Z1103,Z1103⟩,⟨Z1959,(R Z6818 u88 88),Z1959,Z1959⟩,⟨Z2677,(R Z7611 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z263 8),Z4570,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u26 Z1314 26),(R (R Z5771 u60 60) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2087,(R Z6963 u70 70),Z2087,Z2087⟩,⟨(R u87 Z2833 87),Z7787,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u80 Z609 80),Z5029,(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1523,(R (R (R Z5866 u60 60) u124 124) u126 126),Z1523,Z1523⟩,⟨(R u107 Z2275 107),(R Z7172 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z959 u23 23),Z5309,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1771,(R Z6476 u88 88),Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z7431 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,(R (R Z5706 u60 60) u124 124),Z1139,Z1139⟩,⟨(R Z1993 u70 70),Z6856,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2725 113),(R Z7655 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4682 u60 60) u124 124),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u28 Z1365 28),(R Z5788 u126 126),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2175,(R (R Z6980 u70 70) u88 88),Z2175,Z2175⟩,⟨(R Z2866 u64 64),(R Z7822 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5055 u60 60) u124 124),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1575,(R Z6044 u70 70),Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z7225,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3238⟩,⟨⟨Z992,(R (R Z5379 u60 60) u124 124),Z992,Z992⟩,⟨(R u107 Z1819 107),(R Z6626 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z7460 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1194 87),Z5731,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2043,(R Z6895 u70 70),Z2043,Z2043⟩,⟨Z2776,(R Z7678 u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u26 Z475 26),Z4927,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 Z1421 28),Z5819,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2216 43),(R Z7010 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2893,(R Z7851 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z776,Z5258,Z776,Z776⟩,⟨(R u87 Z1609 87),Z6206,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2356 109),Z7257,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z1008,(R (R Z5451 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1866,(R Z6723 u70 70),Z1866,Z1866⟩,⟨Z2575,(R Z7508 u88 88),Z2575,Z2575⟩,Z3633⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4304 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u26 Z1255 26),Z5754,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2061,(R (R Z6934 u70 70) u88 88),Z2061,Z2061⟩,⟨(R Z2812 u23 23),Z7728,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u107 Z545 107),Z5002,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1499,(R (R Z5844 u60 60) u124 124),Z1499,Z1499⟩,⟨(R u107 Z2237 107),(R Z7070 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5281,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1655,(R Z6402 u88 88),Z1655,Z1655⟩,⟨(R Z2457 u16 16),Z7406,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3373⟩,⟨⟨Z1067,Z5494,Z1067,Z1067⟩,⟨Z1888,Z6779,Z1888,Z1888⟩,⟨Z2640,(R Z7573 u88 88),Z2640,Z2640⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3716,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u87 Z1082 87),(R (R Z5503 u60 60) u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1918 109),Z6789,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2653 u60 60),Z7579,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4358 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1301 u90 90),(R Z5759 u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2066,(R Z6941 u70 70),Z2066,Z2066⟩,⟨Z2819,(R Z7775 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u107 Z556 107),Z5014,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1509,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1509,Z1509⟩,⟨Z2242,(R (R Z7117 u64 64) u88 88),Z2242,Z2242⟩,(R u107 Z3042 107)⟩,⟨⟨Z921,(R Z5290 u126 126),Z921,Z921⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6422,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u80 Z2479 80),Z7417,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3795,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,(R (R Z5677 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1967,(R Z6825 u88 88),Z1967,Z1967⟩,⟨(R u49 Z2682 49),(R Z7632 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z315,(R Z4584 u126 126),Z315,Z315⟩,⟨(R u28 (R u26 Z1319 26) 28),(R Z5777 u126 126),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R Z2099 u72 72),(R Z6968 u70 70),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2844,(R Z7793 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u45 Z634 45),Z5037,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1532 26),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2301 45),Z7194,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3180 u64 64)⟩,⟨⟨Z970,Z5353,Z970,Z970⟩,⟨Z1778,Z6506,Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z7438,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3498⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3861,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1146 u70 70),Z5712,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2017,(R Z6868 u64 64),Z2017,Z2017⟩,⟨Z2745,(R Z7663 u88 88),Z2745,Z2745⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4700 u60 60) u124 124),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1403,Z5797,Z1403,Z1403⟩,⟨Z2196,(R Z6988 u70 70),Z2196,Z2196⟩,⟨Z2872,Z7834,Z2872,Z2872⟩⟩,⟨⟨(R u78 Z716 78),Z5203,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1584,(R Z6058 u70 70),Z1584,Z1584⟩,⟨(R u109 Z2325 109),(R Z7232 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3250⟩,⟨⟨(R u28 Z997 28),(R (R Z5394 u60 60) u124 124),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1837,(R Z6698 u64 64),Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z7476,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z4110 u60 60) u124 124),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5743,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2049,(R (R Z6905 u70 70) u88 88),Z2049,Z2049⟩,⟨(R Z2784 u126 126),(R (R Z7684 u64 64) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4949 u60 60) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1467,Z5828,Z1467,Z1467⟩,⟨(R u43 Z2224 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5267,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1614,Z6300,Z1614,Z1614⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7277 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z1031,Z5474,Z1031,Z1031⟩,⟨Z1875,Z6733,Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z7545 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,Z5658,Z1096,Z1096⟩,⟨(R u109 Z1931 109),Z6800,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2664,Z7598,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4504 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1306,Z5764,Z1306,Z1306⟩,⟨Z2076,(R (R Z6947 u70 70) u88 88),Z2076,Z2076⟩,⟨(R u87 Z2823 87),Z7780,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z565,(R (R Z5018 u60 60) u124 124),Z565,Z565⟩,⟨Z1515,(R Z5858 u126 126),Z1515,Z1515⟩,⟨(R u43 Z2247 43),(R Z7144 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3105⟩,⟨⟨(R Z931 u90 90),(R (R Z5300 u60 60) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1731,(R Z6448 u64 64),Z1731,Z1731⟩,⟨(R u49 Z2490 49),(R Z7423 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,(R (R Z5690 u60 60) u124 124),Z1112,Z1112⟩,⟨Z1975,Z6848,Z1975,Z1975⟩,⟨(R u113 Z2708 113),(R Z7638 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4616 u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z5781 u126 126),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6973 u70 70) u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,Z7798,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5047,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1547,(R Z5984 u88 88),Z1547,Z1547⟩,⟨(R u45 Z2312 45),Z7200,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u87 Z980 87),Z5372,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1782,(R Z6530 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2519 113),Z7453,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1187 87),Z5716,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2022,Z6872,Z2022,Z2022⟩,⟨Z2754,(R Z7669 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z4724 u60 60) u124 124) u126 126),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1410 u92 92),(R Z5805 u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2203,(R Z7002 u70 70),Z2203,Z2203⟩,⟨Z2880,(R Z7841 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5219 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1594 u23 23),(R Z6094 u70 70),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨Z2329,(R (R Z7237 u64 64) u88 88),Z2329,Z2329⟩,Z3260⟩,⟨⟨Z1001,(R (R Z5405 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1853,(R Z6712 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z7484,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3613⟩⟩,⟨⟨⟨Z175,Z4118,Z175,Z175⟩,⟨(R u8 Z1215 8),(R (R Z5747 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2053 8),(R Z6911 u70 70),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2790,Z7699,Z2790,Z2790⟩⟩,⟨⟨(R Z509 u90 90),Z4961,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1477,Z5834,Z1477,Z1477⟩,⟨(R u107 Z2228 107),(R (R Z7026 u64 64) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u26 Z2953 26)⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z5272,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u87 Z1618 87),Z6314,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7286 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3321⟩,⟨⟨(R Z1039 u92 92),Z5483,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1879,Z6740,Z1879,Z1879⟩,⟨(R u113 Z2613 113),(R Z7560 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1100,Z5664,Z1100,Z1100⟩,⟨Z1950,Z6809,Z1950,Z1950⟩,⟨Z2673,Z7602,Z2673,Z2673⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4543 u60 60) u124 124),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5768,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2081,(R (R Z6959 u70 70) u88 88),Z2081,Z2081⟩,⟨Z2830,Z7784,Z2830,Z2830⟩⟩,⟨⟨(R u80 Z596 80),Z5024,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1519,(R (R Z5863 u60 60) u124 124),Z1519,Z1519⟩,⟨(R u107 Z2270 107),(R Z7162 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z936,Z5306,Z936,Z936⟩,⟨Z1756,(R Z6469 u88 88),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7428 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1126,Z5701,Z1126,Z1126⟩,⟨Z1990,Z6852,Z1990,Z1990⟩,⟨(R u113 Z2718 113),(R Z7652 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4644 u126 126),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1327 26),Z5785,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6977 u70 70) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),(R Z7814 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R Z5052 u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1567 u90 90) u126 126),(R Z6028 u64 64),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2316 109),Z7216,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z989,Z5376,Z989,Z989⟩,⟨(R u43 Z1802 43),(R Z6598 u64 64),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2524 49),Z7457,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1191 87),Z5728,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2029,(R (R Z6889 u70 70) u88 88),Z2029,Z2029⟩,⟨Z2770,(R Z7675 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z449 65),Z4921,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R (R (R Z5814 u60 60) u124 124) u126 126),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u43 Z2212 43),(R Z7006 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2890 u88 88),(R Z7847 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5255 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u87 Z1603 87),(R Z6166 u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2334 45),Z7244,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3298⟩,⟨⟨Z1005,(R (R (R Z5415 u60 60) u124 124) u126 126),Z1005,Z1005⟩,⟨Z1862,(R (R Z6719 u70 70) u88 88),Z1862,Z1862⟩,⟨(R u113 Z2556 113),(R Z7503 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3619⟩⟩,⟨⟨⟨Z182,(R (R Z4244 u60 60) u124 124),Z182,Z182⟩,⟨(R u8 Z1221 8),(R (R Z5751 u60 60) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2058 8),(R (R Z6916 u64 64) u70 70),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2809 u23 23),Z7721,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z525 43),Z4994,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1494,Z5839,Z1494,Z1494⟩,⟨(R u107 Z2233 107),(R (R Z7033 u64 64) u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5276,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u28 Z1636 28),Z6342,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7399 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3328⟩,⟨⟨(R Z1063 u23 23),Z5489,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1885,Z6758,Z1885,Z1885⟩,⟨Z2626,(R Z7570 u88 88),Z2626,Z2626⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3765,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1104,(R Z5670 u126 126),Z1104,Z1104⟩,⟨Z1961,(R Z6820 u88 88),Z1961,Z1961⟩,⟨(R Z2678 u124 124),Z7619,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4577 u60 60) u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u26 Z1315 26),(R Z5772 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2089,(R Z6964 u70 70),Z2089,Z2089⟩,⟨Z2834,Z7788,Z2834,Z2834⟩⟩,⟨⟨(R Z615 u92 92),Z5031,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1524 26),(R (R Z5867 u60 60) u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2277 107),Z7189,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z960,(R (R (R Z5310 u60 60) u124 124) u126 126),Z960,Z960⟩,⟨Z1772,(R Z6478 u88 88),Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R Z7432 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5708,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1994 u70 70),Z6857,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2726 113),(R Z7656 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4684 u60 60) u124 124),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1386,Z5789,Z1386,Z1386⟩,⟨Z2176,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2176,Z2176⟩,⟨Z2867,(R Z7826 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z703 78),Z5197,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1576,(R Z6050 u70 70),Z1576,Z1576⟩,⟨(R u109 Z2321 109),(R Z7226 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3239⟩,⟨⟨Z993,(R Z5380 u126 126),Z993,Z993⟩,⟨(R u107 Z1827 107),Z6637,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z7464,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5733,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2044,(R (R Z6900 u64 64) u70 70),Z2044,Z2044⟩,⟨Z2779,(R Z7679 u88 88),Z2779,Z2779⟩⟩,⟨⟨(R Z481 u14 14),Z4928,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R (R Z5820 u60 60) u124 124),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u43 Z2218 43),(R Z7012 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2921 113),(R Z7852 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5263,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1610,Z6218,Z1610,Z1610⟩,⟨(R u109 Z2357 109),Z7261,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u28 Z1009 28),Z5460,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1867,(R Z6725 u70 70),Z1867,Z1867⟩,⟨(R u49 Z2576 49),(R (R Z7511 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4337,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1280,Z5755,Z1280,Z1280⟩,⟨(R u8 Z2062 8),(R Z6935 u70 70),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2815,(R Z7729 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z5009 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1500,(R Z5845 u126 126),Z1500,Z1500⟩,⟨(R u107 Z2238 107),Z7080,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5282 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u80 Z1661 80),(R Z6404 u88 88),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7410 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3375⟩,⟨⟨(R u87 Z1070 87),Z5495,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1889,(R Z6781 u88 88),Z1889,Z1889⟩,⟨Z2647,(R Z7574 u88 88),Z2647,Z2647⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31083 ok31083)
