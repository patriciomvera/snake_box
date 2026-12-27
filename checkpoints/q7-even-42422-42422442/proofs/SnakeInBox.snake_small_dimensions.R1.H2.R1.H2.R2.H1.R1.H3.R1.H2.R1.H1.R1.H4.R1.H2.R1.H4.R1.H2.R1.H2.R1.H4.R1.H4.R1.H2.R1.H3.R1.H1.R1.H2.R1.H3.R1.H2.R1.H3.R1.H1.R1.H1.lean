import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309875) (lf 57349) (lf 57349)) (node (lf 3288686605) (lf 1144030866671910996) (lf 3288686605) (lf 3288686605)) (node (lf 43435743043599) (lf 1144027563506122810) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052579048063144) (lf 801734196187250730) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 110512261243017) (lf 3342691) (lf 110512261243017) (lf 110512261243017)) (node (lf 134152768077972) (lf 17046683694) (lf 134152768077972) (lf 134152768077972)) (node (lf 974937) (lf 14966423564) (lf 974937) (lf 974937)) (node (lf 1974385) (lf 127556503011396) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 548922) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833759) (lf 138555109113976) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827019) (lf 1728572) (lf 1827019) (lf 1827019)) (lf 8121147507)) (node (node (lf 1368103) (lf 107213658472488) (lf 1368103) (lf 1368103)) (node (lf 99135754527523827993837576) (lf 9298059819944828796958) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852597349) (lf 9003074034455920082956) (lf 7852597349) (lf 7852597349)) (lf 1720444884832075870))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315169293) (lf 10201022488) (lf 7315169293) (lf 7315169293)) (node (lf 44535523156041) (lf 9371864829330008408128) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943787) (lf 9003074050948594499626) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 14227767354) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023635) (lf 1004417077119418404) (lf 2023635) (lf 2023635)) (lf 132507192107217)) (node (node (lf 10268876937) (lf 14227767363) (lf 10268876937) (lf 10268876937)) (node (lf 12953575601) (lf 8264961083723387158552) (lf 12953575601) (lf 12953575601)) (node (lf 8389369933) (lf 1099008065611399276) (lf 8389369933) (lf 8389369933)) (lf 17114783927)) (node (node (lf 31338833174565) (lf 954870335600754742) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 9150449844055423057960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 9529950222) (lf 16443547813) (lf 16443547813)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3440973) (lf 13221601413) (lf 13221601413)) (node (lf 4362477615) (lf 109961766567966) (lf 4362477615) (lf 4362477615)) (node (lf 132506252353743) (lf 9150593979034708475980) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091597) (lf 127555160834096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113810124955783) (lf 3416479) (lf 113810124955783) (lf 113810124955783)) (node (lf 11511308765289750265880) (lf 113263120072776) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288921) (lf 950357389721616432) (lf 6510288921) (lf 6510288921)) (lf 16846332147)) (node (node (lf 120956615032972) (lf 17046683715) (lf 120956615032972) (lf 120956615032972)) (node (lf 117111747322053) (lf 8855337958876459368472) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827023) (lf 107761266884616) (lf 1827023) (lf 1827023)) (lf 9187586568371679461560)) (node (node (lf 97318121824421) (lf 900827140743299136) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551710789) (lf 1117015860944044078) (lf 59928551710789) (lf 59928551710789)) (node (lf 15503777959) (lf 792723698397610020) (lf 15503777959) (lf 15503777959)) (lf 3178773))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 14161084424) (lf 1990867) (lf 1990867)) (node (lf 69826438324271) (lf 936856480001851452) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220755) (lf 10201096216) (lf 1220755) (lf 1220755)) (node (lf 136901614182553) (lf 131955220676686) (lf 136901614182553) (lf 136901614182553)) (node (lf 761939) (lf 14161428530) (lf 761939) (lf 761939)) (lf 139104933028083)) (node (node (lf 1843353) (lf 819744752982736926) (lf 1843353) (lf 1843353)) (node (lf 13893181639) (lf 7379517371482252951582) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 765688906493804556) (lf 1990885) (lf 1990885)) (lf 68727329366077)) (node (node (lf 128104984289417) (lf 1080973874818842696) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 9150593966940080570422) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 855777398829170726) (lf 132506789404873) (lf 132506789404873)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1138821) (lf 1138821)) (node (lf 7315218469) (lf 1144037463741677664) (lf 7315218469) (lf 7315218469)) (node (lf 100949364644900102929432590) (lf 1117015860944044090) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052578913616040) (lf 8560118005998136262698) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 900812294652502150) (lf 3309929) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 679959) (lf 950356288330924052) (lf 679959) (lf 679959)) (node (lf 62129856913489) (lf 134154378182736) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (node (lf 139650863194270) (lf 7379409281792660979736) (lf 139650863194270) (lf 139650863194270)) (node (lf 2056403) (lf 127558315655272) (lf 2056403) (lf 2056403)) (lf 8523800691)) (node (node (lf 88859811084653856798556166) (lf 107214597963822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 9372026940224896368670) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 6789149494732342476814) (lf 7315693637) (lf 7315693637)) (lf 140204310388927))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060971) (lf 113259898847256) (lf 61026184060971) (lf 61026184060971)) (node (lf 62127843434569) (lf 9372081002112122585152) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930667) (lf 855785096081768496) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1207006482449645572) (lf 3252619) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 9076653869361651826838) (lf 16912449594) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826967) (lf 950356289538883622) (lf 1826967) (lf 1826967)) (lf 132507191877809)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 864774695634288664) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 6272523563778688778248) (lf 1843421) (lf 1843421)) (lf 66528306077753)) (node (node (lf 26940786663433) (lf 105564055535674) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181279307) (lf 9298113868637915480104) (lf 7181279307) (lf 7181279307)) (node (lf 7047274567) (lf 93468420816916) (lf 7047274567) (lf 7047274567)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 62126769446959) (lf 123155906297886) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 9372081009808703979598) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080994218402152652) (lf 129754318340146) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 113260302033034) (lf 3539325) (lf 113260302033034) (lf 113260302033034)) (node (lf 16711622839) (lf 136352864600136) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 122608298623024) (lf 15101272277) (lf 15101272277)) (lf 2007157)) (node (node (lf 1288081172555055118) (lf 878301993096364056) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 125908377247941) (lf 8265096191712208519192) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 6493920523659648335884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8523849851)) (node (node (lf 101716705222823) (lf 1008911880586788928) (lf 101716705222823) (lf 101716705222823)) (node (lf 59928551661581) (lf 1008906378532044854) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642341) (lf 801730897652367396) (lf 66528037642341) (lf 66528037642341)) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308953267) (lf 138549740404776) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 950357387305697292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110620845065368920025317422) (lf 1099008059235991612) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268876933) (lf 13087522846) (lf 10268876933) (lf 10268876933)) (node (lf 67624059232307) (lf 123159530176596) (lf 67624059232307) (lf 67624059232307)) (node (lf 680011) (lf 14161477688) (lf 680011) (lf 680011)) (lf 16443662549)) (node (node (lf 319523) (lf 900809546275553310) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 900806791725006878) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 6789194529629104635916) (lf 1990887) (lf 1990887)) (lf 14020088513050138345532)) (node (node (lf 8560118009301034123400) (lf 1144024269602144328) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629957) (lf 918839882200645690) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108608430249) (lf 104464745201702) (lf 128108608430249) (lf 128108608430249)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 4094042149) (lf 1144046259834699888) (lf 4094042149) (lf 4094042149)) (node (lf 113813078204559) (lf 1135039055815114810) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449960491) (lf 11408998442) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 3309933) (lf 2885787659) (lf 2885787659)) (node (lf 11437512781245968695318) (lf 131953610063926) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 974871) (lf 14161182740) (lf 974871) (lf 974871)) (node (lf 62129722499121) (lf 134156257230956) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 13423370312) (lf 1253401) (lf 1253401)) (node (lf 1441187618913452080) (lf 9150341748868272947224) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 2056347) (lf 14161576004) (lf 2056347) (lf 2056347)) (lf 7986798647)) (node (node (lf 127005875314855) (lf 112163272884270) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668971721) (lf 7084369471799921393704) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 93468018163726) (lf 15906709733) (lf 15906709733)) (lf 1148553160883421374))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 136349643374616) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192781) (lf 8855392028460266979400) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194637) (lf 1071953475719888944) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 113262583201856) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002143725928598) (lf 950356289807319082) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 132506789224625)) (node (node (lf 3959644179) (lf 16644333688) (lf 3959644179) (lf 3959644179)) (node (lf 1630403) (lf 1080947480969297944) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 6494019600652427411464) (lf 16980353229) (lf 16980353229)) (lf 13872496543862660726840)) (node (node (lf 57727112241161) (lf 112163272884282) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 9298239969427482083368) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 127553281785876) (lf 16040927463) (lf 16040927463)) (lf 3293449))) (node (node (node (lf 4765048839) (lf 3375445) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446953) (lf 139648580960286) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670280) (lf 9298240000213807661152) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1957999) (lf 107764488110136) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 116561923440716) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272265) (lf 1044951123838697520) (lf 15101272265) (lf 15101272265)) (lf 68727597867109)) (node (node (lf 12819095695) (lf 954870333587488792) (lf 12819095695) (lf 12819095695)) (node (lf 8412634141899923931268) (lf 9150593950447406153752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 6567779557548658819084) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 8523833403)) (node (node (lf 101716705222821) (lf 1135014321366990912) (lf 101716705222821) (lf 101716705222821)) (node (lf 100344827939109294114947084) (lf 7527172402059630149686) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 1044939578161299492) (lf 66527500509225) (lf 66527500509225)) (lf 3490073))) (node (node (node (lf 79791760605869319544422404) (lf 3473761) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12013838485) (lf 12885426222) (lf 12013838485) (lf 12013838485)) (node (lf 134704470204565) (lf 122608298328076) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192058063) (lf 936856487383924804) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1745045) (lf 376867) (lf 1745045) (lf 1745045)) (node (lf 11585104750433446215706) (lf 139652204838996) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 614427) (lf 116012436029500) (lf 614427) (lf 614427)) (lf 16712114405)) (node (node (lf 1368227) (lf 1008913529518686238) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1080950779504181278) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 801717703512834060) (lf 1925315) (lf 1925315)) (lf 1139548161054703836)) (node (node (lf 3154468875) (lf 1080976073842098252) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898132676) (lf 1135012667535654970) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136904835899593) (lf 129753513033766) (lf 136904835899593) (lf 136904835899593)) (lf 3309863)))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 7315365937) (lf 86871619387416) (lf 7315365937) (lf 7315365937)) (node (lf 8781650092566125297806) (lf 9371846814931498893376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726091) (lf 8781532978078582079530) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3342703) (lf 11476770955) (lf 11476770955)) (node (lf 105015777091735) (lf 12885426234) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777863) (lf 116009483075620) (lf 1777863) (lf 1777863)) (lf 13577312605488510795824)) (node (node (lf 10330573028832560988180) (lf 13825065027) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926222979120) (lf 1134990677302951960) (lf 175926222979120) (lf 175926222979120)) (node (lf 6510321741) (lf 1062977070374420584) (lf 6510321741) (lf 6510321741)) (lf 16712130743)) (node (node (lf 1035920284480454790) (lf 136352529055790) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769540) (lf 954855485616898088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 7674674275065304383502) (lf 16443613413) (lf 16443613413)) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 11142328842871013457934) (lf 10603577374) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 123709085573325) (lf 9298239987019668127816) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057873101) (lf 12752126000) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961448981879698046982) (lf 3187075) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 35737953443865) (lf 136352327729216) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901717) (lf 950373881993625642) (lf 8120901717) (lf 8120901717)) (lf 1085498367650955440)) (node (node (lf 1269909) (lf 16912449603) (lf 1269909) (lf 1269909)) (node (lf 46734412128261) (lf 7822284261949826400280) (lf 46734412128261) (lf 46734412128261)) (node (lf 778319) (lf 9127297032) (lf 778319) (lf 778319)) (lf 136904835801273)) (node (node (lf 57727112224777) (lf 131954482479162) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 1117002666804314158) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577847527) (lf 6567806592340562624548) (lf 16577847527) (lf 16577847527)) (lf 3244301))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 16107577512) (lf 105564391079976) (lf 16107577512) (lf 16107577512)) (node (lf 942163) (lf 9372081028500401651824) (lf 942163) (lf 942163)) (node (lf 69826572574799) (lf 127556100358204) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46730922074117) (lf 1335363) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416524441) (lf 138552156323916) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 14161412144) (lf 14564270233) (lf 14564270233)) (lf 13724936103172250681444)) (node (node (lf 1581215) (lf 1116999920173121560) (lf 1581215) (lf 1581215)) (node (lf 5302198343) (lf 9372080980121890029592) (lf 5302198343) (lf 5302198343)) (node (lf 942183) (lf 91268860657676) (lf 942183) (lf 942183)) (lf 17114816755)) (node (node (lf 128105521160357) (lf 918844288233209928) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 9298077847537477845046) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807751456828358694338600) (lf 129753378816036) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3440927))) (node (node (node (lf 110511187370119) (lf 3162467) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443187349) (lf 15033172014) (lf 16443187349) (lf 16443187349)) (node (lf 9002984002601856041108) (lf 1062965519932293132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762366017742) (lf 15570813032) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691192343) (lf 12214362166) (lf 3691192343) (lf 3691192343)) (node (lf 8389107771) (lf 139653010145376) (lf 8389107771) (lf 8389107771)) (node (lf 1810643) (lf 129757338239036) (lf 1810643) (lf 1810643)) (lf 16980549845)) (node (node (lf 10773348921001831055364) (lf 1134996726899245086) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729259970569) (lf 8855301933377975222302) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 12751831052) (lf 1597603) (lf 1597603)) (lf 1139548161054703836)) (node (node (lf 128654337392778) (lf 1008922877850550356) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854107422429315212) (lf 1080973869248479290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803241) (lf 855780697632538666) (lf 136905372803241) (lf 136905372803241)) (lf 3522863))))) (node (node (node (node (node (lf 155655) (lf 3326259) (lf 155655) (lf 155655)) (node (lf 7315267627) (lf 1080987068958376032) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929465414) (lf 1008922871206674490) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8855486620552901755048) (lf 855781797144182826) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 756688309476966532) (lf 3178857) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1098979476094877844) (lf 12214288438) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 729111) (lf 950356287928270862) (lf 729111) (lf 729111)) (node (lf 62129856946281) (lf 129755526299716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 1597498) (lf 10268893319) (lf 10268893319)) (node (lf 105565935550622) (lf 139654620758136) (lf 105565935550622) (lf 105565935550622)) (node (lf 2056415) (lf 778300) (lf 2056415) (lf 2056415)) (lf 8523817079)) (node (node (lf 30239724216359) (lf 918841537642201128) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485877768) (lf 7822347315643144585246) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 129751768203276) (lf 7047258181) (lf 7047258181)) (lf 1720444884563640414))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 7315365901) (lf 105563317338136) (lf 7315365901) (lf 7315365901)) (node (lf 53331750412365) (lf 8855392024062220468288) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846250155) (lf 129753781469226) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476885643) (lf 3195253) (lf 11476885643) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 15033172026) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728663) (lf 1062972118612672548) (lf 1728663) (lf 1728663)) (lf 132507192107185)) (node (node (lf 12416393353) (lf 14228676692) (lf 12416393353) (lf 12416393353)) (node (lf 12953526449) (lf 8855256894083166552088) (lf 12953526449) (lf 12953526449)) (node (lf 15101305045) (lf 15839420524) (lf 15101305045) (lf 15101305045)) (lf 16577781943)) (node (node (lf 22542605918217) (lf 1008913531129298998) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 9371810772940340330536) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 12751847438) (lf 15369543845) (lf 15369543845)) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3457357) (lf 11074183301) (lf 11074183301)) (node (lf 7583703087) (lf 112160789856286) (lf 7583703087) (lf 7583703087)) (node (lf 123709085556937) (lf 9298167931624653324364) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590605) (lf 129754184122416) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86871016292486) (lf 3441021) (lf 86871016292486) (lf 86871016292486)) (node (lf 12953526455) (lf 116561655005256) (lf 12953526455) (lf 12953526455)) (node (lf 8120901705) (lf 950360688256548912) (lf 8120901705) (lf 8120901705)) (lf 16443662515)) (node (node (lf 1302559) (lf 17047249022) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 9150485864056349065240) (lf 112713432342661) (lf 112713432342661)) (node (lf 2089183) (lf 114358336749576) (lf 2089183) (lf 2089183)) (lf 1121531562716496056)) (node (node (lf 101716168335525) (lf 918841539252813888) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 864791188308705334) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 855780697229885476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195157))) (node (node (node (lf 13356032135) (lf 3391835) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 123156577386536) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1728659) (lf 1004392886252634124) (lf 1728659) (lf 1728659)) (node (lf 69826438094895) (lf 13153894460) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408787) (lf 13087473688) (lf 14295408787) (lf 14295408787)) (node (lf 9150449853405433495704) (lf 136353267253326) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 761931) (lf 116010825252920) (lf 761931) (lf 761931)) (lf 16712114419)) (node (node (lf 1843393) (lf 878301993499017246) (lf 1843393) (lf 1843393)) (node (lf 15503794375) (lf 8855256897381701435422) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 8707628891700623392780) (lf 1876163) (lf 1876163)) (lf 14020088513050675347548)) (node (node (lf 128105521160329) (lf 1117002669690388552) (lf 128105521160329) (lf 128105521160329)) (node (lf 114912724033677) (lf 9372026953419035902006) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404841) (lf 6789194543922755797030) (lf 132506789404841) (lf 132506789404841)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 1204357) (lf 1204357)) (node (lf 4093992973) (lf 1117024662070427760) (lf 4093992973) (lf 4093992973)) (node (lf 100949364644899552838074382) (lf 1135030259721961530) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1925227) (lf 101166478721066) (lf 1925227) (lf 1925227))) (node (node (lf 900812294652502148) (lf 3342697) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 31339772796967) (lf 113261912113206) (lf 31339772796967) (lf 31339772796967)) (node (lf 778263) (lf 116008409333780) (lf 778263) (lf 778263)) (node (lf 62129856913457) (lf 129757942218856) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224791) (lf 13422362659) (lf 12282224791) (lf 12282224791)) (node (lf 139650796011678) (lf 8855148807692109463576) (lf 139650796011678) (lf 139650796011678)) (node (lf 1728667) (lf 129757338910828) (lf 1728667) (lf 1728667)) (lf 7986896951)) (node (node (lf 88859811120682653817520134) (lf 13086703662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 9372080983420424912926) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 747675607495917582) (lf 7852564549) (lf 7852564549)) (lf 1148555360443678942))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 26941189316623) (lf 116558433779736) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192783) (lf 8855355999663247949896) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792478797) (lf 101166881374256) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758472331) (lf 3375481) (lf 13758472331) (lf 13758472331)) (node (lf 1515577) (lf 17046683706) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 116009617293350) (lf 2023623) (lf 2023623)) (lf 132507057856721)) (node (node (lf 2080595987) (lf 15033983072) (lf 2080595987) (lf 2080595987)) (node (lf 581699) (lf 900803493190123544) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 6493884492663606050824) (lf 14832804045) (lf 14832804045)) (lf 13872496543863466164312)) (node (node (lf 57727649128487) (lf 107215269134394) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996939) (lf 9371900844932887904296) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 96766955749396) (lf 7047274535) (lf 7047274535)) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 4362477609) (lf 131951999451166) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229322191048) (lf 9150593983432754987092) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1135039063399416012) (lf 104465953161272) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 113260302033030) (lf 3359103) (lf 113260302033030) (lf 113260302033030)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (node (lf 14564368585) (lf 950367285326413872) (lf 14564368585) (lf 14564368585)) (lf 68727597867123)) (node (node (lf 1288081172555022350) (lf 107212584730648) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 117111747289221) (lf 9150539907251877609496) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 81373255860236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 8389615675)) (node (node (lf 97318121824393) (lf 1008913531800387648) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344827939109294114947140) (lf 1080963973643714614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738633) (lf 104464610983972) (lf 66527500738633) (lf 66527500738633)) (lf 3408153))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1089971177395601554) (lf 139649252048936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762089264516544363790356) (lf 950360685840629772) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735787) (lf 15838576700) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295441557) (lf 11275624488) (lf 14295441557) (lf 14295441557)) (node (lf 11584825526706189451290) (lf 131955623329876) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1007699) (lf 14966833212) (lf 1007699) (lf 1007699)) (lf 139104933028069)) (node (node (lf 352291) (lf 900827138461597726) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 918821190502924318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 792710504258076684) (lf 1892547) (lf 1892547)) (lf 14020088509751603462204)) (node (node (lf 8560118009301034107016) (lf 927853686511222860) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793800333) (lf 954868679756480570) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803301) (lf 11140562982) (lf 136905372803301) (lf 136905372803301)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1335431) (lf 1335431)) (node (lf 3288637453) (lf 1135043458626453624) (lf 3288637453) (lf 3288637453)) (node (lf 131405532717199) (lf 1144046255204073530) (lf 131405532717199) (lf 131405532717199)) (node (lf 109412288176133265261412394) (lf 1044939578563952682) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2885804043) (lf 3162479) (lf 2885804043) (lf 2885804043)) (node (lf 93696104703966975552176150) (lf 136351656640566) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038938879508502) (lf 1004396186398179364) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 62129454063665)) (node (node (lf 31337759285257) (lf 13691543628) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441187618913452080) (lf 83566776401944) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9224371956932425629850) (lf 1062965524495695952) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16712130803)) (node (node (lf 127005875298439) (lf 116561319460910) (lf 127005875298439) (lf 127005875298439)) (node (lf 119311039013001) (lf 7822239234749645635624) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 6789194530728616263694) (lf 16443580645) (lf 16443580645)) (lf 9408965512754617893054))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 138548666662936) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 9298113886230101524552) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389501005) (lf 11811651632) (lf 8389501005) (lf 8389501005))) (node (node (lf 43432789794827) (lf 3473785) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772715033) (lf 116561118134336) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 1004399485335765034) (lf 1777753) (lf 1777753)) (lf 1085498367919587536)) (node (node (lf 1302683) (lf 16643981379) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 1116976278525132824) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 855777396815904776) (lf 1810637) (lf 1810637)) (lf 13872496542763149099064)) (node (node (lf 26940786647049) (lf 116561319460922) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 100059450884142) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 129752305074196) (lf 16577798375) (lf 16577798375)) (lf 3326217))) (node (node (node (lf 9597689991) (lf 3391829) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607913) (lf 11274666024) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898653896) (lf 9372026976508780085344) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856929871) (lf 8560226100085774745656) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 123158993305676) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950553) (lf 1062965522348212272) (lf 16711950553) (lf 16711950553)) (lf 68727597867093)) (node (node (lf 105014031999119) (lf 1008895936929988632) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 9298167903037351002136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101272273) (lf 738667308729532428) (lf 15101272273) (lf 15101272273)) (lf 17114833147)) (node (node (lf 97318121808009) (lf 1144019869408149568) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939107644646129676) (lf 9150485880549023481910) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205487820872) (lf 1062953976670814244) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522841))) (node (node (node (lf 9740205152083657170950) (lf 3490145) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16443138213) (lf 13422362670) (lf 16443138213) (lf 16443138213)) (node (lf 9003002018649834406084) (lf 950367282910494732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735759) (lf 1044942878441013316) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408773) (lf 548910) (lf 14295408773) (lf 14295408773)) (node (lf 11585104749883086422042) (lf 131956428636256) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1007643) (lf 122609505796156) (lf 1007643) (lf 1007643)) (lf 16712114389)) (node (node (lf 1400995) (lf 1080953531370700830) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 1134993975837933598) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 101164465455116) (lf 1925283) (lf 1925283)) (lf 139105000128748)) (node (node (lf 11476942986) (lf 1117004870861127756) (lf 11476942986) (lf 11476942986)) (node (lf 8117504253868195217548) (lf 1144019866924613690) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899561) (lf 6567833617236861780010) (lf 136904835899561) (lf 136904835899561)) (lf 3326247)))) (node (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 7315267597) (lf 92369177608216) (lf 7315267597) (lf 7315267597)) (node (lf 8781650092566125265038) (lf 7822338327135587500096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726059) (lf 107763548586026) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3457393) (lf 13624254603) (lf 13624254603)) (node (lf 135802505339063) (lf 13422362682) (lf 135802505339063) (lf 135802505339063)) (node (lf 2023641) (lf 122606552842276) (lf 2023641) (lf 2023641)) (lf 13577312605488242360368)) (node (node (lf 10330573028832560988168) (lf 13826023502) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187618913452080) (lf 819738698957897752) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8389402717) (lf 1099005866588143720) (lf 8389402717) (lf 8389402717)) (lf 17114783987)) (node (node (lf 8486322021408760414342) (lf 138551552344110) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7969930299079227113608) (lf 1008898681950650408) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 8560117990604973473806) (lf 15906676933) (lf 15906676933)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3539273) (lf 13221568645) (lf 13221568645)) (node (lf 11142328842871013425166) (lf 100066161770526) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 132505178595533) (lf 9372026963314640552008) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127639757) (lf 7674728336952530599984) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961593105863866925062) (lf 3219847) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 66524816023593) (lf 138551351017536) (lf 66524816023593) (lf 66524816023593)) (node (lf 5973385241) (lf 1004417077522071594) (lf 5973385241) (lf 5973385241)) (lf 1085497268139327664)) (node (node (lf 1269901) (lf 16913031292) (lf 1269901) (lf 1269901)) (node (lf 97926681079912863791333380) (lf 9298023787849274884120) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 882809989696618504) (lf 1040479) (lf 1040479)) (lf 1121531563521933528)) (node (node (lf 31339370061833) (lf 136350381572154) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 1135017065582231598) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 765702100633337892) (lf 16040911047) (lf 16040911047)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 16107700401) (lf 109962437656616) (lf 16107700401) (lf 16107700401)) (node (lf 679955) (lf 950356287525617672) (lf 679955) (lf 679955)) (node (lf 69826572574767) (lf 129755123646524) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1243006692703223812) (lf 13086605347) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16711622825) (lf 139651667968076) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 14966718512) (lf 16711884953) (lf 16711884953)) (lf 13724918087124272316500)) (node (node (lf 1843359) (lf 1135014318682636312) (lf 1843359) (lf 1843359)) (node (lf 6912860231) (lf 756691602709479454) (lf 6912860231) (lf 6912860231)) (node (lf 106994141370981130044981282) (lf 6494019602851450667020) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17114816747)) (node (node (lf 128104447385737) (lf 927851487487967304) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 9371864823832450269238) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751488355205487591464) (lf 134151425392676) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473695))) (node (node (node (lf 110512261111943) (lf 3195235) (lf 110512261111943) (lf 110512261111943)) (node (lf 16443023509) (lf 16107044910) (lf 16443023509) (lf 16443023509)) (node (lf 9003002017000365523092) (lf 1062972117002059788) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374758) (lf 15839248492) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080563219) (lf 13087719478) (lf 2080563219) (lf 2080563219)) (node (lf 8389140541) (lf 136355548954736) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 130856044576828) (lf 1810635) (lf 1810635)) (lf 16443547861)) (node (node (lf 11342749829) (lf 1135014319085289502) (lf 11342749829) (lf 11342749829)) (node (lf 57729796874249) (lf 7822320294045380313118) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 139104597410012)) (node (node (lf 128654337392778) (lf 1080980471888609364) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898083468) (lf 1117002666804314170) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789159081) (lf 7674638261661448142890) (lf 132506789159081) (lf 132506789159081)) (lf 3162419))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4093992997) (lf 1117015865977405536) (lf 4093992997) (lf 4093992997)) (node (lf 100948774286038799349235726) (lf 1144030862041055290) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150634525732254580904) (lf 97867943788586) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900803497552822404) (lf 3211625) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134152365310100) (lf 105565330604086) (lf 134152365310100) (lf 134152365310100)) (node (lf 680007) (lf 116008006680590) (lf 680007) (lf 680007)) (node (lf 62129856946257) (lf 134153572876356) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 12886237248) (lf 12282175639) (lf 12282175639)) (node (lf 139650863194294) (lf 139654889193596) (lf 139650863194294) (lf 139650863194294)) (node (lf 1826971) (lf 1826876) (lf 1826971) (lf 1826971)) (lf 8121147495)) (node (node (lf 88858040197222780681601030) (lf 1008913530189774888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 8855446048566051340318) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 134149814779916) (lf 7047258149) (lf 7047258149)) (lf 14093884496544902529118))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349415) (lf 109961363914776) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843434573) (lf 9371900858127027437632) (lf 62127843434573) (lf 62127843434573)) (node (lf 15772246187) (lf 130853293113386) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 16107044922) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827015) (lf 14161313828) (lf 1827015) (lf 1827015)) (lf 132507192074449)) (node (node (lf 119309428007049) (lf 15033172003) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115624272048) (lf 9150404799263056248856) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101305037) (lf 15839518828) (lf 15101305037) (lf 15101305037)) (lf 9372063017957968363702)) (node (node (lf 57727112241189) (lf 1135014320695902262) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 9150503887250951602216) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 6494019607249497178132) (lf 1892455) (lf 1892455)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3490125) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622121) (lf 113260301500446) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178579145) (lf 9371954907919625748556) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167116) (lf 134152230699056) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 927828394254614662) (lf 3473789) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416639145) (lf 123158724870216) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 116010288382000) (lf 5973286937) (lf 5973286937)) (lf 16846315699)) (node (node (lf 10551960965571011592206) (lf 878288798956634136) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377215173) (lf 9298059816646293913624) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826975) (lf 129751499767816) (lf 1826975) (lf 1826975)) (lf 1121530463204868280)) (node (node (lf 92919941079177) (lf 954868685058244672) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 900819985864540214) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 8707655926492527198244) (lf 1908841) (lf 1908841)) (lf 3277077))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920815357025861650) (lf 131952670539816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1744981) (lf 950350790235832332) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332567834702) (lf 13959299132) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1253525) (lf 10940039198) (lf 1253525) (lf 1253525)) (node (lf 33539064487979) (lf 138552290541646) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 122608298688568) (lf 1007709) (lf 1007709)) (lf 139104664576213)) (node (node (lf 123158188507288) (lf 89620801339422) (lf 123158188507288) (lf 123158188507288)) (node (lf 13490512007) (lf 9297978755151535980574) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 93467883945996) (lf 1876131) (lf 1876131)) (lf 14020088513050675347516)) (node (node (lf 6789194545579406164104) (lf 1117002671837872200) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121510062301325) (lf 9298276005921082507318) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915977) (lf 792724797909237798) (lf 136904835915977) (lf 136904835915977)) (lf 3260709)))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 1335429) (lf 1335429)) (node (lf 7315365931) (lf 1135039058432458864) (lf 7315365931) (lf 7315365931)) (node (lf 131405666967751) (lf 1144037459110920250) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449976939) (lf 1062942977796046890) (lf 7449976939) (lf 7449976939))) (node (node (lf 1138699) (lf 3359083) (lf 1138699) (lf 1138699)) (node (lf 11437233557518980268054) (lf 116560447045686) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 974919) (lf 122608298393620) (lf 974919) (lf 974919)) (node (lf 62129856716849) (lf 130857453863016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159239) (lf 13423108168) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 6715371531134182948888) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 1827006) (lf 2056395) (lf 2056395)) (lf 8523800679)) (node (node (lf 88859811120685952352403462) (lf 109962102112302) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 1134999473395974184) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564517) (lf 6789167509130851991566) (lf 7852564517) (lf 7852564517)) (lf 1148555360443547838))) (node (node (node (lf 4630618117) (lf 3260741) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 123155503644696) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 7822347338732888768584) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930637) (lf 104465416290352) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472325) (lf 3408249) (lf 13758472325) (lf 13758472325)) (node (lf 35737953558569) (lf 109964048269376) (lf 35737953558569) (lf 35737953558569)) (node (lf 1630359) (lf 1062965521677123622) (lf 1630359) (lf 1630359)) (lf 132507057856689)) (node (node (lf 2080595979) (lf 16107044931) (lf 2080595979) (lf 2080595979)) (node (lf 614467) (lf 954846689523875864) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 76974940848136) (lf 16980353237) (lf 16980353237)) (lf 13872496543863466164280)) (node (node (lf 31338833174537) (lf 109962102112314) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 9298167911833444024360) (lf 5302214667) (lf 5302214667)) (node (lf 7449927719) (lf 9932603412) (lf 7449927719) (lf 7449927719)) (lf 3211529))) (node (node (node (lf 2617319431) (lf 3490127) (lf 2617319431) (lf 2617319431)) (node (lf 7583703081) (lf 136350046027806) (lf 7583703081) (lf 7583703081)) (node (lf 1080978823360118984) (lf 9371954912317672259668) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1135037413930598604) (lf 12348522552) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 139651399532616) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885013) (lf 950373882396278832) (lf 16711885013) (lf 16711885013)) (lf 66528306159701)) (node (node (lf 10671579279) (lf 900827138058944536) (lf 10671579279) (lf 10671579279)) (node (lf 8412670172896167502018) (lf 9371900836136794882072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 6272631652368769122316) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 8523833459)) (node (node (lf 128104984289447) (lf 1080971125838446656) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344237589254090412032012) (lf 1144014369366425654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 1062939679261163556) (lf 66528037642313) (lf 66528037642313)) (lf 3424537))) (node (node (node (lf 9740205143286557491204) (lf 3408225) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416606373) (lf 12214255662) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726248130400632852) (lf 116007872462860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192090831) (lf 15972810812) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1220741) (lf 11274838056) (lf 1220741) (lf 1220741)) (node (lf 11585104750433446281258) (lf 136353669906516) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 679963) (lf 116011630624828) (lf 679963) (lf 679963)) (lf 139104933028053)) (node (node (lf 417827) (lf 918841536971112478) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 954849988058759198) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 8707655913298387664908) (lf 1892515) (lf 1892515)) (lf 139105067245805)) (node (node (lf 1400875) (lf 954875284275494988) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1080969471201902650) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388489) (lf 12752044070) (lf 132506789388489) (lf 132506789388489)) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 7315267621) (lf 1144050657881211000) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092566125297862) (lf 8855337980866691924032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040960235) (lf 12752076842) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 11437512781245968597014) (lf 138550679928886) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1777875) (lf 950356289404665892) (lf 1777875) (lf 1777875)) (lf 13577312605488510992464)) (node (node (lf 10330428896601853558792) (lf 13690830915) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223011896) (lf 864774695634190360) (lf 175926223011896) (lf 175926223011896)) (node (lf 1810525) (lf 1071972723750453328) (lf 1810525) (lf 1810525)) (lf 17114800375)) (node (node (lf 819747502366670982) (lf 123158389325870) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107132035209) (lf 9150404808059149271080) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 792711603769704462) (lf 15638241477) (lf 15638241477)) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810447) (lf 139648178307096) (lf 61026049810447) (lf 61026049810447)) (node (lf 12396716465226540220488) (lf 9371954905720602493000) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 110016824881924623630630988) (lf 1044939578966605872) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 43432789794823) (lf 3506553) (lf 43432789794823) (lf 43432789794823)) (node (lf 66524279136297) (lf 123158187999296) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 122606955495466) (lf 6510288981) (lf 6510288981)) (lf 1085498367919587504)) (node (node (lf 1269907) (lf 16644595832) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 1134990677303050264) (lf 1613893) (lf 1613893)) (node (lf 2072797) (lf 93467615510536) (lf 2072797) (lf 2072797)) (lf 136905775456441)) (node (node (lf 31338833158153) (lf 123158389325882) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772278987) (lf 900819985864507438) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 6494001601647080685604) (lf 15638257863) (lf 15638257863)) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3424597) (lf 10134560903) (lf 10134560903)) (node (lf 12886352040) (lf 100066832859176) (lf 12886352040) (lf 12886352040)) (node (lf 696403) (lf 9298276029010826690656) (lf 696403) (lf 696403)) (node (lf 62129856929839) (lf 114361557975096) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 131955086458956) (lf 12953526441) (lf 12953526441)) (node (lf 15101272217) (lf 1071972721602969648) (lf 15101272217) (lf 15101272217)) (lf 66528306045013)) (node (node (lf 8191210140077751713934) (lf 1008913529116033048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172895966150788) (lf 9371954879332323426328) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714764496) (lf 8707601870102859120652) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 16980599027)) (node (node (lf 128104984289445) (lf 1144021520621748288) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827939109294114897932) (lf 9298059833138968330294) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205487820840) (lf 12752027684) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359007))) (node (node (node (lf 9740205152083657170948) (lf 3514795) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416491669) (lf 13690830894) (lf 12416491669) (lf 12416491669)) (node (lf 8117540287063797563540) (lf 950373879980359692) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140203773485263) (lf 13154893892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1237015) (lf 1597486) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 136354475212896) (lf 4362575931) (lf 4362575931)) (node (lf 104576584825608356753915930) (lf 127557509644348) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664461525)) (node (node (lf 1466531) (lf 1080971123556745246) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 1144001175226892318) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 1062926485121630220) (lf 1990851) (lf 1990851)) (lf 139105000128732)) (node (node (lf 15704875170) (lf 1135019269370642508) (lf 15704875170) (lf 15704875170)) (node (lf 8707800064226900869260) (lf 954873077803057210) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108474212521) (lf 6789194546121779052586) (lf 128108474212521) (lf 128108474212521)) (lf 3359023)))) (node (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 4093943821) (lf 10200924184) (lf 4093943821) (lf 4093943821)) (node (lf 8781650092016033906830) (lf 8855355995265201438784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846282987) (lf 114360618450986) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403045515) (lf 3482023) (lf 10403045515) (lf 10403045515)) (node (lf 101717107859607) (lf 13690830906) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777815) (lf 122608298524708) (lf 1777815) (lf 1777815)) (lf 13577312604388730732592)) (node (node (lf 10330573028832560971784) (lf 14227767331) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115691389105) (lf 7379517368183718068248) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820749) (lf 15570985064) (lf 6241820749) (lf 6241820749)) (lf 16577880247)) (node (node (lf 1035927981061849222) (lf 139651063988270) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 1134999473396072488) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 101164599672846) (lf 15906676901) (lf 15906676901)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 3375437) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 10603675678) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 9298113888429124780108) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104396091621) (lf 107763951239216) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81605370723245044522893318) (lf 3375485) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 66524816023577) (lf 139650862661696) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288969) (lf 14161362986) (lf 6510288969) (lf 6510288969)) (lf 7852679219)) (node (node (lf 1220749) (lf 17046683683) (lf 1220749) (lf 1220749)) (node (lf 97926681115941660810297348) (lf 7822320290746845429784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778271) (lf 1044939576282251272) (lf 778271) (lf 778271)) (lf 1121531563521933496)) (node (node (lf 57727649128457) (lf 136352529055802) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921925) (lf 1008918473160097838) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 8707628904894762926116) (lf 16040911015) (lf 16040911015)) (lf 3244303))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685160) (lf 112161460944936) (lf 131954281685160) (lf 131954281685160)) (node (lf 1745107) (lf 116007604027400) (lf 1745107) (lf 1745107)) (node (lf 62129856700463) (lf 134153170223164) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1243039678052057092) (lf 10200834072) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622809) (lf 116562057658446) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187708924056) (lf 116010422599730) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 13724936101522781798484)) (node (node (lf 15101075615) (lf 1144021517937393688) (lf 15101075615) (lf 15101075615)) (node (lf 5302181895) (lf 900806791724908574) (lf 5302181895) (lf 5302181895)) (node (lf 1892581) (lf 6567806579146423091212) (lf 1892581) (lf 1892581)) (lf 1144052860663513322)) (node (node (lf 101716705222793) (lf 954873085252239432) (lf 101716705222793) (lf 101716705222793)) (node (lf 130305886871693) (lf 8265096208204882935862) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205353373736) (lf 6494019617145101828134) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490079))) (node (node (node (lf 92919001325701) (lf 3260771) (lf 92919001325701) (lf 92919001325701)) (node (lf 101167016476820) (lf 16643981358) (lf 101167016476820) (lf 101167016476820)) (node (lf 729171) (lf 1098994316951322636) (lf 729171) (lf 729171)) (node (lf 1080995317913796814) (lf 8560226106682844512324) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080563207) (lf 475171) (lf 2080563207) (lf 2080563207)) (node (lf 140200686117047) (lf 138554572243056) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056413) (lf 134154579509308) (lf 2056413) (lf 2056413)) (lf 9298276040563618513108)) (node (node (lf 15369314469) (lf 1144021518340046878) (lf 15369314469) (lf 15369314469)) (node (lf 99135754527527676485877828) (lf 8855337962174994251806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 114358605185036) (lf 1876069) (lf 1876069)) (lf 2089087)) (node (node (lf 3288686629) (lf 1117009268907638868) (lf 3288686629) (lf 3288686629)) (node (lf 1695823) (lf 1135017065582231610) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 8707655929791062081578) (lf 136904835670185) (lf 136904835670185)) (lf 3195187))))) (node (node (node (node (node (lf 1106053) (lf 3424567) (lf 1106053) (lf 1106053)) (node (lf 2885984269) (lf 1135030264486920288) (lf 2885984269) (lf 2885984269)) (node (lf 100949364644900102929465358) (lf 1080987063388209210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150666052579047833768) (lf 855785095679115306) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 900812293645844612) (lf 3228009) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134152767963284) (lf 109963377180726) (lf 134152767963284) (lf 134152767963284)) (node (lf 974931) (lf 1062965520066510862) (lf 974931) (lf 974931)) (node (lf 62129856946225) (lf 129756331606096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159251) (lf 12885450816) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 711652307900809240) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1728715) (lf 116012436930640) (lf 1728715) (lf 1728715)) (lf 8121147447)) (node (node (lf 88859811120685952419553314) (lf 1135014319756378152) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 114912455614601) (lf 9298239963929923944478) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852630117) (lf 6789068429939049660430) (lf 7852630117) (lf 7852630117)) (lf 140204578824383))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349391) (lf 112160387203096) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412361) (lf 9372026958916594040896) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941613) (lf 134151828045866) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 16643981370) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 14966620196) (lf 2023647) (lf 2023647)) (lf 132507192074417)) (node (node (lf 7969822186296669536392) (lf 15033720928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1597507) (lf 9371765728147973521432) (lf 1597507) (lf 1597507)) (node (lf 16980386013) (lf 16376291444) (lf 16980386013) (lf 16980386013)) (lf 2039929)) (node (node (lf 31339370061863) (lf 1144021519950659638) (lf 31339370061863) (lf 31339370061863)) (node (lf 5302231115) (lf 8855392010868080934952) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 855777397621211156) (lf 7449944167) (lf 7449944167)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3359055) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688745) (lf 116558836432926) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 8855392031758801862734) (lf 132506252353741) (lf 132506252353741)) (node (lf 1135039063399416036) (lf 11945869362) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 113259295359110) (lf 3506557) (lf 113259295359110) (lf 113259295359110)) (node (lf 12416639129) (lf 131954818023496) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 122607358148656) (lf 8120901657) (lf 8120901657)) (lf 9224480056519836713138)) (node (node (lf 1288081172555055126) (lf 107212584632344) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 117111478853765) (lf 8265060162915189489688) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (lf 2056315)) (node (node (lf 128104447402149) (lf 954870336271843392) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 954863182198292534) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500755017) (lf 96768029491236) (lf 66527500755017) (lf 66527500755017)) (lf 3293461))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 136350717116456) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 950356287794053132) (lf 64327135043605) (lf 64327135043605)) (node (lf 110621361578709332567834670) (lf 15570108476) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14295441557) (lf 10603749406) (lf 14295441557) (lf 14295441557)) (node (lf 33539064487963) (lf 139651802185806) (lf 33539064487963) (lf 33539064487963)) (node (lf 761883) (lf 1062965522885083192) (lf 761883) (lf 761883)) (lf 16980549875)) (node (node (lf 303139) (lf 107212987383838) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 9371765731446508404766) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 6567833600744187363340) (lf 1925351) (lf 1925351)) (lf 14020088513050675216444)) (node (node (lf 8560118005452542083208) (lf 1135017070347386952) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306155323533) (lf 900825483422728250) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835915945) (lf 8560118003799113007142) (lf 136904835915945) (lf 136904835915945)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 7315218445) (lf 1135039060579942512) (lf 7315218445) (lf 7315218445)) (node (lf 131405666967695) (lf 1117024657037197370) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 1071950177185005610) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 3195245) (lf 1006739467) (lf 1006739467)) (node (lf 11437512781245968695334) (lf 123157516910646) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 581655) (lf 1062965520469164052) (lf 581655) (lf 581655)) (node (lf 62129722695761) (lf 134155988795496) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6715326495144419672198) (lf 13422362691) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738222010417) (lf 7084306412609045069848) (lf 35738222010417) (lf 35738222010417)) (node (lf 1663131) (lf 1062965523690389572) (lf 1663131) (lf 1663131)) (lf 8523800631)) (node (node (lf 100616656707719) (lf 109964249595950) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 819747495050919976) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 765690006005432334) (lf 6778560549) (lf 6778560549)) (lf 1148555359906676926))) (node (node (node (lf 2483200005) (lf 3293509) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 131951596797976) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843418185) (lf 8265096218100487585864) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389533805) (lf 1062946276330930224) (lf 8389533805) (lf 8389533805))) (node (node (lf 112159649513604) (lf 3424633) (lf 112159649513604) (lf 112159649513604)) (node (lf 35737953558553) (lf 112163071557696) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 1098994318696153126) (lf 2023575) (lf 2023575)) (lf 132507057660081)) (node (node (lf 3959676955) (lf 16107724912) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 1008889885857628184) (lf 1614019) (lf 1614019)) (node (lf 1810645) (lf 6789041405042750504968) (lf 1810645) (lf 1810645)) (lf 13872496543863466033208)) (node (node (lf 57728185999399) (lf 109964249595962) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893214411) (lf 9150666016837537234984) (lf 13893214411) (lf 13893214411)) (node (lf 6912794663) (lf 114359142055956) (lf 6912794663) (lf 6912794663)) (lf 3227913))) (node (node (node (lf 2617368583) (lf 3293521) (lf 2617368583) (lf 2617368583)) (node (lf 7583834161) (lf 138549069316126) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898670284) (lf 9298276022413756923988) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1135039063399366860) (lf 7674728341350577111096) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 101717107875993) (lf 113263388508236) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564368537) (lf 1004417077924724784) (lf 14564368537) (lf 14564368537)) (lf 68727329415253)) (node (node (lf 12819095703) (lf 918841536568459288) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 8855446045267516456984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348688) (lf 6493992581253686394892) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 8523833451)) (node (node (lf 128104447402121) (lf 1116999922857476160) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827885064449117683724) (lf 9371810780636921724982) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 66528037642281) (lf 11006345252) (lf 66528037642281) (lf 66528037642281)) (lf 3473689))) (node (node (node (lf 9740205152082650513412) (lf 3440993) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16443187379) (lf 475182) (lf 16443187379) (lf 16443187379)) (node (lf 134704738771141) (lf 122604942229516) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735783) (lf 16375513148) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408773) (lf 13087604776) (lf 14295408773) (lf 14295408773)) (node (lf 11585104750433446281242) (lf 138552693194836) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1007691) (lf 114354779979836) (lf 1007691) (lf 1007691)) (lf 16980582645)) (node (node (lf 1351843) (lf 954870333990141982) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 1008893184392511518) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 96766418878476) (lf 1990891) (lf 1990891)) (lf 139104664527069)) (node (node (lf 3959808043) (lf 1008918479804039244) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629901) (lf 1116998268757737530) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388457) (lf 127554489745446) (lf 132506789388457) (lf 132506789388457)) (lf 3227943)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 4094042125) (lf 1144052856904466556) (lf 4094042125) (lf 4094042125)) (node (lf 8191291231262545068174) (lf 9298059838636526469184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846266603) (lf 7674728333653995716650) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3285391) (lf 10403029131) (lf 10403029131)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827033) (lf 1004399484933111844) (lf 1827033) (lf 1827033)) (lf 111225344864161882050265136)) (node (node (lf 10330573011789929414664) (lf 13691805772) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223011888) (lf 900803493190025240) (lf 175926223011888) (lf 175926223011888)) (node (lf 6510321749) (lf 1062977069569114216) (lf 6510321749) (lf 6510321749)) (lf 16712130791)) (node (node (lf 1035927981128999074) (lf 131954482479150) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107668906121) (lf 864783491727310888) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 7231952417295469838350) (lf 15638241445) (lf 15638241445)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3424585) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 92369580261406) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858317001) (lf 9150666034429723279432) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104396091627) (lf 1062953977476120624) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 43433863667727) (lf 3539321) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279136281) (lf 131954281152576) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 122608298573866) (lf 5973385289) (lf 5973385289)) (lf 1085498367919390896)) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 1143997876692008984) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 101164197019656) (lf 794719) (lf 794719)) (lf 136905641238713)) (node (node (lf 57728185999397) (lf 131952334995514) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893197963) (lf 109955995090990) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 6494019616045590200356) (lf 15638257831) (lf 15638257831)) (lf 3195149))) (node (node (node (lf 11208302727) (lf 3473749) (lf 11208302727) (lf 11208302727)) (node (lf 131954281685160) (lf 11274764328) (lf 131954281685160) (lf 131954281685160)) (node (lf 680003) (lf 9372063005305799114848) (lf 680003) (lf 680003)) (node (lf 62129856897103) (lf 129754720993336) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46730922074131) (lf 3539327) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711688377) (lf 136353133035596) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 1098994319367241776) (lf 16711885001) (lf 16711885001)) (lf 68727329300565)) (node (node (lf 1302681) (lf 1080971123154092056) (lf 1302681) (lf 1302681)) (node (lf 1630279) (lf 9298239960631389061144) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 90169349013516) (lf 843877) (lf 843877)) (lf 16980599019)) (node (node (lf 101716168319113) (lf 918844280247222307) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 8265060179407863906358) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807456308923179341512744) (lf 114360215797796) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408159))) (node (node (node (lf 92919001325703) (lf 3539297) (lf 92919001325703) (lf 92919001325703)) (node (lf 16443187365) (lf 14227767342) (lf 16443187365) (lf 16443187365)) (node (lf 9003002018649834406036) (lf 1044951121422778380) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773452495) (lf 1044949475510779984) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080579607) (lf 12215148598) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 138553498501216) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827037) (lf 129756532932668) (lf 1827037) (lf 1827037)) (lf 16980549861)) (node (node (lf 1351717) (lf 1116999920575774750) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 7379562407478526738462) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990819) (lf 9395732492) (lf 1990819) (lf 1990819)) (lf 139105000063196)) (node (node (lf 128654337392778) (lf 1144026468625399884) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898132620) (lf 1008916274136809530) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905372803273) (lf 792726996932493354) (lf 136905372803273) (lf 136905372803273)) (lf 3457327)))) (node (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 7315365925) (lf 100065759117336) (lf 7315365925) (lf 7315365925)) (node (lf 1712209) (lf 9298077853035035983936) (lf 1712209) (lf 1712209)) (node (lf 16040943819) (lf 127554758180906) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 135802102669479) (lf 13825065018) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 950373881590972452) (lf 1728711) (lf 1728711)) (lf 132507192107241)) (node (node (lf 101715094462601) (lf 14228414548) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575609) (lf 7527091320773662916632) (lf 12953575609) (lf 12953575609)) (node (lf 8389369941) (lf 1071986467847127148) (lf 8389369941) (lf 8389369941)) (lf 17114783975)) (node (node (lf 1384489) (lf 918841538581725238) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 1144006672785031208) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 1071934784022216718) (lf 16443547845) (lf 16443547845)) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3391821) (lf 11074117765) (lf 11074117765)) (node (lf 3288719401) (lf 105563719991326) (lf 3288719401) (lf 3288719401)) (node (lf 132505178595529) (lf 8855446073854818779212) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057823949) (lf 114361021104176) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113810124955787) (lf 3391869) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524279021593) (lf 112163608428616) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967257) (lf 14966669354) (lf 8120967257) (lf 8120967257)) (lf 16577896691)) (node (node (lf 1810573) (lf 17046986878) (lf 1810573) (lf 1810573)) (node (lf 97926681115943859833552900) (lf 8265042148516679974936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843423) (lf 12751798280) (lf 1843423) (lf 1843423)) (lf 1121531563521802424)) (node (node (lf 57728185999369) (lf 900825489529700416) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162635) (lf 1080987063388209198) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781927) (lf 93469494558756) (lf 16577781927) (lf 16577781927)) (lf 3293455))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 131954281685160) (lf 113260972589096) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728707) (lf 1062965519663857672) (lf 1728707) (lf 1728707)) (node (lf 69826438324303) (lf 1556540) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1243039678253408260) (lf 10939990040) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 136902151184553) (lf 123159127523406) (lf 136902151184553) (lf 136902151184553)) (node (lf 778333) (lf 1062965522482430002) (lf 778333) (lf 778333)) (lf 13724936103172250566740)) (node (node (lf 1581209) (lf 107212987285534) (lf 1581209) (lf 1581209)) (node (lf 98531217785703672605851654) (lf 1008893184392413214) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 6789167508031340363788) (lf 1925349) (lf 1925349)) (lf 2072701)) (node (node (lf 128105521225897) (lf 1008916280780783688) (lf 128105521225897) (lf 128105521225897)) (node (lf 121510062301381) (lf 8855446061760190873654) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803303) (lf 765703200144965670) (lf 136905372803303) (lf 136905372803303)) (lf 3522847))) (node (node (node (lf 110511187370117) (lf 3309923) (lf 110511187370117) (lf 110511187370117)) (node (lf 134152768077988) (lf 16912449582) (lf 134152768077988) (lf 134152768077988)) (node (lf 729159) (lf 14161117196) (lf 729159) (lf 729159)) (node (lf 1144045712696983758) (lf 114362363281476) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3691241495) (lf 1335354) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117023) (lf 139654083887216) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810587) (lf 679996) (lf 1810587) (lf 1810587)) (lf 2023543)) (node (node (lf 1026913085091496068) (lf 92369915953192) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135164195684672269221896) (lf 9150485867354883948574) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 127552744914956) (lf 7315726437) (lf 7315726437)) (lf 1720444884832141406)) (node (node (lf 4094042155) (lf 1135023667417153620) (lf 4094042155) (lf 4094042155)) (node (lf 61028331806735) (lf 1008918473160097850) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063176) (lf 96768432144426) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277107))))))
set_option maxRecDepth 524288 in
private def p30064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be423b4fd5875e114a7e9c2f706293f463818f429f9f051c78d83189f9b103c0644fcb9e320c5a7ccc7511f313f262ee88ac9e4f14dc25f851b1e4d3b2622e8ec8902323044084fc788aa0cdc2344805919a20127e2c8ad0e5d216e466885b09253f0e38d871f0af53f067a98318905711744154fbf89e63d1a7dec0e7099e11da7ddc6c90e5d3ee629f844909a21552411c82510453d4643982f71ea13ede469884b913a212a7dac7530f193ece37c852d0ee93e3629e8f8c9f6314dc38387511f5f1dfc7a6854c9f5b130c7d5c5cd0e613d6e29d8f5a8a9312f421985489f5316dc3014fa78bbe3e743aa87749f4b03b40bf4fa38e321cfa7d0c7491e8d3e7e29284470aa93e762f5857b0c6e1d5c3b84f8d8e923e347494f9b8a5a11da7b2c8191042233443a87d510e63d940a34f998a7621ac43988cd10ea203c465882105e21e0411483169eaf3d5c7a247df904a1f7a403c8b1100d3e5e4378f9591621f327c9c62d1d213e4638b87130af53e3e2948f7c9f1b3a7c7a34f8b81c6008278ecf1d028d3d467a88314917f230445f87689f13206441088cd10ea1f54439814709ce15327a0cf411e8d3c6678c88ca9f0f19cc20a4f858a6e04bc2a58f5790d6233407b8f569eb33d643ea4f83881e19f27c0c75b0eb215ea3eec7dd1ea20c5a718c2351c613dfe22e852b08ed3df622e84769ef70d042394f798a3614dc40c886b117a0c5c2a786910ed13dde2c886469eeb11742394f7390ea21ca7b8c0e708ed3dbe164873e9edb3a9408c410981ee3cd2045c10906ca12c2044c089000e022a7b5c5270ee93da615783149e4b17ac7924f67855e0c62772c5b10b223b927b2c4830a993d7e37186f10af51bae12483188dc31c542a186e10dd61d4c7af4f638e960bdc3b34f618a6a1dda7afc78b1ebb19ac337857a9eb7196c3c04f2b8a763caa7acc8cd10d53d5e3ea81469e57153443588cd0faa232c7954f3d8a763cf23e5c4bb08aa1f2a7aace95062a3d4e4398f5190ea2082796c4d70bee1d0a429cf2d10a53d3e3a48e951e8e3d364358f4b919a232a7a4c5310c821dda7a3c53b0e1e1dfa7a2c4c10a993d0e3bf8f419196233440c83149e7f14f479ec51b1e2e3cbc45f8481118221b42a64f3b8e1e3cba79cc84d0ecd3cde46088be9e6b14f40978146906b214c46088349e67213474a485591622152798c455096a11b475a8e949e5f14ec3a48f170efe22fc796c8c1119d1f2e236811910a623043e54f2b828e12443bf4f298b621e2a793c7670a9a213642688be9e4b1c542a185df0af61d6c335878a9e471b84375857a9e4321d43ee4f1f90e621d445a4f1d862a3c6e3ea8f19919a206278bc7490ecd3c56265852f08e93c4e295834108e93c4615e84c702350ede1db8eac8fd7026475345c180de1fac45c87aa8b7f17042df84b09e1f1c843c6474582e217043a24f0d916a21d43e84f0b8b221802784c5910c913c1e05185129e0b135c2584f038c2e0fba780c61b03e93bfe25781269dfb1ab42c885b7039a180277dc5b7039a22022a9c4990936154a3f2c7c5112e1f9277cc7191def135c2fe87409deb027c0fb4ef38a6a1dd2417c869105d1f863f787e087df0f741f785129de30d8c1d04eef87b6144a776c09903f50c7618e825c9dd70d940104ee98652119c19e4ee7899612c2772c69f0c051d16031819a8e7b1cf424d8744910f22a44434ee38c2a191a3dbc8bb0f6d1e563ca80048f2f1e5c0024ee18b3a191a0a9c15301853b7e31185129147228c45d88849dbb3b443264355865e0fb41aa4edb8652162c233833e9db30fa41ec85128ff722e43fd47d382361ea63d487d29daf165c35d48a78a1a0fda3d0c6dd01ba1e8445347738ee613f43bd4ed5865e0d52769c5b10c05229641688971149220602e81988fdf22e43f5479b8f361fba3d2c55b0f4a2202768c6170c32144a0c9c57b0042064c2bd80210e461ffe08682a887f707040b787ff02fe15742af83fa8fff001c00481990ace07da3cec79d0ffd202e3fd88b910153b3e19780470b460d423e3c32f008e168c1a947a18f421f1a3fec7ed11761ff21fdc199002207da1fac3fb09f60fd2766c3b307ed3b2e75b81409d93132c415c52f08ed193e3dc8625915220aa0fcc16f008e168c0bf40a58c4a02940fc464b8c96157c3274ec782d6013c1188188819723343ea40c9819200440654bb19d8e2ec4217842115c13b1e5d88ac7084a2b02586c2bb05620af45864bb1959e2b542148abe975f01342d58188974f2ec45d786d3174d3b162bd86710c9107ee30d81fa9d870c64760c8af116220722a9c53f0aa61e2c28684148c13227441c46078c1215743034ebf8a7e10e41d784169d5f15047574ebd8c4219f275dc62303ed0e8e30e8678873b0e8c24c839c8c3b187c30e85129d7313640934eb7826a04dc0104eb590da177646088528bb717742ab85da909b230443641e782de05c40f347a78f4e2132759c2d901d6049a245c49109161dfa758c54106c20ebc21b84169d5f0d8420d4ead86c214fc21e84169d5714fc22185250aa93aa61d783f09d4f18840fd4ea58faa23343e44ea38a7a04bc3a881491d431dfc74fc7dd10ea235274ec5a70c2219a274dc63b0c8615ea74cc4c7056e1cba74bc2d9024d3a5629b84b50a2e1532749c0ff028d025e04b809b0a25) (ReplayFast.packedGroup 6 0x3d6a780c59506993b160be817b1da93ace7678286975f009406b806f0f2e1eb2466c3610731230601b803b08e922ee08688b980b212c2459c5230aa922c60838020915f177c7ce48a98a72410a1a2c45d0689227630a8ec48f9b136c3e648998a6e3e2244bc5371ec9224e09788b2911f04bc808488d89823e12445c5171e6121fe25f8fb090b310fc42c408b8a8a022a43ec1711e0121d60b98f00904b06c45d74785899e3aca0a4c53d029106160b481848aa314dc2a8426382da098a132c16d04c906260b48188831b05a40c6418782d2061a19dc32906750cf6194833c867f0ca419f44058a721012236c45508d911a622a84688a9f14dc2a7477f8a761dfa0a2c53d0289052e29e814a8f0314ec3c0440b8a761e12204c5390815101e29c8408880714e420141798a72101a0b3c16702f12056412881490bf21d442f47a390ea1e8a3ccc8a90f311ebe45487ae90c322ec430479791761e5a414c8bb10511f0e45d87c28fc722ec3f1487b9176223a421c89d1085124e458849290f322c44574833918220ca41fc8c1107d184e466861290bb233442e480f919a203a3fac8cd0fe9205e40b889890d3205c4454831902e20c2427c869109d1efe43487be8f6321a43d847c5912e1f12432c8b910c91e5645c879490cf22e444947bb91721eea309c88d0c25156e43e855a90cb21e42ad486390fe156a430c87b0ab513d643284f490bf219c27a485d90c213d2419c86309e9124e42e84928f47217c249435f90660d7a002c7a300091e663cc8004a0a71c0c828c751025e3a820c5c1690315152629b8548828f14f40a3504f8982152e29b854a9ef7132c2958f7a8f0714ec3c14e998e0e3a6237ac52d0de93ca62a18f28a02b136c80a4f1588ba3c5276dc0311db53bd60b98ef49df30b4477c488182e222023f5c1730fd53aee0b98eba869b0cbc1a64353865e0d4a363c4610d8d034e23180d282ff05bc0bf419b82e2066a0cec171033907ce0b981f28aab14fc2aa419982e206620cbc171032d06560b8819488f7117423d447588ba11d223cc45d08f10ee619983b8869f0cbc1a74351865e0d4220bc541082d0dae198836a83eb05cc0fa41f782e607da20cc541083110562a084148837150420d441d8a8210723c9c5430f251e2e2a1878a8f1f150c3c7426b82ea09aa3c6c5430f191e462a187909fe71d4c7f94fdb85fa3f6a776c1731dd93bee0b88efa814b05cc0524eab89a23aaa826c5c50e79412e39f873d1ff21c4c7ce504989ae17dc3a050478eb61d643378f251ebe1cf20aac54502a93e9e29a86ef1f4e1cf223bc4cd0a5e11740788476a08b0d8c2585043828a13c420244778de611da820c4c120823a527fdd0251ff60d42820c7d310ed40fe26b903d8bee1cea81dc5350dde3fe43ba877b204940e601a80829fef03e414a46f588ba1bd47fb4f298e3e3ca281bc7531e1d40d63bd8fe90eed402e3738f5c822b174408a4fd78a5e11740788fd69fd318dc7e1477b8c7a1bdc3bd4f9f8a820d842584f4590221f5a439c3890961211e2338cd6908b21d44224839908e231a3e8c53f1f3d1f3e2cb86028307060c6f547cd8e2a0b74239c73f0e861b8c79243818a6e3d14439886f10ea22c445a87cd1e19045622e8069098e0afc08a8491091a046c3e787d1113a21d441c88b507021ccc19a86c908e53c3626382bf00d21744805454d8a6e1532459c0f71fd1045622e84c7057e17447868731091e22cc45a889d10ea20e43e88381022a0cd406a84749e1b131c15f80690ba2046c7868730a067149421c83f0a06314f407b8146a00b109c802502f88661a6a816c6ef0e7d40ae78c8318a05303547be47d589061f52813c819062d40963ab87550af520de4588836a03b18f480e5023898a046a810c7cd1162207418a501f8a4e3ee2805d00b0235407631b857a9fa314ec3a88fd0a0371cc445588cb919a14ec465877e9edf1c643778f6ea0331d447a34f2b9e56405e24184811d41405638c82d30e85404e37782dd0e79404625f87511e550ad615a900f8e0e1cc2806c4450d653dc62678f709e1f15141808f0e88d71154235434588e63dec1a286489f9f14f47e747d58a7a0c6440c881d119a22c43ea88af028e402e2488730a01318547e1500785760c62802c35907053e6e2668f9aa00705bc13f50018e2a1cfa7f6c33706f93e9613f8fa505013f7638182bb0a7a03dc2638fed1fb91e7e00288690f3d3d5e29e8f569ee31be47b84ea782e63a9a7c3c0f702313a4e29e8e9290b30d847c3484790ea21620fdc8cd108d04760b981fa822b047424181149f3711747cd4f7b88ba3dea789c45d1e25226e44e889a9fff1274257873e9ffb14c47fdc6410ee13fe638b85df0e753fde1a284729feb1bdc3bc4ff38a861c543c64ff1848a0c627cdc6ed1f353fbe40c83189ee311742968f708ff320943fc4fed919a206445587c906321cc40de811a9fd710fc75747f7913a1fda7f4c74b0e063a8278ec53d1e393f9e07b83151e363cd27f2cf3710353a8629d8ea0854b131c1524f8b9f921cba7a1c53b1e8503ce0798f8a9fc714b43bc4fe1875e144a7efc0ad02813ef622e852f1f793ebe29b851b0e923eba7eec7d51196051c279877e854b0464786872e85470a8c25782a49d433a840a34fdb8e423ed62a18fb49fb31154369846c9faf)) (q (ReplayFast.packedGroup 6 0x1e4438f8f80a3b714642a551d98a3210c42a551d7818202fc01051d5833a1c7c2de8792a3a714bc7ba5179816e052a8a8c0ff0e0e12fc8bc905fa2a2153282dc0252062052c276812d0256012c24980dd0656417a814c8791f2a40a27d5c4bf0866416c7d5429382d205b414951d191361a628e7c51b0a9547362638118a053131c8148e98a39713bc2015029a05204627ddc707098e434c09787d91eda21e406a8fba9e27132c78951c989960e828e3c5c50e61471601e804108e9470e7e18790a3831d2c3b351bf812a031a8dec4c10a9946ee3a89170a37314341f851b7893a12b41cf5139a2723a4a8dac70f1f5d41fe28b907ea367060414a51b18bae01bc8d7c7b11111103e207844ea35b0e9c0bc51ab8972130c59e5105a20a1cc28d4c6510f153e2e3698f8aa34f18b43a58768a34b108473251a380ce0e6a7c5cf8b08d1456e8ad81449edb03fc7b68e92a34307bc70a519f83e646528cec6330ed1466e0f78e02a32b46548ce919b1bee08746ad519d83fa084c1088d60a33708141038d6aa32b46546e08d4f041636da8cad1951a9a085c6dd519983fa08541088e0ca32f08141048e2ea32b08040ff8d52a2d745ac08c519381ee3db4818519189ca15328c7cf4d0a95463628e846c989716d42d984b09697312c5a584bf098e130c59f4c4b896a12ec25b8b3e96972d2c2608c4aa2c3164c8b0518b840a08446ff51898c8202ba8b8d1710a95461e07c8118a30b20e478b51838e5e460678f854aa2ff1c0c3838b26a2fb131c43c8f950e62124408c517b801207da8bcc4e709ca3a82867c4b90da6147c867511ba23615321a3c34701de3c528bbc6f70ee545d63208ea8a2e70b3438c8f2ca2e3232c435516f8bbe1cf28b6c5310c820fc28b5cf9510de3a528b4c6d30e5d459e26b85f70731411e38a878d208e1e4289ac65b226a40c28b2cf370ecd00164188004a2c7027c01051618b221dca8afc865104d457630d8ee0a2b742dc20351598ea21dfa8a5c6ef064a452c3b951578d9221e474c5155813207da8a9ce9522a342ac435514f887610628a6c0572071452e356873ca017402c3c551499fd2451e7ae878aa28b0ccc28951438b421bf28a0c2cb227f094c192513d8a2e152a89dc673082944e67ac8e94a26f0b5c79651359d3e1e0a899c5e7204944c606590d2a25f16c47c0426785020a1c133817b225b4454010512b8a2e2232894cf810f15449e097886b01963a4a892c809100e3c847dfc8d11f7d448e09787511e5517d62f485f50af5402689087530a6a1ddc2cc8fb520121e3a890c7531de5447e2cc911d8c2a15ea88dcf1f1d314466431882f0675445e00491158a6602ac76551138bfa1d0a888c86f1f2a21ac40280f90232046c06a8067050207a4130818105253c0e1d8853307e60fc409d8f028fd320c43f44dab9c7a119c6d5510f8bf21cf233ac6770cea15ea886c59b06a1442e07f9050a21322f43b151078e962172882c7a31169440e387849311a144062cf834ca1ff0bbc40ac815119122de3ef88b6a1fb22d487dcf730a9943e68668140a1ef107c25583a0a1eb0d8420a50f38a563dfc23a86c9066a415a878c879106e415a860c62d21820f2a877c6730f153fa631e8fe8a1db0d647ce42e189b617e41708742a1d7145c25a842d066e227a83fd07f08d943a61a9859b07ed439e02e819c9d5310ec75450e58e2a1d0a239c71508e5438e7ac854aa1c31d4c86fc7150f15437624c84ad024d436e2f9857aa1b3168c76a4ecd8a6a190422280ab1d99435e4258870a1ab108c7ce50d3825e3a4a868c6150c91433e7c5846ca19b01041a850cb90721d8a864c095015d431e21f909ea18b20dc1bf50c387a243062778762a17f064439185c29f773eec7be50bd8dde1cf285dc8d101f2124a85cc78b0ca2052c0bc90b790961f6a85ad0250a2542ce1f380ae8e3b19047a4877b0a1a0fdc1f8804106a51b1e38e82690d8d42c6277840aa15f13cc3bf50ad812e02ba855c0cb1e963efe7df8e92a15313247eb48b3899222ca336c3b50cda1052853c66d0af541be3a48703081500de01b8084906b20d42344107820e41ba84bc0ab212d429604f8ea690931f6442488a8a11b42347a350a38ea24286381877ea0531b2481444138c3a104c1dc500f856e403a84fc361082d42762658fd6a1373fe48128774a1330cdc842509787660fca84ac0f9056e046a849c359080942462ea88611109423e2cc864691630434458508d91aa422e790814aa113134c2aa50878d921de2842c5170da6420e74a8eb59d6a11a2840cf4d0a9941fe2ee886d0a9941f64218856a0f7101c83ccfb70f01227e23585dd10da152a42fc85f11a91e9e3d3889ea0ef03c437e50758e0641ce3a4877ea0e313042a8506f84ce034a836c59f06a13f267e48468a0d70ebc20a506981620d642034fc589761b4c28f846d0f9617742488fc4a0cf0e9c20250658a2e1b4c2a58eb508d93ace759847a85d30ba442e50638ea61e3a82cc79f10c50dc61b8885a8fff063c3ff5057a0b21caa821c8792086415c19a86c908f54186059905f8f2a1f0282ec6d31d31416e78f8550a0b312341be50578b9a1cca82ac0cb10d61542821c83710f217341be848d0e6140463398fb18ea61e2a7cec3a708053e2613881c7054d3e1602283509ecb196c3c14f318e92) (ReplayFast.packedGroup 6 0x242544c63994631bc631821f18f520960b488248f43033c01286bd0f41326e6538d25043e3412646c05701052e7e66d8ca7042234125cec3191e321e0a5cdc89906310c3e18685430a8a0c241874b8f82e607dc2b8802089ef07f464d430f99d60c3c0cf84f7171e342c7768cb7040a32745c9c03f24052e3e106821f196e32743f2c09903ee00fc254c55f02fd0c3e186853f0a8a0c3c67584a90fca0b640b24b5b843207fc90b47e58a8614fc2a2849705f60bd45cd8b9f173a2e3c5ad8fd722a62e4a254c30d061e14fc2a282c702c90c3e186853f0952151424b8165241e0444093830f094e12a46759227039607841548d0903a6323464e828704fa00bc361826b0b0a03340b387e501b5489e17a8a56a44b02640f952238b2e488601f817ea42f342c7768cb699033204653821d1a0933e62cb81db19cb00e40bf41cf839e485a651cca30442087467c430f999233941878cea89ef0c3427b521f8ace1922651cc9b0446328a90ec1e10d62097a90dc6ad04bd48662db819aa42f16dc02b819aa42b16f40cb521387fe3a72908c05703312eae025806e97272e645c98bab22171c3c88547e18fc247fa174c2e705d113de28284f70282483e29f854501ca0592906c5172245482e02691f8a413072c02b92078b7a06620c5c04d03151a2e34592018b4e175a8ffc04f046e47e28fec32123f7150c2a28308a3f316b40c451f5812a03128f8c275028147b628284f7028144f625a913ca1c7146487151e78312175c8f2c8690fe547562de8880851f136c3a1428d851e1244146464f805a0cec32780a8a3a3018c02e8416a39f186c77a4f838c2a16f43508f82a3370e34767516180de44ae41887b2a1e3198c3c050b586b2109c20250098c2a19127b0c4cd0a5a1bb47ba4e5b8ce20d9c20a4e398a6242d21c7c38f0b2a00ec1a94e358b22166439d4e01897a109c2a54def897a473a6eec4bd0aa1374e3a88f5a88ff11fc247854b1eb2051a6e8c4c30b9a43c26e5c42b0cb237242058481091a152c86b84029b93234c46a884b1ee6100c23f854a9b6b35ac6e082211c5d17ce2f9874086a300ec2ca838f06a135c630d89978b3a192204ec7531ec214d404e498b81ce11d204ec9971ae240247da801f0e363f6c1358db50a8635c480483331f6a12843a98513001e15c400d8563013a47e40fb817f0276262a6dac5710ac619224dac7531f65265e6b890090ae2006c0fb87531e92150c6b8900906663ed425085130eea189c197809d0f1e19447f98dc904e609dc1928163027608f41f9841f23ce26d46da89b92336265a4dac9b5233626526e4c7530a8635c480483331f6a1284289813b1ae240247da801f013a1c6c7ed826b131536d625f8db50aa136e644d88709b6b47444384d7182e605d40b7809d1316003400c80af0ea614c43bb8fb50942150c09d83ee9aa3166c2cf877296972d2c7198dc7043a35ba5a5cb4b1b9e084c6bb4b4b8422085c6ab49bd8ce6112c35d49bb8a62190c3bb498b931626ec700821d1ab926ee10282071ae1262e6dc8dc9041635424c0c9811b7e359410e8e109303260410582051aad26068fa8dce81a30a1c068826a92ff25fc4c08d610412354a4c0c20f23d925fe6ba8dcd040e38323b7c76f041608746de476f9ac608146aa423f8b3a1dca04ecfb51fb637445a5809d0ea647ac3c7409d9fe61d4c3c78fb50e3e370c6e8814d0c2a374c6e5809d0ede26044de898b047e25fc3518ddd1bca08146da497f9bde26e23b7d1211fe61d4c3c78fb50e3e370c6e8814d0c2a374c6e5809d09421bdc3b791e51f8625fc4dd91f11e9237bc4db4dd19b961d4c3c78dc30c2a09847da871f0e360b548fc8e390cfa240c47f86749b971d4c3c78dc30c2a02747da8fdb1c6a372c72d91d51ba138d62b18565201137be2e78dee9c2712fc21891829ba348046f04b4b8e3e065a04ecfb50e3e1d4c3c78ff31696370c30a809d064a0b546e9814d1cb238d41088dd0829b1a7c785409d9696370c3a9878f0c2a3ed438f84a11fe6150c35191eb1c26372c32485310cfa0ebc2898e790bfe3ac40a6809c9c2745842ce8e12813b02740614e139c2637441028e589cb705cc31091fb03ed370e3a98f6096971d4c7b08fb50e3e1d4c3c78dc30d46185433e82610936096416a8e390c9214c48fb815f1f6a1d4c3c78dc30d46096416a823d1fe605645a54e3982fa1bdc13f4b4b8e3e185433e862704c2194438d86ff0956128424d87531fb6150c89085351fae1b2437b86491b960ebc2898129027204dc13e80c302de3ac420b86751696107c71c92051cb647f4895851712c60a2c8ff5205940a17344ef512ba0623a4c4a44e5ba3a21f6a71cca0312ea27ec4ab912b137137561f3844e9b97004c00a8fc29b873ed419282d50ea6370c3c786151b96374e2ce91e502fd372e71c8dd50422397a6e1c77304ee370c72d8dd30432372a72dc211042a396a6e1cdc31c6e087c71652038b3a05fa900c2e51bd147fe8c18976a3fb26844d990d312dd47ee00d8fc2a3f3094c16a8324a3ef10e42aa51f59aee47ce1038e10a3e318542a186490d4647ac8569194a3df07bc70851ed844236ea8c0d1810e6147ae31081f4a3d301dc01051e7937a466c4cc51e5801a003c7e150e78b7a439a8f1ca2f0862289a8f0c17923bf138c2a551dd8f1e))) (q (q (ReplayFast.packedGroup 6 0x5d47ae871b0f214aa63648bcaa53f10b4543528da53e4a32953c2f91e4d2dce85090750ea22dca943c703214241d4943875116694a8e84090a2a53f0b0c28c929f251e291c9518af0a54b0be48ce52a3a2462a82947c2fd0e420c943c8867323d61a8c354928f2543108c56e529f8a3212fc2a6886b1e962e1c94e8a51214628f294ec519097e15344358f4b25361c0c891928714414a6e51a8aab0a3212fc2a6929990d6032c0845297946a4a568918a20a52714644468aaaa523026401f80ae970f0b0c17e8fdb0e420c943c8867323d61a8c354928f08462a7c5728b8714894a3e7328e1d041a3a1a608c6d3182140d63398753206a1e2a946c519097e153443580cb14764a2e50f896382122a0a4b0c96112c62d94940c53522421d4c3bd91498dce45243bb513184e6391a43fc87f02b22ada75ac47f06f921fe43f8ab698231d2425f85190a9a21b479b86330ec52f8e84e8355073921fe0af887e87833cdc2ee852109721b4c23483c10f392f2e21683371d6a152a43fca4b10fe2bca5c4c419083a0d84229487f90fe2e245174b878a4212fc2a68455210a1b4c5c34b898a4212fc2a6886b019604245524b5796ae3df25c3c86d1e6e21ac29e8521025e1d2c42e83c187821d8a5abc4cb1d6521fe43f8b871712057c5ab4b8998a24a1443580cb021230425b1cecf08f521fe0af887e964705bc13e4b0b885a2b1a43fcb23170a146458584c70a9a21ac7a58b7110fe2d8c7ed90a317112d3e29a8d710ef214443ab9155028121fe263854d10de21e474c887f0d9244845c44b2397c62f2c5a7851916452cc61d2841696472d3c25f8b230a9a21ac8988b3097972f2c5f1ca2f01ee3f6c9408fdb250a21ac0658f4b17c64a0e3819286a2af131c08d873100ce17140f44be38212304a5efc1ef05e10d16265834497972f2c6038bdf2216434c62987d922ae44825e5c519250a21ac0658bcb17c64484364928297c7304c8698be29797223c8a88bcaa51314d407886f91d654a1e64b877ea50b14648de528390d621bc065887902123a645e5528198a6414c603527f885a46ea843c627210d49f61248a7e8f4f02dc3d3527b81ee414293cc2f71fcd1e9e32e91ad0f4e1a625cec2490e06196c5ce51ad8cba46b293bcfe5062d49d60038009018546a640e881f10f2226c39786990dfe46a23eac12f0faa49ba936c0cb1e9649b2939cf1d09e63d0a7b6c0f902323db43e484f31e963d1a938c2f51fcd49be0978fce91971c0c18c8fcf103213cc465526da14213cc818526ba056428a934c0f702123a94788526781963d2c0a484f3214148f629484c92479499626382bd0e6117be2f185ef1f01498e2178aaca4c337148cb8dfca36f0cc422f84b09d8b46dc76281ea9f9312e47e44f0b9e16164490f525f9316133c836924ea4bb05d40b882a6a4b7119c737525980a600d404348358862109456f479d88aa1474419455b906a0df203ac79d0ab501ce039800100e91cb639684810e65495e28e84b90b9a0cdc7e4cfc90e65441e0979106919b12e44665255850e09f4361826aa4a725844b18020a4a325e44bd8020a49f039c4154f2f8e063cba926c6c91de5492e17a824f0625492629083371f15491e36492458a52491241cc5210da60cdc7b1883908d1491626480f11ef9469e29091a6a13312f484c508d81fe4232921c61b0c91465e0fe9196a2970b5c8a55085896a4212807c4c7201d4256263909486bf0cac1af523b8a8648ea176c59f05d945360e5914c829b16c40a651f78a4a47da8d5c4c72355490604f81f2a12f14cc84b51cb89a6400242cc54310b1227e25a8517113d11c626484709027149c84446f589961bd23c7c65923961e0238fc2ef1026204479088cf22d915262a4843310e2226c34e471b8e3e1c6c7c08f5d0f1d3b9e22e8ee68827032c29e874b1e6a04bc244885c8143144c0508412a47f0cbc297923d81e211d291dc45f0662136c38a84b0a4730bdc8d352378dde1dca91ac4c1097627e2919c6330c5e27c2918c8cf245f3cdc3b1498b8a5e262a819c32f066640ca916c4c90a463dd2915c6d31d1d48a6197898aa44f1d7428948cd8da6233290bc08123d9483e33d841ca40b074c0bf51fd92b217344a64e138a32384a8fdd205140547b6197833109b20e7a8b6c12f22cf1dfc86dc491028d05de0bb897f043e1dba686c54308be0cc44f5c7211a19276e21d90ca93b3107c7eb90cb13b2108c21689da93b327ac21389d8a1970cbc199916c9317133c4c550658ea6150c199845f0a6a04cc289500986660cc489d4fd7865e0cc48b34fbb89b63dba7d2c1d51f4937560ea92229a4b136c22f83310e32343608284b09a17042c1544d098dde136c16e900099d727dc4f483371401332615e91cc998f402432286170f15233628f90cb08d91dae21f88cc88e3148c23a42ed88e20d4a175c2ed09e60baa2f3c5e721b51d963b284e50ed532de25f9064996b0adc7dd4cb39e9a406264bc4e509e63d5a649c13d050d2e7e6378b9e89ef325c27b8cb50422324a27bc1ff09ed325e6638c97040a32ca638c007002202ba1aac0410b360d525adcb5b241e48948f64b5b96b647ec6758c71196d2d6e63791fb19922d6c6754ca399b632fc0ff8d04993b32ec1028cf298e3082c6384c7b8a8214fc6ea4c6fa3fa3432254c1f303ea) (ReplayFast.packedGroup 6 0x17fa867c56b066215c4199920ea037074c4b24bf7866e2fda7c3c53d025e1d2c1e042bf82c60afa752c33715350d3e02390d883d70d3c1a68ecf007616540f54cb78d421e2a617cd5106993046381875120353036318869c98170da401042bf857e28b2602c72f1156032c7a590af20612f760528512857f0afc9458fdb22421b2455188b7151d0bce0b5816d05e50346068827e857f0afc57b4bc98a5e11ec764896121f12d5e29780f116ad065e0ca819700c216fa1eac4c91f1e41b4238436586ca3b9a1e7c3cf09c60f5245bce99116e434a5e3c49b093a0a9a5d6c82f0fce059a5d4c49d09360a9c92e928897171b043ae4b8786ca01ec1cf4b8380a6020a5b2c74916c92d562af856f0df925962d09220857f058c15f49638a5e09dc5aa42bf861a050c15282bf0776258c31689651cd52dce390879096cf1d2c27a910896cb48c483a4b37892e144a4dec75b03ed259617c8aa292c71d7c32549618b32166c23d42bf861a050c3408163057d13d629e910686bf12e42618c2e857f21fc1af82a51492286427a82bf097e1c1c28c8a4f11ca23a429a90fd1d321b2489087730eea294431e87470a1a40948b8841f0846396c522495386ca0e8215fc0f1057e293c0788535097e146406a854d10d621b47a585dd21421d1c3a8877516da1b248c642bf857e254c7ed8a5092a725845b342bf96ca0afc5c544f589ea286438380d5056e433c4b144f589ea1d7c25f851901aa254c4b1c0f1148d254e7ec88511e962dca27ac0f114a228ec15fc2c309e90a961af82bf054a035488883bf81fe4a1415b8f9723990a9651682bf056e131c1af83bf01aa0a947b68952854b0adc07f8707239a0a943e486c9019644848698c0a92a70adc07f8c0d21a63a948e643bf945a1c1c06a82b7219e03c457442bf86be21fc4a982bf143e21fc1af83bf12a5233638184bf1f5d223e04c80ae877f0afc4de82c3057e035407884f5111e0efa27acb87251d0efe25f85190a7a2cdc5a6812f0e96115465b8fd9119a0efc42a84f4857f4a1443580cb12ca258c25f80d5250a21bc7ca8f87057e03c494e82fd1fb645045c38ba892cb12fc06a928510da177443580cb0a323f644b280f102122f1a4b2d28510d63d2c941928510da177425f851901aa3f644378f951f0e0aac43580cb01e24a3c0848c0492a728b41af887f223603c44a9896517062f224b2c2c312c92e0e3a5812f0a7a2e0c5ee495381e230421afc35f149244fc1af895310fd2d8e2978b559d922d8a5a9c5990df901d6148829504ca16bc03a4953a54a2eb44aa895316a614d43bd9149165e442c5aa4bad975a2a8a8a4d1210ea645227dfc7d91f7d2eb68858af922ae0adc26380ff0e0e434c3ec88791f2a201c8078e9902360a5436481b122422eb28abc2b701fe1c1c12982d521a61f6443c8f95100e46cc8ab52af9c2237fc1088dbea54b4a9451652ab86d21072952d2a515454a9e8858af8a54b0adc95382f925494a9e17c8e5ea54b0c7c726529b8ea61dda89fc35f14920d7c89f8a2ca5271c0c93d513f86be21fc89f911aa51b174428e83371f9144fe5478aa311260b0c4b28af8a2372a3c161913f22364a2e55180f720a62be289fc2bf154603dc82982c315f20bf47ed913f17594a260c78020a2370bf43908b750f2239348f586a31e2b382c1068e56982314f4551812f11261d2c6268b8387821f5c084496585fa1c845ba87910d4618cc73d435f92ca21fc1af8b83143212fc60891db085a2902608c86f10f23a64364900f0b8a0adc38384bf182229042e88a369cab14bc23d4b839caa12fc28c8b831e2a152a5c1c42d14490d7e4b2887f2512286407c82b7097e14641af90fd201e3a642e286c91d92293c29a87750ee614443138141014e0d542a6886d10de20fc7ca9095239a019c1ce841f087e0f541e88467074e2e0a87ec51921f90d7e25f851922361b243698ec9148d0ce622a918d08d2216c067833900a216bc06d87c306bd4a2672a9110a4ff434c59b5111897e14642a68f1590d6032c759d0d31441395625f8519250a417c43788791d321b2443580cb21a639543698aa922422aaa608c2531821395625f82b710de3e547c390950e0e03fc43588050526032c29b905a98230b54888488f8a3230444478b2c937b14645108a33111e3f6c51a497986c6170a4b2c87f137a3c54946852f097e14641dd8a3b05863acc94486c90df61ba44b28703147a1d444bc8b81085a45c24bcc52f07760b0c9448eb30d921bec374927f12cb25949458b8b12f225ec72a528b8e964a9a5bac2fd064925965ba896512ce395617e8e549e2b4a3478a8ec90dd21bec265923f14764aac5288a3d097e1464951527f8ea24a9a6d7c74b254926f643f928d097e4a2c4de8daf25261c0c28c8a2524fe2882949d29305fa28d2949c3bb0a5e0b0c75986e90df628d447188df1cab1c847ae87909b5f0eec1619289250a21ac7a59287250a21ac0658daf05fa4ab26d7d28510d6032c1618daf085a042454d4daf864a094c94980890e421e443548e551b5e044c6a149bd8a324a7c94d8a1e8d6b26f435a529b911a2a0a945d28d09963b2478a909d247e1bec374928b25564a6c25f85190a9a21ac7a59286a55b04245554107826a041a955c2c305fa4aaa945c519097e153443580cb25154aae89f81f904fa)) (q (ReplayFast.packedGroup 6 0x231605a83c101663dc4574851d01ca2be45628337154612e409787512146442c4678a8f0bba0b1c23486c90502098417a871e90c73c649254843820a02041678eb88f2b092c53140b5816a218c57b8af915d22bcc29086d30c5a2d921e0c2bf156902d605981110a7a210c4318ac509b22bdc492892915f22ba429087030e9241d425c86d3119e234446988d516ca17741e0887910963c84234846d025604b4395833500620f0c06d85c50f821dac3ca8adf01fa0d7405a88a890c70afc0598ab5099e493c3648af715f2148417d8f2e908702cc1b6884315ee130c2908af920ea233c2ee90c115d1217e29082fb233921762908f6290872a8c1dd8843025e2bdc57c8f8d151d210e267852f24be23040738105058e049a32bc6f70dce15ea304c4c30a3a0cdc234872906f9172622088b2884b421c39540b3857e4a2405980c50a5217243048a2910861d4c42e8a2f084a1ddc50e86270cad21763a988e311be489a421c0c50c1202cc4218a3490a702dc50e48458f361ee2421ca29074e42a451584550a3a28843d3c53d025e217a32bc2490f4d182605980c50c1228bc51085290cae28d43a990a914562114421847d144921163a988e311be0ac450f8ef30e421ddc2cc86e72571210e92692568caf04bc29e87030ea2428c46788d1106e41447518483091e02c48548a2b0f3a0e947568a250b9a194e2178fec8c1303142948553088228d445985551456126422a851d14421c0c29e812f1d46217c0588b308b930afc7e49288816703140598a3288fb1344952445b88d2215c2ee8609115a415a22ccec30e5d104e17b8f63022b3f9418a40b388263f2406288e111ba045451586d308b228a442180b3145d116620984d1256104562098fc9018a04545149247108628bc46e88e101672884212862d074e148429e812f0e963d8c5b388bd118e230c23e8485090e116422d81fb10ba211443c872b080a195c32983cb07a2172405980b510c600b43cf48438a523ee208ac1150827104c7e480c50c5a1484512842f108648e45104843944a1734462889b0d3a092450e44138826031451744138a4203144298413235628ac5128a29066e1b4c1d3842108d2215c42186330795104e42985211f92031451483a71442104c45e92471ec5214e29080c50a52154c7ee91ab145628d451283370da641d442984689fbb14847e480c5146a41d44678f37248a1b247b18a209f9303145114f8f89923e3a7d6ccfd19ae0864690443d89a20d8421e839a9e230d540a04eeb86623baa424c24106311dee8d98fbe8e0b20fc79b90c287a741f41e943d5899247141ea40c5898e14a40628705057a21243bd8f1109a23eb43a985550eea1ddc20f86c90c4e3f248d483189f9309245374fc5816e29ba7d6c2bd15562e745374f118ef60af42948f110ea61dd43648a9b24ae42a45504f118ef60af4555870324da22ac7d68a9a8ef71dec80f8aa48ef714a48548f110ea61ddc47f89030ef62a92788c2bd01ee050c1dd8aab0e063f7493688ab0f9249947888a9b14ae0de46178c059ca239d4162830690ab1b2445b4849a2e21c1654c80c501ee14a442482b725661d4c3ba86f70dce210442a82b701ee498c3828753120a242454287212571212606280f70a524acc3a990a91de61b2442088b7109221562688555083e10f4382c753150a2ac439083a70e0921265599257155921063a989051212489c55b4705a17202dc53847018f6e1eb2062d2b5018a45c4554462ba4fa2bf2062d2b5057a49e4062905b0c561c043698aa08e030af429080f7257618b438082bd24f229ba380c24906323f3c40d84f3245d18ae2948fb90aa60af493c852101ee131c550890111fa2a6c54f86d31f8a0cdc210924906b20e9c06b80d908d23f24382870110ae21542e5884310920f2c05980b50c56416241ec2bd098e1c0c60240c5a47a0cd415e92790a4214a40628fb9154a18b408a8a9f074e10941e5883d03f64524537411589924ac2062d05b247a0cd492286c9057a49e429083bb018a2a6c4208aa4818b48f4922906d0012001c26482bd24f214a40a1855315362a7c062811514ae050c53780b71b3a368c1628302a0b70af493c8aab11fa416a95dc2bd24f22a9295ad2b51575154e33984410aa61552860c6d31f8d21062178dd11082230c86052b98cea1e2a95bc7210f154ad654c812f1b5e22f40659030a56703dc54c905315794ac629492a5887a155294ec1fd1b9d463615880ff23194a3e38382b10e5d4a2e2c885fe9b5f14846d751b3857a21e47ca8807201e3a646648f1105220a5435e80cf23651706412804d0b814a2615f9231828605925dfc24f04822efa913c535241f1ddc3bdcfe90ef546ce13287fd10491bee07886faa27f13f489f51ad8da61d9a8c6c52105f618cc18a8f1d117f206c27988bea2e30af4938500b8a1e05023bdc7530a6a1dec8058ef28df71bec41551578f3e1fc282dc2bd01ee131c29e87030e921dfc93688d111aa22ac3e48f210e5e3c4408c86d320b5217e3a8885f2145452621280b7235942de21280b7028a42dc8d64f9d826e144a42ec3a703f621742428f9ca27f14440a048b180d2046a1b2c8b106c9446e15e9278857f057c15f5111833a0d9c2de841ca21316f40f451078b7e066a87ec50b096143e62ba85710666489a86cc5630ad6) (ReplayFast.packedGroup 6 0x1c843168431097e2d94438889b10da3cdc28d830d0a8e1c143b187650e8e1e4c32882170d31099e25f8b6510d6032c08484bf16ca21bc43c8aa524fa02c47e28a9f1d622a6c2e6900f15061c8417e8c9704cd49f625f8b6510d6499606582cb81ee052a133c4bf16ca21bc7ca887910da3cdc28d8f0d14ae0b2c3ff82670c5e1d8a133c2cb11fe240c36486d304ce2a82931c7630d922d5a083c0e1020d2d5e1618b5684cf03c413351df875e10dc87a50d78a6a19041d7843b1d52396c7a48d5120491fde3ed80cb109621ac8ef840489c703dc555812f097e138c05b8a8089c705143ed80cb109621ac2a5913d09c62bc485a8f1315990bb628683f7088a144428682ed028108e611c87f70fb518163c586510c0a052427384f10a96435c0bc525f8ea63d2448b8913206a2b3a92bc0f702123f140a551e182860ff40648a9d1512289c53a82b724ad402629983411e2604f41f9405fa27612ac02f90ee8c0b1f6c065884b10d6478202fc43b0a1a19cc20c913b1cb62164804879100be0c8406186b70d72006431f85ef0c0944ee1d7843b2275495e05b81ef1b19402e80583f2a3771be40788fb30ee614445e44b13897e1c0c3c191bb0cb62c4a606c5cf1819493e59391bb16350d9621383651c0115262e68548a497492c4674e138d92384a4dfc753138226fc913524d8ea63d2238dc71b0f191fe63fc8876a49720441784c1d8b363b524e2c753138e2714913487f90fe3072606c24d18192c8615882bd16410bb61fc804505d9492617a923d849e0c5a917c897062d471e2198550a38b205c3f9502f8b9a40ba86ac3591bba21ac0fd90d4a35743ec41051a98d8e3a6e74d8778a18312fc860519d81fe052a860c81910423d2c7b990c0a32706a4905518d8b9e094434d4fe38df23f8a7fec7531ff9460e17c8766a2d30d64210837e9eeb166c2cc8f74a2b702c475f510588520d6405b915a988f131c15b8707220930c62b38646985b30b42198427188d30b6618842b18592056097874b10291c1628d84bf02860a9431684310a961c14436481583de0be431782f1102a1da28adc65d22b543b617c87689eaf146c7ab50e99e8a0bc2863c0530041431625c9168a187130c92450c1a32242825c6c24104962e3285cd0e907e542a61208a7e9f9f03fc7e748a190ca228236ec6dd1146175a83ec51f20db1b4c7b15059a0b612fc5b28877104621bc43c886b100a032c38382b101fe38ec45a8e93052a1cc418c814b0d9604ac02785ab035608ac3fec2650ffa06222e3c5c720b1416e25f8b6510ee208c4368f3710d6203c28d812f05ee416a833c0d522f9416e3a582f1062e415e1018768a0a3092c1278a64a08b02cc5134fed812e0ee202ec05d01851f763ee81468aa7154c339844109f613f420a84ab0f153f9621090ec9fbb0c5c7e4ca1d049228ba5b3c4bf0e0603dc9368c9710d62d9c7504f8b897e2d92797c341131503ce1a08f13212e03ca762c51f1ec53b0e15e91929d5b0af47f34e7d85ee1d2c93b87669ca7092418b4e4f9ea62d921b2d0c510dd03ce1a3836501e538ee38380ff052220247b98f211c7522d694788ab116a032c7b98e3b9d262d9e273854c96cb146c2a64b31897e460a461c2491f9d23063a48f428fab108c83340b5849229da059c0b302c202d222dd0a317cd104e28e83370b9a116a1c2c4b90a3a11a219cc49108b10b3e3919044857f03941c2898a856b14bc267925f1182049a05ac0b3057e0eec05a8ab5124e24ac16783390ea6104c57484b90faa2a3c158922715e6230c53182510b9e3b0c15a48c381ca2ba425c808105b23ae455180ff05621c1c869926f0fb208f443c91c71d891f5605a83390ea602cc167892b124e0afc55a80e5244e210c5798aa314c61cce12885cf05761f52209c3391ee202ca19cc2bf156a0ce453182bb15ee1ccc57486d30a42104c551433995ee1ccc57486d30972115429080b3059e13641b682bf156a044429e83bb0102230c5478707056203fc3978f8b115622b419a880510b6177414a829106ae0e6c1cf85fb089e0ff419c48c381ca210a399caf70a4202cc16784d9057e2ad405a898b01ce493c364873314c60e1454780ff15461c1c15d82f71ec622f446188c9100a21e441182950e5a06ac18943858a86041439082c71dce0e1475c473381660b3c0738af7057e2ad4421918d151d0b3e4958927057e2ad405a80b307761c9c56287330a6a1d4c1678a63057617447b88ae9066e4a3436492270ef22bcc2298607085e39f441cc59b06990b3e05a87330ea62b144958927057e2ad405983bb1ee22ba419b82cf151e0ac416c922715e6114c2e6842f1ca63c0472742cf859e039453c8ac515d20cdc28e87531256249c55a83bb244e2bcc22985cd085e092422d86c9050e3b3c12d8e3a88b7130c22d4733958a0afc55a80b315ee20e453182bb0ba21ccc57486d325191cce56284c3099e493c3648b310e6520e657b8ac509860afc55a8b6515d220e45514b65958a130c15f8ab501660eec29784cf01ce493c92f86c911822494547870705621cbc598c8ad1e6e21745514925820a0b3c09348c58ea61e9e181878c87833f9418940b5816602d41e08af901ca3dc457484550a3a2314551870321461e9c751910b11ae0e941d380b1151e208c56f90c710862bcc5318251200d)))) (q (q (q (ReplayFast.packedGroup 6 0x274c4ea8011222d22d6163810501ca041c05580ad171a1c8492e8aad09b23ae468688b4982f017c54c4b8d971a30645f3c07f1d712e3660c89d313aa2cee75c88b580f200823fec51b0dbb3cdc78a45a98a363c52270c10916750bb670982ed06df0dbc15884bf01fe2264127831886df12fc45a82b11c761af407f889906324164383853d0ffa153474a855109ce138474987d910f2201c2498731052a0dbc2c085a903561b723fec2b106321c1c07f886b10de032c402887921a63a4c0a582950e6204ac027822b049616ac3fe42ed9c262e3402f9067156e2f9c1768e9515650bb643580cb05d92f9e07284bf1ee23c4c5f38b65238e305a5f3cfbd0d920394789870710d621bc065887921a61cac2e68be6a0cf017c2a392308f433a543d04cc981ee332282ec2bd16353a8e42687689c27050c2a3805f02ca2e347098f711d462a445418a8d208704bc9248517112d402619d80db1fc31f144164f7f8a2e11a2709c05f150a384c54a4f4984b6391278ac74b0c5e43b2759c2fb0c5e39aa5c6c05f097e151c0a18b8d1d663c5407f82b1116a38ec44c83190d920984926816501ca0a0416c824b1efd3c565c6805f0a8e050c0b28f71249a3bbe54b8a83241a2a32759cea3171a017c8a8924d15793a8e02f8a849c27416c5414d9d85ea2aa25c6cd9d0286151c02f816501ca12fc7098a9501fe0ac445a8e3b11320c64364826105020b645c64e1380be2aea6d1c53308ba3bbc4c54d9d80be367482d90591505367625f8b65162721ac0658705950a0bb68698a98854b020475c426780ce049a02fc54702860c340af82670d020a941768a2705da017c381826702be1c1447188df1442435c751885390a628a2382c15f00be0bb438184bf1f5e28ca176c05f0efa151c0af830d0286099c34082a501ee417402f80f70efa099c17686411b3a2c4c3824d9d8df21dca5bac5fb07310bb6176805e936b0ebc8a742ed81ee1c0c3be84bf1f5e26d202fc15f05da28d402f82ed0a8e057c186814304ce1a04152924d144d017e176854702be0c340a182670d020a9451382ed02be017c51a44e38a823f8202fc15f04ce050c393805f097e28cc5b2886b0196138c7598a1e89c728a40a182fd143a03246d143bf9e2a3932176c3bf0a8e057c186814304ce1a0415284bf15b624fc4a1853316ea19047a490d70ee60bb42868ae70d9204f4271841f084e0fc456683351e262bc428b908296eb0efc25f900916090efe5ba82670a8e057c18681430d020a941df85350ea602743bb924d24be0c7c31b81f523c10efe5ba82670a8e057c18681430d020a9425f8727077e410c554805f16ca3d6492b8a9e877f1c9c0a1812f077e017c0648f5714fe2b9454a8e13016e0adc18f8d9c9c27050c0648a7f15ca368e05b8da296eb099c17e87210f2219bc3c68fdb0a8e057c18681430d020a94161914116ea1a8c3548e1320870efc54e4e138a1a13f41f883f7065e07e409e828704fa167c0ba8f80877f04bc7ab8ad884cf057c1df8a2f077e099c5acc0f720a62a92133c267077e2bfa5abc4bf0b9a471c219886f20ce410a5a6c03110520cea589ce9510d63d2c94144859cca1d8474343bf84ce057c25f8485077e478c2a8886b0196384c589917f163e14649274b13897e12140af83bf23c615444358f4b04ce2d345ac851b16252d362428b5702be099c24283bf097e478c2a8886b1e962d325abc6f916ad0efe07b848504ce417421883bea0bb2a748298ada877f099c25f83bf0aa11216133815f090a146c94b848504ce12fc804c3bf16c9384e8a8927e890b12141338e12969b2d3428b8b12969b2cb48518b4c962712fc2a8886b1e962c4c51a4b59a50e2d62709c15f146a288451991230a2e384c515448584ce12125e6c0cb24da04245e64fc58a663f121ebc3d70a25121607b89b501ee12143828e138df2384a7e2c50f02760fe27bfca6b20a6295a709c53301e211ec7d987730a220fb40a049b59552414c58248558a6605cc0fa80a503e621d42b88011001202ac1fc9115066a035444f4765a2c20cea382caf120a62a82242ce95077f21ac0658f4b25064ab21a4c829110909a62798e9284cf057c25f8267144228bc1df8a330a362d943a5886b10da032c79b90d3143e09a45138f870c5a498c5154269897e0efc5198b6510d6032c8698a1f0a3621b479b82c310de20dc3a5812f145e460c299851b11be238c25f853d0d921b4c5158f7b01e228947bf847b050217342198499066a0d24134837d091e12141ac8145106628a405883a50cea10721dfcfdb143e434c06589b510d63a54515426784ce1c141df876510aa2aa454e8a8322421c1c15b8e1290ab12fc7e291210d9222dc084885515113f1654a8ad921a6215621890e28ecb099c38283bf1fb62aa456c851908622232382caa515fa3f6c890885515210efe29983bf0eca1c143a99121013a1ddc3648321116e29b443a81ef048637fa382c4bf0e0a449c54a4765877e12fc7ed92990e0b3a542a891c715de107c2158acb15ca0ebc80443bf95523f6c04e8a83063e0c8415b8a6f048638aa133c15f061a151c0a18267077e0a9456a43bf84ce057c1df84bf25322d921dfc4bf16ca21bc43c8a9d0e0a2a0c82e8e99201e0efc55086c90b9a03547648a9a8e0b2a7438286c90da62d5c550470585fa) (ReplayFast.packedGroup 6 0xad428d84bf01aa2d9443685dd1fb221ac065805f01e20afc0848bea857f03940788b38856b01dc02f85470286059415a82bf14fe12fc56c85190a9a21dc411842515510afe15a905b057e29ba2cfc2bb1fe10afe25f8b6510ee208c2e542b5957612fc176886b019621b415f8aaf0e0a0ad45598f8715310afe7a5907515790ad61638105057e0ad21c1c2b106310bb65b2854d0a32307a0f2c0b715b901de2cf864305da041c073872100be12fc2a3814302ca041407282c71ee2497403b8e950aa207942858aeb238e10ac5618add09b23e7a0f2ce950a66050405580ad15d6471c5618923167501de03b838310ee208c32181e5084b0bd437441e5a49229ea0a3c8771046492457540778b3e039c3a9864305da041c3908543070614cc02f84bf0a8e050c0b280e5058e3dc455085171d2a21ac4378877019621e44118077025205240a380b109222a945378249016e2a7c7588a9b0b9a10942a44077820a49742998141015602b412d890314de008442482bb14ae210403b818f07de0a9c0f282730ef11cae22f91448b3f190c073838305da419c395859f20b60d2c43b88230c560bd418b4865841637fa3a7c0f7057a49ba3a6c4bf0a362d94436886f0bba3e547ec8cc91659190e073924d01ce0e0c176872b025e416c833859f15de3a5443580cb029202c4321826784ce2b92395c383097e2aa45b288771046172c53746e984820c5a2e5c2410b9519b628d87688c8719cc4da45cb85f60c5a2cfc1050e420b1c92e80e5020e150c299845d099e262c91488ba81cf172c07383830b3e2bc457f90431555167e17690670b3e0e0c16380e50b96039c0888533097e19045788aab1d2a04bc435886d0196203c2ee8f35029203f407d86430d921de4140874704c20bd417746438a2e24f44a0846d1efe0cd40188ea901b6418457345cb8b3e039c833838305da172c3818533097e0394163866d0d923bcc3b98281050e1d1c28685110c8605d43bf814111aa02b41f38f731e4205fc2a68e950aa2210c2738c2d029202c420b892306ce4092336c703077612fc336854d1d2a13943bf88d110f21cbc15d8aeb14c2471c4218ac28cdb1c0c25f886b10da21bc0658f4b0bba21e485090a30e5e1cac27982bb028e03ec33685cd1549172e1c1859f01ce419c17686410e0614cc25f80e5058e172c3648779050e1d1c28685110efe050446a80ad1ee6154420f83f103f2168c42183528b9703943818533097e172c2a68e950aa2139420f877f11a221e439782bb0dd20db438e46e99586210c53045cb8e0604441dd84bf10d621b443780cb1e96177443c90a121461e0c397872b09e61d343a782bb0b4e051c07d866d0b962a844458f7f065200c406d87c111fa2192336c1110cda222c7bf80310b064022336cbf510862e622cfc0e70706167c582905b155517468a1827c8b3f12fc3818faf069621ac7a590a315510d2e74a8aee84cf02dc53f40e7a0ce0e0c0738f711f7a1b2479784bf04ce0d2c2cf8b65238e31622cfcf2f1f7a1b244c5833504ce21bc2cf8c5920b6304a2cfc4331ba10d2e7978fbd0d922b34133c4bf0e063ebc1338acb238e2bf2133c4bf0e063ebc435886f1e9621e43c1872b04ce173457e42679872196c5dd40e7a0ce3dc483382ed097e274c0738b651609039e1c1906701ce3cbc7de898b065e0bb44e98acd0b3e14cc133834b124a0ebc21d8e5b07ee18e416386e9164615ea1a5c98b066a039c2e8426790de20dc1c190671e5e3ef44c5832f05da274c566834b097e04ec05583e304ce24942a08da3020e1ba43ae8573181619b2492cc0120b631222e8c86f106e133c25f842706b238ec1bf85d100ce2494535426793160cd407384cf020a109c1ac837f058e099a4e9c98b066a0cbc7de859f0d92039c2678105097e1c0c7d789d3171a15342a884e709ca107c213877f126e2b9446a83af1cb63c840a480b1136a1ba48534b8d897e1c0c7d7886b10de032c7a5926710f220dc850878301621cbc27986510556051c4da8127091e019c1bf842715c9274e25f87031f5e3cbc56546778cee2ab24d4ccf1040a32e2420c49508c6210401048b593a6428c4d44855972e428c5d1484180ee249233bc433156d173e2e78a5888ff190422283f088b730948518bea87af116c60c438380be12fc8338be7116a0bb483382c701ca14cc02f84bf10d621bc0658f4b10f220dc7098c17025e428c1eb88410b9a10cc484890515762e3455e87530a2e05042878a710292051c23f80b1016e12441c18ab10e56019c36490dd235219dc20e484187ae21ac7a58c172146384c43685dd20ce039402f84bf210621544208aba90ab14cc6148c27184a190482c43d790d63d2c60b90a31c2622d4833853300be04ec5ad8e930d0210cc55d8b8d157a1d4c538825b10aa07bc1218dfb19620f5a749c86b1e96428c749508388ca2e3282cc1411f8a144419a87790d923dfa749cabb10822af2709d06700be384c60b4e3b906e21e426790f29177049c1a588bb2259384e3a582f91e4e1b243698fbd15652c8e0ba8b22916b419c02f84bf116a2f9e5b28e95171b2aec7b88ab2916b0bb483382c7020a0394083853300be21ac7a58c17214622d45c68141026e384c5f3805f1559384e16381050e4249742a180e5020e2ab426c8eeb21fa05025c6c0e5171a)) (q (ReplayFast.packedGroup 6 0x1ba5a7c57f0b560dec34785d69677160c41287e3867620a43f646098fc6059a108c2110c111cae2a281330e552ce659c8f4d21452ce625f855082f307ec7a58178966b1d243c08e9f20612cb6369883c8e5f131c15e872e85771c5c389857b1e460aea593c67321c12c7e26985290aa92c6e20a841906d2030a58cc0110331188e26d873e8427013c11581888423188c58c8211042635d258cc6231ada08746da4623843e088410a8d6a8c13188c3048d4f044636d2304c2190c11188e6e28d55042e3732247c70f0529123631181f4881744fc3bb44078e421e4a0bcc40702f21234858440982960524247849109e213cc2048fb708152c4e011857f07922a261bc833a85c31c5417045d18ba20a024edc12f029127564ed90d6938b041438c89c493a717dc80a49c585a649724dfc6e11ff926ae2f885e51f0124f60978751202e1542420cf4b01962102492c0130032030a47ed05502110d7e25f835e91770adc814471d8a6a1c7245ac1d91f11045e290923881c70d041a38f130996425c06a80e31dd6468c08b48a9a27e3bca44cc12f1e96032c3a8916690ff2e2c3ae86c50501215632c86948d9b1b3474a42cf81fe0b3a421c0b714f921060a4814b09e6122a3a6c3630731181605b86048e6721ac3fb81fb11511c1678e83150dd313cc8b2881a8dab17e43a146cd90d61a560658f4b0f021e0c27990da8c87206441088991e963dcc8c8848a8c13086c6a945ed90d6153a2e7c5e50e85172e199832f07f1171e3a487688a931b2478b44ef85f648f222dcf7316c90f5e1eb90f08827151c186816487af235405b908a85e71f247ca80cb10de0bca1e5c3af25550eae28d8517189d0ea632d8c970f0223541a5cf731e420bce8de84e720610bb626080f70e1e417c64b84e71d410b3e3878ea0858f2d941a542bf802a006c19880c3082d0aee2f5873c828f13045b240fd895a0aa203fc0ed028101e6411924880ef092c18c405f856a0b3c3a982bf00be2d6c29a80770a8e050c0b280e501fa13640a38107020a0b1c4218d0d16463ae4913807900fe3b2c010809704be0aec82882f519890aee8288a570576330a0a3c0fd1ee203943a9814706de2a3447b88fb1d2a489c4358a9101963cd407a82a50e662952152c2d90549051e1b78a8281fb1d4c29a84bf05da14642a6886b10da21bc43b80cb101e20fc2ee883710460f5c0978f35091e03f407d841308b6051c2168519097e0cdc5e583850d9a13bc19683a907560bcc1e5414781ca0b1c5918f710ea6248c913814688b703941638b230ea624449139249158d104e25f82ed0a32153443580cb07ae3cd4248848f10de20dc43685dd06de3dc43a9929f151a23dc47d8a87244e18247d58a9087af12fc17685190a9a21bc41b886d0bba20fc1b78f7101ca1d4c29a8a83058e2c8c55089031536489c2168337154a0e142e684f11d690bb67b880e50ea60bb41638b23153a04bc56889170a2e489c44b924915a90b3e15f82b50a6a01dc25f82cf20ce03947b8845b1086104c28c854d10ee208c1eb8aab14d6138615d846a87af12fc2a688771046448c1eb8a5688b73dc425f84130a321534435886d10de21dc06585dd106e208c22d8af115563cd42478acd085a1824235c2f50629116e25f85190a9a21b42ee883f10d6448c550845b085a2a6a22dcf4b21421d1c2778ea50709104e56d8ad10a2e448c54e43cb8a2e12fc7bf846b06fe0df436a80250b8d0e161c2908707950b3e15f82b500ee0b3c7b8836f1ddd0b3e25f836f059e14642a6886b1e962f3458d90a3164d0f5e125900685db0dbc54442cf97b62d9c58f42bf80be0ad45ad853500ee12fc2a382bf0ea6419c0728f71155e14642a6886d10e220fc44d83d7020e1c8408282c724ba0bb443f8431082613644218eb91a1a01e403f80211d963adc04a809b012e127c12f8631059e113c20e86510b9e1a52209c54708a621fc21885190ea614d42098779050e189c41c8b4f15662ab419b85491cc207fc70b44138d922acc2098aac85db0b1c390810524ba3dc43a982ed244e136468643d780be12fc03b8aaf0a322c4c2a643d18ea614d49138777003200348c442ed8a321d4c4e289bf25523bca167c0a70a3210c431883d1074a144c6788d13199a07fc7768cb8857f017c15a8b5b00ee12fc83380e51ee2172c28c854d10d63d2c45a84e1057e041416382ed0a1244fc1eb84d9059e409437b823f050d0f5e0538f710b96146425f854d10d63d2c22d886d107e0f5c2168bcb066e1b241e786270ee50bb67b885cb0a320afc1638105097e15344358f4b09c222d407285350bda0bb475c807900fe3b2a2f6cf710b96146415f82c7020a041c25f854d10d63d2c27088b510e2226c0728b5b0a6a151c17688431d72215401a80790042025c2f6887f086230322f6c4611e96138445a85ed0c8618f47fa46439e9621540bf8ce9194a06dc68e45ed8bda17842bd86370eed0afe25f854d10d6032c15f915122462f0a176c45b097e0bb41eb45cb97d230849068c1a89c326ac85189d485db14645e586c90ee90afe5f990d3179d0ad617682bf056a035403b84bf01ca03c42e5886f10ee3e544118cc9166a109458c42ed80be0afc5f884bf00ee0bb443580cb056a039427045cb8a9a3a5428c8c3c857f0ad415f905b01aa0394078874c857f) (ReplayFast.packedGroup 6 0x794546861302562ba425f82b1183e153211cc14503ca2a34309812b15d2248c48f82390e2a3fa457684bf0a9a21bc43c928f0d921dca11cc14503ca2a34309812b15d23ec43308aed097e0ac42a6887710460c6411e82388cc305148088add1f6219440958ae91246247c37089bf207e2b4456192a121a907960a2866110d6032c4508aeb0f462bc481b87211542291c8088a7703ca276a450c91d11422bb40958ae9057a28ac02f8c1a923b307c33048a18cc221ac06581450f462bc43a98d4d1e1e2a845158109148d1e8e30981450256306455046618c2604ac57481450a9a12fc5768719098228ac16984bd15863cb4575854f086236d2309c14502562ba428c8db4828b184c5788a7715de04ac574891d124230f43308a2b119a1e8c5768a8d05a604ac5748aef0c262bc453b8f3d0d92248448e866114560514575851b0e32136c3a085f90bee29845618245097a1d9e8d583168db7120487d46618e92146c2608c2d0a9a3ebc435886d0e1a1c247a58f370f021da43b386610b0e228436d4c3d85f62bba3d1caef0c262bc43a4812b15d21c3c7d08f4105623ebc46b82ab055a2bb425e882314c22b0c6aa83168da33d4c375461382562bbc3098a471542353c17b86558602397a314c2b10629184e0958ae9187a04ac0a1830d016a0592095c12b15de2a840ad8a470a8e184c578910b151a039c56880b313762bb2309c12b15de1d4c0ad8a470a8e039c56880b315da1bbc779412b9ba204ac5788aa105ee056c523812f1246247c88d8fe701ee2bb415587dd09a611cc62c44f185723f9a095caa102b6291c278852915da1d2c0b08a2b02121f7c46b812b14ed13c6550815b148e446c6e8438381ee0f5a095cf5b21e22bac56e8441211101d607b84c7057a14f438383831f9e116440c881d104213b427884f3025646cc36886cb019620143d1807502960a5432a86290462184a6e8c161145536d60738ad09b471d24624406380c606626a9cf250eb2437a6a7ca8d05ee2ba428d8bf11456353c6a98fd3062e0ac41568aed14c2355456184bd0a9a21ac7a59019016a2bc26aac4db0a36248c48f85fd0102093c57587cd15e23e8479d88d50d923dcc77b90f70a9d354e28d8819103620847a58f371ee640647b18b651f162bc436484b320022bb25f8c51b098246ac5f84d4f95d20aac7e988211ee62d947c584c115da0b745154d4d82be02d45594cb98e9643fc3b340b582c22ba4491891f0f9a34240ab8aeb15de291c28d8aa1025e0bdc44b80b5062d32c6869874b05ee032c7bc4c59816a2baa61ec2b515d905165748aef0a3605140ab8a470c8613ba0a2caef0e922ba451584c1058e21ac7a5814498332ba44e98aed01ce1e0c5688c3d15d610c460c854e987b248c48f89d585923e9a4e9c4bf2545190e40c8643112e3d2c24090ae8f072ba40738ad10a322a3438789d31456130407c82af0a9a21ac43b88051e96208c14a8783063208b453b49d3951a055c523910b154126ee2698f6e828b3d6c53b40e793a6051457880e715d62a84559924913762062431c863203116ce3ba873d0e7e16cc81249d382be274c515411981f20adc08c49d381ce2bac0a28af102c62ba426089d515862a843a889d310d615442158add23be19443c088d506961f824eac0e715d6051457891c710d62a844e9c8990fc3056452340e7828a19043f08ab302b2058c5238ae901ce48dc57647e1923e275456e8aa1028a2bc43f08ae9187a055c52380e7127a442c5768427151a274c5614c3d828a2bc455082f50ea228ac61e8a8d18930abc7a04c3d828a2bc43f08ae915420bd43a88a2b185a2bb4260891f13aa2b7438c8c3d11aa235c7b988230aa20c5421382ab1e5a2b0a61ec14515e22a843a8891f13aa2b748788a7698733c6480c4c2d8e060af47a14c299cd630966e78c218412384260fc877104602d418c4c1990d626ee7a58dd314ed24f649e889910d505160a289bb1831306e0ab8a4693772acc3a98923123e489c12d823994ee090455091eb03de0bd46fb414594ee306432887531246247c5f391211fb649344dd8a4715422a3457581ef04861b9c33a8add016e08e40a24c199246247c3a98535183218ec3bb4c198ea626ec7e18fb0982f0bd47e847e182b605840b18a471566305c5508a2b01ee3cd43ec8f951d5a1f845764c1782c62acc17a8aa08fc3407c56184c50a4e248c48f84d30dde3dbc8258a8d05560b6c07c87e10235304e25184951d2d303631f857a86cb12f41ac836498171bc42c8873c98030ca488c497f8e2a1e424b0c96108f63df41f684cb219910d62c584348fc329840348ac28e8b16541a946df87860dd419d443588ce3ba445286de853b1a141ff843480c3127414e87450336018425841678fc2059a3b7c0110012021a303c0110012020a2c6c97f0ede088c1068d4c87231ce41c8860684c71af4131402f8b1a00bc0b34bf38b0a059a2acc28b0ab1101e08584070a2205525f8c2af1fa52fae157918697d313442aa4be785fe02725edc86b1e96374a5e7c13302a91ba627386e881b7033c06d4bcd9a720de47314bc38036003c0574bbb803200340574ba389ae134c22943b5876a10723fdc4bf230115663f787fb0316156413140738b060de4039912b06752e6672087291c89051609780ff02892e5e0258b8d8046))) (q (q (ReplayFast.packedGroup 6 0x408c548448b89ae0cbc19889d90bee15441cf886b00ce3d2c3bf848b0dfe046c1558f2c9c9f26244a149859236262408480cb0fbe21ac46b84771c9e26148118a091d2a2802811c7510cb21e024c2c9890212032c43584771c9e408c91a89851d2a15444ff902993b227ea4c2ca0714061bbc164910f130a0ae49385023825e40048859023134140065048a012272269a727c9891286134c29f81090fbe235c0a181110ea2442c7278f591ede24ea727c6ff0e321dfc4d349899c9e1d2c17b898901ee04240978fe71aa61f5c7ab82ab10223cdc178900108ee27e428f9056a003472c3648ec508ee02d24c4c7151312393c7f9891b200225c4269871508ee0b244b791cb0e86147c36485c51d8a2324411902912ea3cb43e8896b0ab625b2814ca7712bd40062608b6510ee208c212895e9fe70444007801f0036005408790011fe6494c5f889709fe70bdc0978fe71eae0abc4d14f0f825e44e2727c8cb12752626787898920ca031c4d24b7386023fca4c4cf0f02b6246c5b984bb018e268c4c48e4f0849408e74a89a29ff70cbc199853307e1031e180801b002a042c0634f0f82b63c3c5f8892a9e1f0abc0ad891b16e6419450382f51ea92dce0ad902316e641944ff4b7393f248d438a8bf116ca2684435810b1ff63c3c18081fb09ae14445b989dd02aa19442139068a04f394c4c95023899a48fa80fc6c91d89405e19b8d409aab0bdc44c8d55025e22f459a86870b8d404617a8c2c818f031c5e75009888e432a803d0c50da622b4802cf371d890c3e1878d2495db12fc57640eb899e03aa800c53f09a646da7fec7191ff7151408591b69ff3142428184b09feb12f48024fef8a4a15527f0c5270aa93dde7688f769fb316041bc85589fab134c39d4fcf808605fa7e5c2770e753c5e78b832f1ec13ede5b2848120e53c5e2668f16847f09dc11f817e9f5705a42d687a49f530abc3754fa784923822469c8d310963f927d2d01f0fa2111c264871c8ef71c1c07f910b0ef50d0e1d0839d06863baa578c6e715e11b5638c82d10da9332638c85f905a21d0a5cec2bd173911e606a8cc886e303e4383900f06e24252075c0eb08f13e7e2418f34891f03fc892848e9f2f42ac1578fee8dab134c36a4f899132409a7c3c74905ee38267e587809bcf0c045b94d9b9bce366c1188e088ab712dc19b842106b2156a7bfc53122e93df638b85df0e853d6e38b87130d76447c35c427f9f4a09fa256c02909593d6600a801f021e46da7a2c0e516451e3638a897f225e1e327a0c069204537966f28d95046237da79dc543242a065c28490de8b2b0a5c90a40ef8a6a13347b086ed1f363fe439d8595207e03bc7fd4f179ec21bb42968d5121353c2621f90f49e0b019c9344b8b9f2e2faa362c5910d3e191a141cb8b0eba1b1414140b98462013c76380b90f7e1fc2777c6150d46192258dcb1b01910e8e289875307453ba62ca90cc9d6b044c01280709d4b16ac75248258b4e175c44187ef04662092754c5ab03623a962eb91e51d8d3a8643386689d2f1fbc44487b30316176415b80708ab300c4774411f819e156202ac055023e020a749c1a50b56013c8f34e61839a3ea271dc0710f5a1ecc4148869067618c42eb4e178d5a3c222eac5ab0ba9384e01c92049bf700ec8864dd180460f142564dcd81e22d8a6e4c3c5157d37062b7864c97bf3f8406f40978c96192429a8757012d0ad63af82b4897312e43698fd31d824a3a45dc0f91175122617a8bde890f12242438ea09b77233c3eb875122d936d615e926a9aab226417b90269aa704bc17b87dc9a9f198c83d4d4d8ea21e0262cc095231130f628b89d298630bdc7278316983f0ac47e94c1b998633041458ca898331c0c7b24af18eaa1b1a577c5350df203c423d8fb323761dcc1f6913e95db1b4c83f4aeb89b60b740934ae99faa107203ec07d024d2b76625860295a30c4478d810895871bbc3b98ef3181644cc39e48cb8dde4482415c0f7057a232a30fc0f110550ee630f83b895133d14095440b825e3d5a073c5190846039a151c535081505c60ba8171054512b62c18a888713129424c84ad093e312c0f083890c0517560c491e50ba92ace02f80b29543354c3594a8d9cda38441198dea94ef0bdc7294a618e920bec7e590a0948f029430d8f0703ed28ae37789eb85b6443a4dfc24914f909368288a59049a2ada491ca3f01662aba490c54313d522e608188b8923f18747f68512923b157461848a196aa423a426c48d23d61e2a405c6030c021c6478247e18fc246648cb8df68fc337046e682031b751e8e266852d0b6506867268dcf034237aa3c1c6a71aa51c7e73787291ccd1b8631e91768da31a946a946618582202c1314613845a19a222dc7530a4e483a17fc4310a9d0b1e22d88c6828b051457480b502c62aca0a2c6611542184c57880b515660bfc523812f028a28ac8188f5909824a146da82c68cc3184c57880b515660274577851b02b2291c0af8a2b237a4a645504613954202d4559814514561f8409791231eae14646da8aee847312f42168daf109a476a0f2c751025e1c7a0a2c0b502be2aca095c74b05f22f7a073c663074e372487840b5828a04ac0f280b50f062bc205aca770cc22bb411c8aeb03ca2a34309814502562ba407380b515a228ac21882af0da2413a330c23915d6) (ReplayFast.packedGroup 6 0x130c213835f0a9621dc4119249125d130e05a892a88e31964746446b81ce246c5028a0b13fa10ac89e886b01963d2c8118a1520ca25dc4ed80b713310eae05a80e7070a242448d846b08e21b7450289e50756284c21584c31bdd1b762ba8563016a039c484838508d61bf486c86dd23f6281c91589f88dbb15d42b180b51236039c484838508d611c437e90d9065e10ac36e89e713fe173489e8e811d1e21bc2338db101ca256c15e917c8dbb246c0738909070a02d4235847108560d7c17b851b0a9621b443b8f3710463d8c369902688e327845058a03141e27ec213913d0da64014436446b81ce246c197846b13c2282c5018a0f084e146c6f7886d10ee3cdc4118f630d9203ac4ab82bd1fa511ae073891b08e228144f28a13085611ac6f744c38dba21b2238c52f08e2039c86c922923fa256c17b8e6688e3039c86c832f0a5e130c3a582f701e211ec36484711e4e47ea261c2bd140e2d5c4f3447185ea399a1bec0f9188d02d61c2892f01ce24d448480b51222130c2e688db057a30444a140b59212039c0b080b513ca253415e837d20ca49c44b5437d82c225344f289e72236056c4b540b5870a24240ad81610a52039c48d89470a7e0ccc22f87530a2604a44718359065e131447481090fb221e441b8935125e0af476185cd085203541be872d08e2119c05a43859212039c48d87f7122223140b0815b12da40244718935122e23a421083a7098a14fc199852908be1d4c2898129065e042476187d701aa20fc2ee8471028a147419b838492db05844a3c8e3126a24ec88d88e8918b14a429f832f0666117c4629009088e0fcc09d90f891b7058447148c581ce056c49a89170a8e02cc47447f78fee24423fec10b179d1fde495891b084e12f4484855110ee208c21288f48cbf38447198605840639aa2c6c0f11ca9020e041839a8a2b132c91f4487825e4412203c301080d0dfe264923e86cb0cbc19884d108922dd2187c4d705be444a0a4c4b51795039e07382d701ce0dfc4a18149061e238c48d836512561304243892f085623f2243c71509823cb447a8911021202dc1ac84270fed11d628d854b08d71ff4436437f91ea1df42b585710cfe246c3318571003607dc0f78e2486cb0564474417782ee1632187c15f01cf039c4844081810217f48f6414981ce058c48440e786ca238c0b080e7125503d625b849281cf039c0a48475065e03d44bd8f6112de3a544358f4b061a003c00f801b002a0c3c4be90191f76494a187c4db08be0cc438a8921118903d6073814908ea0dfc187923b01ea3cd4065886b1d2a0cbc4c5814486ff246c073814908ea24f4891842b08d6145c1bf430f825e151c1978a171ec20c3c80044758e96146c24388e9025e3cac23a80ff061e269a243d23b01ea23a423ac51b05ee1d2c0978f351aa61f5c4088f3720ae0bc20a4c0e706ca246c4a284750a36052470084870a9d0526097886b0196052405b894688eb0d94073894512360cbc4ad84751ec224f44a8895d096a1c543a98605128d039e1b280e70202238a243c94d083e10ac7eb895681cf0d9448d85710aea121c3af874b0eba055c4ae872b0a66253c0738946890f15141b285710aea121c50b895b0eba34944d2901911aa3dcc32f85150e55197e48d854f085611ac57e448786ca246c1978f6102ae25744a8875108ea44f44358f4b21e2251a23ac91b085611ac4ab4101820248ea235c91b084e107c4ec8fd713cd0dfe19789fb1ec2283a1b2c989123611ac1b2894305ee1d2c624865f06fe11d407b812f07ae3d5c4ca44758e9625c42608ff516c90dfe22f846b0ebe262429f891b0a5243e4094836512861d2c29c837f074e14844748dbb090e20ca1bfc45f08d61d7c4c4853f123614a487c812909a60d944a1832f06fe236c4b7813908e9236e93c8b350572196446d847713f5236e36a84911305197e007801f003600547f992530dfe49ea1bfc51f06fe25b493c8d55057227c436a898286ff147c1bf849189a61f421bfc8e91aaa24ba1b2c575131215c4235875f0eba0bdc48d872b0a2a14a4297853306fe282450089f717e2269c7fe84d713d233ac7aa90eb02260d921bfc91b131215d42b8846b0ebe1d74395852f0a5214cc17b874b06fe27e44f78c4913463ff426b89df06b20cdc21089950e96246c1978571003615ac3318d4f0cfe07dc7c382271c310dfe2ba85710ebe1d74395852f0a5248d429982f70e962d945f88faf10d621b4248870d0e123d2c79b878121e2408c32f837f1b5e267a1bfc87710460c544378f95106e1c9c1938ffd09ae236c4c7899106fe044c875899288d7246c4c485710aea2614727875108d625ec3ae872b0a5214cc50389f501ce266a235c98508d623a27fac86b1e9643c44af446b865e3d8472787511236056c91a846b11ae21dc878901920463fd481489a313be135c7fe5029865e3d8474a90290aa13fd61978f6102b648d448d8ff5084e15427fac15b132911ae48d832f1ec2393c3a8846b0f523fd44ee8e9510d63d2c878898e9feb0cbc7b0891b02b648d43a884270aa221ac7a590f111e90dfe1ac84271fea046c1bf8583057242423d4c15b1255122e07c9103203111ae3d48823065e3d840ad923509ae3ff424589a3055e11aa245c32f1ec21d4448d848b207e23547b98e950aa210ac4fd503fa032)) (q (ReplayFast.packedGroup 6 0x1bbc8b74baf840207fc6bb497b8a1a396c812497592ea2ebc5e5820112f52f2e5d78e0d042e358a5d7c2190436080c6b046238456377a15dc4db1efa3c8c15d862297431d440f7924b22b12e4609790e921a51d16020874495db2bb40a24b2588623d348ed4b0f8a1a1e1c20e4b0d862e206441082d99e963dcc7db4155961e2c3415c82ad16490286050815480fb0b6403e4b75825e225c18a4b5789ae1c5481e4b3b8cae40947794b39a21e094c7ad8742966f0b7c2f3873c966b48b47c28f8e8bdb03542f64b2189b60b748164b118b1200b419d4b0f96422c3c5868b1096432c845c882b717412c861578b0d17291a9e35386a907411a5e2ce8e1307c21a5a570c7ad0f6e02a234bc7c703f207541d046038aba487a2e0c0230b8114ae44d869689c714ac27141538b2e0754301405b80b6054a300c59703aa180250ac1c723a928463ac875b1eba470a0c8c19105512826198808312d619cc20e4a07a1ce37aa501c80f10311b6e3a883151e861b6c4104a0194021a1c3488d149403347c3468d1293f3013c8ab49f7843633da4f7c2171a0127b668b8d210e52339a0c3c22d030d27a61458a9093c31d8468d49a18a0e117427c834f0f8e0e2c1fb459582e6118422f861b0b3a15ea0d5c1ab1341069e0e185948077117424f8495183a20e401d83a0830f069c14585ad030d277e394828b152527761a485d693b7117424f8495073e0e841f1834e93b3029c4cc49a792ca05024d1c45d028926862d58212933f00ec60e499d8b0a06942d585d6933708b48c949958b622652395c3790e55266628584f902812656230845f0b2244724c9c6a30c2a19f24c8c03508be118c04a90c6931f322c0898c5c931332240898c5a930b125459b46698b5a47fc8e2866893071fc43df80ba92f707fc6ba497592ea25ec6ad820d1ad525ee111820f1bed25d66b68dfd041638ba4b6cad314922acc57a496b802a006c0614963896e3f1a14dc29905363fe24afc5332171257655f84311589255e2558789082925464a88d7b1cfe0f1c741495586ea3722208c541093e1044289495192a23a1c1e28d8292a30f0c1e48d7c929b21e47ca8f0c92930c6478c8780928f0c0c95b8308923714cc1fb48db9b5234d40898e0a919f004400c801b012a3b2a462c51b097e463c837484d88822c7a3fbc15b057d1e76484892f049223d219ec379067912be356864a886b00c421a4061895e0182395c029167501ce01480728233131c08c455b8a3a156a38ec72110991b7e2c486de829314640a4452d803614b236ec7151fa91b1630a86c48ab3162c2ac42bf86660afa342d0cf010519e68198082832714c48d4417182e2064a2f6c4c71d8514e6577871c8a5b006488b447f8a6211fa15fc2bf0105145625e91c687ab148c1ea44d981e2258a261c12f0a360bdc91744718a6614bc76a446b80820d541f691c922190eb66d58e4486cb1a14548435d88462b82193c6110f010ba6369814485cf1c1c07c885a818f031c4ee40e780d2244205ac1790bd9020e48180e7016a017c041892a852727ec3698a0e818f1b4c4f3408382c6020a05ac8e902b2020e04180e7016a2424063892b02b623a2063c32f066202cc49584d1122e110c0b0839b1e0a238a041c08301ce02d4484891b097e031c173829302ae154443588e90196434c47d429385ce12fc2a8886b01960a4c08490d312910a4e25f855106da21ac7a590a3052614541b2429390d63d2c851886d1e6e0c9c007801f0036005428b906d08e20a4c92989a720ca2692149c2bd0a2e115443b882310de3e5443c886b100a12fc29c8707201e03e484a8beb10b63d5418c8293052206f41ae82e9075a2eba1b2c9a112de2544500906517e227fa063c08301ce02d448d80c709b234341738b391285031e47180e7097e242448d808305ce154443580cb16720af408480c685cf10ac49740c785ce020c06389751422419450740c781ce12fc484891b0856154443b88230dd6257c48480e7097e246c215855110ee208c37580c713390b9e0738909016a0bdc3a5832f08d5020e07380b508be0cc4173808306ca1364490832f1316051461e894286cb238c48d8909016a039c1738083065e130c1b2893b0e960bdc235cf270d921b4c235814486cb0cbc1998535206e11fc1b2894289872424073917111d10d9625f87031672274c7d784230a2e27d484e89ec8107130c05a808312550b9e07380b51212246c1b282e70987058449542e78106268c4aa8b21098e14e419783330986281c29a847f13de0e9c26384c3140e14d407c8707016625c4832872b14121d1c8518fd1119e2344403909d052227e4173879c89871c1c1978c1f103a21e494790c50d9211ac4fc436581ce02d4484836511f511c64a2895b20ca2572235c4cb23a50d9628a836510423dcc224ce9502890d960a28c1f0a2e3c3c4e9894311d2419449d4083865e003c198801509a20d9422480828757136449040e781ce24d205ac3ab06be02d21c2c971016627ba1afc0f10a5a0cbc37c847a816b0e1405a83ab08d6039c86c891b0ae215ac1af89dd13f61734261867908e22802261c0b507560e14235835f20ca27e402f896e86bf0eac1c280b508d6246c1af89df13c210ac261805f12d5130e89e886b1e96428c83289e886bf130c28b8909070a02d41d5846b1236) (ReplayFast.packedGroup 6 0x2cde0448d39145a2b140348a62964f17ac38a8b270ce643bc4bf87590eb60c7c1908a031e9a06ec2fc800d166e1ad42cc864c8377022469c81bb14c5281e38a913685fb058c17e48c994ea02dc56742fd85fa232429a8b5f183a02cc5de8e1085fb057c5248b4716a20bf45eb8c5517c21d2c5c88a03140e2f0217ec2fd1cbd2f5e0598bf696db04bc3ee4b6b96d62db2206cead15662a721dec3bd081a2f5a603d0451461300e2688fe097ff290452685cd14952f5e5eb8f6e96a32ffc0598c08968f2d445a34bd78a6a1d4c3bb87750b32230c86892b6881b058c206492181662b6a206c921081a29245798a2d15f22a8c08487df11ae374c53c4ba3956631145ff9293168d24860b18920940f08941138229140d24861de840d1192232c89086c91fb624845ff8b47188222dc5eb49218a6a02cc5af48c98a6a232494d440d881a057c7b7440d82be0ef43a98ba309aa149c7f087771a02230c95b89210b7610325d1c3bd12da14d426d90e10e2a1d4c3bb8e3521a12dbe5598ad296bf30747088c0903de2f02464cb5f16de21d48f743bd9192057c1de48c9877a23240b08a4891933dbc1de816115a602cc6218e6b15ea136c6dd440d8c2a10321dec3bd119220ee0b18a48877b232441d816315ee2bcc5518cff15a602cc290862d234e39ac45e84f515ea1c546638e350b362e8c73183bd1cc92fde5eb82b71e992fbe5fb8c02919320ec0b28bef1192292c5218165180e293a304c5850c121fb2603c62d1cd630fc603881b1e6e045c51e4c07862a293415e8a189193301c05988c915fa2a9451780f71fce04246a982ab0fae3cdc42e86bf0d92472a464cc0711922aa40978a3301ee18ac3ee48c98c5a39ac61f8aa7022e22f446480cb104604247ee4c0795aa2b6454e8a2701ee354c1248a7497df28fc0b28aaf01662adc55d862d1cd6301c5f78c3f8e2a134c6db4c07a34e22f40658109144520ee41d8f6e970b2b5c19b8ac89077058c7c3862710762a8c57c8af714923d74569483b98a630fc6038b8518a2148444c883a9f0f310c7354f5b9c9a373c0d081b5241234e2621cf5b18a218c46214b5181662d427b7c3091cbd3d768d3889911793d6e3178633187d37067ba8e548ac315846e04f4d9c9a0c7c72f4f319e6229c27a3cf4b1ba629c20c8c72303213ce6120831a9e5728e41248a4a814315140504a079cda281c6d04f278e0e0ac43984a81884a2a025decbbd03de2ffa76ac0091da905e632c8178881b103433e48c38606397a19cc2490672230a792cb9d14713c7e158905c9e331c1c15884589e1b3eac3f94f059eca3c647294ed5876642e2761cc0d07e13a4e51e907d149d0e9e1d387da937f0c54760872e8d7f26fc55c46138b5a184a2dcc5b90d7d05561868154919f0024467433d8b060cf2210c689084101862518060969f06c45a74b1187922c4236fc0290dbd14b6008852c9d1f19bc3358673010615ea6b6d0e10cd619bc59380831e450dc6263837080eb446c03a47a38dda1e8a412c1b110492b0e16d8ac29543344c55042e7898e0b9a08fc1ad023d02e604980b895bb16147494421846a484a1d3c84b074e10820c7c331066635b2086c10d031e0a9a14cc29915b93a3612882b91f81108621090929d0f19cc86f48d38cc6234c8784e818e320b243a04e7f8572091418d4417882e020a6e4c62d1b91395676886468b8f080c2e34e4f85e208a43c04e31848229e2712c2b91fe11dae2fb84d70ed53866168910e876b0ed42264b6b96d20cdc5b545bf887241aa031c4b10b7e018a659ccb31d2911b68c2846c9c1f16447304e0d8cb61d247d34beb89762faa700c65b1f4d37f653e8a4d15f6154c0648ae3016e3682156c24b055926fe4df8afa81d3090453e407d81d201f244fc42b113d342e39083011a1537be5d78e329b2b36547188df69413150c4e28d250f9917ae1998a088bbf0b2439e85df0bd63c947c086c683cf3ce45b2400d8026003404281e6855b0ab41884de39f02437a6efc67501911dc629390e10ea61bbc8e586dd0ee20b6c7724dc988621a625f5c2af20422faa460c7031181371e07b92729b8b1d447044dbd85621baa41dc8bd0b8d1f4e3e9883a9b771c546dbce35198d36c65c4844e942313ec28687748e8b16c43a143f78d760fc43a283f68e37284438d4a039c660c8472f4769897e146c3a582f70626206c40e88211e6e21e47b987690e621a3c2a5412b8256280c2124c0d8c7230326d5cf1f251d364e2cb85a10e8135f65a58d759dda34526b6c41d010522be457873c82f310ac0bc42c385861bbc7ff8d6c8f271c543c94d6d85861c647b7914b0dde48dc39e83250552135c6058e608d2b196c34a4d6b89ca46aa59cc5f9167135a67a382af205506e669c8dcf0372399a6b1cd771cd61e261078e108e4b1c946c982311bc51c9611282271b111afe3c486bf0e49358616a8b929ab7009c6aac04d0b5646c26a7c4990936170a6a4ce0f045e363a68dcd491a56044c6b44865975e38cc4328d6e975f2ebc70882171ac934569578d15253a38ca68ad18b03fe371a689c3310666105404147e18fc2344c68a81ff043236f268acdc5041a36da689c7e12332087c9304d0d83b2488a62dc0991dda3aec3bb4c4985ae42f2623d17b02fd258e28e8962983b21d4246877698231adc2d886ba9797))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ac0aa838d06a20bf47328e670d1e060c17086bb15a90b862d18e1282ab39ac6bb883b00b201747318d7702aa0d3c26585a3008e34e4011817f0382074430f818781e2061c6f58e4d04e636b43e0811f1c8d061e23284d901e239341708dac80bb01641b68d7700ba0c9c0b78039072638cc10d8e6b0b3a10341ca8e670b0637bc0bf861b1ae2067c03d81c503ae193421f86a11bd6393429a80831cda3b2c34582711106391c3f78186881b35dc7328def19f235c473386b90caa42940478da087270c9c02e83931cd60f162ce8e1287270c9c02e81d300b235dc17e83c51cca0e541c98e67041e384c70885a10df60fec73781451bd6119c6d682751c9a1cf40d7871f17490f161078e1319f238442af8e671dea3684047865480bb0cd402c8d771a7201747198b4b043639ac2ce8def0c3635c432687830c3616740b7839d0bc21a7c6898b3a824306f444387af0d1601bc5d58e6d009a36847c18dea80bb34e46bb802d00b200342a38d011a0a0c9c1e2859d1dde0484357864b0c9214d430b86191da21dd42278137027204cc13b8273171236b402e8e4d1c8e37ac089811f0f82036a090c091066a0db4732839d02421ab40ea858b0c963c2c3778e6e878b0c9c69c8d7700b20db47358589162220bc41888890f66083c70883fb1bd60f142068e67036216ac5cb85d71b421a0c8528e6c881b1ac40ea8258878b34e4026833506da0e745c6859703aa06b40bf8e4d068e010c13b814524b636b2193cd771b9e0554735820710ea3842090c3c50c9d016602c840d09e20164719800d0a8e048435a8851007216746f7817f19f207147338deb1aee0c9c73286a1089639b41fe822d0116230e04781ab009e260a193c32706e62afa448c3730675214602c8b4a8f9f16c43e7483b843638ca3e7c1db0f9d1e0e35586a11cce174c73646b59aee0164719821b1cd62d2c6b88bae89e301647198d771a7200342a38d011a0a04842788e6508a61aac3508e671cda080470885d31cc620e42cd852f1f0a44fc52345d3837a0804708861b06f2160c34588890f622e5c27dcef51b4113c66bb8955081b398c7678b4a878f10342188b0a824335dc02c8e33043639aa02ccd77078e13c402c86ad0d5e02447338e651bf61954731405989e20f1c6bb800d0a8e39ac2e98e650d52112c0aa81d300720224043805900a6107427d850f0242050232ac3730d69174e1938e6b0ba6399c55f83730ca9174e1108cf91b9d13c61e38d77001a151c2298e65064e10321e3cd771a7213c41e38e6b0d5a1abc0488e671cca0dec35a8e631d9e44342e98dce8d6b0f14332c5830c9d174e004820703e638421e3c6811a7200342a383c71cca1ac43548e6d0ba60ff422545d39cce34e400686550c1a169c2bf802307920de458989d7104e20bc60088671122222433286350bae174c381851b037e1b2c59843c7878e1ad455f44f1801a151c27884531cc913c66bb84f101221e0c7338d39001a0dec41d8431158d20ee1bd8023185602a434487b91cda18946e88e630b364342048c091011e022c70847838b22490c70882070c06054c6e744f19aee00342788e6a8d6b0dd432ace6304423b3c6e744f18a8e114c73283c7081b2b542198abe877b166c866436986f60dd47338ee91cc50c9e1e383c51cd637ec73142fd878e0f24732838d1cc50b8e69c8dcf0372068c2c88e611bd50b8608980de852f38cc735865f043608be0f980991aed07ae0e981d505c107761b6844a839316bc0288188832b1fac612408ba39e3682006c00d02b6022c0f5800d032a38cc0a8829702b236840ab8ab50f2a29e4113822f045624ac551892715f228b47088e6d1bd61d4431085bd185a2bd47af8e18832b00340a8800d011608f453c81591b422ad45518af90ea2382411a82371c2237ac912887507f6060e6bb8e6b02ab08846e7408b801a19540f5800d011605460a88e5e8117055c0ac8ab5011638c4719408b81162b4c53c8ac502aa112c8d28ade82ab36843398e6d046a08dc7088deb014a10741b4911081172ad4340836d151e28b41578e4d0116067c2fd81c903ba07447338deb1a72373c2c28d5a811729e4680815503061c5426b808a83072a3c531819503050b865e68e6683d700340ad81eb00190a5e0ac829685bf10bc5694297860a397a0f5c159156a2efc0ddc25b1c6500361de800d1ede230c0dd85291f7205843408553019236840f281eb052e1b540448d3910a60b3405b8a9f09e2297a166ca7300d2294a14bcc07081a37f20f5ca1903d61b540448d39148201a451b41eb8192368450c8a43148a29345208a39057a393472f8315052e20646f581fb046e3f920f2ca3f14e202dc558415582aa0b8c72641bb92da3dbc0b28d0505c206ec46189c51a4a40543ca87831c6506ee0b289c913961f32006c00d077a0b7c41d81630e4e1a0472f830b22e60b34726815f14060c840dd819f1c3233242fc86c9099a399c0f58e6315a62fbc097858306520bf40f288990ea205b442886b5021249ec3eb87df0e121c3440888d721220c9c17846b5967e258c5a442fd989a0cdc61a42df82c600345248b51025e057c5018b471746042462b8bc10fae1f7c3a8881111ae393a006c163077a0bf42f5815f140e2c9c2258b370bf20b7c129800d16721ad42668839028a398c562833715a5) (ReplayFast.packedGroup 6 0x1ae69c800d1c66018404580bd1cca01cc6bb8023175e0eec67f8d030b8a04846f5804d0352048c736869f0d8a42946d0808f045602a43dc87b50f361ebc3dd81c9030a2e3403580bb06fa10a42138afb10262bca091c00d00e635dc01183bb024501ce1dd83ed1726398c0cf802906ea04947338693095a160c0398d55105e37ac44481c30bb6393438f811304f636b2092c029033e34340e38e4d1bd6013403787ab0f5a1fbc414833b0aae162c0c58e6f051644c205ec00d07760f841f38e631aee2ebc014861b024a39b435090a51b42012c04780a90f721ed431287bb095a399c05e85b11bd608ac05d83fd0cf9049600683e71aee0f8473180290776174c73381211bd6048e4cd87ed0f6e02a4046811c824316dc0e38b19023902f634f85b10c2a28540e38ee501733ac433e409b83120894708408b9c6639ac045821b1aed022e73580611c66197c3f58d3901363994348800d077639b4306808b03f2067c05e8e670afe0dec0c18889109e0a7405c40bd838e37ac0c383ff017349046d0409b801a0f8c0aa808b9cc6162469c800d0776022c73381bd012f2f3425683490305022e306868700521624194800d0776488c68681c71c9a37ac0b4899b0b5a08b43f687f30f4a21ec3e18829102e18d419d833f0cce1b3c1bb851f1cde11b4139811301b6391a030cd39001a01845a58e331b9e06cc01383bb07ce0fb47328e630b1e0dd419d8d1510621ecc5d5808a80bb3ecc1a740598ebe07540a9860102fe07e41b687270dde010c7318e6f086a36b2017d1cf175d004635287ce801b003402c8011005e02e402e8dcf03a62e4a02ecd051a0202e40178035015e025c733809b012a04dc4478e1100ba399405e86a30c960f1c3018535213e0e8a05ec5851cca3684736868907fe184411a8e9d112a221c05e819f036e181c0918e4c817b169c33485d71bd60db40e5876e812f1ab42c8809680bb02e40178035015e02546d0809b111e38442a38d011a0a1abc05e812500ba192c2278e671aa22e247319209006637ac2d586091d8d02e6017812119f2399c5c981c51bd616ac0cf859d1c6600d42a38d011a0a223c0578e11011a025404b82251b421a040d5804f0fe21fcc3df881703ba399405c80bb07fa108c46441dd99f2399c2ce919b036a398c73685831d3a3a941fe81dc824300bc01a888f1a2900be6808d05024200bc01f8b931baa16740cf81c11cce3bbc736805d1cca1a247368deb007e223c0578e11151a02543088da100db0ffc334405d8d5e025c057402f9b9e01747338585037200bc7328d39004e04846808d0517862eec036839d0082166c2358471215a0d8c30b90250c9901b61bd823d0a8e0f1c1de895d0d46398c73685a70bae221441484ad067a146425a8a5b04a61d9c556405d8242340468284af1c2e14d410a403d8f5e01b2017cdcf0242151c357805d089e192c3018535005e185477785990eea1d4c33d402f9a72192c29a829f1cce0b842cc8d511cde1dd4731850d17120254057803d1b5a00bc3f48fd885c3192c29a8d011a0a0854324429f9a02341470b821582763b42090c547024235d20dac6a121a104865c9819f0b3a00fc7198d391a02341444780af1c2204dc04a80971b42089c0908e65036a399c35c837b0c2a19345f18a72836b38cc01f888f1c2202bc04a8da1044e2e4c2fd836914e504861138d390d0216746808d050d421aac7368e6702420db40da8e63069e11c484e8edc836b00a42c18bab235e1a2a090cd391d9e112c7318bcd07fa00a42c18121112a3a720aac7eb1cd9004602c8011006a0b840aa81d3203602bc0fc8e6f0ede181c731836d022203946d684670ab200c45ef415582aa373a092c19f006a340468280bd1cce06dc0d28e4d1bd601548a68057024a021c8838387053e12c20aace6b006a223c61040bd8d620e5422940619cd638cc10a8dce802301640068d3900c200fc1708dd51cce00440cf81b1037e25940fc817f1bd639347378e630aba0fec1368275065200a44408e111c8e36b46d0816b0126033c7ec804b0009004669c85471cd605541b68dd51cce15fc01f888f015e384404a8da1009600446f585ab1d5208c476386810fe21fcc3df88690bb202f43478e64817b00fc057808d0a8e113c1fe805f0179004601f80af002207040bf855d033105567678e631baa399c2bf803f111e02bc70880950c1e36840258155036a39920aac45308961a04354815507fa39b444185a7046a3a82170c05900c200fc447865e836b3b3c1b48e630052458436f419786ba2b520c3c99b238a184a030c0591cd6373c10492251c2101766e78d391a0234140cf81b9034606d43588deb1c9a113c22985b7072201841b0805d0961060e341920082ab1a0435886a91cce39b41bc920080bb0a7c0cb405980b2017473181550b36060c4cf818705c2384c6f7418780ba398c0c183511cce01641c68e6502aa166c1b68d771b9e2d2c1038eef1c2239b48e786891b4221f46f5823715b9060e02e8e6302aa166c02c8183069e061c7198baf05c3186c84e864c830f01747318183069e011c6bb8d39004605542cd817f1b9a07040e8818683070174731815500b22d2c6bb859b06da373c69c82071dde3844736861b239e490c70b8da10d02399c0dc85850b4e2e5c8d785d682ab017473180591aee)) (q (ReplayFast.packedGroup 6 0x16442d88e390d89022e6e78053001a0f9c6bb91f300c321d402940579b9e009c033802b00a6000400685bd13260ebc02b91d103320734733887d1c22081c6bb8097105e1f9c5f940578002014c01585bd13261a8c00683e71f0610dc6bb8da11c1e01ca029c02b0002003473580571cce014c0458061033e02f4015800100c2067c047406181160034000802b1cd6015c733805300c234e40e9809b017b07e41fa409b83a6023e354825880c3015c73380611bd616ac0068001005639ac0298d7700460eec04d8da1011e02a43dc879b1d8e47ac708409b800200ac0068e6b00ae399c0298d77214a1e22030c00d000200ac02b8e6701160eec02440538afe0eec3f58e1102d6183c0298dcf0136067c4b281f91cde398c19480bd1a7248246f585ab00c102f60d881bf1bd639340d38e5e8137014c6e7803f0fd638442bf809b1a7248240e98deb03f2398c12a82590d021aa473283731d4a36840af8b828137014c6e783bb009237ac04d8e65169e02f44428e4d1052074425681f91cc5026e3f58e1107760f8c731872b0462026c6d040bd809a16ac5a7837b110622243f787b103163ad41458dad04e2391a04dc6a91f9a056412d404980ce16f40e0819903f201247318bcd095a00a48b04057800200ac02b8d771cd6026c6e7859703aa1e243108c4681370004015805700db35dc1108e6a80af39ac6ea819480a71fac610402f83be0c8c12e402b800200341dd8e6d00ae00ac1e28d39005e399c0298deb036201b46bb80910046026c6d091cf151a02f4905409b8046048a036c5a71a720eec1f383ed1cca398c5e686890b0627742564053805e399c000805700560f1400683bb03822e4c0fc803d9aee398c5e680910cc900be000805700560f1469c859d1cda00341dd8dd503aa35dc0bf81f90122008c0218e631b5a0ca40298e1102d6184401e8deb151a16b4026806d0fda482c0d68e4d04ee09b47378e470b1600ba036c16b065220a43cb8edb019e44c4737403d8056015c000859d03aa05fc0218dad000e0f1469c8dd51aee008c04886ad001a0eec77d8efd1cc248646d082c906da012c72680a9022600f43dc40538056015c000859d03aa05fc004811c8057015c736800d1b9e01b473380531bd600ac6d091cf1c22081c6bb83e707da025c7328e63105e1a241b98889133900ae6e7806d1cce014c6f581a50b0a015c736800d23fe1fb441480971aee00ac0b340978b0a0eec1f383ed1cca398c019889080a739b40368e670b4e373c2c28057000200341dd80971c22081c6bb83e707da3994731868900660dcc19d8827105e219c44484210bae368402981b8812f21f402b40739cce00341dd8d39037204841bd8bcd07c23992036cdcf00ae39b4000800d07761ab40368deb00e6384454682071aee0f9c1f68e651cc6025c69c81e104b1025e2c78033034601341ba87e323f101ce006800100ae373c0368deb1cda0eec8e78da1009e08dc0398d77012200ac05487b90f6a1e6c3dd91ff017606840d183ff1a723994191921c80e73bb402b406d8b221ab473683bb1a02341477d81cd0b6e39846d0836d10fa38441038235012635dc1f383ed1cca398c1ff80330b1e0cec41387bb00da34e41c481cf229a0414405406d809602ea02bce6d000200341dd8e6b0c1a01b40398e1102d6083c1048d771b9e00fc6ea901b03a6384c7338e6f03f215742be85a71cc60ca402b921100c237aa02bce63065239ac7368e670d061dcc73783bb00ae37ac54680970092013c0438da123be46fa02bc057229a021c0cd901501d640345d340739cd618341dd807303a633e470983fb03f2399c2af857d0b4237ac73185a71dea39bc0b483291b42013c11b809700c306bc726827504da01846d6409782d21a0c2d3860d23f217543f6887b10c21b2c31a40739cd601cc6e7406d9cda39ac3068001001a0eec69c808b012e38440b5820f1aee3754733857f0b4e1a0c04d8e63179a01b40148c01033e06fc4b28e4d1cde09b435e8e468137375473381f907c607047328deb06f6209204bcd39000200341dd83fb1bd6025c73381b1244a35dc01192410249025e000800d1baa07540fc83f50d620962045cdcf1cd608247088073844208ba036cd39012e398a029c1cb00a646fc8ef925880c3391c017cedb0d7a457a000c00d077638cc0308297005e3994036808b007216740398e6702fe067c0e28deb0002398c1f68875175d00062d586930b060dcc2eb8883110a1fbc41481ab0676368400090a5013501ce039808b9afa0a5a036c02f1cca0a5c0308e33001a0eec7368d130d1a35f40b780390b3a33e40bf8e67033e07146f5822d011638446f7861107da01b47318da10b060dcc02980950d1600840708885169a36b2045c59d007205fc0e28deb045a33e47338eed1aee473c6d083ff118500be14b80611c6600341dd83e107ce398c6bb802d011600e42ce8baf19f205fc73381c51bd600bc73690a51b42023c05e81aa805f018404582970b3a00e40bf81c51bd6067c00683e71aee0f84731802d077600bc092cda1011e048e8ff80bd908a02a2017c297001a0f9c0178e3281170a5c00683e7169501ce67c806080d7014c0434011872a0042030ce33001a0eec69c8061011602f473280731aee2ebc30d806b1cce06f41bd84fb0243008c0478ae1172d) (ReplayFast.packedGroup 6 0x14cc2e583f30876191a040c0550ae2158c32680db01020afa06dc571003607dc0bb40818ac615c4326800f02fe0204229800f0ac605fc2fc80550ae2006c0fb897501b60a32147c1f712e90a3626d8eff051d09962ab865f1bfe0834721422b85ba0394377828080ab003c00d805502ae08ac057419d81061a1421d813682032c3c0114055820217ac10980150036030c684856b01061504692819d11ea15c42b181f70c8e057c12d830300aa37e41068e368457020c210843b057d084e47a8243125d05b61f38fee82d312fc6d58f8a81af3d445b240bb82d205b4146404b8096035c012880508aa03e4256879f0f7a200405d822b04260a5205dc7f10096201405d826510b60a541ad840c84cb20043f8870b0e220994146840d83520622109c28d0e1609920d3c17d081903661438cf91d0101463a484bb08aa0abc24781a71eda3e3484680510b5e035c06c812d22ae084a2b4c2f7036515761978d510f45073e0e790a28ab7146c17b8b74881343c474f8408868f0d1c7758ee688f341d441e88d10d923e5423c8f8e897b0d6421384bd01ee1ccc6ee45578cbe07fc10c8e228a9330a42a48dd9041a36fa2a4c205043e388a27dc20b1c1513c610e820b1b7d0f1e1118e428443376c74882211b090a5e262829685bf0f1c56282df15e5138e38b874489b31c946c644cf951e133c52440e3883e038a123c24714c5133e9538aa2899b2c946e944b7924a25ac6ef44b180be293a257c0d501e22bb2214c429160512b606c80d70f3112ae6938d1108ce3242245c07b12a5122650d8a6b14ce28dc9498a5688db1c5c26b85ce88d72dbc524445180be2bda227c05f1479112e599805f160d10d60b18a2c848f29e41238af288532484528442192d61a121f8c3f11dda0fca068cfbb0dde2c8438980d11ffe33e457544178a623a6a03ec4cf0f0a01f48f4440d8de20a1a1ffc56b0ae219ec68943d582ea400a1e5cd2d1ae606fc6bf43bd9a2a316c5a543a388ba138a1cbc4330b9a1fea1cacd7f1ae61ca46c243938e3e39321c8c4b70ca5072615b81c882a7118c0a94035806a3b3a02cc1c500b106c60d885c0871b1a5c1a7438b885a2ab2159c75305650e268e687a121290e1e840901886fb26d456f43778da60b1a16cc8bd05b2231a1b4c24116190d8e18b835d9032190c0658f4b09ce13948b343518e062e8427389d285df11dc0a240fb85de120c07d8661058d0d2636482c6867f145c3178ea31d290cf679985a883cf146c0f342c78a360b1a193c2c90e42177c7ff925c858f0b1c8e042fd89ce1394407848885e303a426142e386021ff2170c12f15120422159c94720c50a7e3eb82ab1e6e407c8e5429da2023c0439e4297856622c212cc2b3150908be15c8069045d0036012800c846b1714364855a845f13143e99168845b1c6408282d3054d089e12d8e40844b3afc93a895e840f14fc103421581e20512104c75105e1081e22180f283d7151c0ee41df8a76122a0eec9231571073e3a8924a839b11746e040f588aa03d20e5c8bb103a307a0e4c7071fed070e3758f1b22f106f6317824f09de1f7427388be8373159c2b4875c836f374c53e41b381ee2db20d6c85f048249da0d3c53b0e1e42ec7d041a58b8e0bc20d1c2411439068628f91ac8337147c2a44197980e28620cac431155d059e2ae81668317118401141878b3a19320c2cc0b1f223cb20c1c19715e5059e2b3864c82ab12642558e3482a714d409a8512829b14cc805413786620ccc20b40618b220182093c2751151025604a90b2824b14d40354123807e3162090c41512ae0d9c89440619f860182075c4a3024d021e7f48fb080d705040998164804f009c6ca40618bde1e2a02ac0611bc900ce39a873900aa21cc0194039809a2e32008c03900220e54228808700d60f2a06dce1319f2168439e40bd899a135c3e340b989fa229a054c5971da5028e1458cdc8137263c671409782b2030a048ccf10045023e09d891e81173f2c3a1406f827e01ba039c6c70f4d01be7f6802280c301846c782251b150186113862280b704f41ea40598072323202bc5bf093247da029c4a10a121e2a024c9d918d900f604f805a806b0d3c1c588b28067021c04484db117100ae67e8ced08ce322a013cd490452089c6cf4023827e04ec289400d8226036a000c0010056014c3518615004e0f142ce8d390c8e00d4733800d033e06c40bf8deb000e481a006c0010056014c35180270b3a185432380351cce0f1469c800d077600cc6bb8091004601246f5804d007a0f84732837b01521c04037403d801a0eec000802b00a6009c1e286a30b3a185432380351cce00cc01e40358b620162019c3c51a720eec1f68dd51726398c73381c103a207ac2c18029095a37ac7268827105e20c402685ab1d2d009e015800100a61a8c0068d011a0a373c013819f1eb600cc69c92091bd60694733859107123b940a683970e6a12c40308e11011e00d402a40339b9e18543518067034606e41718deb0b623bec05c40279b9e014c0158001001a009c69c80611c22023c6e783ed1cc6163c01986a304b207847338bad012d009e6e78053001a019c02b8deb011639940398e11004e023e1038d76804f013401383bb07da398c2c783750ec901ce029802b001a34046828173239e3bb408e80a51b4235dc00d80a300e6))) (q (q (ReplayFast.packedGroup 6 0x2760b9816f2329025e26080839ece35ac6b4404b80964672040c4fd23710156007817322c500de17a8c390559007e00787731816149c26985b28037130407b82af05e6046a00ac0f9056e0e22007c055127600dc1bf892b006e48fc259832f1316003c00a858d12961b2417b82c6802b003c0808f8b10ee208c15e8fd31205003e484800f006e0dfc495400f806e003c0ac8101097e0cbc2c686c90102259c02f8100801f0404007801f003600540ac80e681030be4163405586be00de040893b012e020c01b85710ac602043238679026e015449a80370a8e1b4c059815b12dd020e01b808308821fda04bc0370aea01542b180810dfa020c1978333012e1104689809d0a4a19e41f88e6f1c4e1a8c0ff8e44813b15d402a856301021bf42b8801b03ee19347378e27041a3a4204bc09d012e00dc0418571066215ac33d85be813b025c01b815b0139025e2b180810ae219142ba80550dfa003c00d923303ee39a4710820b015e360201bc08100aa020c19980371256025c06389d1139e271c4e186d3029227040ce88591e1219440c7419d810200dc06389d100aa273c4e386d3012e270c2ba85630dfa15c43228f931399031e06388f4826f015417489f2818f020449d8101012e24ac0638145097e2d944368f3720fa26c2063c0c70202020c199819d1e120ba44958137097e344c20f854b10da3cdc42e89af029226ca0cec0c70202020c328867305d2063e04b892b00aa02042ba85630dfa020c1978e85031e3a24462843f19d5063e1978055010215d42b186fd1d0a025c2b883c30c9a3a42063c18f0ae2031c32880550102158c04b86451256040425f81370aea1bf4197819d13f608844f88e851d220f0c2a5886d1e6e41f44dc419d849212fc5b2887710e2208c44d8a771b9226c20c7c0c70ca224ac08084bf012e020450789f523b210c4124887710e2208c44d918d0d3640bc4c385c513ce485c4ad82bd0631031e4958101097e04dc0408d13031e107c2a5886b10ee3d2c41180c7141e306450b896b1bce36f44d240e780be4942063c055010224ac09b81010ac6025c2b886450aea1bf40a284bf1a26107c2a5886d1e6e1b4c83e8e91136218b4497409780aa24d447a8037012e090448440978106039c21d8d131ff61a7c351832f066614cc1f8808100aa15d42b186fd001e025c71f8e411c7a2e641b98e2b018e34541ce81d702fd039e2b885630102191c07341378102145c28d89fe81cf015401b8081010615ac2b180e704423fec21b85ff026e08ac5098eb3139d04de3ce822681cf015401b80810aea158c37e879d1e91025e02a80810aea158c37e80971c8900de49585710ac6020409b864701ce003c00d8037015e067201bc5710ac60204323857500aa1bf4041832f0ad600547fd84370bfe084c7488e831d16088411589fd13ca119c1bc8db31a8a039401b422b810217340634221810201541498a0a842718bc497419da46615c400d8d831cd6082c0fb8e22826f039c2ba80550ac6020437e8083001e15c400d8213087e07dc09b80af0c9a06744ba89f3028a094c369817f0441084e09b89110202051484c8916833b0cbc4a84137810610ec09b815912d5039e49d808181ce020c0ce808108820afa040c0e7010210820cec0e7010201540ce897712de259c4be8c3d12e10676040894301ce0674495893d1205067620f82be81cf020402a89351286051448190a311aa3dcc74a87a881031d4c0418081065e003c00f801b002a039c7bf8b8f04b6020c2a0833308be008c43240e781ce040602a893481cf419447480e720ca017c02a83851409039e04085470106154c8328161013a040410980e6820301544a7895901662512073c05503ba24d4474874f1205027604185750662158c2df84b71d7d02060b1809d01022f9c7ed80550106150419985710662158c8908dc30c920afc4b58437083a057c2dc84dd1eb1030e293847c81032f9c2f5405580aa030c041884d1255015606181010102020c260805501ce1d244848b6510d621b47a58f370f021944689843b10be245a073c94300aa030c08080810aea15e42b18e8f1212240c5f8840b11f6379c47440558186020c19780551efe24ea02ac47700aa003c00a80c3033a0214080832f122224ec48b8145066e35040738a2b11dd0676041832f0ed5040602a88e281b70dcc69e40c388ee020402a85710ac6030c323864902020f9c409890901b624aa080c01b0202003c00a801f171e219206dc79d01b50406040825a81b7051447189030a2e12ec17a8766818715c400d81f70102096c13240978d5e1a8c6894081801e007c00d801501022e3c19088f52342240a040c00f0ae2006c04b8081015e0a3a040c0970a66172c04080830a820ccc2b8857508be030c3ae8022818714cc199809702b2005400d85cb0106150422f83310186040400a80970036007c0078b8f0ac61f8419282d502fd025e04080830ae20cc400d8563002a1934323913b012e0672040c32f010602045e18f7f246e0f9c15f906507fd020600a801f0036003c5c785750af2158c16b86ef18920204135827f10c9020637788a905ae3ffc624800f0ac61c641618321010222d40bf405582ae0152040c01b233d015604185411a4a15d400f805504d608aa02ac16100aa039416e832f01060ccc2b885630102) (ReplayFast.packedGroup 6 0x1603984470aa61f4424d8005116605140ae8fa50102034c3c5866b0d4607d42a440d3847a0c343a385e7057a0c4440c881b01963cdc74982cb0342099a040c0730fa217ac24d8499088e22cc2928fb902de1f1c0e081d501a614343ac80810ad61a8c2e140d3888e14947dc88b30fa200142f5849b0f8e425c0f9807303a2057415e878b0d460efa039c4470fa2126c2f585251f7222cc2488fa503921e2c33581f502ea01cc2ce8ed680e73e9424885250fa2111c4598005061a17ac7dc81c909361e2c33581f502ea1f1c84b81e501a601cc20641e5893609cc0bd82770f4e041c1c441759f4a124422388b301a61f442f584950a7e46543f0813b0be9034e0ba856502de15dc06380d2839314343ac83f70c7e1bf41c2817502de031c142415d800a1f4426a85531f4a28cc0ad8a190192214c17d8da0800b1f4426a8491000a28c400284911f4a2ae4580815d019b2a9c52682e114f9001600287d109aa058c5114005800a058c022c15b147d00160b181430fa2127424d8499088e22cc2928fb90aa612447d285df150a00140e4804501560332022ced503ca257c022913f0f4d079628683d9044e1e2a0e4c005088e149445987d10aa6177c542849d093612642488fa5212e03341fa83f30a1a1e2c35180a523290336056813b027a03340ba85650aee034e37e8284819b1c1c15b80f7028603240f282cb0fb23e5440390950522072403382610302034c012c0650041001622385251f7222cc0a187d10bd6154c2ef8a85056e127424d8499092a0eec29f816f0f8e425c78185ef015a04ec09e84d9038237548aa81d103a603240f28a7100ca366c6978d8d1b3236246cb8d87004200941bd816b03e2013419485830676033400244d982de050c2fa86b70d761fac0ec81c70192079426c8a708beb18fc1f78385895a0e143c386b88bdf0fcc28687a68bbf3e9455d81430aa61c7406481e50bbe363c53881ef153117ae3e884c909a2058c292844704aa17ac76a807f233d17ae0b18255088e17ac5c992230d7517ae0b18255244a345203fc1f907ea0fcc901850f00fd179e2ef8d9d1575177e17d82f91531176e0fe80228baf32b465787611955173e28485070b9e278467a40c595b629440628b0281c303b407080208bab0d9c2e9c5e3217d173e68c8d170a2503ae24a80ea882f16c420b42138e32084a2e5c5430c3a437a030c69f00c10e2e1c58ab48b8f2ad42188ab68b832ad42158ab085fb04bc212881905fa225a2dfc6731bcd16f626088fc8b73167477145b79a0231fc10b8cd88b671a746dc85508b5f178c88445a98b3a05bc09d813f1da2265c72a833107dd03460af80d08a47145c8918aa481a3058400080d10a462bca2d3c05f1495148e57781570a46309c6118b79241a2fb2291c15705ea303c02f8b7081a3039480982dd01a10d1645985231f361bb47b08f6b0ee601143ab83e1068a44322c8c0691a75163e3768f611aa22cd2247c58f15e6169c2c841ad85f606b208dc17502de039416e827c80a303dc3a484bb055e42ac2478d6900a21f2408d45a7954a169c0b08a2e8b4f2adc57f85a715fa11dc0a281a502b6292a0d2c51f05ee1d44097810903661f5c4088f370349169e0ad8a4b221626ec548459195fe2bec579815b02c2292c5ac8a2e88f32cb423c81448b1f058c579457d8a6a316a0d4cc0b0dde0cc4779411b8352046a2bdc2f51f1115e65a08c3b182a30dc4158b7c847f2ddc17a8b6883fb32f411f81ff03fa326211fccc5040a3252004c5790b4205fc004922104e609ec151811d000208fc2bd8585041638122bdc57b1ace07fc6ae457b842e082c6f9423f8af21684910827b02c600040bf800905460474377815f047e056422582e510ca0c8470a444b88962cba11fc5790b42339413d800102fe002491082a3023a08fc2bd857d041616122bec11d11b515ee2be857b042e07fc694457d8b1e085c105857c8b1f346c0ff8d5f0226351a2c2c3211af115fe69c8d35041634b22becdf5022636922bdcd2b041634c22bcc7730b3a05fc0218b93115108fe13a8277047e00fc45441cf825e073a20bc6210519003e00784168aeb003c8eb407d801e01f2193c00f064d081e007820680c3003c0304185801e0612090c00f0241021e00780868ae7003c8ee4571801e378a2b5c00f1d85158e007897a8aaf003c606454b801e22ba15dc00f057512ce0078b3a895b003c38d4483801e4072077c00f01dd11ce007878c88bf003c561445b801e195a21fc00f13a910ee00786d0886f003c22d4421801e26aa079c00f01e50f4600783d08327003c0c9440d801e451a1ffc00f25010fc600790348713003c5d44385801e17ba1bfc00f0bcd0dce00785f486bf003c823435b801e19d2199c00f0f990cc60079024865f003c81d42f3801e11ca161c00f1ebd0afe0078f22855b003c7e14295801e3e02149c00f113905c60078170851f003c75b428d801e15ea010c00f004108ae6c98fce844f3a9c0bb42218cee2ad2109c4db0e8107de66588471911075e7138da908ce386a0cec1c12441063e007891d0c8e15cc30a8de280db01b46e78d5704463762036c06d043e08746c14183952218c43178bd88293327c6508512826f060c41a813708562b4a09bc835159d040628d81bd049e120c3b340e783de0bd470840c7827a)) (q (ReplayFast.packedGroup 6 0x319a043c20b0402331201dc49f092a0e6c67c8398801721d44c0400790ea002c432800700161612003c00b000e00ec29a87750eae26042ce800904a6192201dc0070002082c325825309e207e41c18dcd0075001e19085990002082c191808709e20f14004838302fe09cc0b3800703320032043c32100160004191808704e62602043c20b13020f1413d81c1001b0ec46d38e071a66380c08f87c1001901766528ca70a25005e16a80088017002c1918eed0016358468a400b8016005c32585350c061dd42848503027a16a414340179dda002c1ea8c71002e017401f818717260a3c1298085827e185c30c80851a0234147684085881a01de0118cbd03fe336202ec00b1925005e0058c930a6a002c3ba8755044e0f5403b803f024637341a78b93015e094c2f1801702b204f4140826b01ea01746d083930391017601d81ff075a051201dc1d70289002e2cc83f70a6a1db4005816302be056409d8c7117763bb409b8637010e1a8434f803b0542125c25284f7007e01745c984b3073202142d7403b8d3e1a845dd8c71092a127c230803b03fa0e647478293007e2e4c04280d28543021c2cc83f70eda2eec04786e70525021e1fb800b064a3bb40ac813b1776166429a876d02c604dc1858087215a00fc68a4087810e18dc2cc84a509ee2e4c15084b28617021c24f846103fa120c5c982a18ba60c2a09bcc7121a219241ac813723ea43242a0803f03fa144a09bc3591b620e2407ece6500c7018c7688ccf03fe32ea031ccbd03fe3332005c3f70eda14d42cc8eef02c60c8409d800b06b215f4031803f18de0e9a031c359026e144c020c4091a01002e5dd8c71027a057c2cc8eef07ee1db431b82530d5a1abc8aa90390002002c057801717c6018a005d155027a002c020839d00c70c84129800902be058c25986ef1f662e7c13e92550e46137407e82a100c6102665e8205194903f639180fd0b8504de2a085050a0214fc09b8c7b19e605241028cba87ef166432683f716aa117430b86190c36192c2048b9304a6328c011440d997e07fc66d440988ba2e7c01143f78c2e186430d864b07ea008c24b84a7173e1d0c2fc922287eb12542508d01197a1d0c0ff82050d5a17e45c98c9487e7096c1df8dfe878f03c47f186f912c201aa1dfc24104862ada0b8caf102e1099e1338a4e876337a41058de080cb0a3c58d8064874f432485683891b62341a1c4c41f026e3abc16f438599ce06bc65640258946127c231802480cb126424e8064870716747e743598c96186450885990c910d362b08b528623149c4c28fe0861b08346c14309814a123478381f285ff38cc1e38d6e85c30b4c03440778eea01dc3b9401581f20c6478c8819103a208440288791f2a3dcc148873116ca160400a42bb89822e2c0a3406989b614d415d8f7d0abe15bc03442cf8e2a14a4269908908761d0a0aac7530a6a35b43ba41219d0e14343398aa1082a055409042cd86823dec23f86f50dca0ec414642cb8a320bfa0c6cf0d03190a5e0ad8b7e84ff1d6c2e5422b84ea08aa11ac55d1ec1089e1ea854a840707d43f041f181f20a5a0f1c173082d069e16d81a6812b00fc04a41a98dde1dcc5e583d50351023e09f808e83b70af44df41bd85f606f2019c1e3006500460ed8010824304842b941e587aa09fa0d2c0b70cc610220aec3a7059503d633885d480ef1d54241406989060cc43bb405180d201442948fb902b600142a3807702ba2b645278acb016603dc2628b01109a1b545728a9506b203d427684eb059d057603485291f72056c002854702ba290455f80b314562b220aec15d032f2bbc0a2415d82ba014403480770a523ee40028197034a0cdc5c29293153906962948fb9000a1194617815b0efa39d41868308832f14a47dc800508ca30bc0ae805100d201dc0ad877d061a290c5268337057a30120aeca2b00d103d629d870f09263efa03bc5291f72056c0b0853b000a151c5198197144a286442684d31992163c5148a1f028a0d6438780ff01ea3efa034c05102b60584002854700d228cc0cb88df02b901a6028807702c214a47dc808902b600145278a43148228dc03486e115de0d3480b814480ef0144002854700ee29a452e88eb0166299c0aec4d3065d01de07b85291f720ae403b810904960c6440e8f951e822a6a03bc2b90196206403b40cd8e3211dc16481450e7e08d43a1405183ca21343a4815b02c200140288a751486289c1c18ace80a3056c0f2884d0a523ee439380cd09a61d240b0805111a629145148477028a069454f4051943a28e447988f108ee05140288a6d19920b245298089059a05720f2c7490a523ee40ad8161000a151c0cb81e50e0611e415e8a391486290446990c3148a17240a241e5800a1d2453e81ad15ad07265718843149905d60ad8a4c819b056c0b08ac9109a0334520415d857234da066c749144a2b0407b83d714e500160ad8163019a00142488ab902ba4acc51f40cd82b612447d28175160203340ae417582ea05747d282bd0e06056c0e48dc71182293a0e4c2fb149e42a4415417582b600140ae849116060af45289271155505760b084911f4a00140b1815d146a28cc51881a314c105760b08a2281a716bc33f4081997a01ce03981ff041a334a039ccc5040633da002c15b02ba12447d2800514fa2c0452682e1154d) (ReplayFast.packedGroup 6 0x12541c68e1303aa276c18780010dfa02ba045c00300aa11742d1849f092a09ec138808b071a033c70989db000202be05187611a45028e63e82231a41022e0018073008e05bc2318087011607a403d8021013216da045c00301ba1284251807304e20a9c13d80550bf6048c7d685d7011618bc3b080a31521022e0698cd280e7015422e8003069e127c24a81c1038e07144ed83a107c20124039827b005a31e202ac05501160236001845d071e09dc2d1846104f607e409182730bf6075404381e300b202bc0468cd2815f0864069408b80aa000c023845d069e05bc13d80de80ab000c02a808b03b207e2045c003008e015422e834f02de07e413a80ae80ab015408680f4809301cc0458048821b015422e80030a1613e41388f110219048e24f845d092a000c1c681f9010e17a42ca410d80062684912800313423754040408788ba32f40408355010d037606e8cc281eb09c4001804708ba0d3c0b780df815e07e206ecce308ba0864091835519cd02be285846309f212540a0852d07c6122c0104055815e08f4001804708ba0d3c0b78463094212540fc8055010201cc069821919c6337463683e3013233c40108691021a122c2fd81c715220a2c655405580060a0406a84a103f23bdc057823d008e11741a7833502de118c24f84a3092a0d541f08087197a16542f483a1091607140108055054e3ac407a812301be03741458cdd042e31a2091cce3042e31aa07acc65042e32aa06fcecd13de009a06eca91049e05145458a8502c6227c54740d3800607e411e804708ba0d3c2d1816f08c2118c250849519ce337c040807318f20f8c04c8021021a122c2fd81c703c632b450089e8815f000c284845d093e128425184f9092a034c0fc8ef701ba0e3406781c10ef2339c66f89ed054e02bc65640dd8006034c0fc819f06da117466b8cc31982334c35e8355010e32f42ca85a50bd2334439485810bb2228c36c40d381a6338c66180030b46088c0678e1313b631aa069c50909f2189c3bc80030b46128425181f91dee02340678e130382276c153802704463402013cc7d18d231dc0138c64815f0a2c5f2408d800607e4313804708ba0d3c2d1816f08c2118c2508495010201cc63383e301323334010810d091617ec0e381e318360d9466a403185ca3382013c28b0e522f92008c4a1092a1d046768cfd19c633d46368cab07921ca40d78ba48007000c138827b04ea127c24a8031019e0e7c1e28031092a127c001827504f609c4067839f03a612843a08011011a009c111820f19da33f46718cf5197a0f2439483fb174a06bc6554027800609d413d82710062033c0138cf7015e024c1fd8cbc819f165c0f240af800609d4673827119be32b414584a109460a9c13d849f092a0e7c3a089ed1a2e074c1c28b94811b000c13d850909f21de4018802704e209d400884a1094631f46368c6918d631cc63c80930ec232f41fd82a718ca0a2c0c18bd920920f0c5f28c750e521ac463b4031804e000c018838300e631b4045cc790432319a018c4a1092a000c13a827b00621d0424f8399073e009c0438cbd04e200440be81c5015e01cc069859480e701cc4fb8cc480e7085c1118cd28063009c0438cbd0022127c24a8cf9073602340214027827a000e008849f0942128c24a80030b4209cc13b802700620e7c75c80731332022c6ea9221197a02046618cc1038e17f4003898905ca0a9c5998f1f1651024e106820b18f101ce0018031092a127c1cf80270a1613e466281d5134d00c60018273004e00c41e28cc1198a09dc2d08011093e1284251849519ca33e40e2839919520a9c60d81b519aa170c2ca8cbd05ca08cc5d94031804e000c2d08e13198a334c04082230116319a013c00304e608f401380dd197a2664039816f132205ac5c981ff19f207146458ced19ea33746428cab00620ca4067809313f206aa06ec50b09f2022c0a040d3836a170a013c9d90022127c24a839f0736009c0458049011a086463c408d8d5635c2013c00304ee128c75c8495093e0e6c1cf89d9047a00440b7808d18da026c0408007132a1aac04a80271f922c52001c0d3000626640458cbd19ae07fc67e40d39332022c65e849f092a37541cf83c51a02083469140039332022c008836d01a607dc6448ccb0ab200c4413882d0fde1f146448cbd007e02048648b931906067c06f80dd0006033c660826d1986262467c81c519a232a42d582310311034e069802b1345034e4cc808b011b07fc65e408b80224a42016cc6d0ec231f2008c50b09f2004401681408077082c63f402d80760f9c016922303aa010a02cc0eb19ee331404d8cfb0d0e28ba016c03b07ce00fc008844502de118c24f8495073e01640408099005a008202cc509094213e424a901b03a61de412f808b1a020c8c22e8d2319d2347469384ab0e521d8462740118a0e13e4008813d07f1010e6918d0104323362016cb870fc90046138827504f600ec0b78461093e12542ce83e7070600441cf837303ca186c0438cbc8023128413d827507063bdc01d83e701ca09c40218443088a0eec1b6816f08c6004402c807b078a00840468087197a45743af80af01a6332c66b8cc3198233442c5802d0d7a1ca419d88a50db1034e10b8ced19fa162c32740af8942128c1538c7d18d631a463289df18ed021e0438c6d03fe)))) (q (q (q (ReplayFast.packedGroup 6 0x10c0ab8a1f236a233425a82ef1461010e0218157119a28c2021c7270512146c3a4802502ae288446e82f70db611dc79e82d9161a051436786d70cda12d474a8faf10d61c347a587810c1a2184406824b058100ee564842715c500c60d18766805b147429385631cb63dac3bb83a50a1e1b24313814112c6029c1e9402b8dde0f5422f4025804a00b44a0802b006224cc23b81450a2e448c48040318056017c012402d80560094016805f126500b6480802d0056009422b832d0062342449c4031825e14dc28d84f50e9621ac4198b650fae3e7a016c03112822384015802511b2240408485bd0196102c016893907fe00ea018c8e1006223ca01dc90f086624b2018c031123200ac01282ed11f2130446c83a916ce0d2c64b892d1266235438c87810ca200ec932886b1d2a2d940a280ef127100ee4968025005602c47f589b5121e245421685bd120100c6015803b004a00ac25e890f24ca00b601580f7004a130446c87c910d64a1474a8551122a038c0a2402b91ce00ac0218939006225043a48025005a24640a3886b1e9643c4479403191ce00ac02189390062241c016891911ce0094195832d028e21ac0fd804f125a10ac20184050ca202c4203890117e223e2027c031120e010c49c8025028e21b479b886b03f6146c016891906560cb402780b10faa42d448a890f00aa1b247b1890080ab00941948b571ef624cc8428144809f00c4483804312720094473890117e20b8c47c4043805a2464012832b065a010c496842b009e2384260855110d607ec201865d11e5010e02188d907fd010e0168919004a236422b832b1282013c47084c100aa24cc480875103be23e4021843f1259010e215804280ab240402788e10062241c15e8c171281013e0ab88e680630564473402d91ce00b4499804f128200c4015802511e612fc46c82bd1202035c49c8535206e23e4383801504920fc44964015857a12fc00a404f91e600b449988e702b2241c0158025057a4304424402d91ce00b4018c159120d00b6473802d0062232c49c4031804a055c47084c111e62d9443b8823006223e42df892d14ee2402018c02517e22402016c8e7128200b449c802b004a2364479803111f2240423b843f028a24b45ed8e94806300941208096805b250401282fb06d223ca015c15711c10096494802b006224a4016893309a6009429488d90652050c0278939068a05844708055123211f48fb890f185e26ec22f88cb060e23b4044859080ab24a40168933009e24e40b088e1006224b448081090fbe235c46590231281013e018892d12520094483816111c2012607b81bc80870cac196865920f2100a01dc0b711e500c6016893312520094483852911b20ca4002805102c221347dc815b122a25044708919121e239c16780f7045e0b6c476402d806223840128907005a24e4494815b11ce446c480403182c224a2016c929006224a4012890700762504028892d0a7600b447c870708ae0cac07c84c7092623447b288f2807700b447c8025120e24a40b0912111c2131c36487070652115c19586f9028a1cbc45588ad05ce177426f8468805b0094483892911b200b44a0903702c2448447988e712022384364812f098e0af419c8437125900b6494802d00630584470402d925200944838051125a009c015c15b11cd009e127882a804b058c49440119346010c00883c5004e03ac2ce846108c612842518495005a37540ce8025197a00ac003816d0e8634040ac8321055209ac0188c9119d2044c63040318062112a015c02d004a00442ce819d1baa010c0b7802b04b6118422e849f09421a8c1fa85c309061bf2016c027133100ae013845d00061f1c2554027827a00441c18027197a00ec68040278382075424f84a100b21652008c01104e2117400187c7002209cc25540118022337c27c802b0a1633dc02a8cbd02820fec656804319ce117400187c71a1e0ca413d80a30b161af414591eb2482347c64385ad046e013c0c6860b03e90046015801107f6015465e40118022021c25084a300860a9c28384f908ba000c3e3802b07f2142c284804900e601ec13d828b0ef2009c1118ced18ba0f245e88bd906f2033c2e7402788ba000c3e38c73005a2f6419b8bd48023021c25084a300860a9c28384f908ba000c3e3802b07f2142424a81d304f61de467c807b0456004405182230ec2009a043c02b133101ee635822319c501ce66e822318d10126655822318c900ae09e8025197a3754021845d00061f1c02480eb00e6343c6738c8f19be345c62f8379022600ac1728b2a80e708340154049a0360a02012c03f02de0fec04c91552482157c709802480573754021845d00061f1c25084a319c600ac6768cdd19ea16844b2901b033a304c62e809b054e32ac1bc828b1639010e0e8832304a9000e001804303a201ca001c003009207e2039c1f900050126001845d069e127c24a8049008607540e983a1088a096a02ac09319ee083c63640438086000c22e83550b6d012603980550ebe1174001834f02de118424f84a1015e021c024812322ba155c02cd1eb0b850126001808b015e021c06e84a3054a0154023845d069e168c0b7846108c6125402483e301320084245807b011a17ec0f18fad00b21d846698c8f18be28040898a2e815f000c02a875f08ba168c230849f0942) (ReplayFast.packedGroup 6 0x1d240228a708153058404940a1800a02dc55880a10152022e0b08345011502de0028ab7157a10e40b08055015e204c55d815b018e28fc05b9030818f056c51f812f153102d651f8abd22162a62050c0a1157a2adc32c83fd15761d2455a85c10a36153c05a8dcb10d610040fd8f4b0f1d028655e8abb0e92056c51f81a514e1025e0b080ae81132af404480a102b62aec55a87491d2a21ac7a581071532031c538878121e2194404b8ab0818f02240508abb02b62ad474a886d15323cdc09980ed018a36bc55740c58a663f7a04bc15b156a24142ba8feb136a2ab411c8aae81132adc0ad8157012e2a62043ca99010e2aec28f8abd015e0b2451f912301122ad205bc7df11ae3cc2022cabd034a0112057c0a9015e2af455d8055157228fc4498a98815f2aec55c8abd02b6233455a40a99572027c04340a1920a3c5c170808b81260512044c4d31f45019e29a929b0c2a0afa007cab70116022455e800f150a1c1c02a82b701f21d4c29a8ab50152051428b8397155a028403580a71d2a4104436886f00ce20fc43c8f95201e3a6408c85c50d92119c3bc862717c6107c1f383cf155d028655a87530152051402a82b701f2131c06a916a801f022c0448abd0ea62ad448280a115e22a640548145015e035444586c9001e159c0fa80b6815f2a642968a7103e602ba05bca71015f07bc1f940a98a6a0f1a050cab5156e022455e819501161d4c29a816502660c046f3810b01422f3c2078d068113022c3be8087832e2af40498ab90e06015425d853b08aa02a451f8165011203dc0438aaf156e29c489a8f6509e6234446a83d709263c84558835722b6052a054c0931572056c55a8e9510d63d2c55e90a31531028e55c809f82ae058451f805f1569026e55e8ab52246055c51f40939532024c0ad8013147e2af488589bb1509024e54c8093156e232c04bcab50a2e015425d8abd0a9a3d1c4354093956a145c54c8055097624140aa8abd070e10fc542408f8d2a29c2045cab715322aec55a808b067a0512045c08d156e022c5578a99156a2aec25f8f13044211d2046cabb095e2ad2045cabb0a4218b41dd872715321d2c340808902b604cc55a85c7059621b479b87630d921b4c0a280f11d922f24229848480730e0c5c98038811328fc5598ab880df04fc76883ef00dd021e0ad80050a8e01540ee80510189020673d820d1c2901fe6808ca5043e348a03dcab905f62c02039c4fb0729014e72b82231ae500f626b873b12f20b0a01cc1f90a66050403f86af1f8900d610e8c7e80670de444487b10071007674887291d15004e0b1801d0026096a017c05505720abc52a401d8a5200d400e8033006a00743f08211013226f486f401d89a600bc38a801d04ee1d0a00ec02f0b420074239873700a6134c2aa80350026150c37986e300e60a341bf8f290b6216d4625846d0a1a1f1c03d803d083a113491183f880f700bc00e85a10dc600d4029807306fe48844ba40738a86159c3ad827f0ae2143c0f1802312e9014e01a802f08c2014c039859303c60202039c02f0e2a134c3a1827700a600d4019c7e100664554108405984b2015201fc05501ee03e451d403589a61c5471a802f00261bbc0c7402fa3960b6c01740338c4218543f0402f805e00cc36e8073005e00cc36e80130eb600d426984fd0eb61444284802f0066472c36e9121003a004c2a18787063e01ec01f805880f7150c7bb40738026437c7698ee50152157c101405984060c0c2cb8298807f150c0a782031896165c2b8403592fe3b940548202805f472c36e8013005d00ce8e586dd003a004c2f885fd08e60c7400986dd0be2179400e8571006a134c8908eab1b7600cc4ba40359d7a3a9c04f83b68067004c36e801d084217f48e585f108e60c7c12e85e50ae2134c8908eab1b76150c3f587e1006a00fc0018033087a023a00ec163120a134c00988cb003a3aac0b9816f1b7605dc09e8b23055605840ad87e1047a01cc5178973141a01644db407389a6004c465801d1d5605cc0b78dbb02ee04f459182c902c2056c49b807311fd00760ad801c80b30bdc568401d82c61dc4482893708ee058402a814511ca016447f40138e2a134c2a981610a52056c58f8fb900f6004c2b6801d06d6021c35486b121be1e448728ff90536043a043c17302de007400987150fc2031c65b8b231ff20b24087407b89a6058c58f815b00f610ec36e86f1060612b203dc2c905e501ce17b805508ee051402c8a3b055e3f4c726881b103a0b6c79b8f95146e045c0f88a431d56290202cc109053e49e202ac04f1466000417c8a20809f013c5118a1d048200c451a88df07fe06ec17a8a20809f00c451a8be71432288450e81ef0ea6237c29a91211b8630742cc86e7000e18ec156878b096e0d6c4298d908063013c50c88df00aa017c5188031046a051428b9294806300c45118055009e286402f82d7146101560188435144500c60278a19144200c45168051145e093c2bd403180622882027ca21009e00c40ac8a2280630bd402a81450a2e12d4018405580aa11dc518405585ea0d4450e404f82b628b2021c043009e0bec02a851b00b2448c79f86c91f7a05147a78a8280b328ec8da88cd096a0bbc526405580aa0b4c26d82d9020a039423b8aeb028a0bec0cd80d880ab233428d8a4d22462a9a027c4130087)) (q (ReplayFast.packedGroup 6 0x18600e8041000e027416a80a9064a02842ce816f1dda0f7409d813d19460214770806110fe01da054c0a90a86027416a801d008216740b780070a660c9468080a10276018472a40a9813a0b5400e80071a0a340405083ed07ba0f9c09e80231e0621fa050c87510c9027600e8041000e2e4c1c1852d023a2192030c54307ce0f7431c80610d723a3c3c3818a808302740208d14813b00747768b4b0083007443a8b9f003a001c04e804113020fb41ee83e706420c8c09e8f03004602a459180a1050502a61f383ed173e04f4781908f050d007605583210152489400e40ab803a4894132401d811a31bc053806d03da0044055817d03a607540bd8001003a0c22055c0a7095201b200ec471003902a60408000814f02bc6b1409f8a62307404ec0290012074c0e081d506423854000820b041a0eec69f8e791bda39ec6bc83e707da0e7404f8e750e5607bc54d40918e52389a014c5490122260409e827d050e04ec05680ab00a62e7c31d83dd0eda0fbc0a981fd064200a2048c05306463452038c3b31f390056383801480a7014c12d8d1480a719042a4404d8ea60242014c6c304d61bdc1378170803b00741fd80b4803b0c8c029801d0796088c0548d44803b027405382231a8a3a0c7458df1003a00a41bc804d04f601c46d987ab023e09cc72440a79af6360c6bf8d2d1ab216241bc8029009a16ac71d409d813a088c2c2409d9a8a0074089827b1b65016e70f820b1afd00b671f81ff1c3900660b1816100aa056c29480050a8e3ee401680c900320584066805b000a004c2a985291f72056c06e8145013a1b4c41c8547069a39bc74282f701c62daa04ec26701b5016e00980c9003214a47dc815b000a029c26488b31eea016c04e86a1166a12b44a3875920ee44fa06fca3d039628ea066c01302b6037a064c15b000a151c066801301920772071c0e31539032606680130032058402a815b000a032456b8ad91486446c54e40c9819a032400c815b01d6293c17b8a3c81d705842948fb90a8e00140ad80cd0aa6004c071c0b301b903362948fb902c201540ad80050a8e00b60228051159a2b6c52880f7085200b442684d3028a2b9c19b822f14d6033416d8a97053a0abc728402d8a8e00140ad804500a211dc21440198a523ee40b0805502b6001400c877325361b240228051159a2b6c5288aab021204bc3eb85dd12c605142c7805b160617b415140198a523ee40b0805502b6001431b863d003201140288acd15b6294449f80f701c611042e4884d0ac605145818f6b0a3a0cdc15e86c90f960354016845a81c7056c0288a5101ee14a47dc8acd000a2b6c2a38ae715de051419b822f14d628ac214401982b60acc0ad86a30032027421b40c98aa6004c0ad80e3019207246d040e39b86056c0028e6b01c6293c3198a4281c7056c2a980050a8e02cc06488c91b41037e00281ea81bb072402a8ac915ae29340ae8ae281b7015456c8a4f15ca057456540d98a4e4a6a069c15b149d033e02a80cf0086055c52740cf82ae2942063c1ef048637dc43a8e2e812b3dc40a2406f83521bbc09340199dda190403185350ea60acc3ba86a30cde116c33987530a8600640b783b90bb5018e031863b000e186c31b8535027631ec768806f04b607f2037c49f0c2a025400183b480c718ec30c86150c3618dc30b85670a6a018c29f80cf00de04ec2d4800300222ec407e409182760c42037c06f0a6a185c30a861900c6033c31d863718062ec2037c5350276186430d8617029226a464e8ed080c7186430a806321ea18ec003861b0c2e14d45ad909d06aa04ec0378985093e000c0fe83990736078490d40638c76001c30c86370c2e2d6c16f8091018e18ec31b800716b60b7c29a813b0c363b440088062818f18ec31b861b05be031a067c419082a04ec20840c79bae39941028e1c813301b42a480991d76029403f8c9b004502de27f850b061102be05780b59c46088c6b240af84160c32019c2fb020100766a28e831d16360c6f8801d006502a60df8e8a801b35e4105800c814f1abc459408d811a0bfa050c63f0959027e04f8d431ce20de473b409f813e34ec1bd8e72813f0dd406d409b8fc2489410840338b0600ca04bc2d30425023e222808e81271904003408f89960b341a085e10e990236046821b042e39aa046cd83043235da045cafb02c605642d38af280670de42d580330bb1022616e8aeb19f20a1a02cca9905f22ad40448ab908ee051425a8045150a24145b2886b019601641998157156e28fc134833e80b32ad40448ab915322a1402a80f908ee051425a8b6510de3e54022874b058e1b240468a5900b23d045568b57011502364f5808b867e2ada044cab50a361d7c29b8a85011a12fc54c8f8b058e21ac436886f0d921b4c41f88791f2a05142978fbd08f63b240358055066a2ab4053900f212a0dc41bd84e919de0f341f18aae810f18541564045808a051423b8ab9013e02ba022c045156a12d428b8abd010e2a1482f8a3f02ae011455a84b5157a021c54280af012646d455d4087808a021c057808902c9021e0228ab50a2e026c54c4045812e0114426808701162aea043c087150a056c05a40878152051404b8045109a2adc0508aaf0c5a148455e874902b628fc0b080870d921d8c04788bc815311dc04b404595620bbc55e80a91576) (ReplayFast.packedGroup 6 0x20c03f809d009e018203ac075162d022e04580751449022e04e80830e960bdc016801d00fe056c562851b09822fc43b381e701ae091436482bd01160c9c564408b803a29544f58bd281070274016801d159614d41ff8c1d01ce263203fc04f148101d600e804f005a02740b08067158a055c5b48b7f097e01fc5c082f700ea2dec1a48fbc80ff001c027815716d2027401682b323d6039c5ae4075805a0584562801d00ce013c0ab8b7f097e2da404e82f706ed007600e8ac6809f007456380070032050c027816480cf046c199404f9536027400c8ac505fa017c027802d06662ee2027c11b13c5007603a80a9005a013c465809d003a019c157805480cf0154027809d005a004c562824f00ce0274260831b10423dcc5b28aca809f020c04e815b158a0074127804f17f60054595404f810601fc057808b013a00740278acb15920ac43838768809f022c041801d02ae027402780151591022e01688cb15960274041801d17e2055c512408380ea290200ec01d150d01d600e8a87013a01d41b78ac9005a020c4658aca8107027403a8cb1153501d60168ac50026058404e80ff028601541578a730dd609240e188191582201405d8ac9004a02cc03a8abf009a2b2a03fc15b1589007600e802d805a2b3200ec09d003a022c03f82b5158a0584041911b1449020e045801d00fe0ad45628161165601fc041808a80ff29040ad807e8117022c05a807f148102d600982968117027400e80b502c2004c5a18bfb011615a2057c0af013902d604e8ac500660072050c4c3025e0bdc3a5855b04a2102c7bc80cb101e03ec79a408b84922ee200ecacb003a232c564401d959602d403f8a4101420072041c08b176d007656580b500fe007404140b5a06e29040098ac9013e0286539808b813a09243a78a9a803b2b2c00e8ac900fe022a041cac51612017c5a288cb16850076169801c80ff055c0998ac5144a130403f8e95028e4764838814515962afc215875307462b0203fc09d14e609240ab8a2510ee208c54d8a7706322b2c15e8b73159101be07f81bc80a3093c04140318a6a28ac91b83bd172601ba016c0a1013a01fc0288ac5098200c423b802d121a2a6c0a2890b004a1d4474a851710d621b41c3880f1e963cdc5438d4d0efe10fc386870915960bdc762866d0b0e183453987a51f3208a4401813104c60baa057c24914e501fe04e807f00590286016809d00fe00c404e8051158a11dc05780a11656483459e40a1815e0274028803108ee2b1426d811b065e0282057c093148102a60ab8a40813f058402a409b863235ac4a4406985f63832016c09d005a0bd454d402d80d20274016815b158a055c018809b135a2cac2608bb7013e1d9c5fc85171e2e2fd204dc09d005a056c5628751062e20644078f4b0efe12043b384e7041207bc5394069813a00b40ad8ac500d22c345654069813a019e03382fb17f9019e04e82f7159500b60188477013a019c0b08ac5013600b408880690143010c5fe920d186501a60a280310efa046c155806901a20584562920d0d9a196c5db409b80ce05845628b6901422dec74a809b10d62df47a58dd316b9028623b8030813702740b08ac50062046c25a851718620e1c5c082e116c1019e018809d00ce0144562809b0af60d8c01682fb055606a45fe409b800e02740338051158a00c44b4823f16122da42608c310ece2e0428b8f1716f5019e0038031013a05940338bf916d22cac07b8f97037a2f144dd8bfc80cf02742bd809d05ea1d440338b7c80630274564809b02c202a40188007013a2b2404d80510efa05840ad807f014215e2054c007013a2b2404d80510efa05840ad807f0af202bc05480a1973a0282057c09d105629845a240ab8c821812054c09d16122dfc0b0809a814302745ae882b1771027e7828e01049212042728766813b001c556404d875e10e48fb88b3009a1264112401f8dde0b6c00f409b958a026c02f8a408137055c54d8a250ea24042049c15700a9022e520805f1589021617b811704920f0203fc24f158d01de003825a80cf38045ae406182ae018454d8ac500aa12fc15e80d680c3056c520405381fe13041578b9a80832d5c337866b058500e60038256805b0d7418c402b800e05bc0b98052803b3d143a985350eea438426d84e300cd005e2958856802335f404d400d814a01b403f915507ca3b7a004c52523ee10e41d784c92171001e0b1800d003a010400b800102be0044637859d02de001c299805500560024554802d04a639542dc8afd14fe04cc52783a9160a0c842b9402d800e2e4c1c181f902b20534527841f0b790026020801d002e057c02a8001001a00ac2608323002231bc11e859d000e189c17c802d17260e0c0fc803902b205341908aa5147a107c004805f0b6609cc8268aa6805b001c29982531caa04a40998f57147900ae55182f915ed003600b801d013e001a004c041003a005c1e2815f00aa0004003800d17260e0c004803922ba236c2bf820b1a96044c6b9400d802e010400e83c500020044637859d000e14cc12981c110ea027c72a813b0272003200bc04100c2005c004802b003a024c045801d00ee3bb40308aef0082005c000800707ce00b4651813d07ba0fb40af8055028a02140ff869311b633e470f4085827a33641d6876d004501de43288750039))) (q (q (ReplayFast.packedGroup 6 0x8a040ca6314ae29ac9068a3680fb3c74374831480ef056c0b0803b028a015402382bd0032020202bc4c900921d7c29480190a7e18bc17d8e6b039a04cc51e8a3900ee031a024c16100920152011c023010e056c0b08055003200ec02b8034804700ec0b080550032005c004815b0046015e5278aa90c561d3a011c0090076005c0ad802302c2015415e801900ae1c8403e81450092020651e8f2b05ee0f0483e407d8076058402a82bd0032012451e8a391e560bdc042831314862074103887917fe491c39640578046058401f81bd0a52058402a803f00ae051426480de80af0af40de80828047058402a801914964aec57e400982b6151c0468eab02c2015402380f7000a0064006853f003a0194243800b075e015c8fb8787092a12640118ebf24ea0022026c16100aa14a426888b7196a0ba200bc04d0032003400b82430009013600b8019049e029453d4017a24203642cc86270d92056c0b08055003200ec040865100fa0034023800501ee019404a800b01860d6c026801d0dca016c2e68145085e005c4b14095825e00640068487216e0074755805a81031d4c040407d803201f40ad8a4b02c2015401d82bd154a0bd4568407d82c2015401d82bd098e14a406c862722421b2422c83190dfe207440f8fb110f2226c328872d0d32173420f8be9003900ee038893100760064051816100aa025458180a1154e01f41808a4d14fa03dc79a87db0196212c40c8a77160244843a98af10dee4adc1ad8ae3090e452400e8eab15ad01f65538095160600ec0b08055003224c4038815b010e2934580807d0ad10286549803b02c2015403882af0032028c1278aa705ea2b440ba4095807600640518071049e056c526857b154d023e0a3887710463da201dcaa7011e01c401d8b0115ea051c43b8823084a29f2047c03b16022bd4038805502ae29341788aa6807701c40748af500e202a402a84c10142025457d89310ece0c5c28b85191042051456b8f73011e000c7bf803b20e102a655380b515ea01c417e8a7c814301c417a8aa6812b1a0405080a900e2093c05080550d02025455382f50366293418080771c5902be28a8e95003a3b9c0a240a195ea028443b882300e2492455340a18a2a3a5405740999962028204acb0315ea01c404c805500862c0404a8af51606026402a8afb02ae2934366865b14f902d60ab8a4c815f051400e82cb1e5e2b5a04cc11101322bec57a8b03016202bc571811101521304498810714fa0ea45268133017e03042ba80e1018a2b5c2668aa6815f10ac0bc80ae8137196c04d40a980aa2a4c57a8afb154e01c415784c101ae2c0457781451d2a21dc4118fa914f9026602a8afb15ea02a443b8823013201c403e83188153130428a907123b200742158ad71d622b8a04cc05515ea026405480af90d641c2054c07100aa0abc5498afb1e9601cc1718b03036e2a9a04ccaf515f610ac218809908662b8c758801c8133010415e8ad68083026402d403d8bee2d5c38a84d71e760104378803d0ace15c2053c2fb1e71021e06c91210b323ed404390628147151c247801315f5001e00380a2814b001c1df4045800e0112007c007001d01660038058813b001c1c54099800e171a048c007049901ae003806a811b001c0ee408b800e0492040c007128d01f600386be80f7001c4824073800e0592038c007157101b60038a8480cb001c54c405d800e2ad202dc007155d011e0038a3e806b001c55d4011800e2962006c007156d002e0038ab0800b001c5384003800a18e41f6800303ea2192002c003001a0232001c003027600140018505016e029a002c0110006144428785050a1613fc00283ed07c2166c31c86ad0d4600d40fc80470382384c005807102660192005c007008e07e428885050a1613fc038813502660a3c1a183530016059201ac1f5130100460b78173002205bc04c401187da2602006c13b0005002e081807c800700340058011000e000c5ad8ed88023003400580810069002e0068081001600341f4859b07c20044040805d0f8e47c42fd805b0d7247ac432405b8c7205bc0c285fb06da19040e08e130d4601b42ab88750afe01ec360805b00e501ee6bb8deb1cce2a340d84073800e01ea02dc3950726082c039809100b501b66a78ef080bb0204078913e801b003402e808107be000c0038b5b0612029a02ec007010202e40068b5b000614cc5ee80a6801b02040bb80a5123602040bb8c63001900d664083d900da0fa476c805d006a3402008c00704aa07e4008408181160fb41f183eb013a05bc2d181f9244a0204198829504ca07446ea85030a121acc30e80a881030f8c1f6808b013a02040578c110b7619bc1f185a31c261a9c29c81b8815f02740fc85e307c60fb43594081a44a0fb4132809d03f2168c04585030a120fb41f183eb03a2375404087730d661874057866f037102be0b78295015304f443f4081813a07e40e880bd01160fb413d86c104e611bc2e8924d000e07040e88bc7060a397c0038305010102761f6809881170fb404580990007117400187c68117001c1ed83eb16b6144a041ca3b097228f203fcf13003901d6574841a80c3189c3bc404f9e4e3b04314402d86020b241af401d9536020c3a5809d05ee01fc0ad8ac5011601d42608bf103ce1b24027801d005a2ee41938bb4809f) (ReplayFast.packedGroup 6 0x14157801500221d2438782fb1e8500460028023055e00540018a51001a044401f80110d920082008c0230222000c008924500e5008e02a802d02c2003400184cf00aa00b40068005000600540218a9714a22aac1b78f0f0076008c0a2402d805a00cc01d402d805a058400680050006005415a8a3b010a05a2019c02d08ee05140338e9510ee208c002801509de00340018a4b15223c3c552402d80060584524800d151e00cc01d8067005a2bca019c00302c229240068a8f01fe001400a82b1010a008617d807c8023001400a82fb0021006e15784bb0a7a44e474a805306960aec00d812d10d6202406580bb009500460a2800d000a00540088021005a2a0c88d80990076004c547402d802a01bc002402181ee044400a851f000a000c01087050da600ec0098072804304440068005057a0abc017803b13d62a42008c145022200340028003002200841578a91003201ca010c00d000a3d5418a848f1032006454790ab15f1004607b8020801b001400680110026006439380a3000600540168a5100d228e2016c00d0022027c07b80190e4e028c010c005037a0052008c00d000601cc07280210022001400a800d08ee051474a886d1e6e0444021811b00061b247628a3d15560ccc0198aa4804300540068477028a147c001807301ca0414575811b05a600145248aa305ee04bc00886c91d8a32e473e88bd04c22264116827d15f207141998246802304140448096801b003402a81610022000c002801514922a8c097812b14f1004601d8003001a01540b08085000a005402f851b097e2d944368f371ec628f2006c0030222002e0398009803200ec00282bd002a000c0048aa524f2292a004c04900ae01da002c0050076000c023800900be0172004c065002a0be400c8015001a18bc735891d000a01ec022800900421c8401d800b00220074103814511421b4c72e401186da0042010c0050076000c0238045002a01b4010801900120034317806505f20134735801d123a004694585cd1cb100160328011001a0114009801500ba146c0018047102a0012008c0450026000c03d833300e5002e001804700f6011400a805b0022107c01680710026017402084230242002a016c05b008a02cc2a3842300820274005805906c2216403285070756102c02a401180b6000c0238011007602cc01d800300be011a008c01500b61484022801300ba00440368477028a01940168a09010500b60018047008a0194009805d111a0152008c045002600b2001c00302b60044016c2890043016400a400382b600540088021005a000c551821505ee03540728beb00a9000e0ad8aa30126056c17b828902220abc07c80350076131c3839007028a14bc7e9804f03b6072c40c86c9099620142c6801d052217341308af3050a000c5b1403582b60bdc4938477028a147c01a8e4d05b600f459b403585ee2bcc08a8f14805b055c008801500aa0abc0a3887710462fc40538a6e8043024c00a82fb002200546d1802102b62be2010c011011e0052008c15b002200545478021150611dc0a2815700aa00b4548806d09760bdc16386c91d2a21dc41189eb14da39fc52a402d80da0bdc74a88771046394c5364021802201b400a803b0042056c5478f8b10ee208c0ab8055057a0c52010c011007201b2008c15700aa056c0858545002a00d428d84c100fe011403d830105c61c845b2886d020e0194016803b011a14bc078806b119e0d1c00e838100220b143ff8021047202b402d408d802a1d2c79b814505f20682016c07f008a019401a801500f611dc016814501070cf4006407f800200e617d8014806b056c551815b14f2017400a874b05ee00d401c82e315f23804579807f1b8a1944331837c80ff29e4120805c8073056c02e801505ee054201ac15b00ba005453c874b035a2b4a00ac015160a00e401d803514fe020c57e801915ee430403f82bd21520c6203fcaf700fe050c00a80cf0069020e03f8039007600545828035173a024a03fc03900760054582803514fe01fc2a3801902c2123c5ce805480ff293c01c8451007500e653f8015160a2aa401c8afd1ba623547b98f2108ee051474a8af702c2015408480d2807311dc0a2801915ee00d45548e9510ee208c2128a7e80471bcc7de4015802a015403f8039152a008c57b815708ee293c0a28f0f155101fe041803a802b00e454a8035002a21dc41190a91ecd00560118af7098200d453f8039152a24dc74a90710a9a051420f851915b201fc572808d1e2600741208515002a2bf4090803a811b008c57b8e95042901fe0118af70982153428c8ad91d2a0514838842701e201fa01cc039149e00d453f802315ee0bf455440238026008a01cc03502ae0c0402a80390076023415e82c515520bd47254039926e00b457e830102b62bdc17180b102ae015408587210a8600d453f862b00720b443ff8d0b0322060404a8ae5017e0284057851506c20072050c93710d61fd411d86510f2603840d38294812b10ac32e90710ff208ea01cc035126e00b4315815700aa29a401c82b906020b24714408d94d229fc393802315ee12c4393802315ee1c842a1803502ae01542cf84c7126e2074410894d1ee6007474a854d20e2051428c841f01e62b62041c16102ae020a042c6c900e63ef40a286d3010711445274023926e)) (q (ReplayFast.packedGroup 5 0x11dc0a28e9500f221da008c003001600ec377800d05b60f5423b8145145600240028aa3154a12d428b8e9510d621bc41b8011147a417c366884110aa006432880b1153e1c6477c8075003a12641ab83670be63a0419885c503260e4454e40118012002c01d8477028a00145518045001a3a54438889b10d63d2c0018a2b154a1bbc29a815700aa00445418ef914de0074124865b08661e0434c874700c1004625a805080170054008800b00aa006e0ab844e80170114008800b028a3a5443b8823002a0af44248a6e802b0044004804500061d4485188d51ee60bd461680551ee21122008c009000a011455187510022404402a4011800a0024551804500063dc40a2815708d6292485188d710460bd4924857b039e02ac00a400d80220032009d09d00390046008803b00260024002804502ae015400d90a31b6a23547b98e950f29006e022801302ae01540028aa314ae3a5443b88231c4a29ba009c011007600140098a3d00be2a8a009c009002200ec00280452146235c4118013028a138404040138012004401d90a311ae208c381804500260154244927b1c4a28e2009cf710005004600480050022004c23b81450032006c51e91531545006e8858cb314910066004800514762a0c9068a8e802700440048005008a004c5478aa3006e298a009c011008a000c0ab802f08ee051474a887710460c6411e80310121004600880130032041404b80e5011100660028072802b00240028af30a46292a009c003059206a423b8145000a01140ab805500262bcc53d8a651d2a3d4c7124013808a12ec00480050026005453c8a531d1a3a5200ac0451ba6235446b8f7310463a547128a628027011400480051546295c53782510572026a008c6ef00050026004800d828a002e5778002801301140028aab15f23a5443b8823150100160228547003205842478055000a00245558109019620649244009800a058402a85470032123c02280090016009c01d400b9376000a004c16100aa001407b80450a8e00642478003001200ec005910b11ee007c0178a5504a249ba005c0450a8e0064247816100aa0014004803b00062a0c47f8f9704a2007c52b400981ee2e74829877b150500160b080550a8e00642478045000a056c51e800914760abc4314009800600244dd803a8013056c002816100aa151c00c848f1e4a0112002c15b14a1000e0068003001228ec0118005002a2a0c88d81090076032c40c886b028e2a3c00c8013091e29dc536400980460444001800b001200440118005055e0054012801324f22a8c00d82ee8013004401180050006005451e8bf11492004c00440118046) (q (ReplayFast.packedGroup 3 0x3c004803b000a000c2a3815b001a239401580b31225003e0018535000a4a6c3a987750b320444004803b001e0af40088e4d04ee09e404583d100c63bb401486488023044400782f50015003e0018005001200ec03d83ff001d002e00180050016232c01d400b91fe00140018727001a2a8c1ff8aa500163a5428a80130289002e43b8823000a000c47f83ff154a01940058055057a1bac537400d802e021a005c0090076058400d8aa28013000c4658005801600ec0068009000a01140018a2b00221d4400a8af305ea380453c40158006002c01d800d0022011423b81451d2a21dc4118a2b002a109453d40158076) (ReplayFast.packedGroup 0 0xc02a8009000e002c17a80008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30064 : (runProg 6 (evenMask 217) (s30064,get4 s30064 0) p30064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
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
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h31 h64 h72 h78 h80 h87 h90 h93 h94 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3560,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1098 22),Z4692,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2009,(R Z5737 u93 93),Z2009,Z2009⟩,⟨Z2676,(R Z7579 u94 94),Z2676,Z2676⟩⟩,⟨⟨Z187,Z3774,Z187,Z187⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (R Z4825 u8 8) u72 72) u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2840,(R (R Z7826 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4007 u8 8) u72 72) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1617,(R (R Z4901 u8 8) u72 72),Z1617,Z1617⟩,⟨(R u109 Z2319 109),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u43 Z3002 43)⟩,⟨⟨Z936,(R Z4272 u93 93),Z936,Z936⟩,⟨Z1861,Z5283,Z1861,Z1861⟩,⟨(R u49 Z2524 49),Z7032,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1114 22),(R (R (R Z4740 u8 8) u72 72) u93 93),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2050,Z5767,Z2050,Z2050⟩,⟨(R u113 Z2720 113),Z7628,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1400,(R (R (R Z4853 u8 8) u72 72) u93 93),Z1400,Z1400⟩,⟨(R u107 Z2233 107),Z6328,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2869⟩,⟨⟨(R u80 Z602 80),(R (R Z4027 u8 8) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u80 Z1659 80),Z4997,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 Z2337 45),Z6694,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u107 Z3044 107)⟩,⟨⟨Z991,Z4492,Z991,Z991⟩,⟨Z1888,Z5379,Z1888,Z1888⟩,⟨(R u113 Z2557 113),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1203 22),(R (R Z4775 u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2083,Z5829,Z2083,Z2083⟩,⟨Z2774,(R (R Z7681 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨Z344,Z3875,Z344,Z344⟩,⟨(R Z1437 u26 26),(R (R Z4869 u8 8) u72 72),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2249 43),Z6450,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R (R Z4047 u8 8) u72 72),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1768,Z5025,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6868 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3102⟩,⟨⟨Z1016,Z4556,Z1016,Z1016⟩,⟨Z1949,(R Z5578 u87 87),Z1949,Z1949⟩,⟨(R u113 Z2617 113),(R Z7425 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R (R Z4793 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6026 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2802,(R Z7776 u94 94),Z2802,Z2802⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z3975 u8 8) u72 72),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1459,(R (R Z4885 u8 8) u72 72),Z1459,Z1459⟩,⟨(R u45 Z2298 45),(R (R Z6530 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z2973⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4206,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u107 Z1815 107),Z5249,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2508 113),(R Z6962 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3176⟩,⟨⟨Z1034,Z4608,Z1034,Z1034⟩,⟨Z1981,Z5699,Z1981,Z1981⟩,⟨Z2660,(R Z7493 u31 31),Z2660,Z2660⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1102 22),Z4708,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2021,(R Z5744 u93 93),Z2021,Z2021⟩,⟨Z2680,Z7592,Z2680,Z2680⟩⟩,⟨⟨(R Z192 u72 72),Z3799,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1360,(R (R Z4841 u8 8) u72 72),Z1360,Z1360⟩,⟨(R u43 Z2218 43),Z6186,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2846,(R (R Z7842 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4012 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1622 u87 87) u93 93),Z4928,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2323 109),(R Z6612 u31 31),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u43 Z3011 43)⟩,⟨⟨Z959,(R Z4376 u87 87),Z959,Z959⟩,⟨Z1873,Z5309,Z1873,Z1873⟩,⟨(R u49 Z2528 49),Z7085,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1152,(R (R Z4744 u8 8) u72 72),Z1152,Z1152⟩,⟨Z2055,Z5788,Z2055,Z2055⟩,⟨Z2736,(R Z7644 u31 31),Z2736,Z2736⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3854,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1411,(R (R (R Z4857 u8 8) u72 72) u93 93),Z1411,Z1411⟩,⟨(R u107 Z2237 107),Z6354,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2876⟩,⟨⟨Z618,(R (R Z4031 u8 8) u72 72),Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5002 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6718,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3067⟩,⟨⟨Z995,(R Z4514 u93 93),Z995,Z995⟩,⟨(R u45 Z1898 45),Z5406,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2578 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3339⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨Z1210,(R (R Z4779 u8 8) u72 72),Z1210,Z1210⟩,⟨Z2092,Z5852,Z2092,Z2092⟩,⟨(R Z2783 u86 86),(R (R Z7729 u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3879,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1443 90),(R (R Z4873 u8 8) u72 72),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2269 107),(R Z6464 u31 31),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2946⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4076,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1774,Z5042,Z1774,Z1774⟩,⟨(R Z2456 u64 64),Z6905,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u45 Z3108 45)⟩,⟨⟨Z1020,Z4570,Z1020,Z1020⟩,⟨Z1962,(R Z5658 u93 93),Z1962,Z1962⟩,⟨Z2639,(R Z7435 u94 94),Z2639,Z2639⟩,Z3432⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R u90 Z1284 90),(R (R Z4797 u8 8) u72 72),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2176,Z6058,Z2176,Z2176⟩,⟨Z2810,(R Z7792 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z3984 u8 8) u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1473,(R (R Z4889 u8 8) u72 72),Z1473,Z1473⟩,⟨(R u45 Z2306 45),(R (R Z6566 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4218,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5259 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),Z6972,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1040,Z4620,Z1040,Z1040⟩,⟨Z1986,(R Z5709 u93 93),Z1986,Z1986⟩,⟨Z2664,(R (R Z7531 u31 31) u94 94),Z2664,Z2664⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1106 22),Z4720,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2035,(R Z5748 u93 93),Z2035,Z2035⟩,⟨(R u49 Z2694 49),(R (R (R Z7604 u64 64) u94 94) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3816,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1383 u31 31),(R (R Z4845 u8 8) u72 72),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u43 Z2224 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2856,(R (R Z7851 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z565,(R (R Z4016 u8 8) u72 72),Z565,Z565⟩,⟨(R (R Z1646 u16 16) u31 31),Z4949,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u109 Z2327 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u43 Z3019 43)⟩,⟨⟨Z971,(R Z4392 u87 87),Z971,Z971⟩,⟨Z1880,Z5353,Z1880,Z1880⟩,⟨(R u113 Z2549 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R (R Z4748 u8 8) u72 72),Z1160,Z1160⟩,⟨Z2063,Z5803,Z2063,Z2063⟩,⟨(R u22 Z2750 22),(R Z7657 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1420,(R (R Z4861 u8 8) u72 72),Z1420,Z1420⟩,⟨(R u107 Z2241 107),Z6402,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2885⟩,⟨⟨(R u45 Z637 45),(R (R Z4038 u8 8) u72 72),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5008 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2363 109),Z6806,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3077 u64 64)⟩,⟨⟨Z999,(R Z4524 u93 93),Z999,Z999⟩,⟨(R u109 Z1924 109),Z5413,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1219,(R (R Z4783 u8 8) u72 72),Z1219,Z1219⟩,⟨(R Z2100 u72 72),Z5864,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2787,(R (R Z7753 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1448,(R (R Z4877 u8 8) u72 72),Z1448,Z1448⟩,⟨(R u107 Z2273 107),Z6474,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2957⟩,⟨⟨(R u80 Z758 80),Z4100,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1780,Z5048,Z1780,Z1780⟩,⟨(R (R Z2460 u16 16) u64 64),Z6935,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u45 Z3121 45)⟩,⟨⟨Z1026,Z4584,Z1026,Z1026⟩,⟨Z1967,Z5672,Z1967,Z1967⟩,⟨Z2648,(R Z7463 u31 31),Z2648,Z2648⟩,Z3437⟩⟩,⟨⟨⟨Z165,Z3761,Z165,Z165⟩,⟨(R u90 Z1341 90),(R (R (R Z4816 u8 8) u72 72) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2201,(R Z6072 u31 31),Z2201,Z2201⟩,⟨Z2819,(R Z7797 u31 31),Z2819,Z2819⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z3993 u8 8) u72 72) u87 87),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R Z1490 u31 31),(R (R Z4893 u8 8) u72 72),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 Z2310 45),(R Z6578 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4236,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1847,(R Z5264 u93 93),Z1847,Z1847⟩,⟨(R u113 Z2516 113),(R Z6983 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u22 Z1045 22),Z4636,(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z1990,(R Z5715 u93 93),Z1990,Z1990⟩,⟨Z2668,(R (R Z7563 u64 64) u128 128),Z2668,Z2668⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1110 22),(R (R Z4734 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2046,Z5760,Z2046,Z2046⟩,⟨(R u113 Z2713 113),Z7615,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3825,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,(R (R (R Z4849 u8 8) u72 72) u93 93),Z1392,Z1392⟩,⟨(R u107 Z2228 107),(R Z6314 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R Z4023 u8 8) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R Z4977 u87 87),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2331 45),Z6676,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z985 u87 87),(R Z4412 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1884,(R Z5367 u93 93),Z1884,Z1884⟩,⟨(R u113 Z2553 113),Z7131,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1172 u31 31),(R (R (R Z4770 u8 8) u72 72) u87 87),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2077,Z5812,Z2077,Z2077⟩,⟨Z2763,(R (R (R Z7666 u31 31) u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z321 u8 8),Z3866,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1430,(R (R Z4865 u8 8) u72 72),Z1430,Z1430⟩,⟨(R u43 Z2245 43),Z6426,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4043 u8 8) u72 72),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1749,Z5015,Z1749,Z1749⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6855 u64 64) u94 94) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3098⟩,⟨⟨Z1005,(R Z4540 u93 93),Z1005,Z1005⟩,⟨Z1939,(R Z5556 u87 87),Z1939,Z1939⟩,⟨(R u113 Z2612 113),Z7412,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z4789 u8 8) u72 72),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5871,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2795,(R (R Z7771 u31 31) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z474,(R (R Z3895 u8 8) u72 72),Z474,Z474⟩,⟨(R u90 Z1453 90),(R (R Z4881 u8 8) u72 72),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u107 Z2277 107),(R (R Z6490 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4112,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u43 Z1789 43),Z5056,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2496 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1030,Z4592,Z1030,Z1030⟩,⟨Z1975,Z5685,Z1975,Z1975⟩,⟨Z2652,(R (R Z7485 u64 64) u128 128),Z2652,Z2652⟩,Z3463⟩⟩,⟨⟨⟨Z176,Z3765,Z176,Z176⟩,⟨(R u90 Z1349 90),(R (R (R Z4821 u8 8) u72 72) u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2205,Z6086,Z2205,Z2205⟩,⟨Z2834,(R (R (R Z7811 u31 31) u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4003 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u22 Z1528 22),(R (R Z4897 u8 8) u72 72),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2314 109),(R Z6588 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u90 Z2991 90)⟩,⟨⟨(R Z907 u26 26),Z4246,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1853,Z5273,Z1853,Z1853⟩,⟨(R u113 Z2520 113),(R (R (R Z7015 u31 31) u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3209 u94 94)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z4676,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1994,(R Z5721 u93 93),Z1994,Z1994⟩,⟨Z2672,(R Z7570 u31 31),Z2672,Z2672⟩,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1099 22),Z4696,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2017,(R Z5738 u93 93),Z2017,Z2017⟩,⟨Z2677,(R Z7580 u31 31),Z2677,Z2677⟩⟩,⟨⟨(R Z188 u72 72),Z3793,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u90 Z1357 90),(R (R (R Z4838 u8 8) u72 72) u93 93),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2214 43),Z6122,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2841,(R (R Z7829 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4008 u8 8) u72 72) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z4902 u8 8) u72 72),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z6599 u64 64) u94 94) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u43 Z3005 43)⟩,⟨⟨Z941,Z4284,Z941,Z941⟩,⟨Z1862,Z5292,Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z3236 u31 31) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1115 22),(R (R Z4741 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2051,Z5775,Z2051,Z2051⟩,⟨(R u113 Z2725 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1407,(R (R (R Z4854 u8 8) u72 72) u93 93),Z1407,Z1407⟩,⟨(R u107 Z2234 107),Z6336,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2870⟩,⟨⟨(R u80 Z608 80),(R (R Z4028 u8 8) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u80 Z1668 80),Z4998,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u109 Z2356 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z992,Z4496,Z992,Z992⟩,⟨Z1889,Z5381,Z1889,Z1889⟩,⟨(R u113 Z2558 113),(R (R (R Z7151 u31 31) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1205 22),(R (R Z4776 u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2086,Z5830,Z2086,Z2086⟩,⟨Z2777,(R (R Z7684 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3876,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1440 90),(R (R Z4870 u8 8) u72 72),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2250 43),Z6454,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z724,(R (R Z4048 u8 8) u72 72),Z724,Z724⟩,⟨Z1770,Z5026,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6873 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1017,Z4560,Z1017,Z1017⟩,⟨Z1955,(R Z5653 u93 93),Z1955,Z1955⟩,⟨Z2626,(R Z7426 u31 31),Z2626,Z2626⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1278 u26 26),(R (R Z4794 u8 8) u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6044,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2807,(R (R (R Z7781 u64 64) u94 94) u128 128),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z3976 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1464,(R (R Z4886 u8 8) u72 72),Z1464,Z1464⟩,⟨(R u45 Z2299 45),(R Z6534 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4208,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u107 Z1818 107),Z5254,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2509 113),Z6967,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1035,Z4610,Z1035,Z1035⟩,⟨Z1982,Z5704,Z1982,Z1982⟩,⟨Z2661,Z7502,Z2661,Z2661⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1103 22),Z4712,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2022,(R Z5745 u93 93),Z2022,Z2022⟩,⟨Z2681,(R (R Z7596 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R Z193 u72 72),Z3800,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1362,(R (R Z4842 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u43 Z2221 43),(R Z6198 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2847,(R (R Z7845 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4013 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1624 u87 87) u93 93),Z4933,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 Z2324 109),(R Z6616 u31 31),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u43 Z3015 43)⟩,⟨⟨Z960,(R (R Z4380 u87 87) u93 93),Z960,Z960⟩,⟨Z1875,Z5312,Z1875,Z1875⟩,⟨(R u49 Z2530 49),(R Z7086 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,(R (R Z4745 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2057,Z5792,Z2057,Z2057⟩,⟨Z2742,(R (R Z7651 u64 64) u128 128),Z2742,Z2742⟩⟩,⟨⟨(R u78 Z282 78),Z3858,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1413,(R (R (R Z4858 u8 8) u72 72) u93 93),Z1413,Z1413⟩,⟨(R u107 Z2238 107),(R Z6366 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2878⟩,⟨⟨(R u45 Z631 45),(R (R Z4032 u8 8) u72 72),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5003 u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2360 109),Z6719,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z996,(R Z4516 u93 93),Z996,Z996⟩,⟨(R u45 Z1899 45),Z5407,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2579 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1212 22),(R (R Z4780 u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z2097 u72 72),Z5854,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2784 u86 86),(R (R Z7733 u31 31) u94 94),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3880,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1444,(R (R Z4874 u8 8) u72 72),Z1444,Z1444⟩,⟨(R u107 Z2270 107),Z6466,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2947⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4080 u93 93),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1775,Z5044,Z1775,Z1775⟩,⟨(R Z2457 u16 16),(R (R Z6916 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u45 Z3115 45)⟩,⟨⟨Z1021,Z4572,Z1021,Z1021⟩,⟨Z1964,(R Z5659 u93 93),Z1964,Z1964⟩,⟨Z2642,(R (R Z7453 u31 31) u94 94),Z2642,Z2642⟩,Z3433⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3758,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1306 u93 93),(R (R Z4798 u8 8) u72 72),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2177,Z6062,Z2177,Z2177⟩,⟨Z2815,(R (R (R Z7793 u64 64) u94 94) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z3986 u8 8) u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1487 u31 31),(R (R Z4890 u8 8) u72 72),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u45 Z2307 45),(R (R Z6572 u31 31) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2983⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4220,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R Z5260 u93 93),Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R Z6973 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1041,Z4624,Z1041,Z1041⟩,⟨Z1987,(R Z5711 u93 93),Z1987,Z1987⟩,⟨Z2665,(R (R (R Z7538 u64 64) u94 94) u128 128),Z2665,Z2665⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1107 22),Z4724,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2038,(R Z5749 u93 93),Z2038,Z2038⟩,⟨Z2705,(R Z7607 u31 31),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1384,(R (R Z4846 u8 8) u72 72),Z1384,Z1384⟩,⟨(R u43 Z2225 43),Z6300,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2859⟩,⟨⟨Z579,(R (R Z4018 u8 8) u72 72),Z579,Z579⟩,⟨(R (R Z1647 u31 31) u64 64),(R (R Z4968 u87 87) u93 93),(R (R Z1647 u31 31) u64 64),(R (R Z1647 u31 31) u64 64)⟩,⟨(R u109 Z2328 109),Z6658,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z982,(R Z4400 u87 87),Z982,Z982⟩,⟨Z1881,Z5357,Z1881,Z1881⟩,⟨(R u113 Z2550 113),Z7108,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,(R (R Z4749 u8 8) u72 72),Z1161,Z1161⟩,⟨Z2066,Z5805,Z2066,Z2066⟩,⟨(R u22 Z2754 22),(R (R (R Z7659 u64 64) u94 94) u128 128),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z315,Z3862,Z315,Z315⟩,⟨Z1421,(R (R Z4862 u8 8) u72 72),Z1421,Z1421⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,(R Z2887 u128 128)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4039 u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5009 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6810 u31 31),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z1001,(R Z4532 u93 93),Z1001,Z1001⟩,⟨(R u109 Z1925 109),(R (R Z5521 u87 87) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1245,(R (R (R Z4785 u8 8) u72 72) u87 87),Z1245,Z1245⟩,⟨(R Z2101 u72 72),Z5865,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2790,Z7754,Z2790,Z2790⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1449,(R (R Z4878 u8 8) u72 72),Z1449,Z1449⟩,⟨(R u107 Z2274 107),Z6478,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2958⟩,⟨⟨Z767,Z4102,Z767,Z767⟩,⟨Z1781,Z5049,Z1781,Z1781⟩,⟨(R u80 Z2479 80),(R Z6937 u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u109 Z3134 109)⟩,⟨⟨Z1027,Z4586,Z1027,Z1027⟩,⟨Z1968,Z5677,Z1968,Z1968⟩,⟨Z2649,(R Z7464 u31 31),Z2649,Z2649⟩,Z3439⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3762,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u90 Z1342 90),(R (R (R Z4817 u8 8) u72 72) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2202,Z6074,Z2202,Z2202⟩,⟨Z2821,(R Z7798 u31 31),Z2821,Z2821⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z3995 u8 8) u72 72) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1492 u31 31),(R (R Z4894 u8 8) u72 72),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨(R u45 Z2311 45),(R Z6580 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4238,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1849,(R Z5266 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z4640,(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1991,(R Z5716 u93 93),Z1991,Z1991⟩,⟨Z2669,Z7567,Z2669,Z2669⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1111 22),(R (R Z4735 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2047,Z5762,Z2047,Z2047⟩,⟨(R u113 Z2714 113),(R (R Z7617 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1393,(R (R (R Z4850 u8 8) u72 72) u93 93),Z1393,Z1393⟩,⟨(R u107 Z2229 107),(R Z6316 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z590 u16 16),(R (R Z4024 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z4991 u93 93),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),Z6682,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z986,(R Z4416 u87 87),Z986,Z986⟩,⟨Z1885,(R Z5368 u93 93),Z1885,Z1885⟩,⟨(R u113 Z2554 113),Z7132,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3660,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1173 u31 31),(R (R Z4772 u8 8) u72 72),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2078,Z5813,Z2078,Z2078⟩,⟨Z2768,Z7667,Z2768,Z2768⟩⟩,⟨⟨(R Z323 u8 8),Z3868,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1431,(R (R Z4866 u8 8) u72 72),Z1431,Z1431⟩,⟨(R u43 Z2246 43),Z6428,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z4044 u8 8) u72 72),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1754,Z5019,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6856 u31 31),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1006,(R Z4542 u93 93),Z1006,Z1006⟩,⟨Z1943,(R Z5557 u87 87),Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R Z7414 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z4790 u8 8) u72 72),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5982,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2796,(R (R Z7772 u31 31) u94 94),Z2796,Z2796⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z3918 u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1454 90),(R (R Z4882 u8 8) u72 72),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u107 Z2278 107),(R (R Z6492 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4116,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u43 Z1801 43),(R Z5197 u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2505 49),Z6959,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1031,Z4596,Z1031,Z1031⟩,⟨Z1976,Z5686,Z1976,Z1976⟩,⟨Z2653,(R (R Z7488 u64 64) u128 128),Z2653,Z2653⟩,Z3464⟩⟩,⟨⟨⟨Z177,Z3767,Z177,Z177⟩,⟨(R u90 Z1353 90),(R (R (R Z4822 u8 8) u72 72) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2206,Z6088,Z2206,Z2206⟩,⟨(R Z2835 u87 87),(R (R (R Z7814 u31 31) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4004 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u22 Z1534 22),(R (R Z4898 u8 8) u72 72),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2315 109),(R Z6590 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u90 Z923 90),Z4248,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1856,Z5279,Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z4680,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1995,(R Z5722 u93 93),Z1995,Z1995⟩,⟨Z2673,Z7572,Z2673,Z2673⟩,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1100 22),Z4700,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2018,(R Z5742 u93 93),Z2018,Z2018⟩,⟨Z2678,(R (R Z7587 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R Z189 u72 72),Z3794,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z4839 u8 8) u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2216 43),(R Z6134 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2843,(R (R Z7832 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4010 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z4903 u8 8) u72 72),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u43 Z3007 43)⟩,⟨⟨Z957,Z4296,Z957,Z957⟩,⟨Z1867,Z5303,Z1867,Z1867⟩,⟨(R u49 Z2526 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3237 u31 31)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1149,(R (R Z4742 u8 8) u72 72),Z1149,Z1149⟩,⟨Z2052,Z5778,Z2052,Z2052⟩,⟨(R u113 Z2726 113),(R (R Z7631 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1408,(R (R (R Z4855 u8 8) u72 72) u93 93),Z1408,Z1408⟩,⟨(R u107 Z2235 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2872⟩,⟨⟨Z611,(R (R Z4029 u8 8) u72 72),Z611,Z611⟩,⟨(R (R Z1673 u94 94) u128 128),Z4999,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u109 Z2357 109),(R (R Z6700 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3047⟩,⟨⟨Z993,Z4508,Z993,Z993⟩,⟨Z1890,Z5394,Z1890,Z1890⟩,⟨Z2575,Z7215,Z2575,Z2575⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1206,(R (R Z4777 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2087,Z5831,Z2087,Z2087⟩,⟨Z2781,(R (R Z7687 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R Z348 u72 72),Z3877,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1441 90),(R (R Z4871 u8 8) u72 72),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2251 43),(R Z6458 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z746 u16 16),Z4056,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1771,Z5027,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6880 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1018,Z4566,Z1018,Z1018⟩,⟨Z1956,(R Z5654 u93 93),Z1956,Z1956⟩,⟨Z2628,Z7430,Z2628,Z2628⟩,Z3417⟩⟩,⟨⟨⟨Z139,Z3737,Z139,Z139⟩,⟨(R Z1279 u26 26),(R (R Z4795 u8 8) u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2155,Z6046,Z2155,Z2155⟩,⟨Z2808,(R (R (R Z7786 u64 64) u94 94) u128 128),Z2808,Z2808⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z3982 u8 8) u72 72),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1471,(R (R Z4887 u8 8) u72 72),Z1471,Z1471⟩,⟨(R u45 Z2300 45),(R Z6540 u31 31),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2978⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z4210 u93 93),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u107 Z1819 107),Z5256,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2510 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1036,Z4612,Z1036,Z1036⟩,⟨Z1984,Z5705,Z1984,Z1984⟩,⟨Z2662,(R Z7503 u94 94),Z2662,Z2662⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1104 22),Z4714,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2028,(R Z5746 u93 93),Z2028,Z2028⟩,⟨(R u49 Z2682 49),(R Z7601 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z194,Z3801,Z194,Z194⟩,⟨(R Z1381 u31 31),(R (R Z4843 u8 8) u72 72),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u43 Z2222 43),(R Z6204 u31 31),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2850,(R (R Z7847 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4014 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1625,Z4940,Z1625,Z1625⟩,⟨(R u109 Z2325 109),(R (R (R Z6628 u31 31) u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u43 Z3016 43)⟩,⟨⟨Z962,(R Z4386 u87 87),Z962,Z962⟩,⟨Z1876,(R Z5338 u87 87),Z1876,Z1876⟩,⟨(R u49 Z2531 49),Z7097,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R (R Z4746 u8 8) u72 72),Z1155,Z1155⟩,⟨Z2060,Z5796,Z2060,Z2060⟩,⟨Z2748,(R (R Z7652 u31 31) u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u78 Z291 78),Z3859,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1418,(R (R Z4859 u8 8) u72 72),Z1418,Z1418⟩,⟨(R u107 Z2239 107),Z6386,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2879⟩,⟨⟨(R u45 Z633 45),(R (R Z4035 u8 8) u72 72),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5006 u93 93),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2361 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3074 u64 64)⟩,⟨⟨Z997,(R Z4518 u93 93),Z997,Z997⟩,⟨(R u45 Z1905 45),Z5410,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2588 49),(R (R (R Z7264 u64 64) u94 94) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1214 22),(R (R Z4781 u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R Z2098 u72 72),Z5856,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2785 u86 86),(R (R (R Z7740 u64 64) u94 94) u128 128),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z406,Z3881,Z406,Z406⟩,⟨Z1446,(R (R Z4875 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u107 Z2271 107),Z6470,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2949⟩,⟨⟨(R u80 Z752 80),Z4088,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1778,Z5046,Z1778,Z1778⟩,⟨(R (R Z2458 u16 16) u64 64),Z6933,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u45 Z3117 45)⟩,⟨⟨Z1022,Z4576,Z1022,Z1022⟩,⟨Z1965,(R Z5662 u93 93),Z1965,Z1965⟩,⟨Z2645,(R Z7457 u94 94),Z2645,Z2645⟩,Z3434⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3759,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1335 90),(R (R (R Z4814 u8 8) u72 72) u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2178,(R Z6066 u94 94),Z2178,Z2178⟩,⟨Z2816,(R (R (R Z7795 u64 64) u94 94) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z3987 u8 8) u72 72),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R Z1488 u31 31),(R (R Z4891 u8 8) u72 72),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u45 Z2308 45),(R Z6574 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z2984⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4224,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1837,(R Z5262 u93 93),Z1837,Z1837⟩,⟨(R u113 Z2514 113),Z6978,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3189⟩,⟨⟨Z1042,Z4628,Z1042,Z1042⟩,⟨Z1988,(R Z5713 u93 93),Z1988,Z1988⟩,⟨Z2666,(R (R (R Z7545 u31 31) u64 64) u128 128),Z2666,Z2666⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1108 22),Z4728,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2043,Z5757,Z2043,Z2043⟩,⟨(R u113 Z2708 113),(R (R (R Z7611 u31 31) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1385 u31 31),(R (R Z4847 u8 8) u72 72),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2226 107),Z6302,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z586 u16 16),(R (R Z4019 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u31 31) u64 64),(R Z4969 u87 87),(R (R (R Z1648 u16 16) u31 31) u64 64),(R (R (R Z1648 u16 16) u31 31) u64 64)⟩,⟨Z2329,Z6662,Z2329,Z2329⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z983 u87 87),(R Z4404 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1882,Z5360,Z1882,Z1882⟩,⟨(R u113 Z2551 113),(R Z7109 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1164,(R (R Z4750 u8 8) u72 72),Z1164,Z1164⟩,⟨(R Z2072 u8 8),Z5810,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2755,(R Z7662 u31 31),Z2755,Z2755⟩⟩,⟨⟨Z318,Z3863,Z318,Z318⟩,⟨Z1422,(R (R Z4863 u8 8) u72 72),Z1422,Z1422⟩,⟨(R u43 Z2243 43),(R Z6416 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4040 u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1731,(R Z5010 u93 93),Z1731,Z1731⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6817 u64 64) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3087⟩,⟨⟨Z1003,(R Z4536 u93 93),Z1003,Z1003⟩,⟨(R u109 Z1930 109),(R Z5523 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),Z7399,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z4787 u8 8) u72 72),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5866,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2791,(R (R Z7758 u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨(R u90 Z1450 90),(R (R Z4879 u8 8) u72 72),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2275 107),Z6482,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z2960⟩,⟨⟨Z776,Z4104,Z776,Z776⟩,⟨Z1782,Z5050,Z1782,Z1782⟩,⟨(R Z2482 u128 128),Z6942,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R u109 Z3137 109)⟩,⟨⟨Z1028,Z4588,Z1028,Z1028⟩,⟨Z1969,Z5678,Z1969,Z1969⟩,⟨Z2650,(R (R (R Z7467 u31 31) u64 64) u128 128),Z2650,Z2650⟩,Z3460⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3763,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u90 Z1347 90),(R (R (R Z4818 u8 8) u72 72) u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2203,Z6078,Z2203,Z2203⟩,⟨Z2827,(R (R (R Z7802 u31 31) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z512,(R (R (R Z3996 u8 8) u72 72) u87 87),Z512,Z512⟩,⟨(R u22 Z1521 22),(R (R Z4895 u8 8) u72 72),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2312 45),(R Z6582 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2989⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4240,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1850,(R Z5267 u93 93),Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R Z7005 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z4644,(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1992,(R Z5719 u93 93),Z1992,Z1992⟩,⟨Z2670,Z7568,Z2670,Z2670⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1112 22),(R (R (R Z4737 u8 8) u72 72) u87 87),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2048,Z5764,Z2048,Z2048⟩,⟨(R u113 Z2718 113),(R (R Z7622 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3830,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1394,(R (R (R Z4851 u8 8) u72 72) u93 93),Z1394,Z1394⟩,⟨(R u107 Z2230 107),(R Z6320 u31 31),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R Z4025 u8 8) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1656,Z4993,Z1656,Z1656⟩,⟨(R u45 Z2334 45),(R (R Z6686 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z988 u87 87),(R Z4420 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1886,(R Z5371 u93 93),Z1886,Z1886⟩,⟨(R u113 Z2555 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,(R (R (R Z4773 u8 8) u72 72) u93 93),Z1201,Z1201⟩,⟨Z2080,Z5826,Z2080,Z2080⟩,⟨Z2771,(R (R Z7672 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z326,Z3873,Z326,Z326⟩,⟨Z1432,(R (R Z4867 u8 8) u72 72),Z1432,Z1432⟩,⟨(R u43 Z2247 43),(R (R Z6446 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4045 u8 8) u72 72),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1755,Z5023,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6858 u31 31),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1008,(R Z4544 u93 93),Z1008,Z1008⟩,⟨Z1944,(R Z5561 u87 87),Z1944,Z1944⟩,⟨(R u113 Z2614 113),Z7419,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z4791 u8 8) u72 72),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5994 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2797,(R (R Z7774 u31 31) u94 94),Z2797,Z2797⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z3973 u8 8) u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1455 90),(R (R Z4883 u8 8) u72 72),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2294,(R Z6498 u94 94),Z2294,Z2294⟩,(R Z2971 u26 26)⟩,⟨⟨(R u80 Z813 80),Z4120,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u43 Z1802 43),(R Z5226 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2506 113),Z6960,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3153 u93 93)⟩,⟨⟨Z1032,Z4600,Z1032,Z1032⟩,⟨Z1979,Z5693,Z1979,Z1979⟩,⟨Z2654,Z7489,Z2654,Z2654⟩,Z3465⟩⟩,⟨⟨⟨Z181,Z3771,Z181,Z181⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R Z4823 u8 8) u72 72) u87 87),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2210 43),Z6094,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2836 u87 87),Z7818,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4005 u8 8) u72 72) u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1605,(R (R Z4899 u8 8) u72 72),Z1605,Z1605⟩,⟨(R u109 Z2316 109),(R Z6594 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2993⟩,⟨⟨(R u90 Z924 90),Z4252,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1858,Z5281,Z1858,Z1858⟩,⟨Z2522,(R (R Z7026 u64 64) u128 128),Z2522,Z2522⟩,Z3211⟩,⟨⟨(R u22 Z1096 22),Z4684,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1996,(R Z5723 u93 93),Z1996,Z1996⟩,⟨Z2674,Z7574,Z2674,Z2674⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1101 22),Z4704,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2020,(R Z5743 u93 93),Z2020,Z2020⟩,⟨Z2679,(R Z7589 u31 31),Z2679,Z2679⟩⟩,⟨⟨(R Z190 u72 72),Z3795,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4840 u8 8) u72 72),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2217 43),Z6154,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2844,(R (R Z7839 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4011 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1621 u93 93),(R Z4926 u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2322 109),(R Z6606 u31 31),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u43 Z3009 43)⟩,⟨⟨Z958,Z4308,Z958,Z958⟩,⟨Z1870,Z5308,Z1870,Z1870⟩,⟨(R u49 Z2527 49),Z7043,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1151,(R (R Z4743 u8 8) u72 72),Z1151,Z1151⟩,⟨Z2054,Z5785,Z2054,Z2054⟩,⟨Z2734,(R (R Z7632 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨Z1410,(R (R (R Z4856 u8 8) u72 72) u93 93),Z1410,Z1410⟩,⟨(R u107 Z2236 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2873⟩,⟨⟨Z615,(R (R Z4030 u8 8) u72 72),Z615,Z615⟩,⟨Z1678,Z5001,Z1678,Z1678⟩,⟨(R u109 Z2358 109),(R (R Z6710 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3052⟩,⟨⟨Z994,Z4512,Z994,Z994⟩,⟨(R u45 Z1892 45),Z5404,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),(R Z7219 u31 31),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1208,(R (R Z4778 u8 8) u72 72),Z1208,Z1208⟩,⟨Z2089,Z5839,Z2089,Z2089⟩,⟨(R Z2782 u86 86),(R (R (R Z7704 u64 64) u94 94) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3878,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1442 90),(R (R Z4872 u8 8) u72 72),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2252 43),(R Z6460 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2942⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z4068 u87 87),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1772,Z5031,Z1772,Z1772⟩,⟨Z2435,Z6904,Z2435,Z2435⟩,Z3105⟩,⟨⟨Z1019,Z4568,Z1019,Z1019⟩,⟨Z1959,(R Z5657 u93 93),Z1959,Z1959⟩,⟨Z2636,(R (R Z7433 u64 64) u128 128),Z2636,Z2636⟩,Z3418⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,⟨(R u90 Z1283 90),(R (R Z4796 u8 8) u72 72),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2175,Z6054,Z2175,Z2175⟩,⟨Z2809,(R (R (R Z7790 u64 64) u94 94) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z3983 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1472,(R (R Z4888 u8 8) u72 72),Z1472,Z1472⟩,⟨(R u45 Z2301 45),Z6554,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4212 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),Z5257,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2511 113),Z6971,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1039,Z4616,Z1039,Z1039⟩,⟨Z1985,(R Z5708 u93 93),Z1985,Z1985⟩,⟨Z2663,Z7526,Z2663,Z2663⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1105 22),Z4716,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2032,(R Z5747 u93 93),Z2032,Z2032⟩,⟨(R u49 Z2688 49),(R Z7602 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1382 u31 31),(R (R Z4844 u8 8) u72 72),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u43 Z2223 43),Z6218,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2852,(R (R Z7848 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z559,(R (R Z4015 u8 8) u72 72),Z559,Z559⟩,⟨Z1636,Z4942,Z1636,Z1636⟩,⟨(R u109 Z2326 109),Z6638,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z970,(R Z4388 u87 87),Z970,Z970⟩,⟨Z1879,(R Z5352 u93 93),Z1879,Z1879⟩,⟨(R u49 Z2532 49),(R Z7098 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,(R (R Z4747 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2061,Z5802,Z2061,Z2061⟩,⟨(R u22 Z2749 22),(R Z7656 u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3860,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1419,(R (R Z4860 u8 8) u72 72),Z1419,Z1419⟩,⟨(R u107 Z2240 107),Z6394,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2882⟩,⟨⟨(R u45 Z634 45),(R (R Z4036 u8 8) u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5007 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6738,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3075 u64 64)⟩,⟨⟨Z998,(R Z4520 u93 93),Z998,Z998⟩,⟨(R u109 Z1918 109),Z5412,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2591 49),(R (R Z7282 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1216 22),(R (R Z4782 u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R Z2099 u72 72),Z5860,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R Z2786 u86 86),Z7748,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R (R Z4876 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u107 Z2272 107),Z6472,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2952⟩,⟨⟨(R u80 Z756 80),Z4092,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1779,Z5047,Z1779,Z1779⟩,⟨(R (R Z2459 u16 16) u64 64),Z6934,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u45 Z3119 45)⟩,⟨⟨Z1025,Z4580,Z1025,Z1025⟩,⟨Z1966,Z5671,Z1966,Z1966⟩,⟨Z2646,(R (R (R Z7460 u64 64) u94 94) u128 128),Z2646,Z2646⟩,Z3436⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3760,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1337 90),(R (R (R (R Z4815 u8 8) u72 72) u87 87) u93 93),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2195,(R Z6068 u94 94),Z2195,Z2195⟩,⟨Z2818,(R (R (R Z7796 u64 64) u94 94) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z3988 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1489 u31 31),(R (R Z4892 u8 8) u72 72),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 Z2309 45),(R Z6577 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4232,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1843,(R Z5263 u93 93),Z1843,Z1843⟩,⟨(R u113 Z2515 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3201⟩,⟨⟨(R u22 Z1044 22),Z4632,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1989,(R Z5714 u93 93),Z1989,Z1989⟩,⟨Z2667,(R (R Z7560 u64 64) u128 128),Z2667,Z2667⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1109 22),Z4732,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2044,Z5759,Z2044,Z2044⟩,⟨(R u113 Z2712 113),Z7612,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1391,(R (R Z4848 u8 8) u72 72),Z1391,Z1391⟩,⟨(R u107 Z2227 107),Z6304,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2863⟩,⟨⟨(R Z587 u16 16),(R (R Z4020 u8 8) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u31 31) u64 64),(R Z4970 u87 87),(R (R (R Z1649 u16 16) u31 31) u64 64),(R (R (R Z1649 u16 16) u31 31) u64 64)⟩,⟨(R u45 Z2330 45),Z6674,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z984 u87 87),(R Z4408 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1883,(R Z5363 u93 93),Z1883,Z1883⟩,⟨(R u113 Z2552 113),Z7130,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,(R (R Z4768 u8 8) u72 72),Z1167,Z1167⟩,⟨Z2076,Z5811,Z2076,Z2076⟩,⟨Z2762,(R Z7663 u31 31),Z2762,Z2762⟩⟩,⟨⟨Z320,Z3864,Z320,Z320⟩,⟨Z1423,(R (R Z4864 u8 8) u72 72),Z1423,Z1423⟩,⟨(R u43 Z2244 43),(R Z6420 u31 31),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4042 u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1742,(R Z5011 u93 93),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6847 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3093⟩,⟨⟨Z1004,(R Z4538 u93 93),Z1004,Z1004⟩,⟨(R u109 Z1931 109),(R (R Z5533 u87 87) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),Z7411,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1249 u86 86) u87 87),(R (R (R Z4788 u8 8) u72 72) u93 93),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5867,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2793,(R (R Z7765 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨Z463,Z3886,Z463,Z463⟩,⟨(R u90 Z1452 90),(R (R Z4880 u8 8) u72 72),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2276 107),Z6486,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2963⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4108,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1784,Z5052,Z1784,Z1784⟩,⟨(R u49 Z2490 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1029,Z4589,Z1029,Z1029⟩,⟨Z1973,Z5682,Z1973,Z1973⟩,⟨Z2651,(R (R Z7478 u64 64) u128 128),Z2651,Z2651⟩,Z3462⟩⟩,⟨⟨⟨Z175,Z3764,Z175,Z175⟩,⟨(R u90 Z1348 90),(R (R (R Z4820 u8 8) u72 72) u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2204,Z6082,Z2204,Z2204⟩,⟨Z2830,(R Z7803 u31 31),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4002 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1523,(R (R Z4896 u8 8) u72 72),Z1523,Z1523⟩,⟨(R u109 Z2313 109),(R Z6586 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u90 Z2990 90)⟩,⟨⟨Z883,Z4244,Z883,Z883⟩,⟨Z1852,Z5268,Z1852,Z1852⟩,⟨(R u113 Z2519 113),(R (R (R Z7008 u64 64) u94 94) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z4648,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1993,(R Z5720 u93 93),Z1993,Z1993⟩,⟨Z2671,(R Z7569 u94 94),Z2671,Z2671⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1113 22),(R (R Z4739 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2049,Z5766,Z2049,Z2049⟩,⟨(R u113 Z2719 113),(R (R Z7626 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1395,(R (R (R Z4852 u8 8) u72 72) u93 93),Z1395,Z1395⟩,⟨(R u107 Z2232 107),Z6326,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2867⟩,⟨⟨Z599,(R (R Z4026 u8 8) u72 72),Z599,Z599⟩,⟨(R u80 Z1657 80),Z4994,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u45 Z2335 45),Z6690,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u107 Z3042 107)⟩,⟨⟨Z989,Z4484,Z989,Z989⟩,⟨Z1887,(R Z5372 u93 93),Z1887,Z1887⟩,⟨(R u113 Z2556 113),(R Z7142 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1202 22),(R (R Z4774 u8 8) u72 72),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2081,Z5828,Z2081,Z2081⟩,⟨Z2772,(R (R Z7677 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨Z341,Z3874,Z341,Z341⟩,⟨Z1433,(R (R Z4868 u8 8) u72 72),Z1433,Z1433⟩,⟨(R u43 Z2248 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4046 u8 8) u72 72),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1756,Z5024,Z1756,Z1756⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6862 u31 31) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1009,Z4554,Z1009,Z1009⟩,⟨Z1946,(R Z5577 u87 87),Z1946,Z1946⟩,⟨(R u113 Z2616 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z4792 u8 8) u72 72),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6014,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2801,(R (R (R (R Z7775 u31 31) u64 64) u94 94) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z3974 u8 8) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1457,(R (R Z4884 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u45 Z2297 45),Z6518,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R Z4200 u87 87),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1807,(R Z5230 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2507 113),Z6961,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3158⟩,⟨⟨Z1033,Z4604,Z1033,Z1033⟩,⟨Z1980,Z5698,Z1980,Z1980⟩,⟨Z2659,(R Z7492 u94 94),Z2659,Z2659⟩,Z3467⟩⟩,⟨⟨⟨Z182,Z3773,Z182,Z182⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R Z4824 u8 8) u72 72) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2212 43),(R (R Z6098 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2839 u87 87),(R (R Z7822 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4006 u8 8) u72 72) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1608,(R (R Z4900 u8 8) u72 72),Z1608,Z1608⟩,⟨(R u109 Z2317 109),(R (R (R Z6597 u64 64) u94 94) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2999⟩,⟨⟨(R Z932 u86 86),(R Z4270 u93 93),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1859,Z5282,Z1859,Z1859⟩,⟨(R u49 Z2523 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u22 Z1097 22),Z4688,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2006,(R Z5727 u93 93),Z2006,Z2006⟩,⟨Z2675,(R (R Z7577 u64 64) u128 128),Z2675,Z2675⟩,Z3559⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30064 ok30064)
