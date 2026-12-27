import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s23647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 819741997492781086) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 846764700271607820) (lf 1614019) (lf 1614019)) (lf 1117020815994978472)) (node (node (lf 84122371432581) (lf 13087719478) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121808009) (lf 105557411708974) (lf 97318121808009) (lf 97318121808009)) (node (lf 100948774286038799349235726) (lf 792714902036152340) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577781943)) (node (node (lf 44533509398537) (lf 116557896908816) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 1117015860944044090) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 6936768495413189017636) (lf 2023575) (lf 2023575)) (lf 3293453)) (node (node (lf 12282159251) (lf 864783491727163420) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 116009617260582) (lf 8120705081) (lf 8120705081)) (node (lf 106994141370981130044981282) (lf 7231970450385677025328) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425))) (node (node (node (lf 1089541) (lf 878288798956634136) (lf 1089541) (lf 1089541)) (node (lf 10773348921001831055364) (lf 109961766567966) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302198343) (lf 6936714440123032567822) (lf 5302198343) (lf 5302198343)) (lf 24428519524)) (node (node (lf 5033517067) (lf 13423370312) (lf 5033517067) (lf 5033517067)) (node (lf 128654337392778) (lf 954876376337989678) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750363153) (lf 9002857866071852417044) (lf 53331750363153) (lf 53331750363153)) (lf 136905708339416)) (node (node (lf 97316510998665) (lf 86871619387416) (lf 97316510998665) (lf 97316510998665)) (node (lf 3422855189) (lf 123158187999296) (lf 3422855189) (lf 3422855189)) (node (lf 14564368537) (lf 8560136017098110894116) (lf 14564368537) (lf 14564368537)) (lf 3522841)) (node (node (lf 119307280490633) (lf 900819985864507420) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738222026781) (lf 127557509644344) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315726437) (lf 9002857882564526833714) (lf 7315726437) (lf 7315726437)) (lf 3457359))) (node (node (node (lf 13221601413) (lf 109964249595932) (lf 13221601413) (lf 13221601413)) (node (lf 819747502366670982) (lf 1144006672784932904) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147913) (lf 855761998687174670) (lf 128106595147913) (lf 128106595147913)) (lf 7852679219)) (node (node (lf 9731940491) (lf 83572547584016) (lf 9731940491) (lf 9731940491)) (node (lf 26941189349415) (lf 1116992771199549494) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990867) (lf 846770199171924010) (lf 1990867) (lf 1990867)) (lf 16779215036)) (node (node (lf 12013723795) (lf 9371765728147973521432) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950965997588) (lf 139651802185806) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 104576584825608356753915930) (lf 846767993437749286) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3309861)) (node (node (lf 86871821664394) (lf 1008911876090232860) (lf 86871821664394) (lf 86871821664394)) (node (lf 34638576148511) (lf 6125057697579801018376) (lf 34638576148511) (lf 34638576148511)) (node (lf 7986864231) (lf 882808888305942588) (lf 7986864231) (lf 7986864231)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 109962102112302) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061861) (lf 116559507521576) (lf 31339370061861) (lf 31339370061861)) (node (lf 1925323) (lf 1044923084413141012) (lf 1925323) (lf 1925323)) (lf 136905641205973)) (node (node (lf 113810124955787) (lf 9371657637358869921808) (lf 113810124955787) (lf 113810124955787)) (node (lf 91277957943849737030778894) (lf 139650191573046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 729111) (lf 10738303032) (lf 729111) (lf 729111)) (lf 8120967233)) (node (node (lf 116558232961156) (lf 113259898847256) (lf 116558232961156) (lf 116558232961156)) (node (lf 855784546461073558) (lf 950362884998135822) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778271) (lf 8781451913285289263146) (lf 778271) (lf 778271)) (lf 3326257)) (node (node (lf 105014166282391) (lf 16643981340) (lf 105014166282391) (lf 105014166282391)) (node (lf 139650863194270) (lf 846751500763332616) (lf 139650863194270) (lf 139650863194270)) (lf 13282196222757368004648) (lf 3195245)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079192) (lf 9150404802561591132190) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734143692805) (lf 846753699786588172) (lf 46734143692805) (lf 46734143692805)) (lf 7449960523)) (node (node (lf 110511187435657) (lf 548922) (lf 110511187435657) (lf 110511187435657)) (node (lf 792726454291169416) (lf 123151745237038) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 131405666967751) (lf 7010564470111323176980) (lf 131405666967751) (lf 131405666967751)) (lf 66528440295481)) (node (node (lf 10035389090457605750792) (lf 139647641436176) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100067571941522) (lf 1144050653250650170) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973385289) (lf 6936777502612443775012) (lf 5973385289) (lf 5973385289)) (lf 3408145)) (node (node (lf 6715326495144419672198) (lf 1144006672784883740) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953443865) (lf 1004417077522071594) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876163) (lf 8781496952580097933360) (lf 1876163) (lf 1876163)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 954870333587488792) (lf 1409392645) (lf 1409392645)) (node (lf 1026913085091496068) (lf 9150539910550412492830) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 8781397854696597929998) (lf 15503843527) (lf 15503843527)) (lf 69826438094895)) (node (node (lf 13624254603) (lf 14228676692) (lf 13624254603) (lf 13624254603)) (node (lf 12684976293) (lf 14227767342) (lf 12684976293) (lf 12684976293)) (node (lf 123709085573321) (lf 801730904363253796) (lf 123709085573321) (lf 123709085573321)) (lf 8255332411)) (node (node (lf 114909770817673) (lf 92369177608216) (lf 114909770817673) (lf 114909770817673)) (node (lf 4094107669) (lf 139650862661696) (lf 4094107669) (lf 4094107669)) (node (lf 16711885001) (lf 1098968476817391652) (lf 16711885001) (lf 16711885001)) (lf 3473693)) (node (node (lf 972865490711134356) (lf 1116992771199516700) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564735) (lf 1071979320820219984) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 103361341259832) (lf 7315693637) (lf 7315693637)) (lf 3424597))) (node (node (node (lf 7231862348606289805445) (lf 1335324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 9150404808059149271080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 8560136005003482988558) (lf 128106595131529) (lf 128106595131529)) (lf 16846315699)) (node (node (lf 1155205) (lf 79167924437008) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 105565330604086) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400632900) (lf 1044931881311469616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523735103)) (node (node (lf 1946329107) (lf 10201022488) (lf 1946329107) (lf 1946329107)) (node (lf 31339772698647) (lf 139652204838996) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 7010609516003201613862) (lf 1728715) (lf 1728715)) (lf 3227943)) (node (node (lf 10478164998020038606868) (lf 927851479636181020) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 69823216705567) (lf 6494001586253917896712) (lf 69823216705567) (lf 69823216705567)) (node (lf 16577798375) (lf 8781587031169715273788) (lf 16577798375) (lf 16577798375)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 116559171977262) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999397) (lf 136350717116456) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027415749) (lf 6493992585651732906004) (lf 14027415749) (lf 14027415749)) (lf 8523817079)) (node (node (lf 927828394321764490) (lf 1143993478645399568) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35737416622097) (lf 1116998268757737530) (lf 35737416622097) (lf 35737416622097)) (node (lf 1777875) (lf 1071960076145508412) (lf 1777875) (lf 1777875)) (lf 3219847)) (node (node (lf 2080579607) (lf 136349643374616) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220062870) (lf 122606553661476) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826975) (lf 7674692304856976687146) (lf 1826975) (lf 1826975)) (lf 3506485)) (node (node (lf 8191210140627843104918) (lf 756691602709479454) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362575929) (lf 7674692286165279014920) (lf 4362575929) (lf 4362575929)) (lf 136904835915977) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3277185) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 10603675678) (lf 319523) (lf 319523)) (node (lf 14295834821) (lf 846753703007846412) (lf 14295834821) (lf 14295834821)) (lf 16040943787)) (node (node (lf 7379382255801213173892) (lf 954870336271843392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044931881915941000) (lf 900825483422728238) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8781650092566125297862) (lf 855765297222058004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121032761)) (node (node (lf 97316511015053) (lf 1008889885857382424) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089971177395601554) (lf 9371846814931498893376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120967257) (lf 846766893926121508) (lf 8120967257) (lf 8120967257)) (lf 3522833)) (node (node (lf 10330573011789929414664) (lf 109955994992668) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 67624059232307) (lf 846773492539424816) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892515) (lf 8781587024572645507120) (lf 1892515) (lf 1892515)) (lf 3375433))) (node (node (node (lf 4630683653) (lf 107212987154460) (lf 4630683653) (lf 4630683653)) (node (lf 56628540203047) (lf 139648580960286) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 7010555459613533536270) (lf 1646665) (lf 1646665)) (lf 140203773452495)) (node (node (lf 11476885643) (lf 15033172035) (lf 11476885643) (lf 11476885643)) (node (lf 11879620749) (lf 1117015860944044078) (lf 11879620749) (lf 11879620749)) (node (lf 14027399313) (lf 936838893184614436) (lf 14027399313) (lf 14027399313)) (lf 2056435)) (node (node (lf 7674638247921714299016) (lf 954846689523777560) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7852204053) (lf 123158724870216) (lf 7852204053) (lf 7852204053)) (node (lf 761931) (lf 6936768496512700645414) (lf 761931) (lf 761931)) (lf 3408159)) (node (node (lf 1269787) (lf 113254932627484) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 7010402333927667777544) (lf 69823350956091) (lf 69823350956091)) (node (lf 16443580645) (lf 1044949469739221048) (lf 16443580645) (lf 16443580645)) (lf 3359063))) (node (node (node (lf 2617368583) (lf 13087522846) (lf 2617368583) (lf 2617368583)) (node (lf 22542605918217) (lf 11274764328) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 738678309751390228) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7852679253)) (node (node (lf 43432789811215) (lf 927820693310242832) (lf 43432789811215) (lf 43432789811215)) (node (lf 25841409253391) (lf 9150485880549023481910) (lf 25841409253391) (lf 25841409253391)) (node (lf 134704738771093) (lf 855781796473192498) (lf 134704738771093) (lf 134704738771093)) (lf 140204310388927)) (node (node (lf 1946329093) (lf 7822284261949826400280) (lf 1946329093) (lf 1946329093)) (node (lf 93696104730989123407855638) (lf 1004392885984198664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056347) (lf 846767996659007526) (lf 2056347) (lf 2056347)) (lf 3195179)) (node (node (lf 1302559) (lf 954876376337989660) (lf 1302559) (lf 1302559)) (node (lf 69823216607263) (lf 8560036922513145774088) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040911047) (lf 1071960072790048828) (lf 16040911047) (lf 16040911047)) (lf 3228003))) (node (node (node (lf 79790579942186610048679940) (lf 1335342) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128457) (lf 864791188308672558) (lf 57727649128457) (lf 57727649128457)) (node (lf 13960298692) (lf 7010501419716539875348) (lf 13960298692) (lf 13960298692)) (lf 113039213253971786519593014)) (node (node (lf 9346855575561) (lf 9371765723749927010320) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369121227842846736) (lf 954876376337989690) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1777815) (lf 747687701855387684) (lf 1777815) (lf 1777815)) (lf 3318163)) (node (node (lf 2080563207) (lf 86864505847836) (lf 2080563207) (lf 2080563207)) (node (lf 3825655833) (lf 14161281080) (lf 3825655833) (lf 3825655833)) (node (lf 123709958062288) (lf 8781505956480817807402) (lf 123709958062288) (lf 123709958062288)) (lf 3424567)) (node (node (lf 88521357598865) (lf 9150341752166807830558) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691421857) (lf 7674701293364533772296) (lf 106115691421857) (lf 106115691421857)) (lf 136904835899561) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 13087408144) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 8265006123018195828766) (lf 1368227) (lf 1368227)) (node (lf 15369674949) (lf 6936642382528994508814) (lf 15369674949) (lf 15369674949)) (lf 200118431989860)) (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380318601250) (lf 954873077803057198) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1712209) (lf 7231970434992514236436) (lf 1712209) (lf 1712209)) (lf 1121531563521933528)) (node (node (lf 114908697059465) (lf 6715326495137909162008) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852204083) (lf 8265096213702441074752) (lf 7852204083) (lf 7852204083)) (node (lf 8120901657) (lf 90167201693732) (lf 8120901657) (lf 8120901657)) (lf 3408153)) (node (node (lf 84122774184073) (lf 136347495284764) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 1044957720908464176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 97863783088178) (lf 1990851) (lf 1990851)) (lf 3539273))) (node (node (node (lf 11074084997) (lf 100066497314844) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 900812289283047464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 6936777490517815869454) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 139654017630414)) (node (node (lf 15944059559947) (lf 16644595832) (lf 15944059559947) (lf 15944059559947)) (node (lf 96768433094796) (lf 1144050653250650158) (lf 96768433094796) (lf 96768433094796)) (node (lf 696403) (lf 91270202982438) (lf 696403) (lf 696403)) (lf 16846332093)) (node (node (lf 10134659219) (lf 7084369463003828371480) (lf 10134659219) (lf 10134659219)) (node (lf 7852040213) (lf 116562057658446) (lf 7852040213) (lf 7852040213)) (node (lf 679963) (lf 801731996895559718) (lf 679963) (lf 679963)) (lf 3522847)) (node (node (lf 3959660571) (lf 139646432919580) (lf 3959660571) (lf 3959660571)) (node (lf 35738356146207) (lf 7674512142180183867400) (lf 35738356146207) (lf 35738356146207)) (node (lf 16443547813) (lf 8560145037491505184828) (lf 16443547813) (lf 16443547813)) (lf 3359067))) (node (node (node (lf 13355786375) (lf 1144006675268616232) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 105564391079976) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443753096) (lf 801728704534691860) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 136905641320661)) (node (node (lf 87420906365067) (lf 6715326490739862650896) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810447) (lf 123157516910646) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098997070630109332) (lf 104464342564920) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1148553160883421374)) (node (node (lf 83572884127876) (lf 9371810764144247308312) (lf 83572884127876) (lf 83572884127876)) (node (lf 100617327796375) (lf 1044957718224109576) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 8781587019075087368230) (lf 6241820701) (lf 6241820701)) (lf 3178801)) (node (node (lf 10551960982613777367054) (lf 1144030862041055260) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551833759) (lf 6936768480020026228744) (lf 140200551833759) (lf 140200551833759)) (lf 9076870068535266164902) (lf 3228009))) (node (node (node (lf 92918464454791) (lf 1008913531129298998) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402149) (lf 1008906378532012078) (lf 128104447402149) (lf 128104447402149)) (node (lf 13557596300) (lf 6936723450620822208532) (lf 13557596300) (lf 13557596300)) (lf 16712130743)) (node (node (lf 44531361898505) (lf 1143993478645497872) (lf 44531361898505) (lf 44531361898505)) (node (lf 11879653521) (lf 1008922871206674490) (lf 11879653521) (lf 11879653521)) (node (lf 2023647) (lf 765702100364902436) (lf 2023647) (lf 2023647)) (lf 3293449)) (node (node (lf 10671562903) (lf 10603446300) (lf 10671562903) (lf 10671562903)) (node (lf 31339772715033) (lf 1004399484933111844) (lf 31339772715033) (lf 31339772715033)) (node (lf 1013431976446263456) (lf 846773490995888176) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440955)) (node (node (lf 123705863954577) (lf 864777994169073694) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115624304800) (lf 8781587002582412951560) (lf 106115624304800) (lf 106115624304800)) (lf 1117020816129425576) (lf 3506553))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 123708011454609) (lf 7084369466302363254814) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630403) (lf 6936723446222775697420) (lf 1630403) (lf 1630403)) (lf 7449976939)) (node (node (lf 92918464454789) (lf 1144014371850010678) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104984289445) (lf 109955995090990) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465358) (lf 6936768486617095995412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372063017957968363702)) (node (node (lf 10035244958226898321416) (lf 123154966773776) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3959873587) (lf 1144037459110920250) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002143725928598) (lf 7674638258362913259556) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3244303)) (node (node (lf 10671546503) (lf 1008898681950502940) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 950362886608748582) (lf 3825541145) (lf 3825541145)) (node (lf 1892581) (lf 7674692308155511570480) (lf 1892581) (lf 1892581)) (lf 3408193))) (node (node (node (lf 872488965) (lf 878301993096364056) (lf 872488965) (lf 872488965)) (node (lf 11342749829) (lf 113260301500446) (lf 11342749829) (lf 11342749829)) (node (lf 13893181639) (lf 7010501416418004992014) (lf 13893181639) (lf 13893181639)) (lf 1957999)) (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (node (lf 11879669925) (lf 13825065006) (lf 11879669925) (lf 11879669925)) (node (lf 14027448521) (lf 8560226080294565445652) (lf 14027448521) (lf 14027448521)) (lf 136905574121688)) (node (node (lf 97317584773261) (lf 9371657641756916432920) (lf 97317584773261) (lf 97317584773261)) (node (lf 7852154917) (lf 9150593972437638709312) (lf 7852154917) (lf 7852154917)) (node (lf 15101272265) (lf 846766897147379748) (lf 15101272265) (lf 15101272265)) (lf 3375389)) (node (node (lf 119307817394313) (lf 927841584031383580) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094124061) (lf 127558314950712) (lf 4094124061) (lf 4094124061)) (node (lf 7852597349) (lf 7674701316454277955634) (lf 7852597349) (lf 7852597349)) (lf 3539279))) (node (node (node (lf 11074183301) (lf 116559171977244) (lf 11074183301) (lf 11074183301)) (node (lf 1035927981128999074) (lf 819747495050919976) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 119311039013061) (lf 1071934784022183950) (lf 119311039013061) (lf 119311039013061)) (lf 16577896691)) (node (node (lf 1155211) (lf 9150269686876188377104) (lf 1155211) (lf 1155211)) (node (lf 34637904994347) (lf 1144014369366425654) (lf 34637904994347) (lf 34637904994347)) (node (lf 1728659) (lf 1071950180540858410) (lf 1728659) (lf 1728659)) (lf 1999036)) (node (node (lf 12013756563) (lf 864774695634288664) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 855775192826708006) (lf 1827027) (lf 1827027)) (lf 3326245)) (node (node (lf 33537050976269) (lf 12885426204) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 738665109437841416) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449927719) (lf 8781532987974186729532) (lf 7449927719) (lf 7449927719)) (lf 3408225))) (node (node (node (lf 13356032135) (lf 109964249595950) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 123156577386536) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663115) (lf 87970863218708) (lf 1663115) (lf 1663115)) (lf 16443547861)) (node (node (lf 711647915559436422) (lf 92368640737296) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1450033) (lf 900825483422728250) (lf 1450033) (lf 1450033)) (node (lf 581655) (lf 134151156957240) (lf 581655) (lf 581655)) (lf 1729451534196670528)) (node (node (lf 116558434312324) (lf 8265096191712208519192) (lf 116558434312324) (lf 116558434312324)) (node (lf 1107989974220161190) (lf 1004417075643023374) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843423) (lf 846770192461004842) (lf 1843423) (lf 1843423)) (lf 3375413)) (node (node (lf 105014166282383) (lf 17046683676) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650796011678) (lf 936823494652919816) (lf 139650796011678) (lf 139650796011678)) (lf 13282128667113555558440) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079184) (lf 9371765731446508404766) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953940559313576148996) (lf 7010609501709550452748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449960491)) (node (node (lf 110512261177481) (lf 1597498) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044931881915957412) (lf 475182) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131405666967695) (lf 801722104780570644) (lf 131405666967695) (lf 131405666967695)) (lf 8121131113)) (node (node (lf 10035389090457605734408) (lf 9372062961325334003728) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133053122240674) (lf 7822320312737077985344) (lf 133053122240674) (lf 133053122240674)) (node (lf 8120901717) (lf 7010564478907416199204) (lf 8120901717) (lf 8120901717)) (lf 3440913)) (node (node (lf 1253401) (lf 100059182383132) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 950357389721616432) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 9002857881465015205936) (lf 1925351) (lf 1925351)) (lf 3178821))) (node (node (node (lf 2483134469) (lf 1008913529116033048) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 123155906297886) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 6936741461720796839950) (lf 13893165191) (lf 13893165191)) (lf 13503584176538450182190)) (node (node (lf 10403045515) (lf 1144030866671910996) (lf 10403045515) (lf 10403045515)) (node (lf 11476967565) (lf 1117009263874179118) (lf 11476967565) (lf 11476967565)) (node (lf 114912858284177) (lf 90170691354660) (lf 114912858284177) (lf 114912858284177)) (lf 8255266875)) (node (node (lf 114910844559497) (lf 9150341748868272947224) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852236857) (lf 9372062987713613070400) (lf 7852236857) (lf 7852236857)) (node (lf 14564270233) (lf 6936741474914936373286) (lf 14564270233) (lf 14564270233)) (lf 3490077)) (node (node (lf 972861642219094152) (lf 1144014369366392860) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244535) (lf 6936606350433440595976) (lf 35738356244535) (lf 35738356244535)) (node (lf 7315693605) (lf 1071960072789655608) (lf 7315693605) (lf 7315693605)) (lf 3473749))) (node (node (node (lf 1105927) (lf 1597468) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 9371765736944066543656) (lf 1384489) (lf 1384489)) (node (lf 128107668971721) (lf 846754802519474190) (lf 128107668971721) (lf 128107668971721)) (lf 9224480056519836713138)) (node (node (lf 1171471) (lf 819734300642738192) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 9150449851752004452406) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762089264516544363790356) (lf 1071953479075741744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 69827243729007)) (node (node (lf 1946361877) (lf 1116976278525132824) (lf 1946361877) (lf 1946361877)) (node (lf 65424767508519) (lf 136354475212896) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 7231970444888118886438) (lf 2056403) (lf 2056403)) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 954873077803057180) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 34638307647519) (lf 747672308692598792) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257863) (lf 1044938474891575356) (lf 15638257863) (lf 15638257863)) (lf 3514795))) (node (node (node (lf 40133852274697) (lf 116561319460910) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112224777) (lf 139649252048936) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027415693) (lf 6567779561946705330196) (lf 14027415693) (lf 14027415693)) (lf 8121147447)) (node (node (lf 927828394321764486) (lf 819734300911386640) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737416572945) (lf 1144019866924613690) (lf 35737416572945) (lf 35737416572945)) (node (lf 1827033) (lf 1098981673909780540) (lf 1827033) (lf 1827033)) (lf 3227907)) (node (node (lf 1677910023) (lf 139648178307096) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 122606687879206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 8560136020396645777450) (lf 1843297) (lf 1843297)) (lf 3522869)) (node (node (lf 8191210140627843104910) (lf 7084306415907579953182) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362543153) (lf 8560136001704948105224) (lf 4362543153) (lf 4362543153)) (lf 136904835915945) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3342721) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 1116979577060016158) (lf 352291) (lf 352291)) (node (lf 13490495621) (lf 8781496932788888633356) (lf 13490495621) (lf 13490495621)) (lf 16846250155)) (node (node (lf 7379454313395251101828) (lf 1008911876090232867) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 1008911876090232878) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 81371108671508) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 113643491687329514818043960)) (node (node (lf 114908697059469) (lf 10200776728) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094107699) (lf 7822347334334842257472) (lf 4094107699) (lf 4094107699)) (node (lf 6510288921) (lf 855774093315080228) (lf 6510288921) (lf 6510288921)) (lf 3391763)) (node (node (lf 10330573028832560988180) (lf 113254932529180) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576115755) (lf 950362887279837232) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990891) (lf 846774590507515954) (lf 1990891) (lf 1990891)) (lf 3408201))) (node (node (node (lf 4630814725) (lf 92369915805724) (lf 4630814725) (lf 4630814725)) (node (lf 88858040197222780681601030) (lf 9372062969021915398174) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 7674638246268285353998) (lf 44535120437257) (lf 44535120437257)) (lf 139654017663206)) (node (node (lf 13624500363) (lf 15033983072) (lf 13624500363) (lf 13624500363)) (node (lf 12685025421) (lf 1144037459110920238) (lf 12685025421) (lf 12685025421)) (node (lf 15101206673) (lf 1044925284241702948) (lf 15101206673) (lf 15101206673)) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 1008889885857529880) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4093943829) (lf 136352864600136) (lf 4093943829) (lf 4093943829)) (node (lf 1007709) (lf 7674638259462424887334) (lf 1007709) (lf 1007709)) (lf 3440927)) (node (node (lf 2080612379) (lf 123151745237020) (lf 2080612379) (lf 2080612379)) (node (lf 35738356211759) (lf 7674485120582419595272) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638241477) (lf 1071971067906097208) (lf 15638241477) (lf 15638241477)) (lf 3424599))) (node (node (node (lf 4765048839) (lf 1144021518340046878) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 1144006672785031208) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 747685509006147604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121131093)) (node (node (lf 43433863553039) (lf 9663905808) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026049810471) (lf 113261912113206) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470204565) (lf 936846589766008882) (lf 134704470204565) (lf 134704470204565)) (lf 1148555360443678942)) (node (node (lf 5704491029) (lf 8265006119719660945432) (lf 5704491029) (lf 5704491029)) (node (lf 93696104730989123407757334) (lf 1004399483054063624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021966727823514) (lf 8781496947082539794470) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3244331)) (node (node (lf 10551960965571011592206) (lf 13825064988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691372703) (lf 6936741458422261956616) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911015) (lf 1098981670956924988) (lf 16040911015) (lf 16040911015)) (lf 3309923))) (node (node (node (lf 79791760605864921497911300) (lf 1597486) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999369) (lf 900819985864507438) (lf 57728185999369) (lf 57728185999369)) (node (lf 114362766885004) (lf 738671709997269012) (lf 114362766885004) (lf 114362766885004)) (lf 16712130803)) (node (node (lf 26939175854093) (lf 864770297587777552) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132681310224) (lf 1008919572671742010) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728711) (lf 6936723459416915230756) (lf 1728711) (lf 1728711)) (lf 3326211)) (node (node (lf 3691241495) (lf 864777994168942620) (lf 3691241495) (lf 3691241495)) (node (lf 8120639543) (lf 14966587448) (lf 8120639543) (lf 8120639543)) (node (lf 1013431976446263456) (lf 801737494453698608) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506487)) (node (node (lf 106113677910169) (lf 9371702681051725103134) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 7674728314962298044424) (lf 106115691323553) (lf 106115691323553)) (lf 128108474212521) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 1144021517400522768) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 105563719991326) (lf 1400995) (lf 1400995)) (node (lf 14295801989) (lf 846764700405825550) (lf 14295801989) (lf 14295801989)) (lf 200118431989860)) (node (node (lf 2885787659) (lf 12885450816) (lf 2885787659) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 1008916274136809518) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53331750412361) (lf 8560136008302017871892) (lf 53331750412361) (lf 53331750412361)) (lf 136905708437736)) (node (node (lf 97317584773263) (lf 711652307900809240) (lf 97317584773263) (lf 97317584773263)) (node (lf 4094058533) (lf 116561118134336) (lf 4094058533) (lf 4094058533)) (node (lf 15101272277) (lf 1098968476816965668) (lf 15101272277) (lf 15101272277)) (lf 3424537)) (node (node (lf 88520954929289) (lf 139646432821276) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550600218) (lf 1004407182454145074) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 1098976173398360114) (lf 1990819) (lf 1990819)) (lf 3359055))) (node (node (node (lf 13221568645) (lf 107214597963804) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707719) (lf 927833887449923624) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 7010564466812788293646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1144045712696983758)) (node (node (lf 15944059559941) (lf 17046986878) (lf 15944059559941) (lf 15944059559941)) (node (lf 103365905563788) (lf 864791188308705334) (lf 103365905563788) (lf 103365905563788)) (node (lf 679955) (lf 846768000148668454) (lf 679955) (lf 679955)) (lf 2048244)) (node (node (lf 10403094675) (lf 7822239225953552613400) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172407341076) (lf 9371900865823608832078) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 1007691) (lf 7010564480006927826982) (lf 1007691) (lf 1007691)) (lf 3178789)) (node (node (lf 3959676955) (lf 900825483422728220) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956079) (lf 8559955857719852957704) (lf 69823350956079) (lf 69823350956079)) (node (lf 15369543845) (lf 855787290541670460) (lf 15369543845) (lf 15369543845)) (lf 3391835))) (node (node (node (lf 10134610055) (lf 100066497314862) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174537) (lf 9150449844055423057960) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663051) (lf 87970862792724) (lf 1663051) (lf 1663051)) (lf 16443662549)) (node (node (lf 87420906365063) (lf 711647909854298128) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770711055) (lf 9150593966940080570422) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098995421161226388) (lf 107762877497400) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523817057)) (node (node (lf 954846693886673028) (lf 9371846792941266337816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968418983) (lf 116007872430092) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 6936768498711723900970) (lf 794719) (lf 794719)) (lf 3211569)) (node (node (lf 86441664369572064459407374) (lf 15033171996) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105565935550622) (lf 7674638242969750470664) (lf 105565935550622) (lf 105565935550622)) (lf 1908841) (lf 3309929))) (node (node (node (lf 92919001325703) (lf 12214255651) (lf 92919001325703) (lf 92919001325703)) (node (lf 97318121824393) (lf 12214255662) (lf 97318121824393) (lf 97318121824393)) (node (lf 13960249484) (lf 765693304271880212) (lf 13960249484) (lf 13960249484)) (lf 17114783987)) (node (node (lf 26939175837705) (lf 105562780467216) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 14227767354) (lf 12953460881) (lf 12953460881)) (node (lf 1826967) (lf 6936741473815424745508) (lf 1826967) (lf 1826967)) (lf 3326217)) (node (node (lf 10268893319) (lf 1116979577059786780) (lf 10268893319) (lf 10268893319)) (node (lf 66524279136281) (lf 122606552809508) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 936845484885475376) (lf 843877) (lf 843877)) (lf 3506491)) (node (node (lf 123708011454623) (lf 1008893184392413214) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115624206496) (lf 9002947931467330224136) (lf 106115624206496) (lf 106115624206496)) (lf 1049465172316979368) (lf 3187075))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 8264961087021922041886) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663171) (lf 6936741460621285212172) (lf 1663171) (lf 1663171)) (lf 7315742763)) (node (node (lf 92919001325701) (lf 475171) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 113254932627502) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 801722101290909716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2039929)) (node (node (lf 10035389073414974177288) (lf 9371954874934276915216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3691405331) (lf 16643981370) (lf 3691405331) (lf 3691405331)) (node (lf 1777753) (lf 8560081973902582349860) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 12282224791) (lf 11274616860) (lf 12282224791) (lf 12282224791)) (node (lf 8120639529) (lf 950357389318963242) (lf 8120639529) (lf 8120639529)) (node (lf 1925349) (lf 8560136023695180660784) (lf 1925349) (lf 1925349)) (lf 3440961))) (node (node (node (lf 2483101701) (lf 878307490654584856) (lf 2483101701) (lf 2483101701)) (node (lf 15369314469) (lf 8265096195010743402526) (lf 15369314469) (lf 15369314469)) (node (lf 15503794375) (lf 6936723447322287325198) (lf 15503794375) (lf 15503794375)) (lf 61030076637231)) (node (node (lf 10403029131) (lf 1008922877850550356) (lf 10403029131) (lf 10403029131)) (node (lf 12685025451) (lf 1144027563506122798) (lf 12685025451) (lf 12685025451)) (node (lf 15101206735) (lf 747687708834709540) (lf 15101206735) (lf 15101206735)) (lf 2056315)) (node (node (lf 114909770817677) (lf 6715371531134182948888) (lf 114909770817677) (lf 114909770817677)) (node (lf 7852154901) (lf 9371954901322555981888) (lf 7852154901) (lf 7852154901)) (node (lf 16711950553) (lf 8781496945983028166692) (lf 16711950553) (lf 16711950553)) (lf 3391773)) (node (node (lf 720660063086346376) (lf 1008906378532012060) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362575901) (lf 1044951124644003900) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 855787287454646328) (lf 7047258149) (lf 7047258149)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 116561319460892) (lf 13221666949) (lf 13221666949)) (node (lf 1035920284480454790) (lf 7084369471799921393704) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035269) (lf 7010609502809062080526) (lf 128107132035269) (lf 128107132035269)) (lf 16443662515)) (node (node (lf 9731940485) (lf 9371630615761105649680) (lf 9731940485) (lf 9731940485)) (node (lf 26941189349391) (lf 7379562420672666271798) (lf 26941189349391) (lf 26941189349391)) (node (lf 1744981) (lf 96767761121328) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 954846689523875864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 9371954912317672259668) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827019) (lf 936839987327336486) (lf 1827019) (lf 1827019)) (lf 3162407)) (node (node (lf 10478020865789331144716) (lf 1116998268757737500) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576082975) (lf 6936714436824497684488) (lf 34638576082975) (lf 34638576082975)) (node (lf 6912794663) (lf 8560226102284798001212) (lf 6912794663) (lf 6912794663)) (lf 3440993))) (node (node (node (lf 7305658333200028598407) (lf 113260637044782) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 9150593959243499175976) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772278987) (lf 1071944682177413140) (lf 15772278987) (lf 15772278987)) (lf 1117027414004498644)) (node (node (lf 7600770206283894702214) (lf 819734300642885648) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622121) (lf 1008911876090232890) (lf 35737416622121) (lf 35737416622121)) (node (lf 974871) (lf 1044938478381236284) (lf 974871) (lf 974871)) (lf 211114286383168)) (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161174) (lf 116009215361044) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827023) (lf 1071950177184972842) (lf 1827023) (lf 1827023)) (lf 3391797)) (node (node (lf 105014031999119) (lf 1144050653250650140) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581121) (lf 1044909887320424456) (lf 1581121) (lf 1581121)) (lf 13282196222757367775272) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 1008911880453030032) (lf 864777994169171998) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115941660810297348) (lf 7674692288364302270476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846282987)) (node (node (lf 110512261243017) (lf 139646432919587) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 136347495383086) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405532717199) (lf 9002812830075578630164) (lf 131405532717199) (lf 131405532717199)) (lf 8121131065)) (node (node (lf 79724190736521) (lf 819738698689249304) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 109964048269376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973385241) (lf 801730900873592868) (lf 5973385241) (lf 5973385241)) (lf 3457297)) (node (node (lf 31337759301641) (lf 3892690972) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279021593) (lf 116010288349232) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990887) (lf 8781505959779352690736) (lf 1990887) (lf 1990887)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 13087473688) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 9371954882630858309662) (lf 30239724216359) (lf 30239724216359)) (node (lf 15503777927) (lf 8781415869095107444750) (lf 15503777927) (lf 15503777927)) (lf 13503516619794991923246)) (node (node (lf 11476787339) (lf 15033172003) (lf 11476787339) (lf 11476787339)) (node (lf 12684976269) (lf 1144030862041055278) (lf 12684976269) (lf 12684976269)) (node (lf 123709085573265) (lf 846766900637040676) (lf 123709085573265) (lf 123709085573265)) (lf 13946306040905086091322)) (node (node (lf 114910844690577) (lf 9371702677753190219800) (lf 114910844690577) (lf 114910844690577)) (node (lf 3825508373) (lf 113263120072776) (lf 3825508373) (lf 3825508373)) (node (lf 16711884953) (lf 8781415882289246978086) (lf 16711884953) (lf 16711884953)) (lf 3522845)) (node (node (lf 972865490711134344) (lf 105557411708956) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356244527) (lf 7674476113383164837896) (lf 35738356244527) (lf 35738356244527)) (node (lf 7852564549) (lf 1098981670956531768) (lf 7852564549) (lf 7852564549)) (lf 3490133))) (node (node (node (lf 1006706695) (lf 139651063988252) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663461) (lf 864783491727310888) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013001) (lf 8781496933888400261134) (lf 119311039013001) (lf 119311039013001)) (lf 2007157)) (node (node (lf 43431850270727) (lf 79168729743376) (lf 43431850270727) (lf 43431850270727)) (node (lf 61026184060943) (lf 9371810780636921724982) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974726248130400632852) (lf 97867272749106) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 115457101795695841518534718)) (node (node (lf 46731190542357) (lf 1143997876692008984) (lf 46731190542357) (lf 46731190542357)) (node (lf 93694038668630720082395158) (lf 139653010145376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056395) (lf 7674692302657953431590) (lf 2056395) (lf 2056395)) (lf 3326247)) (node (node (lf 85837127663780156267462668) (lf 13422362652) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216672815) (lf 6936723444023752441864) (lf 69823216672815) (lf 69823216672815)) (node (lf 15638257831) (lf 8781695117560772362300) (lf 15638257831) (lf 15638257831)) (lf 3539297))) (node (node (node (lf 40134926016521) (lf 123156241842222) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061833) (lf 9372062974519473537064) (lf 31339370061833) (lf 31339370061833)) (node (lf 13624713357) (lf 738671706507608084) (lf 13624713357) (lf 13624713357)) (lf 8523800631)) (node (node (lf 927828394254614662) (lf 100065222246416) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11215908654132681310224) (lf 13422362682) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1777863) (lf 1071961175657136190) (lf 1777863) (lf 1777863)) (lf 3252619)) (node (node (lf 3691192343) (lf 9372062965723380514840) (lf 3691192343) (lf 3691192343)) (node (lf 4362543159) (lf 116010423418930) (lf 4362543159) (lf 4362543159)) (node (lf 12986944728738600517712) (lf 846770195682263082) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359031)) (node (node (lf 8191210140627843072142) (lf 8264898036627138740254) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806208975238779568176) (lf 846751503984590856) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 128108608430249) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 878285499884830736) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 1144001175226892318) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 6567707501054132387854) (lf 125908377215173) (lf 125908377215173)) (lf 15772246187)) (node (node (lf 7379454317793767399558) (lf 1008911876090257472) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 32438747488267) (lf 12885426222) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125297806) (lf 1098959680723943444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905775554793)) (node (node (lf 88520417992841) (lf 1116976278524887064) (lf 88520417992841) (lf 88520417992841)) (node (lf 3825623077) (lf 113262583201856) (lf 3825623077) (lf 3825623077)) (node (lf 8120901705) (lf 936838887815708708) (lf 8120901705) (lf 8120901705)) (lf 3424531)) (node (node (lf 10330573028832560988168) (lf 123151745138716) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94902964506261946789871642) (lf 846773493344731184) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925315) (lf 855781789896474674) (lf 1925315) (lf 1925315)) (lf 3424585))) (node (node (node (lf 9463472261) (lf 107213658325020) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952419553314) (lf 819747494782418984) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 8781442890692871716878) (lf 57729259970569) (lf 57729259970569)) (lf 131407344877774)) (node (node (lf 7453250302387237781643) (lf 1144037463741677664) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12684927117) (lf 16643981358) (lf 12684927117) (lf 12684927117)) (node (lf 123709085524113) (lf 1098968479770247204) (lf 123709085524113) (lf 123709085524113)) (lf 17114816755)) (node (node (lf 7674638256168252833928) (lf 10200924184) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7852236837) (lf 139651399532616) (lf 7852236837) (lf 7852236837)) (node (lf 761883) (lf 8560081975002093977638) (lf 761883) (lf 761883)) (lf 3473695)) (node (node (lf 1946378259) (lf 475164) (lf 1946378259) (lf 1946378259)) (node (lf 35738356211743) (lf 666607515399782408) (lf 35738356211743) (lf 35738356211743)) (node (lf 15638241445) (lf 134148204101688) (lf 15638241445) (lf 15638241445)) (lf 3473751))) (node (node (node (lf 9597689991) (lf 92369915854888) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 7822284270745919422504) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560262138234951729288) (lf 765699907515662356) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7852564565)) (node (node (lf 43433863667727) (lf 1143993478645252112) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743823) (lf 116560447045686) (lf 34637770743823) (lf 34637770743823)) (node (lf 1098997070630109380) (lf 1098976176351641650) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1148555360443547838)) (node (node (lf 117108257235091) (lf 105563317338136) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 950373879711924232) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321749) (lf 8781505954281794551846) (lf 6510321749) (lf 6510321749)) (lf 3326251)) (node (node (lf 10551960982613777399830) (lf 14227767324) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117047) (lf 7674611221371986198536) (lf 140200686117047) (lf 140200686117047)) (lf 16577781927) (lf 3178857))) (node (node (node (lf 79791760605869319544422404) (lf 136352529055790) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 927841584031383598) (lf 97318121824421) (lf 97318121824421)) (node (lf 114362766885004) (lf 9002749779680795328532) (lf 114362766885004) (lf 114362766885004)) (lf 17114800375)) (node (node (lf 44531361898509) (lf 9664151568) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369129474381381648) (lf 13825065018) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 2023635) (lf 7674593222366639472676) (lf 2023635) (lf 2023635)) (lf 3350935)) (node (node (lf 3691175943) (lf 927828389891653660) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558553) (lf 950352990869733412) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709958062240) (lf 6936777509209513541680) (lf 123709958062240) (lf 123709958062240)) (lf 3359035)) (node (node (lf 123705863954585) (lf 819741997224280094) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557105825) (lf 8560226073697495678984) (lf 106115557105825) (lf 106115557105825)) (lf 136904835670185) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 89620398440472) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 9150449838557864919070) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 1071944681774759950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 24428519530)) (node (node (lf 1812062219) (lf 13087801408) (lf 1812062219) (lf 1812062219)) (node (lf 10994736881380117200906) (lf 13422362670) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535523123217) (lf 846758101054357524) (lf 44535523123217) (lf 44535523123217)) (lf 136905708437720)) (node (node (lf 114909770817679) (lf 7084261376612771282968) (lf 114909770817679) (lf 114909770817679)) (node (lf 4094058517) (lf 9150539929242110165056) (lf 4094058517) (lf 4094058517)) (node (lf 14564368585) (lf 7010609514903689986084) (lf 14564368585) (lf 14564368585)) (lf 3473689)) (node (node (lf 88520954912905) (lf 100059450884124) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 936846585403932722) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 7010609522600271380530) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408207))) (node (node (node (lf 10000375941) (lf 10939219996) (lf 10000375941) (lf 10000375941)) (node (lf 127005875314855) (lf 954855485616799784) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 8781451897892126474254) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1990771)) (node (node (lf 1206973497100812292) (lf 17047249022) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103365502861452) (lf 1008906378532044854) (lf 103365502861452) (lf 103365502861452)) (node (lf 1745107) (lf 855775199403425830) (lf 1745107) (lf 1745107)) (lf 16779215036)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950966112292) (lf 123159127523406) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 614427) (lf 7674647266661679644710) (lf 614427) (lf 614427)) (lf 3195173)) (node (node (lf 10671579283) (lf 927847081589604380) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 87970057486344) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944167) (lf 8781505966376422457404) (lf 7449944167) (lf 7449944167)) (lf 3490139))) (node (node (node (lf 11208351879) (lf 10939220014) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999399) (lf 9371810772940340330536) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302214667) (lf 846764700808478740) (lf 5302214667) (lf 5302214667)) (lf 16712114405)) (node (node (lf 113809185431687) (lf 86871082516496) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585063) (lf 9371954895824997842998) (lf 61027123585063) (lf 61027123585063)) (node (lf 729159) (lf 114359947362360) (lf 729159) (lf 729159)) (lf 8523817025)) (node (node (lf 116558434312338) (lf 7822347312344609701912) (lf 116558434312338) (lf 116558434312338)) (node (lf 105015642742935) (lf 950340894765252622) (lf 105015642742935) (lf 105015642742935)) (node (lf 778319) (lf 7674638261661448142890) (lf 778319) (lf 778319)) (lf 3244337)) (node (node (lf 88521357615247) (lf 1117015860944044060) (lf 88521357615247) (lf 88521357615247)) (node (lf 139650863194294) (lf 8560081958509419560968) (lf 139650863194294) (lf 139650863194294)) (lf 66527500738633) (lf 3342697))) (node (node (node (lf 110511187370119) (lf 12215148598) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289447) (lf 1116992771199516718) (lf 128104984289447) (lf 128104984289447)) (node (lf 61028197523471) (lf 6936741465019331723284) (lf 61028197523471) (lf 61028197523471)) (lf 17114783975)) (node (node (lf 44531361882121) (lf 9150449830861283524624) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751733905) (lf 1144030862041055290) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023623) (lf 6567833613938326896676) (lf 2023623) (lf 2023623)) (lf 3178765)) (node (node (lf 12282175639) (lf 1144001175226662940) (lf 12282175639) (lf 12282175639)) (node (lf 4362543145) (lf 1004407181514620964) (lf 4362543145) (lf 4362543145)) (node (lf 876645) (lf 1044931877552980016) (lf 876645) (lf 876645)) (lf 3522875)) (node (node (lf 106113677861009) (lf 10603577374) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115489988768) (lf 6936615359831718608908) (lf 106115489988768) (lf 106115489988768)) (lf 9150634525732254580904) (lf 3195259))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 100066161770526) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 6936768482219049484300) (lf 1613893) (lf 1613893)) (lf 8255299691)) (node (node (lf 92919001391241) (lf 1335354) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104984289417) (lf 116553870164014) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405666967755) (lf 6936777493816350752788) (lf 131405666967755) (lf 131405666967755)) (lf 66528440393785)) (node (node (lf 10035389090457605750796) (lf 136349106503696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3959840787) (lf 17046683706) (lf 3959840787) (lf 3959840787)) (node (lf 6510288981) (lf 801730897383931940) (lf 6510288981) (lf 6510288981)) (lf 3375377)) (node (node (lf 12282159239) (lf 1116985074618007580) (lf 12282159239) (lf 12282159239)) (node (lf 8120639513) (lf 116009885696042) (lf 8120639513) (lf 8120639513)) (node (lf 1990885) (lf 846773494217146416) (lf 1990885) (lf 1990885)) (lf 3506497))) (node (node (node (lf 4630585349) (lf 954852741401444376) (lf 4630585349) (lf 4630585349)) (node (lf 15369281669) (lf 116558836432926) (lf 15369281669) (lf 15369281669)) (node (lf 13490512007) (lf 7010510423617259749390) (lf 13490512007) (lf 13490512007)) (lf 61029808201775)) (node (node (lf 11476770955) (lf 14228414548) (lf 11476770955) (lf 11476770955)) (node (lf 11879669901) (lf 1008922871206674478) (lf 11879669901) (lf 11879669901)) (node (lf 14027448465) (lf 792723705108496420) (lf 14027448465) (lf 14027448465)) (lf 8523833403)) (node (node (lf 97317584773257) (lf 7084306412609045069848) (lf 97317584773257) (lf 97317584773257)) (node (lf 4094107685) (lf 136352327729216) (lf 4094107685) (lf 4094107685)) (node (lf 15101272217) (lf 9002857874867945439268) (lf 15101272217) (lf 15101272217)) (lf 3440925)) (node (node (lf 7969714099905612644488) (lf 12214255644) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581245) (lf 1044957721713770556) (lf 1581245) (lf 1581245)) (node (lf 7852630117) (lf 1044938474622779448) (lf 7852630117) (lf 7852630117)) (lf 3391829))) (node (node (node (lf 13221798021) (lf 123158389325852) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 100066832859176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912455598217) (lf 7674692289463813898254) (lf 114912455598217) (lf 114912455598217)) (lf 16577880243)) (node (node (lf 1187981) (lf 711647907975233552) (lf 1187981) (lf 1187981)) (node (lf 61026184060971) (lf 8265006136212335362102) (lf 61026184060971) (lf 61026184060971)) (node (lf 64327135043605) (lf 846773497706807344) (lf 64327135043605) (lf 64327135043605)) (lf 8523800687)) (node (node (lf 1220629) (lf 1008889885857628184) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 136353669906516) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056415) (lf 1044926379994841126) (lf 2056415) (lf 2056415)) (lf 3211559)) (node (node (lf 10478164980977407000588) (lf 1144019866924613660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705583) (lf 8560027915313891016712) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040927463) (lf 936852083834486844) (lf 16040927463) (lf 16040927463)) (lf 3473761))) (node (node (node (lf 1122313) (lf 113262784528430) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 9371954888128416448552) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 1098966279941685268) (lf 15772246155) (lf 15772246155)) (lf 2023543)) (node (node (lf 927820697673220230) (lf 9664053264) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 26941189333009) (lf 12885426234) (lf 26941189333009) (lf 26941189333009)) (node (lf 103367511432038938879508502) (lf 103364831313980) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3187075)) (node (node (lf 1677910035) (lf 123155503644696) (lf 1677910035) (lf 1677910035)) (node (lf 1107986125593821334) (lf 950352989795991572) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2089183) (lf 7010609518202224869418) (lf 2089183) (lf 2089183)) (lf 3424565)) (node (node (lf 8191075032088930599054) (lf 756691601904173086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356228145) (lf 7010609499510527197192) (lf 35738356228145) (lf 35738356228145)) (lf 13282196222757233557544) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3244417) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 1008893184392511518) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 8560136003903971360780) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16040943819)) (node (node (lf 6198790635083801870468) (lf 954868685058244672) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044931881915957384) (lf 139646432919598) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131405532684431) (lf 846758097833099284) (lf 131405532684431) (lf 131405532684431)) (lf 66528306077753)) (node (node (lf 88520417992845) (lf 864774695634042904) (lf 88520417992845) (lf 88520417992845)) (node (lf 133052920774802) (lf 9150485886046581620800) (lf 133052920774802) (lf 133052920774802)) (node (lf 6510288969) (lf 9002812838871671652388) (lf 6510288969) (lf 6510288969)) (lf 3490065)) (node (node (lf 10330428896601853558792) (lf 105557411610652) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 122607358115888) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 8560226095687728234544) (lf 1892547) (lf 1892547)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 1144021517937393688) (lf 2483200005) (lf 2483200005)) (node (lf 30239724199943) (lf 136350046027806) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486430125394151096454) (lf 6936768483318561112078) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203773485263)) (node (node (lf 13624270987) (lf 15033720928) (lf 13624270987) (lf 13624270987)) (node (lf 12685025445) (lf 15033172014) (lf 12685025445) (lf 12685025445)) (node (lf 15101206729) (lf 855774099891798052) (lf 15101206729) (lf 15101206729)) (lf 2089211)) (node (node (lf 6493974569610265067656) (lf 927825091356901400) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852204069) (lf 116561655005256) (lf 7852204069) (lf 7852204069)) (node (lf 761939) (lf 792724797640802342) (lf 761939) (lf 761939)) (lf 3359007)) (node (node (lf 972865490711117960) (lf 109955995090972) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738356244511) (lf 6936615357632695353352) (lf 35738356244511) (lf 35738356244511)) (node (lf 6778560549) (lf 1044939574134423608) (lf 6778560549) (lf 6778560549)) (lf 3539285))) (node (node (node (lf 2617319431) (lf 10940039198) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174565) (lf 1008898681950650408) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 8781505941087655018510) (lf 128107132035209) (lf 128107132035209)) (lf 66528306159701)) (node (node (lf 25840603766799) (lf 864770297587531792) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637770743847) (lf 109963377180726) (lf 34637770743847) (lf 34637770743847)) (node (lf 102762974708232082422267924) (lf 846774597218435122) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 140204578824383)) (node (node (lf 5704458261) (lf 7379562404179991855128) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855654) (lf 139654620758136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1663131) (lf 8560136018197622521894) (lf 1663131) (lf 1663131)) (lf 3162411)) (node (node (lf 10478164998020038557708) (lf 1144024264971190300) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 69823216672799) (lf 7674593206973476683784) (lf 69823216672799) (lf 69823216672799)) (node (lf 16577847527) (lf 9003056046445689634876) (lf 16577847527) (lf 16577847527)) (lf 3162467))) (node (node (node (lf 40134926082057) (lf 123158389325870) (lf 40134926082057) (lf 40134926082057)) (node (lf 57728186064937) (lf 100059450884142) (lf 57728186064937) (lf 57728186064937)) (node (lf 14027366541) (lf 6936714443421567451156) (lf 14027366541) (lf 14027366541)) (lf 7986798647)) (node (node (lf 1187857) (lf 9150404794865009737744) (lf 1187857) (lf 1187857)) (node (lf 1369129474381430824) (lf 1117002666804314170) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 2023641) (lf 6494001601647080685604) (lf 2023641) (lf 2023641)) (lf 3293443)) (node (node (lf 2080563219) (lf 756691601501437980) (lf 2080563219) (lf 2080563219)) (node (lf 3825655849) (lf 122607493185586) (lf 3825655849) (lf 3825655849)) (node (lf 123709622460577) (lf 8781496949281563050026) (lf 123709622460577) (lf 123709622460577)) (lf 3408183)) (node (node (lf 8191210140077751713934) (lf 92369580261406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421873) (lf 8781496930589865377800) (lf 106115691421873) (lf 106115691421873)) (lf 136904835899593) (lf 3211639)))) (node (node (node (node (lf 1204363) (lf 107212047613968) (lf 1204363) (lf 1204363)) (node (lf 1351843) (lf 7822284265248361283614) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 666610813934665742) (lf 117111478853765) (lf 117111478853765)) (lf 1126030764498567338)) (node (node (lf 7379454317793767399556) (lf 12885426211) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 58827831894059) (lf 1116998268757737518) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092016033906830) (lf 7010609506107596963860) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 136905641238745)) (node (node (lf 97316511015049) (lf 1143997876691763224) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825623061) (lf 9150512907644345892928) (lf 3825623061) (lf 3825623061)) (node (lf 5973286937) (lf 1044925280483213348) (lf 5973286937) (lf 5973286937)) (lf 3375385)) (node (node (lf 10330573028832560971784) (lf 376860) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124558541550665770) (lf 1004406082808283184) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925283) (lf 936846584397103154) (lf 1925283) (lf 1925283)) (lf 3457353))) (node (node (node (lf 10000343173) (lf 10939121692) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 92362869424168) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 801718802756026382) (lf 57729796874249) (lf 57729796874249)) (lf 139654017663182)) (node (node (lf 1155085) (lf 16644333688) (lf 1155085) (lf 1155085)) (node (lf 103365905563812) (lf 17046683694) (lf 103365905563812) (lf 103365905563812)) (node (lf 1008921229322158224) (lf 801732003874881574) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114816747)) (node (node (lf 82814444134824463330082835) (lf 1143997876691910680) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852236821) (lf 9372062992111659581512) (lf 7852236821) (lf 7852236821)) (node (lf 680011) (lf 8781442903887011250214) (lf 680011) (lf 680011)) (lf 3490079)) (node (node (lf 1946378251) (lf 136347495383068) (lf 1946378251) (lf 1946378251)) (node (lf 69823350956087) (lf 6936642379230459625480) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547845) (lf 7674701321951836094524) (lf 16443547845) (lf 16443547845)) (lf 3539287))) (node (node (node (lf 11208302727) (lf 819747502097350696) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 8265006128515753967656) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769480) (lf 792721505279934484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16712114419)) (node (node (lf 81604190059559036492267526) (lf 711647909048991760) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61027123585067) (lf 9150539923744552026166) (lf 61027123585067) (lf 61027123585067)) (node (lf 972894631594852500) (lf 103364830920760) (lf 972894631594852500) (lf 972894631594852500)) (lf 1148555359906676926)) (node (node (lf 117108257235077) (lf 9150449835259330035736) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841239) (lf 1004417075240370184) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510321693) (lf 8560226090190170095654) (lf 6510321693) (lf 6510321693)) (lf 3457327)) (node (node (lf 10551960982613777399822) (lf 1117009263874179100) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117023) (lf 792708304966385672) (lf 140200686117023) (lf 140200686117023)) (lf 15503777959) (lf 3211625))) (node (node (node (lf 84122371432583) (lf 139648916504622) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 954863182198259758) (lf 92919941079177) (lf 92919941079177)) (node (lf 13960298636) (lf 747678905762365460) (lf 13960298636) (lf 13960298636)) (lf 16712130791)) (node (node (lf 26939175854089) (lf 1116971880478621712) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460905) (lf 1117005965339246650) (lf 12953460905) (lf 12953460905)) (node (lf 1728663) (lf 8560036937906308562980) (lf 1728663) (lf 1728663)) (lf 3547567)) (node (node (lf 10268893331) (lf 1008893184392282140) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023607) (lf 950356289404665892) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709957996704) (lf 8781451916583824146480) (lf 123709957996704) (lf 123709957996704)) (lf 3391803)) (node (node (lf 106113677910161) (lf 86865311285278) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115624304816) (lf 936823496532164616) (lf 106115624304816) (lf 106115624304816)) (lf 1117020816129425608) (lf 3449251)))) (node (node (node (node (lf 7158066364012550996100) (lf 107212584484888) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 9371810767442782191646) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 738668407972724750) (lf 1630279) (lf 1630279)) (lf 200118431989860)) (node (node (lf 2885804043) (lf 954873083104755784) (lf 2885804043) (lf 2885804043)) (node (lf 15771984011) (lf 1144024264971190318) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412305) (lf 8781496937186935144468) (lf 53331750412305) (lf 53331750412305)) (lf 1121531563521933528)) (node (node (lf 88520417976457) (lf 8264852997332330070040) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236851) (lf 9371900858127027437632) (lf 7852236851) (lf 7852236851)) (node (lf 16711885013) (lf 7231970443788607258660) (lf 16711885013) (lf 16711885013)) (lf 3490073)) (node (node (lf 119307817394325) (lf 864791188308672540) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362575931) (lf 122608297689144) (lf 4362575931) (lf 4362575931)) (node (lf 1876069) (lf 8560136024794692288562) (lf 1876069) (lf 1876069)) (lf 3440975))) (node (node (node (lf 11074117765) (lf 107215269134364) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298439) (lf 11274666024) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107132035271) (lf 846754799298215950) (lf 128107132035271) (lf 128107132035271)) (lf 8255348851)) (node (node (lf 1206980094170578948) (lf 684626312090026000) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 103365905514636) (lf 12214288438) (lf 103365905514636) (lf 103365905514636)) (node (lf 1728707) (lf 1044926383753330726) (lf 1728707) (lf 1728707)) (lf 2048188)) (node (node (lf 10403111059) (lf 9150404799263056248856) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950966112276) (lf 136353267253326) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1007643) (lf 8781451911086266007590) (lf 1007643) (lf 1007643)) (lf 3227941)) (node (node (lf 10671579275) (lf 954868679756480540) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148527) (lf 846764700003172360) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047274535) (lf 9002866895261339729980) (lf 7047274535) (lf 7047274535)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 13086703662) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 8265096200508301541416) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695947) (lf 882793497827508244) (lf 1695947) (lf 1695947)) (lf 16712114389)) (node (node (lf 113810124972175) (lf 9150296708473952649232) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049777679) (lf 136351656640566) (lf 61026049777679) (lf 61026049777679)) (node (lf 974937) (lf 127554087092280) (lf 974937) (lf 974937)) (lf 8523620417)) (node (node (lf 954846693886673028) (lf 8265069170114444247064) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322663) (lf 116008006647822) (lf 135802505322663) (lf 135802505322663)) (node (lf 1040479) (lf 801734195918815274) (lf 1040479) (lf 1040479)) (lf 3260721)) (node (node (lf 105014166282395) (lf 1144037459110920220) (lf 105014166282395) (lf 105014166282395)) (node (lf 1144019871287656606) (lf 7674647250169005228040) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 66527500509225) (lf 3178861))) (node (node (node (lf 110512261111943) (lf 12214362166) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402121) (lf 1144014369366392878) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465414) (lf 6567833605142233874452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114783927)) (node (node (lf 44533509398541) (lf 109960827043856) (lf 44533509398541) (lf 44533509398541)) (node (lf 105564995911824) (lf 15033172026) (lf 105564995911824) (lf 105564995911824)) (node (lf 1630359) (lf 792723698129174564) (lf 1630359) (lf 1630359)) (lf 3244301)) (node (node (lf 10671546515) (lf 92362064068636) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 1044957720103157796) (lf 4362543129) (lf 4362543129)) (node (lf 876647) (lf 1071953475719856176) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 123705863905425) (lf 1116979577059917854) (lf 123705863905425) (lf 123705863905425)) (node (lf 565315) (lf 720657313635139596) (lf 565315) (lf 565315)) (lf 1117020816129196200) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p23647 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x167e28e8502891f0114269816087cf1a6c27786a287271fc43ec42c38ea61d2470a41e583ca038a14cc6130aa508d63f887e284671bdc39042278a9a11da10ac0630a0502fe2e385fa81371864177804b0fc100a63028213013600a2057c05d0489012e3ff875a805b090412180110b160a82014ce19053500860258021017e2fea010c04b042e00b41148043177200fc5d68021001616ec5f983ff042a00a42d68325066e2f7c5f48309055208cc5ea86f101360a6c0e1878a805b16e45fd802d175a0ad41f3402d80960b0c5ea802917ee16e45fd86f1044e167c2c185bb17e60ffc10a8217005a026c30d87df0fc61b9c376874f0f1a0a6c2078e0b098a131c1228bb900260582025cbe317ee08d45ef86fd17aa085401482170c0a0a645f482b5175a026c0578bfb06622ee409e830904660a6c3a787510dce1ba43ac8747009502be37e8bd5046a2f7c14c8be9056a2eb404d8605049608540148bdb042e1914185823305361d3c3738759015e18f211acbe306322fec18b8bb9042a1bf411a8bd5071e2fa415a8bad01362fdc3028be307262fc41118225049600a45ed821716aa2d5c380827917ea168430d87df0fc21b9c374874f0fae0a6c16282c717662fe402e85d304920d741af848f0e8a1994350852d02c51d165fa85990d22179423d843108391c065ea86051c160a6c3a786e70eb218f237ec2a917d20a647138bde8deb1bd43f342998dfa04f414c46fd842e38a22d3c7fb0e89085610b8213042a2f545ef8be305522fa4194832b1772387c5fd42c3817e0b0c5fd42999c362ee211ac2350b762fcc1ff821717ee02fc5fd85a70de20b0c5ea82990452008401f8043175a2ee404d878b03860a7214cc235017e2fec1618bd50de22fdc2d38029042e161c37e8bad056a2fa418f833717be2ee46f0830d0fbe08cc373874f05311bf604d8e2e8b77085c02385bb04511bc605f8bfb17ee18145ea82c385520f9a05fcbf7042e16e41148021007e011c0218bad17e62ee405f86051c4902fe5fb85a907fe186c3f187e50dda1bc43c68701081e054c05f809b1c4908d60148bdb04960b0c5ef8e3117c61bf45ea829917ee1d3c3a886050dce1ba43ac87df0e8e0bbc30d836d0af6168411a8bf504f22f3a3a4c6ed0e9138c61618bdf0052389c5ea8e0b04f22f8c5fa831317d20ad45d68bf7013616843028e2f9c320a72713cbe30dfb0c4c1548be8891f1344269850308a6017e201805f091e174421743e79c4e2fa2119cbd504662f6a161ce2f17aa1bf45dc813d00522f6c10b8e1d06122fec5f1832b17d20ad45d68bf70136181414e874f0ea21b9c37487590e8e012c119ce0b05860d545f8404b97c604f410b830f0c9216641848043049600a45ed804b015f0d545f883e705dd012e1a18b5516ae2f3c119804b00a2007c0578bb29c5f1bf45dc813d042e0aa45f48e299c3a38a2716c2ef1c571d143fd87589c532fec713c32b17c51bf637e8e2597aa0aa45f48e1b86522f8a3e7c017061d1bf637e8be285330a643028bf68dfb0a4c014832917d20ad45d68bf70136181414e874f0dce1d643ef863d04f22fd42d086188c7b092c5ed8e0b07d60bba30fc7ff0ea111d620080470b7610720e1c7fb0e9d00a610b82af05620a8c5fb8be9175a2f5437e847517e616ec114828317c600a45dc81c302c2134c1958bfa838704f41898bde80532fd42d08bad17d200a40e1809b0c0a187c05f87e50f7e1c0223ac2b1175a00b45fb85a907fe0abc5f482a317aa1bf404d86050426085c23a82290b0e16e45fd861f0fbe1f8c37386ed0e9e1e3414e840f071e131c5ef8e1b177111d61588bf70b520abc1518bd50c0a085c125827505060be45e78bf50b7e11d4373848d8fbe187a23acbf7175a16a420383ff013618141098be90e8a1d3c3e78e1505360a742c08bb305a60e3c31e8bf917be0c3c009801701ce123423a46fd81361814109821700160084023804317e62ee41ff85a9038602fc37e86ff0dce1bb43a7878d053a103c1c784c717be38745fd4e238fc638863f8873e9c3f04f470ec645061d386e09e830e8f171bf43c580bf02a6103a3e8c6ed0fa2160270cc61b0e9e1fec3ef4e178a3615ca70ac21300a20b4411b4e13900a1cba075c4e70e661fdc3d940e981d200440754e11945e241c0688b3e9c1f0a3c14485b50bed38360598552815f02ac05785528c03180451047978fda1e5a705cbcf17b60b045ea4e098ac6148c25a85729c0f005400385b7083918064f785df145d17fe30085830bfd381617489349c07158c25e851b0a0538062b185250ae937fe2b184a508be124a6fec6110c69377e6ef81ef08b306fc00f445388b213b42294dfb8c1e18342a94df988ca154c30684969bef14ac0d54df58a5606b22f3c8010f4d17962f3857b0bc937ce3d487f70e4d37c639288010f8537be1d2838107d937b62b2842308be128c2494deb8ac612bc2b84bc997922f5c12e8bdc8c73184415046378c72162c31b4de9832a379e39788050e2d379629681ac9bc71cdc3e5880a835f06e41d18398834b06bc27881a49bc3181430c4ddf82fe06f40f74ddd8b6217da6edc561036602a26ecc36d0756375e181835081530ed4054493f927e0dfc1b88aca927f255c1b6893e815305cc0ea40a5814a02a42a9430d827a0c326eac20f0441) (q (ReplayFast.packedGroup 6 0x1ffc356473d8ffe1cf23dfc7ff0fc11c363f6870c8e271fdc38941378fee04da3dec7f70fe91d9e3fb87668f6720043d946f390021bca3b2c8010ec91ed640287b48eeb20143ba477f8efe204a3ddc77f0fd51ee63bf87dc8f1f1dfc3c747058f7e1c1237cc7bf0df11ede3f488108d5b1ff435646718fde19c22c0c7d30b0115063de85408f6b1ee42a047b38f761502273c7b509cd1c563db84e68e271ecc27341378e2a04da379c713026d001637980048dd71bac0024f058b7e08e610882389e0705cc0eac56103a93c06289856d8ab615b277fc0170c79394e28e8e529dfb05e40f440a98ac202a25fdc56717f5398e2b18e629d9714b476545758ace15d2351c5d50d451d1e1098746815f08640574e1d843a387231cc21b0c7108a610b8228883b100420e464b8982192a0a2c4c30289091e10c82468493086412445778ac615da2b8c5630ae1091610c82448487086412142418432090226dc4bd09b5135e25e84d68927159424945798ac615e2217c403085d0a8610d82a0892b159424a44918aca124224bc565092d1b4e2b386d28daf159c36b430b843a0c2a186c21d06193bee0be8de483db15a40f641e78ad2079a0f4c56903d107ae2b481ea8dab159c36a46d98ace1b622b9c5230ae51d1610c87449df305dc0d341ef8ad207ba76ac51f1da93bde1d48ed2884b10942814ef583a614f42404bb38a26156c0ca8e6117653bce22f84769cb705a472d4ef1806a023a777c12901293bb62c685f8882b12f4331841497f719f45fd4eeb8d5e1f9a774c5650846140a773c33106723442772ce870e613b8e0d481ad02aa3a3a718c5691c613b8622085028ae7158c25785728f1b19d435042358c3608d43c64edf82fa06aa748ce910d253b7606c80db003d3b6e725818e9db307d40d44ed78966081276ac65f0d393b4e2b0816903a93b462ac814d1c993b3e0a3818e9c5f1acc358859c8f2b1fdc3ca44cb897205347268df309951cde39b8e2f07d93b0676083ec8e5b1e243964ecd8ab205340c78e491c993866393871b031d1c9639287c28eef38643bb4ecb8cf21a82764c6a7078639ca392c8010e4a3a7a3f3c56907b21f9a763c0c5003d3b1625c84ca9d87156470b4ec197e21e0a75fc42108753af63cd870689b3147c26c4de18ab2378275dc52d0d393ae635085cb0a053ade33a869c8ddf00143df86ee9d6b05a40c94eb380d20652758c17d1be93abe5f887088f5b1f2c3d647118f121c426f5c18f0e171c6c385479b900a1e6a0cbc5231bd5063e0cb84e1031d3a162b181f51d093ab629f853303913aae38d878489b312f426c4ea989c2137c1a94ea78972142c0a986530ab21332729c4bd1ca52eb625e8bac9d4b177c28a806d0842127421d44d589e2140434e4415882a1352751c5670cea1b5270bc14b1c2d136632f84d89cf7143473d4bc99a6a09cc5e447578fda1d5a750ce4903253a7e0dc83a30296072274ec45f0aa50d8e0a985590ca637821b0c3610a020d8a74dc67f1c793a660be852103513a5e2b184b30aed3a5624580e89d2702246fa4e918bce1fca747c08100ee007a746c5670d5e19fc1ea86d49d1706ec744c35107321dbe3b78e8790021dda3b6c8050ed93a1629385748f6320143d884e69d0719ec33e859c9d030c6c6554e7f90121e863f687a09cfb01ac0ca4e7b829a064a73cc5630ae939de33583731bad39d62ac814d0ca6385a739c303035d39c619881909cdf17342fd4e6d814a007a735c6790d3939a603581909ccf143c250856c979f12f45e747398f121ce2732ccd719d60cbc6564e63896615ca3b8c7f70ee139863e2871b8fee1c6a72fc6770ce6167272ec4e70e2e20143d84e378ace0f5c0f485510da91cbe71b872e9cb7144c2ad81bb012e075272cc6b70d6a167272bc2d91b11395625e84d89ca7104426a4e5188be11ca727c4bd09a91f263e587c89c9b06e41d081c89c970724724cbf10e31391e0d9816917be075204bcde70325025604a8007012d39162ed86a09c87054c6f04e41829a378625c8de09c7f19d471ec5670d5e1b5271dc52d035138e61b883509c6f20143e04e358ad20f4c0c281e89c6714b45fc4e258ac63892718c1bf01b2079a70bc50d0972385a717c7cb0f0d200e40288029c5303c40e34e27832a0ca40c84e258a3e15d270fc561075e06ec0ea47a78f4e20043c94e1b82a607223d4c7f70f51386640088069c2f13340c98e0b8f4e200438c4df18f4e20043984de1899a1ea43fb872703912fee2e386d297f305f40d44bf78cae19742ce4bf58f961cda5f9cdf103912fc6400872497d31cbc402878097c706cc6ed8bdf83922f6e39788050e452f562b18e16979f147c26c4bb98a3e1a725d9c5130ad908860198220975b104426b4b57871614640ca4b558bae175428147fb8c2218ca3f3c67f0da90c3e2c9859702860c3a3f2c5970b16015c122471f8f961c7a3ecc5b10bf11cfe39f87f10fc61862025c04b0e791f3e29485028f1714b40d546a3843a191c1ad86a3048d1d46323869c8e9f08743e782a08e8f182c16c809f05350c4610e83108e8b173413e80ae8e43191434d470181c6016c28146fd827a0c2610e83088def1abc35e46f1813e0b4414d46ed8cf214a42fa869e881f0ffc20746e98b4e1cea373c427003d1a8e00983108d3704f431ec21d061d) (ReplayFast.packedGroup 6 0x5041ab8310a00b147c32f8e4ea007188c24b5001889216cc01d841c815704ec055801e8e5f1374271856d0e5e07527ffc18507a607dc0f641a78a4202040ab81a69ffb0a8405382be9ff71abc1d386be978f3fec68b8cf704b62f1a7fdcffb049e099c5e84ffb97ca09446a34ff98b6e1b0a7fbc4930c693fd60e085529fe706740474ff18d5e1afa7a2c5071e8930263488c089fdf07cc0f44f958a0e3e527f6c3a30fc13fae25285708403080473c476b8ca61daa7f4cfa30bf13e6e7cd87309fcf198c35d476b9d4e054c3d7876b06813f964db8303135132be66c8315195d3f8e580830315b53f860b68fc18a263f027efc01702c132367ef8c8d1a1e0cc46354c8d865e0cb46464fdf9b36321419c8d069fbb142c1b14fdb803600747414e918ca63a427ecc03d02c1073e006800f1d0507160e28535039d3f5e2418fd58a6215b276ec043008e135a29bc7350f421ccc2b080d108421c4c29b8480832714640c94cc39c9e330c72a46498616192432386d4998701140ac445996aa09220f5c2c5059a330a020c03d0082135a041cfc70105060e71786be81073b747e381ed03d6060c22c4079810601e400f4fd38146039a730ce611cf53cee2508f3a9fa31ee43a14fcf8a9a11c27e6c4f109fe11527e5c7c51009037621580dd09253f264a683c112813b9677283989f8f06f40bf81e89f8b3dc42054145837a05127e1c2cb0d993e3605d8f8c8ed33a9c0a983a306061da23edc6f90fb53f060a585571d413efe0de85529d433a8474f4fbd8db625aa7dbcfb70ee63d0a784c1831e11025e0a6850d0366025a71bce7909de13c471b44e78aba10842734e918a163a442664e178ab205b470b4fbb83663b4a7dcc51900d63c527dbc1731f6d1df63be87148ee72fd43b94f8b9f16076a7dbc3c11ced025e0b980971e05112e210844a9f6b13343b4c769067d1bfe71086fe9f673e8c2fb858d0cc93ec67d883d1078e28027d8c9f5079229ba7d7cfaf07860f3c4fb4faf87960efc1e68a149f5b05a404b8ed29e7701ac5d9444b80d63cea21fc44b087e140a7d5c5cb0b92140a7d4c55509993e9e35f86c30d6216e43324fa59c5e3e8e2d886c29f43037c0f347ad82da064a3b4c7ad0ed11dbe0b68303078619b4764876f06a13e7e163809a9f3b0bbc30fc61f0eb53ac60468eb09f13052c7c44f9b97e2072a7ccc1691e7a1ccc346871b1cf53e5e0e4872b0ef53e563978f829f270e340b1c069031d05760b1800b02b93e462e682489def3bdc1fb4e418a4a39aa714c169036614340a685591c8213343d287af1c261cb471481d28def0e7437b4df183aa37c42664f8f8c9a3ada7c6c0b908161e3c0024f8b9e5a1212713ce870e3606447138195062e0e627c4c37103253ace1c68eb29f0f1db438b4f8580ae3bc2036c06d02113e0e2aa856c9f031abc71f83f10d7d3dfe36a86d91d6e1a8435b86b51efb171c2d8859c9ef70f2c06781d89ef30f140eb45f38bda17cc2ce4f779c263cf27a0c0d11e82120a7bac5f50d413dce06881d29e7b06ec79e4f718f1e1d0a7b7c6310c5e16727b6c66b06e61a4a3d1c6d30daa188c1d487a309093dae0d981d49ed310bc28147a38f461ce40eb4f67880e11e27b2ce1303ad3d8e23086169ec3108c2484f5f9c5e1aea7aec07b02f61e2a7adc50103513d6602085b708393d5e06881d68d833ce43604f5597f617ea7a9c08703493d463578f4f8cea1b4a7a6c08703593d2e2f8859c9e931e843e34f4782f206b27a2c4cd0bce1f0c2b64f43878206ec7814f418a7a074a730ce6110093cfe1ec81e89e7b0f247694f3b82d203440c88f1d8e361faa26dc42101a2136c3f54e419c82133226dc795087510f628b864d09b6101c21e8f1d08713ce62a684789e6f08f434085d89e6b00ec0484ddf9bbe063a799c0911e63004c0ac4f2f8daa1b4c1d4862303b2120c796c7a10e693cae71785529e53153420384709e4f11c4020841c9e4b3a9c705818e9e47118423844e789ce1e5c21d4f218c361efc3eb4f1f802e05623f5c7330f3e1faa78ec4e30d1e065278dc51f09b2197c0a38e4f0322101c27184389e33101c23d4f1788c611ca78ac16d06f60652789c42109011fb60c387ec9e2305a40d981d29e1f2f6c0e9480b89ca06422a0c54110153c3628d8e789e1704ec0f34f0982fe007a783c45f0921012e6ea804b05e93bd629e8480828b05fc0a247a78f4e10e2773c5d304913b8e6fd86349ccf1abc36b45818dde1602723c67f0da9390e29185709c83382c0c84df98a3615c25d6c51d1759377e34684cc90271abc369481184f20d9a402c5571e01200627e86a08fff117c24947fd8a5217d422a84fd0d3d1fde29285708feb00dc01d84d68fe3061c02cc0590a051fbe20c8e4e8fdb060400f47eb8aba3bd23f4c5211dc51f862ac8e428fbb158472347d38ab239023e5c5691bbd1e262b28df88de30cdc773429b8ab6399a110c5af044100b610d802c8423084437841d78ac2075a11bc211046d084e109829a853b084c14e440b87fe102a206c3ff0819133e25c84ce8903157424044cd89721332264c4b90991076e2b081da83a715840e941d98ac20762366c55f0d9912162ae848488ff157423f44838aba120a3bec7890ef91dae3c4876a8a831f2c2a0470f8f961c3a395c7cb0e551bae3f886ea8d5b))) (q (ReplayFast.packedGroup 6 0x534266401b82d20e1c73a400d801a006c0ac45f381160be46d844538962022c72984110cb6114c79185f2a1df126c58a50ed870e0e144934a5d94ae1b6c52e50eb80860582874cbfb1bba1aea1cbc045072d439e3dd874c882f031c20b50e58cce140a871c173076a0762020c52b02ae01021b5c21d04320daa81ac3bd206943860d9814b1f59437e12b9024a1bb384c70f50db8086426a6d8c4b11b61073605b81cc8fff129c3ff4de982d237a40e950d9810e0be40d68291051205ec7c84bd589662f5286bc3e106c943561748108a1a7162400f441788be129c23b404980ba038a020c4170fea010476e80489c0b381446050d187163eb26d8c0c7026915e62938578883310646d84f659eca1e02867c50b0ca606cc0a983a51bc143361da8abea0970f3c82550cb8d021092864c7f50355431e35790c587b61b52497c0cf01a224ba861c4f50da543066bc82a71ac542fe28d8e548dcf100c37350bd8cfe1b4a85dcaaf05ca298a377c6ef0e9542e61dc83af151142de01f909aa16b36b41998d1aa16740346888d930642323a849c2172125091e5aa8246a163163c2cc8683211117de2c4858f0bed42be7d585f6a0f3163c2018595080a41e2856c0a32157015407150a985ee0ff2853c70b0211429605180e284830904121806116a902ce05982a0a14711942a944559af20c746b9442785220a242e68ddc80ff109c03f8454a1430344240509f80aa023a686c36106d2060431e4c8b82d23dca639cd0d192631cc18a8c8aa13b19fc36c509b8b7208a284cd09907920f44544509996060f145594eb38e661c6c759442b8856125a84bc5650846167a84ac3c516d5424e10d82b6a12321f4440801ea11f015c049508d819e075a81ac3b5075e2b0a80dd03520362852845c0070012038a844c403097e140a843c9cd0bbe261277cc52102aa3be27adc4ef1eb501960bd8064a10b087410c8366a10713d4260902f8c7a0d9a6c5cd811b16131c641501b875e406a422c055006a024a421c843108a007a41dc83b1072007a278c17d1e9912b6256857909da13c4249854f03cd406e1d583b1141538ae12c8e2a9f1305b47c44eb38a323aca7f9c3b7205d3ec601b8ff29e8b15547a24faf8662406a7bdc1731ef53c567d886c51f5d12ee28c8f14826f12ec09b46f389761bca694c5671a510e5e2db83969f0b09ec7c24fef82f23fba280c0610a013cfe2928eb68443061479f420f841e0882840c14f0a26155426687a51c263b4a7c0c51b09ad080629382009c6f07ec71b44158a3a10526e9cf811c01167e25e859e88ff126c210847e9b6b07c40bc81ad1c623a3a694c4bf080614b433a85029a3334a46da832b066a34626dacda91ba60cbc6914d299b6a34a41938dd2a0ff021c2fd507d89f2154a6d8c51b1c9d363e33a901c9aaf36c46c782551aad06660cc8502a0f7323464a831518e941e63198496a0ef154435f50758802100c2958454a0e73f346fa5071874e0bec1fe4bb380d22eca7bbcf770f4941be32685090fc141b67fe82b69be315646f850658cfe41927abc3c91ead209620081470296135c2908824a0d7100420180890a561142834c51f09ad419e29684bf080619e4832c17d0a05418e0bc8e3aa0c30e8c0dc81c88e4b1c944024f95829e052c42241d59f2a07526f8c153036637c282cc3a520b1417e2009004a0bb06141b4505b8a523dd282cc1530ab22f8a82bc52d1d6d415617b82289feb1abc2b3853f880a12fc00e80191fe90e5e269841c872b0e5c29f83949e9717ac7a547d38a1a1f4a7bfc5250cea3dfa829c5270ae92c7e58f8b190db62c72575caeb15ca1b6c5745051956e413e557904d8db62ad27c2c1211f092d4e02b808e96a32d445a94b799fa21782275c56309f615a42758b79035140ce08d80e896ff1b7c5324b6b83763b4a5accb6916d6093c5b94b5196a22d641318b7e96a309945a84b999382271436d89c6812f0de404b4b798416047c0d54b5396f22d4c1358b98a05b159c2b49033209a40bc50fd02d143d413681985670ad2280c566904b87922aea014c5a9005141263028212a08f278c4ed86db13c12d461388b50a08b174c12150438aca15a447389fd01a22a8a820c057048940fe02b8240a07b1734122503b81e60bd281cc0f1009a01c281bc50f161540ce2b49033206b0ef41db83b1140140ce2b3856920662b0c1d78a0aa067159c2b483ab076a2852818c5630ad2082a4c4c9830dbe2622817c3cf07862832812c04f204940b61e08aeaa057174c1224239809e08e2814c60b0425409e02882df2049279e51b8a410792279a812c5c3046d408e2b285670c6d15ee2bd857f013540860568638a03f06cc2ab81c6a033082c09484769f07141c7c150118a8e1afa5d1c7b90e990bb604f82c520220bb25c7c5d3015d2dee80c8ba3171e09945bd501d8a5a1a8280dc329065a349a80cd019173209a45bc501984c209bc5bf434f86aa0c2a1a6c34f09ca0d3280bc0251ba94056031805d09251cfe2d5873f202700ac6ea50118c3e084a715c0510b7e0b241788e2b046d403e2bd857f0c3540368068c850666341a806c31d063631b2805c3710edd398e29381ff1cc54026210849b0901140628086d30daa174c1ae82489b3319141884cfd865a0c5c67e4d0d9b320cb418b8d0c9b3334641908d98a00f) (q (ReplayFast.packedGroup 6 0x363c82b91710b8e193472c865915aa46c628387e08cb3188c4d381b310fa220432c8f6f15a6443c79781d711da13748d5c49b235546be4d391ad87462afa8d5c041159d46a633a8adf0dc2469e7fd8ac8a11b0ee484651a5819e29ea8d1ce0115bd46861bf919f829e3eb28cec6dd15bd1c3e3878786a33705dc71d51998db62b828cbc1c9073a41da209c6e115bd03162a784b1082603142395193838e02dc23b4ef7878e18a435386cc898f0bec1ce84c70e623bdc50381f707f9131e263864d073a464a8cac3d114f5464e2aa8abf23232fc420381b9038e463e05b86c09def06cc77b44578a52115a70ac48b0c6d27ce70a83c5078e27ca70ac9e907a2294a1b0c21d04320d82108c5a7038638542bf8210a31b0fcc17f518b9ad6353c1688c48974708dc5d185e0a31306cc0688de8a30f10442385185811a37d28c1c3b5075e2b02866c6050585419633581730782145406881bb03b714dc0ed4a01956a0ba448349f794220c0c50349f594e227dc50083ad13e927de1d583b313ed2a062b3906480b305ec02c4a71875e43324fcca8113f20f0453851818a0637ec8834e6d82ee39b28bfc52522fb12cc2b8517b8872101c802517982da3e240a583a50e2e1c643d88bf10a7214bc0e447cf8bf617e433c87cea16b14340b481b302a644bc7d6832b1be1172628f85c89e17037c7ff4bdb97b6386a08bc179035a36d408b8f0a992b099c12d8cf28de3325437890b4a2ef0cd46835175863e0c6a684d17506320cbc68451759a220c8c6c95173850617ea8b8d01d0b62415a86ec4e121ba1c8a70dc5591c3545be0fa8578a06714b47ba4be3874a155c5f146e983c640ca11cc02504721ba46ea47158b56404a273c4210a32139c38a8691046639f28b6c67906c945ae7198efb006e058289fd13f03d945a60fd8e00a2cf05840d551658ee237628b1ce771f0e3e228b0c0630489457e292878ca2bb130428147e59df638cc0be852d0cea1abc75b8f4f1d96195c32e87210b8e16741b3827f0fc9172635e83e70d3a1724717407d82f601f46fa4ea182960dfc750515b86da1cdc78140c98186032400f515985de1d743a4902685870b0c10851538b9a02ba19bc33718ba33ac1988cd6866f0cdc62d832b18cd0cde194833719c5347e2d9841c881710cc20545fda2a2454a14ec6050539112622485fc993300440048092806300c40178033193100c663780311a3d1d363a68755046e000c1094fd3877a1f723d6c3750f5917f62d985fc896b12d47214e7d8a2e39f202ac0551fa5455e0bc81ad1b6a046608c8f17837a079a373cc5b0dfa3332020c0890a5610445d684b1008211440aa86e701823c5a8aac8e705d62a528a9cb2716961b7c5a75151a29e2ca436d8b20a29f1b743708b4ca29b04ec0e0514b85f60fea8a4c21704320a2280fc6350da53c3e0d98f0f203d2d4612082430b9a2d428a3c0ad054145160fe9070a28729a48a0ca630db629aa662c2910516015c1244ca7998a329a89fc52d015706b40d48055006e02aa869c21721a608a289ec0391f3316d41144f77898612f40b04dad8c8a0c2a099c1791c62079c09981bd1d1d36862d085bf086e178a6cdcea702a61ebc39681c49a4f145c271818d0875343e28685591f323ddc6d8431b8636343c6d083271b350c6e18d8d27062a36b218dc3130636346a596c49f165944ee181836f1a7144e61b7822d060634e282ac03920a944de02882c9046d332667f8d1704b233c2653cca7195609bc659432598da0c9468d4cc5998a09941308cde998b33241348cc4a26b2d547b4513387ca0e0449f51318cda0d4a897c14b0fb944b60bc81f31be944ae35786baa25304ec0ac51198cfe0a8430986d2895b037c25641d9893e446426e87c103b1449e184830b00261634124512581de43de8808b20992b323c64a833518d93fb60dc8feca1eb05347d6503583fa13c280dc14d0fb93f5e0dd83af03ad3d060be8679210917be1b683ec8bd317bc2f48e5883b307640eb84e121e91fbe3cd8e1321ed01b6175806c89bb1cd47eb87a109ba121236cc0d11c261e6c77a83a90db2188c7a046618cc2147c3f74fa9a06a406a256c1f9095921162838fa88c2b043442240b38c2a02ca29bc49d0a6d2cb62508b2c97670e0c5d94f57879206ec068849f1eae1cbc7a451238cbe394a890c51f0cbe39aa400c4ed1001447e47d911d8dbe24227c5c5d30ff53cbe36a83a901a2127c29a84e109ba3cbc29e8f8aa23709f417f5119893e3bd27a2c14f1e89445e2e98634a22b19dc35051138bd21a82888c405080211e2738ce710329443e56980d514f51ff603387fc8857117c21550efa1de2c32886c06906f20652885c0150032100c07184929deb1e6c70980d1157707640eb84e31de9118e1e28aba816b118c05a510985d22a2a880d1011619441e2e88634a20b11e423d845f096d440e0be90d6a203128447d50ff8982199287ec4a708be125287dc49f15a53a762b28e9ca1f32eb43908e5288d711ac2a950f781a23d067a084e309093de60dd8f789fab117c2518f609e931cd470987a10f823f5424045358da61b5431183a91fae075c29a853d0ada3d2424150f58a6a15b2879c67f07aa1b627ebc7351c261e843e08fd69ef3033c7bc4e6d89ee05ec73650f18852140a6f1cde303b539d602284509b63) (ReplayFast.packedGroup 6 0x23b4070868f12790e26082853515a904160d880cb0c9a269c070893d11da0e2456c8513020a0d8e2508362820b20143e287cd0f2a1c6c38884c50c9a269c070893d10fe21ec7298413159e051c0358105031e064405d80b909c6059c0b58d27000a10e42d184198f1e103a209c64d01c224f47298bcf159e2b7c0358412871319347298acf217e051c28d81b101c224f43848ac908320e241c58ade8e1307ec73c438991da038449e806b0196063c38e870d11da29ec38490d4836319340d8838908322b7c3978ac90dba44ac570472f83f63c3220cc87d1102106435d8e2f0cee3b52384c4991bf10e260d88ad5087a2b2432688ed0e122b7c29280e1127a14344d3857109321cbc1c483e7148e176c2fa8acf00d612945698ebf0f262fc4403ced1157d1cbe29285710932269c070893d029a065c567806b031e1c7438684a515a629ec06990d48e13194c56a468f80d61a360cb8ace887b07ec700865315bd06c621e8ad511da2b640d885358a6a2afa32cc68d15bd14d64d380e1127a05342ab85130ada1f0c5f881b903920e74538443d95b223b40d889a701c224f42ab85130ada1f1438d87950c9a394c567806b08263c6c56f4413887a051c0c781910d1e349a1b1ce53159d0386070836315c2104c36f86dd23462b62209c0e106c62b8429a81f5082514d607089a70a6a23b41d283e506c62b8443e8881140e082c1de81b30a4e1b742b88adf093217ec56a8e1b0e463bd47f58ad28bf7197c8028ebb07ce19dc2d98f5e8a6b03841b18ae10a6a15e420945e99c263daa2bcc1ff1c0114d60708363233a2b82209c6df15b106c62fd84a1159d04d60ff857881c32b2429a807d81c22b248a2813517e2269c2ab865900fa46b40e5407d957e23b44d385e900fa06c409a8bf10aae19641b18ae10e12281c0f981e708262b7c29681a9028e465a384c8ed134e02dc2ab8acf05361f143ca87c11c2612842b583c903ae1cbc0788439080e44122f4c9a70aae23b403e8acf05361f04709865906c62b840bc870880fb0d8c57085e9036204d44d385570cb20d8c570855f22462b5425c8abf0d4e1ecc22d8807140e05e40f9912d03ce01f471d8037037a06fc84848078d4e269c2ab85fb0ada1f044018e1307923d5c7b58ad309ca108c80186cc8e13281c53d841f819e18520d8c50f0a22141c5678adf22462b5209ac9a70aae0d8c57087310f8604d4503841f11da0a6c56785fb036215b22fdcded21f5107e1b18ae1134e155c3e186db15be14b409a8a070e6207f40d8856d0932465420f8e93035a2b3c043849b15a6117c24a849309fa174480e869d0cba17ea0d8c9a709c246547b541358f860d8c570887d110205e40f981e7037a06fc09a88ed0bd214b46da4135934e155c43e88810536104c5678adf0a5638ec0d6807d006e007a070c9a70aae2b2432c836315c2032c09a88ed14f6104c56f852d03621cc438487c3100e0a6c5678615140e15a40bc81f3225a01f471d8abf00ce023401b86a7078e291c173810921f603847ea84232122188c26190e50d9918561e881d683632fc42098adf134e155c32c81b115aa13640a38abf074607220d8cbf10cb218541b181b107c6141c4d3855706c62b840bc81f3157e29c40a38e3b0bd129c62f389a7099a3b1432691908cb3269c0dc8abe8363269c32c81b103663fbc503465994f6269c09a80cb0aae0d8c570861507f207cc50380e907a2075c70987c11f06126422f89a702a6464a30ac9a7073a386a09ac36315c204d42f4c6db15bd04d609a81fd01960d8c570887d110214b42f48a0702f2037c8ab81a9035a29ec5698637022e021c81f86291ab2291c6c882551b6517a60fe89a70aae17a42b68f830a1e2b54567865f09aa3a4a2f4c9a703660d8c57087c11c2646540eb413583fa0d8c5708499026a2b3c287849b15a6037c22f8a0714f60f4436d8adf0a5a107c0d680870c2a11da20fc9a702ca1354326865f1be22b5209ac1fd0196269c0448e93034a44b40b28147140e3c3c05b82fb0269104e8cc8363a34e2afc2f4836314e223b44d3865915b2155c370829b15be2b3c33a903286c717a44d3865915b2155c3e187c517e21e547268147082629c4476865915b20d8c0bc856710fa220433a852d0d423adc3c590330bb616c42f58067159e396428784a11d7e3d3c21d8ad3083e45747b745e9948e0df44d3865915b20e845238a7111da0bac3708adf0cea14b4350855706c605e42b3887d1102308c3c1878717e21f24726829b028e2b3c71d81ab0bd2110436a8503231a2e32538c65915b20d8c0bc856710fa22040f88e310dc22b7c33a852d14e206b2611ce3f075229ec17283ec94e314b404480871d1e1a8434e84c30b623eac2fd411982f207c471881191d1d19661b1864b83ea414a1b1c36315b2192c32c88ec8c970d8c56c85270c9612642b8464b86c62b64293857101de269c3258ac9157e0e845038a7106c62b640d98a7b019e3de417483db0e621cd45f88e870f4212bc2528acf15a603a42108c4518624284157853b0a62308c1cc83211c9919660ff90528c970d8c29ac20115b10d8e50391a9102646bc4d381b310fa2204311865915be1444357836315aa14847f3864b1ede2b4c8878f2f0a6a46ac476464b8cb6192c37e8e548cb329ec55f83c5235e269c0d9887d1102)))) (q (q (ReplayFast.packedGroup 6 0x376a523cd31185e0b446ad4a0780be07ba22bc567208a115c1204807845a201a4d3c5d117ed23b67678f808e1f1c3c1f648818366143487a487f8a263e2243ec16d221921ee12190450cfa204a405cbf51e85201e18183bf1a751cae76481b907461dec3958e1a8fb7054c3ed480580d23b6a3edc5591d211f367b283ec8f6b155c0a581b907463b6a3c7c069037637a23b9c5592035170628685c08e5f19b40b983b5073e1a9c394c3031d151c460d98fac8e1301ac8538e7c8e07145429b46fb9c361c8c5f8876d0eea1e0c1a6839505820fb2365c4df1d111ab621091788d1f126c7c1468d8ee63762344c04d086a01cc3ed85e48d0f2a5455786e10dbe2ad47a88ab68ce316fc12e805105a22e8a32cc5211c9d193e7ad901c86630cc465a464184fa39ba31fc78f0df601d2313c5bf174518960438de48c0f3aac1f645c1875e06ec8d045ad8f3a1cc455d45a396fe29b22adc5290cf23dd2206c5af081a15067b8820e8a7b1d141f3453580ba039a110c2210aa21f9a271c559029a0ebc1d087dc898f3c2428141db82e619b41e781da88ff108424e848488af152c7a74137829a3b12070c65f0d750276070893d134e052c081809d15b204dc564845184063a5a09bc09d15b2040c09b8a07081307e474b4137826e0ee453d4137934e06cc070893d013a2b6408184b5159e145c1bf8fac813b04dc564809d15aa1b7c57086e115be064632f851f1d6d04de070893d020604dc3918e13157e3fec5708f3d140e07dc838413781c224f44d385570321027604e871917e204dc5648abf134e155c070893d0a26027438c85e71d8a21145f881030372131c0e4409d81c224f44d38557013a1c9c0c8ce9f157d04de4d385571c9a2afa04ec7a9013a2b4c4d3855701c224f42898ec5080e040c253845f08e102764d3855701c224f428987a91d8a101c25c855b013a2b3c09b840915c206442728a7b157e06e435385411ded064604e8acf0f5221144d3855701c224f42898ec5080e193473d819100ce196408185290d3a13f4258845088131ea442283918c9a44aa09bc10308b612c4238409d934e155c070893d0a261ea47628407108a193424d88050f862fc404e853d0392071c1ce918e813b038449e89a7093620143e18bf10f821e6c21085570a261ea47628409108a16b425c855b08fe402422b809d09c606d40b3813703921ed473087130c820e4436586070d0e17043568670813b026404e81b089c7188c25c89a70aae156c08180ef01c224f443f887b0dd61c0c27185350b0218fc32787b515be06cc7a880d70c522b8229ac5570ab6181c31287b50366035a271c5130ab6189c2e080d702d21c4a22bc04d02d606421b1c3831f81040e47683630932040c6fc8ad9094243ec567841388be461a081cad5157e0d8c476841315b243ec22f80e1127a143408189a70ab2053426687af0e5a12640dc91928827038449e850d0206269c2ac814d099a1ebc3968413100e2b2221ec5591b61104e1b1849908250e260a58e1903890d8e1c48ac906c6040c4d380e1127a23b40cb8acf087a2b5428d8feb15a6115c56f838b084201ac28b83a50296063c38c871d17e21d943cb81c5068210e421d8ea5017616941078f71081d115e1b18197159e10f456a851b1fd62b4c21088ed01c224f40358517134e115c0a5818f0e3a1e5c8bd445781c224f41c4837f159110f647680e1127a0d8c0cb8acf00d6145c1c48ac90206269c2ac814d1b621ebc119837f031d0e261b189a701c224f44768abf03720e2421e8ad3032e104c567806b08ae07ec2b78a0702d23dcc29b84db2312199c2ed86890d422b7a22bc9a70372040c070893d11da3c347008ad515be15643e98db1073a1eac3cb90a91d4a291a21ec4a50827040c47680e1127a269c6fc857715aa07ec7148a068713038449e85170d190d8e56c80e1127a269c2ab8725157d040e4d380e1127a23b43268103140e05a40d98363071201ac567841315b2155c40287c10f86384c5f881d301e206c40e38ad5028e147472a441391da038449e868f071323b40818a0706c60e2456a80e1127a05a432689a71ca62b3c28b843d0322051c85f841315b21e547e5443d91da040c50389a70366038449e81690e2e384c8d281d28713269c0d980e1127a05a42ac814d0a1a064438b87190e36384c5f885e70f8a3dcc0d88ec5100a2b4c05b840715b2117c252847286c7269c0818a070366038449e81690c9a23b41c4836315aa053428681910e2e1c647098bf103a603d40d8436391da193424c83631bf22b621c4c9a70366038449e816900d603f407c8acf03a61cc45f881b11ca62b520d8c559029a071a081c8ed01c224f41c4810300ce01ac0348a47159e12640d88e4315b106c6567849921f6108c0828adf0dc21b6c5648ffb15c104162fa845682070e2424c80e1127a041456a850d134e05342ac88ed02062b240d88ad903f615da0d8cffb15c2126425090fb159e117c7b08a7b0c462afc070893d134e06e48c986a7078e1c8c39388030e36202c366410387121264070893d020a2b5428689a7029a15640d880cb11da21fc43d8abf1c9a3b34393872907161c6c3d4870d15be064476287f702ce05ac2d68ad909423e341f581028713269c070893d020a2b541c48ad909c610f4564837f1d9a2afa271c38915b2) (q (ReplayFast.packedGroup 6 0xfa645181bb105a05a47b987330e3624dc4388881029a212a0edc40107d221bc42881bb0d1e076c51c8823200a219441481651c3e0e7c3988bf11c36207a51cc1db0d1e158c833809c83b7228c1f4886f10a21a3c4168563037614fc3578a3901a221c445e89370a12076a347c68f116521be34783e9105a21bc4594a399cc62062312c1f10c4921be0fa8e008d1f1a3c4378a390a5a0f9425f84030dbe214c33a8a81218d28e6347886f075e06ec36f8a3b147a28e44554a3d83aa059469488bc9477228c24c849b093e228483588189473100c25f852d150225fe33a83e5218d21be1f4882c8d1f1b7c45e83e9105a05e469443e987d221bc45983e90d1e05b436f88bd1dd60272347c68f10ea1a3c1f4886f114a144c2ab8ea090e3100480288a88d1f228c1f4886f10da0d0c42a852910e23b445f887c311661a3c4504871908e1b7c438884c90df062c292885510d225fc454886d909621bc04e485d8cea21b442e497f8a4a21540b6809c926f065c45043e987d2100480288a909c6212a1f4c3e91fea214a1f4c851031624dc434884b07d222a249bc6df108e0fa445248ab8802401445548a58802401445248758802003c00e8019002a40144214871801e007400c801510760f6471f486f86ea2b82436ce3f03c23802435c30307563652434c401001e00740ac8f8090cf06cc7258eb490cb19e442e48638a42135a430ce370d5e14fa42fcc8d20f60c5c1908d1a90bb158c2929088895b417c00784ac90b70a1489e42fd83ee163c00a8679030a0f4c1b483fb05fa091242ac6790efb15a40c290888c33152c2a385028b93180c2cdc5ab0c32388c80b4597921228c40688b40892b155c392442996060eb4559434b9f4a1afa1a4c3af160d04d61d68b08822b0fdc1fe81150207078c855408187a60f5c040813503f607cc21481030692266c1a58936869324d41a48996826b12541eb8597026a2aba2cbc597156a0e9c32f900510e621c47fc85c88b2f02041e983d702062a2c55b8aa90e56265a273c3a31ce6054c75644958ae62a741eb8ab7092a12e404083d30abe040c473866d1c022ad410089350aee05b40358499094a139c55144959e1a2aa2214ca8914f2394c55941178b660572040c11703ee0f5c0408e971565020608b8429151202041e98e3914f110a60fb8e968103020449a4117810224d408b83d7132e0d241a5c16d151e0dc47e04349a0162a2a09ac6db156d04ce2d9815d06e204660a58c5a822f0f4c04e4081826a13140bc81f707a60f5c43881190c4a14b471d8e93085206b437e8081207e125425691570266045c06f8349146a33d47cc909b07cd0d2625c830314e234f45ce8d97147228ec4bf8a4106960d2428484210efa3b22256c01d02c112560bc81ad207e0204537885f146e455c08b836f19ea35ec6a28f9904b2355a08cc3d702322a3c54686db04022a2208cc3d307ae046453f8a7d04021b6c53c411990e20f5c24a8ab9209a21d408c8ab0892b04d41eb8769133604d43b486db092904d609a83d7095a2ab42cb852d0db62aaa2cbc4ad10d221ac54383d314ee10a40bc81f715be06a48ab8a3d0dfa29c2256c42903ee05e471883d307ae15a425e81a70a422b7c0d481ad0482055437e807721a612b43f4885b10ba2154538913b06060dbc0958d06895b100480290b0826b07dc09a84ad1e1a382454c44ad826a07dc0bc8e93153504d60fb81791c6204d4436886f0fd22a9a09ac4310ad20f5c1e981f702f2149c09a84ad035a01dc08c85910b3621a42178e031c4a1a0a09ac86b1c4a42c208cc1f702f2149c0d68119026912561008994885339540fb81791c623a4c2148863092a1fa41eb8a9f10ce0f4c2cb849b14ea2a14550872b1325165e1e98a7315062a643958990892b218424d8864885312640bc81f707ae037c0f3854f037a124c24a84ed080610a46da85970c6539565578a9f893245ba433ca9f154a126c559486390c6126c4334e53926638e680589948267455c08b81328feb0a247c882908c4b05e431247f18d5e43a2047c7f10fea023a6efc64d0d7536c61278d7c995f05b41818e388f3332bc66841e982f20f740f444db80d614540b484db0d22390a3c9c14d0ab214543c98ebf0d221a2c0c78e0b1b611e4e3c987990bce08cc6ef47a78ab2145c3d381368fd703440ed453980d6034426d87eb0bb61a8433385370e2614e47b948818a2e39a21f4c559029a0ef47e983e9110139261ec909c9c87034424e842102d23c7473e4db38cd636cc8714e19896637e26f8c3810f9936ce0b985368e13034c3844d8f91020fa43b94d5983c603a210ac215226934ee1ba8e169a7306cc3e94d079a0e09346b94d33874606e47cb8ec89a4f130c7df4d158a0e3fb23bbc66d0d4e3b243bb86cc9a0733c41908d38997f1c841b3430d8c8a0c32652ccbf04d2329267accf51af635141268d1499eb349c681825519e9349e12782611a6516ce802865f09b20f9c5dc84010b66003433b8f5e98470dc47f04bf5999a3a0466b4be9806e3cca5e7c3c9225d1da632983730ed12dfe1ba816d15c33b447248e7a95bf07f47a64ad9810e082a56ac51f0d412b4e035842101a612740848ebd0909181e3038e7c959f351c1328d2e957732545e64a7b868608b41b7830308ae34e2538c30306de365a536c3ed17d2) (ReplayFast.packedGroup 6 0x16fc89b45e38b4a094c2df85e290db0b2c86f486590ca2e1a434d00f0bc12196196831516ce2e14260869a90c300f47bb485f8982130c31e462d8b86409c873862c908f160c2c286329083005400c80e28de31bc44208faf18de0cbc650470f8e1e435218dc8471a120c6a429c58904152136009801701c5211e8ba8864908716c433248418de23ebc193832b18e91ba60f1811b07e6081410585271fd61ba241fc7490fc520ee1ed90bd07c120d610786ff1b811ff613d87fc9063240c1748aae8a6b3dbc7a841138146044c2458534905f27d44fc48098ab242d2019c0331011208601190388897145c225477787861dda397c36d0e5d1036019840c826f143409b440b8b52102a0ecc0d103b116be2618820881f16bc207482d821a42b221ec50d0879207e202881e905741e400748298a2e3c6a278c4f121b10ffe1ff8f8c90471464868482189ee420a40fd10b001d206e1c090ec902f0ef4825440f8066103a40ace7f08fd204633b85cd203920262d78fc5041d1ff602b902a8dff16ac6ea40f5858a027c82440bd817a1bfc38a40bd805603d405e479382863872187c30f1bf51e3e68b825f19e11df673c84b684af095c3be8bc904de09b45e8477d84ae2f2c69782711a8d095e3be878f04ae09645f2478f8efa2f5c12f8d7c8efb095412e825b17b91d5e3be87571992095412e8d048efb1df4567826104d234d23beccf119de09bc67b4757849a094c6d847258b56405a365c32110dd18ee2c38eec8bef3f1c1848cd08b330e8c18183c1037605cc1b8912f0e2214cc36541d781aa0ee40eb444b893a112a2c4c5770ae2149c10245238cd605b43d844ad840a38021f4c1b303ad003e007888a871f0ea47b5431181aa18520afc62919d9056e0a687ac80fb18a41e68c4e801f01f445c815f001e1b6c7fd88bc801f057c03e88a311660804416884b0802003c00e88690622056c45488bd1a1e21440fd85770ae612642fb88a1029a317c63084350f250c462b1886083d707c40bc8e9282bf0e3c0f5889d00fa0fa4192884b097e100c291815f095a20b45408310895b138c36e8851117a19fc3be415f813a1b7445e815f105a05b443643e9915207ac44e838f00fa003c28e840109ae00740ac86dd117a057c192438f80fa22e20f5c1eb00fa2274192c8b90dc222ca0f5c07d113a0c942fb88a11172057c42581b907421454007801d105a0e2c43488a902b615640a684cb1d9a07ac2198435103212cc651432580fa227445c83118dba22f20f5c38b00d63b6a0edc4bf0806148454041d58a320e343c7416583f22f520afc5670d5e3a1429f40e58f821e6c23f407d902e00742cc863d11460fa403e80e503aa003c2c4816510562294262850d029e057c42381b920160e8c6f088790c9a19e417084d507ce2044114416591460fa403e80e503aa228c072849f00fa100480281651052155440f81b902a60e8c0f541659146039424f83e903b6206c0b28725107d059624f8401200a0c4400e85990c7a127c78087c11006144c7ab800f003a006400a87251f2a3d14418832502ca13940b68ef7107602048b643258c9a3c043e2871b0a2610045d988811ce220d43fe88408623003c00e8019002a1c9442141d5905e22d424f8495109903960ea88bd07d201f4072800f0b32007431e8159064a3a344168f9506220e3c43c431181ca007403e800f02b20c947468f95062200742cc863d001e006400a883b071f0dc41818c84864b1004834431187d2039440d8e9f0e4e1c6c43f8e8d01390bf6210849b1e910b8642f8c8d06320c8c19241d583b6075444e41eb97e63e0a0eac8730d8a01f445185950b1e0f1c314863b103212b40f581d501960bf431483c70b3200742c780150622208c124866d1dee20243ab82e105f60e3c1818d3e871f0b046bb83451afd0b862ca801905420b8440a8d6083ab165400c82a10b3200742c780151ffe0c44411824903aa0e3c6b08d2d102b0d146b2438f85a20b1417d8d3683d7163c2ca863b00320a8403e88a3002a208407680d510a6313c61682fb186a0b046148355187a0e3c62683f103d512b6362858f0b2a18ec00c82a1114618a41e3807d002a12b40768853102a21d46278c2d07e20fcc6268c35071e0b0461e8355185121d62ca80190542035441888751ae20fc41d18d6e90eb0b4416282fb1b1a34dc1f883551b120e3c6bb48538b2a0064150858f002a09241f18c4f1aaa0b446b848158c5207ae2ca8019054230740f582fb199512b60fb86290802003c00e900502b63e5463241d5987a310c1a28c2880fb039403e81f3095a418a03ec85100fa205c42983e9102a05cc45981d510e1219618d886522ee3422432c31b06563422429c3c10786214a072c1db113901f6432852d07d2076c4518595097e100c00c858f002a21d403e8a8120ce215407282a10c7628e425b89371166126c24f88fe947302342fa9074926f2ea45b18b8905b2410a03ec07d10f121d61f488b303b601f42cc801d0b1e00540be8679048a40ba437c32d199921960ed91451139075651d81d49037206c42385591149206e2ab855510e9205e35786750b2a163c80f4815837606e441843e983b6227410083e903b6227470081fb10a11a3e0fc8e0087d307442b18401200a1fdc1f484b3102a240429f88170d5e156440d83c92169))) (q (ReplayFast.packedGroup 6 0x19a45a345398a7a07ec3d187f70932289c10189011ba62594292851700d605a429c89d115e22cec0d986a707923cf43988e270e6514e60b485170ac2108429c47a3968e14f4101890103f6259459c84db144d1a360688421093a1e8a29fcef70c52034c40a453d86662d0a258c14b1101115e1e983f682170714757810a86672754072c3330962039461a83d91c7e313a072cafb066612c429e80e5013a0eac1d08179186a313c3578f511a52229c35d86231552197432b8dad060614d459c84571202318417480d30bde1e043ba879b1ce6120e29d848288af14b40f8862514c2115c1168cb681cb2244447809d186a313c357852d1ea219d435d86231552197432b8dad0a6a2c4c29f86252066240458580d301ca28f229fca7b14a912c6346853d066630d42b386af0a7e05f42b58c4f217a14b47a08ecb0fca171c75b820b17ee197423080890356031c23b847909620e5a346cafb066630d44f990c70cce027450b86e118ba28a40b9868c942f285c7db8b1c93e719d486343338a7a2bec7fd83328113022483f433398e20ccc0f983fb013a191c1d18303074e333a199cc710a5a2aa40dc8557144e0f1456b817d1d9639ac32b83a3066624047bc8a9b0e62051c5f88e330356072c1d3885b016e27cc1f982be866719e4765817d0a5a07f481a8e3b06661a6c1b34ad79552289c1e28c71013a0f8c32383a306060e9c6ce4a2995ae3d0c514453d98d231dc4b28c350d5e1f9c6278c351c7e0ea429e4c7798d22bec7468aa912ca155c0ae83a31d3e052c3918e13212a289c1e98c77078e2d2263bc3a7192d31a66348afa98eb308c04e4c7196921b6c5a34c69813a308c4b24c658eea39ca630c49f1671313e6278b1a98bb1b845144c4f8dc22d1a621c2452082001c8b34c35986a2d2261ec497001d30d636f8b1a97bb0304763453d9636289c4ea83a517b90fee0c283d30cf20da48b68e35037a07b41fd8e1d0a79136e24e84da97970e948ad4a8384a62f2a1afc3d301050d761ae835f04291506035837f1bd6042a207c541081d29ce5418a73121d30b65fb86c2924f358c1688c3e924b249c1bf836d1249249e5228371124d30766818c7694cf324468983211b2924ae40d837f06fa24aa2d1ca670b45297652e8a5a94cf1b8436e8a668d071b4432186828d7b35bc1668c2a8d13009c344449188061014248800e871f05a421e87a507ee384c1c746b18d62196c35e49fb983a42644fd83c71459115622a8c2d1901115622a8c2d985a0ca418b8d74985b320c1898c7e8b330b2469541a1829616620ccc1a11eee0662614c013000e058260ed099141d2fd6538914c97e7397c34e41e78162079a5efc10d03cd2f762ab912e97af1a9c0dd83c91dca3cf25eacb050db62c1a5e8c52d0c9a39aa5e4cbc917a232041908d7297a30cb418a8c7e979333fc67e8c6894e300247ef4159806e0562521c85f1485294e5298a711911294e18a831718e1292e25e855294871e4c2a94a418a5a28de735809c827f004c09f8f68866717348208332866b0cd46528cb8866b0cd466f824f19650cd6129825d19550cce0be8efb1bea17fa18fc3f907de0bdc114c31d04520cd43908332845308a418ec31d063e333c51b8327065632a486d8cd4863f0c5418c8313062e33ac65690db18b90c7666b8ccd17ea0c7418f8c5b21b6338a51bcccd199e0ca462c43338666335c656832d18b90cce51b8cab0666316a51bc3270652314219ace65146e0cd41958caa946f338c1938cb4946b123c23c43379962337418a8cd2845308a419b8e1d0016426a114c0430d36161c11449f39b4a34744f9832f065a36fc3908c9693e7369468e83151b390fe61d383f893cf27cc4f343c3948628d451b83c31481290e52183c7077e292a521ca43079a294a5d9c66d0e661dc46574ba994d23fec8a04ba38a9a1b3c24b4b9d8a3e393a5c4c4b108f52e1e0f98179227e3bf2249c4910926188c0658de30d99191e1858dad0c8e3aea5bacb750f152e160d58b75834a05e41054b678a4a3faa5b1c21506cd2c2606780d31445073e0e78fdb02c121ae1d2839f136d1b9e1b6886a86471b9c655832319c520be0d98fdc88c727d44178463077e0f2c506446388c6280a56fc4f51bf6397a567c5a504d63752555c61f155d04661bf8118954716d48b941e580b60792550c60d0d7d187e54a86e115690bc607b82c501ea187c1784a9f86060efc1b98d948bd31c8c27085e88a6f14dc7b94a9d800e3cc20eac0cf03a920160a5838310092a6e0dc8bdf1ef12a661358cac950b08f41b44a8382a6052c4a84a7780123c7a53ac303158d22a61b888a894e7053c4df49f993f239aa3bdc3c10ef639ca538c32d1a15064e1c3819294df002c0494a3d8aae0a6a51dc1e3187d28e602885bf05922e8a4fcc5b10d4124de1cd82c707d912d625a82049047052c41148ff85a20b646a9480b844a0ada26fcf8909be32ba3bdc80b0ef522e6252845f1e4e3bca45ac52d1cd522a61818d92914b13d427b836491470ecc1db8ab691433c842f0486f813a25541bd8b2684b309644374875802218e23ddc0f31c5512fe26084bf1ef91d560f18e948c17182c43a85bd0eaa1eec315488b8a96430a43ac2c7205121965c3886516ea21d45b3885f062e2e1243cc4bd098613dc274916690eb12f426190ea90df) (q (ReplayFast.packedGroup 6 0x12a40e484cb077615641d2837f15fe06e43538ed10b8b3a843918bf109ca1dd44018783126e1b320adc37f074a05341dd866d02b605b438b87190e361db44018bf10f0a44c47568fc30bdd132e5a685070996171445a864d1fda2c1a2e2c09d11461bec58344cb874a2d34283855912d60dfc2e2809d160e3b4426583ad1fda12543da8bf1086619343c18b3507da1bb41728a6a8b8b2dfc58344a983922adc36f8aae837b05e42b4852d03e236d430f81bd1f410d464538366860b41643958a1080a71cac1db866d0abe054c4a48885111214340ad837502da45e41d287170e321c6c3b68bf10f0a0d448988e1b038a28a418285c500a606dc05d82eb0dde08da0e9ca3103660e9482c8e1b013a1c8c45a8e130c9a1f84270850903a62cd4254859694530edc2f749338ab228440a98e4c895b054c1a184ad02b60dd469d816d0e3224cc3268bf1080e071405b8f390d75288e56181b91c3512b61d28941095a25322c9c64d146d07be82c81ef0b25285e2528f06914f140c5aa916087ff01ac1ff461f82f214b433c8e3322d607ac261813d16c507be5e8809c82b714340ad41c983de21ac35781c9114e3a6c1d4861e914f07bc43581c90d5e460c30fcddf0b2507260f788a703923a1451741c983de187c1d281530d5e28bc0e48b04911f118431a41c99bbe072230fca170d5e1f9c0f7888f07ca0274582861f0df70c0c37d4a178d5e1f9c0f78adb1562223c5808fe30df706e41b683a50df51eb683087230eda1dd43d64a0785a233024f9c49b16652746063812e911f223c56083b3151925fe0d98a2e92bf129477948a792be07bc4b488a70752363c51748a79d36229a110c20d0441257e77588a783de229a499c5591cf6382c09b48a7960a02745bf8968911f0eb41d58a7c90ab19fc1ec905c908b1b5c35b9146904730bc72b8d5a8f473d8c74145e983661a320f3c6392042079a1f5c01302ee3da21b5ccd707d6331a014c2c100510bf606a82fd03ad07be0f7836b1046027445a864d0f4638fc1d485e8904741643d1c6750d5e1b4c3118e3f07521e8c742852d074a27f417488230bde0fb404e837d116a27bc508864d20663fb42848a2090471e043cd8feb032e288c0548a208f473a1471f83a90f46027445a864d0af223741d285928f47398c41145e99fe20e742c9443f887e08522c9c1b31c3617a43f0453d8cba1aea273c58d0b250dae0f7856707ca0dac29e84e7041638fc3d183da9047416446e44e7874a141c4228e3f07b202741d4855910461e043c187870eea2fc42f387c91f06126424f815309ce07147628af5016e101c72848238a0e21144118e3f07b202741d485ee904714b44119108908b141c29688f510473e3c7f646f787561bda29ec36b12060e94557853d145606cc5ed908c8a7b20c455783a50d5e2bfc0dc83ad0a7a1f9c04e47a39e82419c3f244ad83721e8a1b5c1ef0a5a159c2ac836b0d5e12b47a8897f02fa3d048338ecb116a2fec32686570cba02247b781ab028e21143d287af1c261cb47268a1115ea2a2c0d981d68f5b0d3416083948def0ecc545436b83de1abc0a98e3f07222bfc1d083e514560dac1ed45758a5a40cc13e8279042a2e345c5831516ed12b63578391a0ae1974312852d0cea1a840f58f5486d722d432681c9836615640e490dd1bc107be1f281ef072212b42ba8e0506d62524411809c8aeb14941f286f7040a15d237bc14d0a1a0dac04e816d06ea1eb47618ae10e36193454588f50f0a0ecc88486f707d90dae2928675030a0f6442a836b1efd0e460f785590722223c49a892111822524448c3a102a62a6a447c39107ca07bc1068221126a252404e83b30742223c3c087830eea2fc4273488f926a0ecc70285ee904706e41d087a3875614f64118e1a87230e44271c4e31b1e0ee4545439183de0e4435787a287230f941068221072202720f7c53d03de25243578e3f03720e843f383a9126a02741b683030df5208e5f887830bdd164e2c9863483df19d41c881ef01390e461ba83911c2d07be0c283d91c921f9c2a886b703de0da406f9116902b037c87e47ff81be1ffa29ed17f0a791fc61f283da8a7b14f435789210f4728440dc83a11bbe1f4a325cbf10f06205229ec6af1c7e0ea46c7853d0a0e25242b7cddf1fd914f60d985591266251c1d0815303921c8c709841703ae257a084c06b093a042225ac3ad07762bf2115c37f21c101be199806f16362d1c3d184b50c9608aa25acaa9144e2c6c1dc81b3168e398c48082e9211a384c3c08dee84571b745a440a981a611fa037c56f0f462d1c03786dd16922d1c35787e7013a25941c58afb07420eac554840912020ba41f687850e363ee429e406f8ade25945a3838b0f460ccc51381b302d21b745a48823013a19ac05483b50e661c6c3b88b5706a6019c11584b5165e1fc47dc806f1202298417c828e896b12d42b94823968e1b745a481b31d360ea4411481586fe0fb23d1c56f168e1b845a1456f86662c6a29ec197165d06b611083d9030a19fc257856f0fce39242a88a070c3105ee0bd81ac8a73419c5c3449387462f3a0b1c38302c50cce199849304022d0a249c96513aa14f42498e01168e05740a5838718b5124e29e8197165e14f40fd8539094a117c5b38feb09da3fec4b28a2702d22d243d18afb03761a9c1e484928f47) (ReplayFast.packedGroup 6 0xed62b2868121e1090600688df048206cc8ad424191de0ed446f41d9801a0f940ec85fc8477100c2028c3c83b3014c006806f04760f941928b05116e1abc0dc8b4b15560eb41208a2f0a6642f425a8623167e075c06a81d909ba241c02089f28a6700343578b0507ca02741ed81731bb61b5428fc7330cce4592120c00d160a0f94029806f0476148455583ad1696155c1d086af0fce027428f81470482280448385ef0f0e1f245d68a3d1665147e181836d075a0e843d681ee896b1abc85e8fe71ede0ee632d86ba848305e40f881a88477003411d83e510d628bc5558b05075a2d2c2ab912f001a25a211dc00d07ca17f411d800d0d5e2c143f38c7512d108ee0068b4a82b7163434d400d801a09040ad84b50771061e0c3823b06cd137e32f88b4896b197c45a83e51e1a3b5c6fc43b982b6003402984b50772027443881910bf622ec39788868773213c42885fa82b70904292800d00a638043fb849909be19e40ad85791202289c0d983a50a3e0ee42998feb167114ce5a48afb0d4e0f9406885ad1d0e04641cc451f8af224042c9851e87730ee41de8aac8a3f22d432b865d1d96158c8338f4102fa19e43fb85251ea21abc5fd853517ee183c5218367087e130c2ba8c4289bf09040068053096a289c04e83b5036615e44808593179512d61208e010a4a00340ad424180a612d4890824089973b4c1bf8736896b014c006824109b2051c0c884b50dbe02745f18a30896b064426c83e514560f7c25a809d0e5e2bfa25ac6fd15ba1b9c581448392ce137c5a643b7876a29b20f0c51f0d3104661809102801b014c006811903c23a142d941e18fee3a1448081e11dd60e942c98b49076e25940a5837f07da1e1438d818f00d6132a1dbc4b5076d078648087f709323a1470085690a6619d442e8e3f1ea21abc29e83a903c2077c0f1862302ba0e942c985c5104e251449d893106060db42f78f3f0f02195c3b687750f3614d41a68e73072a257416884828b8b0e943fb852502960dfc1f687830f0a2fc438d81c5031e03c40358b5d095e1aec2818dfb113e269a2c9c2e9155114ce5a4896515f6138e805809c899712bc597408f897a023a20dd1070a050ede1d88a8686470cfc3b38784836b07d47864119801a014c0da86df064604645a1865f148104661f2820d0b66258c0ae811886470e9419184d9028e2bfc41881ee86470edc1d28af90eee3b24181836d0ef23a1c3b88783069a28a41658aa6853730fc16f8daa836b003402981b503220c8c2ab84d9028e44745838e4d17e21f0c14d912316690c8e0da8191169907be1b683ab0bde07bc3c0853318c906d60da80e5083614b41f28e3f07b202741d4867512022be41918aa7074a06e4181836d0bde1e043c1876d0eea2fc41a68e73045a14cc7568a5f0396051c8198b75016e1e348009104883724040728e3f07b202741d48af90646258c1d0837507da1e043c2876d0e36106a191c2e9154d0036347800d00a6132c27186df0b8a13648028401028e197c2b4896702f218940f885bb1c620c142c983228b8b0d0c1db86c507ca16cc0f8836d07ba33622c9c7e906fa215a271c053001a132c0c585b289bf02743b78afe89971b7c5a1441b8756137a182cf4120ce1fa20e4c09d155e08b4531400d80a61a3c2b48305036a12f428f86610cbe4014455841b0d76003431281f1116a0722006c6b309b2197c28f84bd1986003409c8e2f1cbe3eac34c430583221a3c120c0e5168507262b483e507ba0c141208083197a220c43b822d10b106d60728b4480a7014c26581c91cc606d42ac8ab5145e241c4488b048393072402989688393014c0da84e3145d06d62e284cb1d0a07240298a010b2625a4483814d036907260e48053169d171620484ca8b270eec1d88a8c8997014c0e484a8895b0ec41de8a1289530f942fe43ff95b23b7a18cc0871dbd0c161828ac3075a29fa182c3b307562a3a13fc22d1a8507be1d08ec120c1074e1dd83b11511014e0e483e503de158c29287f700a60c642bc83e103a60c1413f809c8633014c1ff81ee82b70f948be820480a707bc29281c90ab213141f28e850d1e0c640ae815300a60eec1d2815b013a19e40c284a905d206d44a486a720c21c8c5f887750f0606bc1f6830106fa0d9c350892904f2446c5e441b5874a15641bf83ed0f061e145f885e70e363b4470d81c5087a04dc73d818f110a06d2254c3a50776156447a88c103721a9c830850d06fe17120adc3bb0df6056c4a44053926a239c545850d00a6164c7f643198d1e2adc48482e9063109fe33c817d116a3b2c1b283690cae217c34d88a704fe06aa1ffce0107ca45fc10243198d1e3a14292855902a60e9418c84a90cf20ffc4a683ad1c9a2fc43c183ed06fa1a74350892d0c9a17d47f6850912b50ffe2ac8153095a0e94262815d06fe132c1f687830f0a2fc42f3871b1da2071470d843d026e39ec0c7888d036b06d432a816b07fd132e0c2867907ca0ea464086a122360da2254c3a5158625042548a22895b0e9447c88c520c212a61d6864a86330e9425641ef839212a426586df0952072426583bb0c3e0e9418c81ef14550c661d2815309960eec2ac86ed0dde2bfc35390610e462fc43ba8783035e0fb41be831914c63fb42ad850916611bbe265809d0e562bfa376c8310c4a42ea30fc9670a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x42140ed85210632021c2b381af096a0b8c25e9085001a114c10a836702b6383a0d7c053070204d40be867f210a076c29083192172051c2b381b30af21f343c087830eea2fc475684b5026a42e425e9085069a06bc180836506ce114c1ae434d9512035457941d7853a00340da8135217606cc85c85790f02384c55781d7167a076c45784b4868304d4481433d9ad636e41678d4e836f0c940298135013a3edc57f414980a6052409a8325036606dc1d2833d0d5e19fc36a83a9068206cc077813500a60e0441887cc8683033c557433d93f62acc17480cf1be10c9609a8149145506de19281b300a604d41c083a5029203bc4fa81b714f20ba42c941b7826a0e9441881b6864b014c09a814907ca03bc1058381141e28145168303218e19ec1858ccc8293014c36e814881bf003c06f882a85d72f640788c2e852b03cc2404231846e439c315422f9fba01ba0f7c56908061014007908901be125c36881ec829312b40a481c99dd6069e09a914f00a505d66d28a3b19ad052614e8149013a014c0bc81f11c6204d4006817503a6072404382f9064a22bc3b4806f034e3be400f80db13a107260298135070221ec0e48cb883a704d457f417587ca0f7458181d306810526117809d00a604d400683e50cd60ddc555883115fe22c445686f707421abc1f687810f061e143b687750eca1ef40ba86bb0c9a0c0c0f78e771ce60cf41a683950292054427086ab0d5208c414a8f6d0b4a160214bc6ab052e0e6a117c13500a62acc56e89051606074c1bb82e907420fb43c08775026a2c0c0e98add09ba39cc6d686a50d7505d61178174853b04d402986e112cd05d60ba835283eb211c45c41b780a60ddc1db413f85d228fa09ac13f001a04d40dac50f00dd04d609a81b7036a3a1420741b780a604fc006806f1d4e1ebc39682330ca6142c0da83811fda24cc037815302ba2c1c7758c5b03f222fc7c488ea836b014c09f800d036a01bc28586531fda3a1450841b580a60e041d2813f001a0574037850b0ab2054c329876b1fba366c7da8fed005606dc180821f191e324c2d586210fbe1f8c0e18e21053a1bfc63d82eb054a2f220b2d0650d1a19fc04e413f80a61b740cb805302ca06d473181f507761abc0e8851b097a3fac47a8fb7027d0eee35781d102ca146c25e8feb077604fe09f809c8777014c3358fb71bb605cc57a870315d907d60b281b51cc6146c0fa8b07166a3fac0298515075e06cc0e88381074a2d042cb849d08423f5c2d687cd1dea1cd45f88e8705d21e443d090a108fe14ec298845d0736072c30580fb1d7d06d61dd8165036a103e73188dc8777065c28d8feb02ca146c25e83bb036a28c4357813f950204fc85e85d1111d0eee0b2809d01de0f9437b8e85146227dc1ed89fd01d219245848c3a86830c0c2fb41f582ca398c0fa41b5836a05960cb851b22fa0f9428d8165077507d609a890882cb0d040fa81651182146c7f58eeb0c290d06029816503ea1b7448441f5832e146c1f280ef077607d4029861f0a320e2c775851b098a052c1d285711fd6126436e864b168201ac210818f0e321c743b287971d4a10e475f840f0d160d02325c1351669187e0fa8eeb0c9507d60fa851b07ca03bc1dd41f58a363fac0fa8615813a05b4029866b0a323e2438b876d1bb22bd430f8aec83eb014c1c0851b1fd639e432586af0d7636b404e894912c207d437381e30c2a24d2325c0530dba25aa30fc55d0d5918560698c368b8b3d043f2423984a208e22bccdef00a515d62e786828a7b0f944954533818e2e22291c67913f102f604c80bc84bf097c6d0451f804a2b3a09bc559026d102e013840a8a1f433c02944cb866626fa256c6e100a50036342800c87830f043944115815a0452234c50d233d10a627d8e6c84830b248ac41ff8a32148a0e9c1d3085107d61818948826b1b74029c13500a6003403741d98cce376209ac1d91e1a003423481ff03ea2c1409a800d145e376c3988e871d922d3a09ac1d90a363fac0cb800d08d204d478681ff03ea25fc58286af001a28bc5998b3f02e6376c28f868c83ff00340ff83a1160907fe006813508d22c1400680ef140214cc0f7413588d207647868135001a12b40ff81f510d6280412044ad83b211a46fc800d096623dc1d0850f140207ba234c09d026b0034029806f08d2076428d813503b245f40ec83e50777081473c4135877611a40ec800d1dd625b455c857502ca242c500800d03b20dfc0a584ad026a0fb2256c7850e36063c0358197166d0eee23483bb074a076428d800d095a07640068a2f12d206cc265917d14010eee0068ab5001a21ac00681d90a3605945008469077607640068969120e0dfc1f68781032e3fac3cd853c8a67052c4b4450f8296230a234c1d90a36143c5d685331d0a3e042b88feb08d215e409fc51b097a158c357867f150242f42a985d1027e070621780110381164e06787cc8a6700340ec850f1d0a146c5d6853303b2398c0ec800d1fd62ad45178b331c222cfc0d986150c523cb423f450f8a1e05f40ec851b097a158c0cb8feb0af21abc33f86bb042a32fa2bcc00d169d15d6006886a8a1f143c0ec851b1cc6003425681d9156a28bc48380cf07d21cd40cb8feb0f4214f659980a9167d14ce73189068a1f3a140ec40a98c5202a226ec3e507ba1b9a17ec50f05f9) (q (ReplayFast.packedGroup 6 0x1934531800d14b20ccc2838fed14a109861628a4684ab361c6988d851af230bc6ad824f8b42192a126c6910b9104b6126812d049e09347f89142849f093c05b83c1057d093e361865f0c9a1bdc53040598d2a1a5c7708058849b0f04096824d1a6233cc1308d40849b04b412682551a010936127824d1af1008e0278022863f426c361412d87821b0c3b4812d063e0af410d82fb0d7e44443598f39054200242238ff90d522ea432f8e5f083a110c22286a0888f111c64c4769863e1d9611386be825b0f040964251801a244a096c31f05fe04b47f88580825b1afc2a6812d08ed00ee35f854d08ee11e4223803b04a2024a39bca550a0e3fb4526472f98062f3407e8d4c8e5b0f0415e47038072426a18fc2a7018e0c7a380ca59001a261237dcb21001a276a18fc6fb006a0bfc83b8701213e20b418f8fee8e030bfc7fd86c30c9a0bfc380865f06661c0c16a8729932e2abc2838fed15151c0e18f82fe8e030c7c16a90508df70ac417f80b70d8619343548ba90cbe0ccc37bc98514c6054c2ac8507038a37cc26645398dee14e22c0c5810def003452c442b952600344ca406180c21f3a128c42b096d04b6096812b04a11bbe2e9887504891bb6350852901291b9e2da80be8c1b174c5c79045048a0f5433f80630daa15343068ff68d7b048401a908e84a332ec5df825119590c7e1f9831e8d5b131c38046ab915e226436f88ba8d531aa455d8d408d531aa41288c951a211aa65e2824f17c11a6622f9014820b2004082467197a60b3c5f342dd9ba2354416e8dba8c971a4433842d585aa192a345c9271a8102f66e58d21017a303a2d2c5a10b4a348a341c86516c20b445c14667975e0b445e942d585aa30941678c2a85ab0b6c16a8d2a8cc30c541968c868c9731146a482d11acd18ae67d8cf305a230822d1c5a31a422f141398d108b47168c133826917d5182e40d853d0706255a2d1cda704d62f822cbc5a314b9143e2878c028807100c029c5970dd2014a2fbc5f70c15187e60085fb1959185630f861504a6349416e8d1c8c3f373416e8db88c2b185416e8d250bf6304a30acd1d0bf6302a309c5bd0b91182e28785930bb217ee2df85a50bc23f4480945f78b26094c2eccdcd05be31222e4c5a504d62de428f459997a62fbc16c8bae80a7014c65d45978b32165c6a982cf1add16666b38dbd05a635222cbc2dd05ae34aa2c9cd2505be3082287cc1305be2ff2240cd4d179a03e461244038806354c69582d91849100e20188ff05a63132201cd6f05be30aa1b5c267049e2f648208d3085d73fc42fe42e585d6301a165c2cb0d7e1abc172840285973fc428786c3059641dc849840313b6278c36f89c30c6e105c811836b0cba212c26e809d15be26d46d6901d090116064c489808af3068c0cd85028a772e6429d86e10dbe279229dc9dd0dba277a287cff10a1e100a29cc98713021b844c1450f8b8e2a8431944e18436184461644dd88ae3b2c10343a187420ada010c4dd0041040e14783f702060ff2172c1970c6e211c2528df9117104fe09f82e522aa0b9c47d413f91c604fc52c44c78ad2131a162c2c518560b0461242c5858a166226ec10101f63032165c9e10596276a26dc89d117a1b7c45944b580722d4a256c7ed06cd11fe4b88215119108c62e1823088b7390c4bc4403874a100c1e0c6c307821afa201c3a508b6212c10b847f07ce16e435f89b50d6638bc72f84030bae3cdc80e9127013a1206454891288ff212c10b85b50bd6060a22ec6770305116e1ff89e10596276c0cb8201139a244c22989d306d6080c0fd88d309b625e2229ca17081f13b47f542cb8db60b2a1e0c54d216e16ec23c40ad8102078c1f6407382e60f02024c0ad0091008e011807287ff270c1ff89e0859b0b346a982c91899079640985fc81ff02b40f24021975603fc0104405880a2eac0798bae880b03dc07d8bfc88072fdc72f86a109da176202cc093012a14b402c43ff8dba0b2e7f889e284e3240c48386db121109be43682cb1c5909b61378beb04da369a137c27104de2f821f6c6bd058e0b1462643bb9b0a09a46bc425584aa3442132c265178a09c4690426584ca098c5f543b791a60b9c4cb404983c601221b5c3fd06d6270a166c2cb059a30921d9cdcd1a4a370c019c43500650ba6469899705d2270a1d6cc4d0b92312a1d2c2b71ffa184c35f43a18c2241b21bbc7890aa62e8c319435d91a62734035891285cb0f94172915486a72b1c549822d14ad0d362458dfc869321d4773434181a626f2192c341064a26341d5898a868326b44c783bf133d0c961d683b313390a763099146853329d4572422b842a234406a88c8842b033c068899283db07b44d683c9138d07b61de83af1371075e0f681d706922ca20f6ca1b14620ec450841d7877a0f2457341cd81660a620dbc14d0ab22fc40e681b683a7149c0bc8ed8815702ac0f641c9a0be17ea0dbc5590972179c3d9813708b63d9a0dacb150c522a520d7c65f02b9069e05b8f1882b70f4c1b085690a7104d63408a8480a733a41698cc0801b056c0d3867f0d5e014c37086d5075206bc00680530a3204d41158a2a835f07240adc09d02b60eac006816d00a614648b1415b80a61b840e9400d895a00320a4c52107fe3a62006c0530dba0e940a481b7064a069c1a081d7053a00340da817d0cfe) (ReplayFast.packedGroup 6 0x26e02782ef0eba1d6c3a487bf046e15fc807809a80a7070c00082cb001a04b4125805301ee01fc1fe811f0556097a07bc053015b000409682850749014e0638052813735b407b8c4a80a70004096828f025a092c00082cb001a070c02983fd07ee0aac056846f0b6a424c032825504de026c2e38e0f0946003c0c142559b0e356c12a82110eaa30ba056c001025a014c165800d0496019405685c71c1e3e9c2088fcf0d7d0a6e2008182815b02b41378dc9020208d67f88270815b361c6ad8d890c0a170c169874d0dea1872013c04f046a02b413782071ba2370c6e4818b004e102c219863e85031abc038425f8186040c00142118c0a084416187df201d0966137809b9ba2370c6b785a90582181404d42559b0e36046ad8d890b5218141699025107e186a11acd871b0636046ad85a90816181411a42398aa602c431c41c3800205d616582eb0df6041e361864d001a197c58d85071fda2b9a078c1b915cd02f605e8dd081cf303c6088bfd1812168451c40bd8af608da001c26104aa0bbc3ae87590e92070c05e82111896312482485bf000608da05ecd6b04b230aa04fc001051e04b203fc001051604b2038c7a30da501965ec8bed17a60b04177875d0eb21d6c3a481c30f7e4124001900f046d014e0968289000304b417b812d05f201940008d4f0d86350465d8691041a03c480e86750cee136c355865d030500be0ce832d18f1000609682f9025a0bdc0008065025a092c01782a300a6372c6088d2300e217ea029c00100a60a8c20e802f00ca04b4125807f01ce1ba4810884522a2185203fc2a30496303c1a38d2080a700bc0008065025a0a8c04f82ed083a0a8c03f821b049602f4073820d0416066c03d808500a61f2c00c863880a7014c11c85fc80a7407433b805281e30ffc0068b2681cf187c3488cd6817b17dc348829a813f0a34096407f84962e945d38c49181e176405e8ce501e20b6c6e2820d04162fac6dc808d02f2068c25b84890a06173c029c6d10ff500be1538001825a0bdc03f80e705da01fc0968001057a0a04032824b083a014c01785bf0806027c37481071fe23852083c107059e301407e8d68820f36dc07e8c0a813f168466b8cc10d221814450407f825a0bdc0968001057a0a04176807f1822312c0788bec80ff0bb40968001057a0a04032824b013e10748c5868b0b7e168434885e10fae1efc22280f105a23012000c12d05ee000403f80e78ce235b203fc12d00ca000416a80a3019602dc17182ed083a1bec0ba849908de041c38687c71f06014c24584b701ce01fc294851d00de0ffa0bac41d05621694125817505ba1234374866719f635a43928fd104bd05d620e80cb05c6092c41685bf02ea1a4419ec5e10fae1efc31042dd8806107216ac41d005f0b5419e4001825a000462582f71ada0b4420e4001825a0bdc1588065025a092c000802f0b7e107431585c900e33fc48a8402f9ad631240388d20800302dc171824b05ba16fc2d082ed069a1074315868b0d2217843ea87d70b4e1cf46ea8001005e3c141b6837113862c844aa808d2202042a1a6cbd3219a2eba16ecbeb2316348401a8da7065a0cbc18a8aab1936373c6cf813d0cbe058216ac6e919c90a0e1e08be6849f0b7c313409f97d62f4c5d7824f17c1019609682f900ca04b414382d5013e0a0c15382dd069a1cbc17642dd85060b540968065013e0a9c2878d50850704b4032828319e60a1c5e68d510496111c69542d585ee04b204fc12d050e01945e68c25013e0a9c3418c02813f0a1c5e68c25050633cc0128d51049634ac37f809f0e761d040e186f90e8e41246a982d50b8e2f34612804d17060bb42408377197501960968287050601945f6864b057a304417b82f90d5240840968065050e2fb4141864b057a304417b82f90d52086c67386e905ba21cc2218aaa8d53312c341c0f105d9192e032812d05060a1c5f68d23004a0bdc1538d6d0c96312c338c41d059e36ec3748ce68c97348c125821105a2346439d8aab0cbe20d42fa8f588b27048c673434d8b8e0d32038c2110e761c92032c12d05f20bdc143828300e20af403290210a1f0a0c17b82bd04360eb437488450bfa136c221c5eb0be2060a1d6c24b19d2300465686030e7d0d1e38a87430dea16ac310406585da0af410d841d025a092c1a38443075a171c3fd8dfd0912143c106820b02f2019431c8009003208e43e5450f980203c460d43ad8b26143c07883ac8887110c60680f1188d110e07e80f917f90d1e20e8baf05be0b6c5f78be70b8e1fec11cc6cf0d7d01c609682f7054e01c422180cb054e0bdc20e82f905060b8c125864b0dd2082c0ba866719f6359c2d58725068e1d0c11c86f5201d199e16786050b3634720bad0c1059e05d2325c24b091b32b466084478c0a166a221c41d050e100e33883c18dd22efa038c12d05ee0be415383c10b8e10741438283049618ac16a868300e2199c02780250e4a1d0437c844306ef408c106820b0316077c03a8431096e121c244837680e316ac17b841d050e0a0c1258403004a1c943a087430df21bd40388c4705a235a2038c04f05ee107417c824b088608340c5807101f2111630d86051855110e5038c1a883b265c0068a9488072f145d78bd30b561814108848c8783100c34342ed91a6003447d40f781ee0bb2162c6c30cbe))) (q (ReplayFast.packedGroup 6 0x8347f885fd0cbe01446148f5c804b173481e806300c1006600080030dde006401282fb0e02000c15382a30b4604ac3b240258002000c012800305fe00c415382a30076168a017c5cd1fd1009603280ae8047015c25a803900fe024a001c00100060af413a872c8007000c2c9800300020ac46918023049609f413d82f71b9636a45f6851f0d2200943a087430df21ee401780330226312c026843508de3702026c04d00ea062c1068ce68067372c6e384370bc900be6e586131ba1008e00182b11a46000402787fd17da0bfc011802f1b9611bc13580331b81013e00182b11a4600646e5804f00a600c203fd041207e05f42268b5480a709a46d4402f8ba6091430686990c6d000e1588001005e0bdc0018f850d7a410481f852b02fa175c2ea86190d7d000e01780030b4600c617b8985058a2ea2017c02f0002174c10c8ff109b6211c0c1402f80060004027827504f600bc08886870062014c6728ce9195a335c2de824c80a7017410686e900a2399c2fe40519d962044124403197a600c45f7402f8006013c17c80030002013c13d827504960bb4343859900a211bc01783b280a300bc62680f91b91013e027812105fd013e38082ff0222048c34382b10b322a64672403185ae0a0a017c60300620b64624802f184100c667d8d6b005f09ac2cd40038002000c00c802384fa1d148228e8d108e18dc6f680be804308ec1a54003800209f42e69041000209f400187010562000413e82ff024632b41338cd6803300043a2823b0b9a08641a54003800209f417f8123177d0006096824b00020b2c00680031aa234c40118685038600646a7828f00420aec6018115184a013c81d402185160a3c1fe824b004100660e18001004604b41fb83a907fa000c6a88d310596003412585f5003202dc0178285179a00c4065810f03c60aac695860500a204046a6846f096e352c24585a91f3e354a028c90311ba155c0d98f9b07d100c61258030805f04b400080030386006401185f507ee0ff46a08d31056e33cc1448035022a047c040802f040d013e2d080508047000c6a880011a620b2c006812d04960bac01182bb180600646a785a1009e350408a8691184a40ec028c75d0eb60e4c3df8868809f000c096800100460a3c00ccd511a62300c15f82cb001a092c1428bcd01f60062011c2eb0006354400082cb001a04b41258023009e01441fe8021823e0aac029802080a301fc027c0ad0047000c5e682eb1aa20004165800d025a092c14483fd07ee008c087803185560082011cd511a620aac69580210c0a078c11a81011a9a11bc6a585a90c361bd43b082ef058e3a546a940219a6234ac61282611f3a03d200cc2f50eb61efc04d40038002000c0e18019017a008200cc00100060aec00c9021025a0004849802100a2070c1fe828f003204742f885eb0922060a00cc051025a070c000828f0bd60fdc01080ef00060aec165824b003200c401140198bd618e400c84e080630034018402382620ea407782bb172a2e446c38bd91af2301c61780231b12129c6fe40238132013c16f90270c061d2c31682310df21c1423e86c70046208406b8517031a03ac7dd40518042000400181c300a202f61fe80a382521d92028c001025a0144147409f853a1afa028c0010386000c01083fd00a204743b2409b8c3a15f43104051825a000400182bb004204c404f80ef05960034125809b00630b34179875d0e9200c402882410179026e6c38bd9185e026c6c4409f8b8e383c2558dfc8137013c12582df0c06413c1184031975e09bc626402183860004096802107fa000c15f82bb049600c4142811509ba0f9c04f80e7013a026c0798c3f068a36b461c409b825a000484981c300060aec0108031057e00e414283f7022a027c1f385b907fa20640518081040e117480e40818102026c16640a3825a00040e180030576008401882bf050a0fdc08a809f10320ff482d808d0cee081c27082cd0101026e0f98875012100c60e18001025a00841fb83fd0006424c14785eb0be200c40f18841030500c684980271032060a010c00100060aec0e18021022a026a010c0210002000c096824b046a027c01880e6813f092c6c38d791b0a30bc04f86910b4201441278d88813f0aec1258d871af2361461785bf0d22168402885e10faa169c7828343068a35d431c80170611026e010809e806303cc6248c4b187e16fc34885a1067900860008003057e0aec0e1812d050a0ff41fb8235004e356407f81e3040e422c01880210946383c032c58b228d00c62b282bf07fa16d41428b9317b2301c07e8d83094642bc290819f06663ecc68f8d8a804f101417240038386000409683fd004e047c01882850006014e051810280070004096802700620a1415582cb001a092c0014031800204b4029828b0be217ac849829b004e070c000812d00a60ff408f82b7022a0fdc165800d0496019404d808105de081c3ae819d1c4241a40188333106a054c637409b87420b32032c24b1a0230bc6c0820f0e76169c81383a11b11009e0638053025a070c000828f0bd60a242da803f07ee0ff4165800d2126092c15580c300ca026c0f1820710f20a6c2fa824b004e12dc12a848b04b1009e0f182070a5a17d4125802700be4294811881f109a1ab47ae8695173a3f6204dc2610136361c6ad8211185d) (q (ReplayFast.packedGroup 6 0x12cc6fc80c708f6089c23b86bb08c216dc332858d0146027c02784b90101027e36e809e8147105c31a8812813f26e44ec85c112f9020674b81f9040625cc0b48561032e26ec4d6917d0a0a07b44e38b6b0cd21a9c39987390e26203421086cd010226f204cc06f13ad0206311845280eb103c6ff405d9f520172002c3a7000901863f786c91de901464e989e312f226d4030809c800b01442928e79032e0e74102800500ea0204487894f128606e4357819112a241bc35d40818a4a15c40d681970d5e064435d864d1386020428b8ae71fda2c6a040cac5161605b41b88ec280eb0034489800d00a214942b88e79040a00140d6839d00ea0264465837507561abc0c882e912021aec2f78303029e19341914075801a014400286750a4a15c473c8205035a3fac0cb839d0d5e38f440981e30c460644174815d0d7636b403a808115a626c406b89a2810300344c680d7131501d64e489af134226444e5830301a6053c60a4005800a01561288954800b014402a856b001a14942b884991fd61a140cb82ed16522c3458a86e50f6e1dfc3af800d02961084035855f1136225c1ce8ae703721a9c03a8005010202a41778383100a0e242988294810300343ce879f036e1e5438d882916350016035810b017202ec002816b019a2204385810880eb059c18388810de61c6202ac9c300a20e744f1837f032e0d742928feb13a60bb42b88499136a0ec4174809f083901461d3819700a2114c2528feb0aee37e442984ed09de37fc0f18e3d03e9014602a800d12aa01540068051040a3c340278197029a028c02a800d00a20814786804f032e003417680bd1619014602a800d12aa0bb402a800d164e015403a8eeb00a2003458a8081013a157424e8421017a19ac073405180ea3bac02a800d032e2b141bd816d15222b8c1df814b03263e1c0284075832e0154057800d16522c542af8669093a108405e807501cf003444d889700d614641ce8ae70372052c1c4818f1db602e405d87170e3a14bc3d8879702ce05ac21d8439000a177420c40bd80d600340a680931e4902be0068b0c80ab270c4898055032e234c01c838b139a116c4e940559226234c0578039032e37e44e684990716015477589d3013a05b41748709083902be48988d3015e02f401c40d786ea05b41d58606817b01ac02a8eeb13a6275404e855d084212e40ff8717097502be0cb89cc815b1084035849d0f4d029e334853e814723f45878b170896287204fc0d30e1d0266479800d1199024e03a895481030e1c4aa407f870e287203ac387164d01960d98a0c80c727944db83c912f501860dd87ea80b7016c0c4405d80ba287c566405d902e3fcc5014055801a014e36e89e280a319ac0b68dd6809f01bc265404da082175402b903d00a21bb2024c48313b500fe594800d13c500ee26086b5005a1b5201ccb27006b00344f040338dc2270a018c10d00a900be5938a1b1f6e2b9a016c5670d9e08e2013c6df13c5008e5fb8bf2804305fc78b4019a23e240a00ac8fb120e1b8448140079f7a25a2001c44f1ddd00067f8804d007e005400182cb0002008400c8f8b000e092c13c83e707fa07f4342865f066605740a98c9b193a327c30185a10b7a2282003c02100060b2c162804d0006001c00040198042013401f801501de000c16580010576008c125827904ee0f9c1fe81fd021e0494082865f0666057423a8153003231f464e8bb705e23062011c04d000600d415d4021809a00fc00a80030002086436185b900423e2c01183fd07ee07dc1f1823d013e1afc11d8e2e80471b0c0269143216e0004017803f002a000c1fe80a30059008602686c30b7200fc00a80030002086415d83fd021e4144415804f0ba6060a00acff10006005415f82bb0596000401d8021004609e413b83e707fa0fdc3268049004e197c19989030a0e3fb447a402380060b2c000801500420b1415f8007863e001c01c903d0059008600182cb0002005415d803b057e09c40108277004e0ff402483f68043000c000801505760afc138905122860b9c5cb8b930eca1afc011829d004d005600180010432008401885d300a60174155803307ee0f5400a8ee68067000c000805d0596003436185b9113a00c42e9803280bb00c400183a080a7000401885d30432211c3198595030500c605b80030596000401f805321e6027402682ab07fa0fdc01883d7009e2abc54589fd0aae06e47cd8f4280a700fc0018001009a0aac1fe83f70062013c82886c30cbe19343948332809f0fb4411404d80060e9201fc00302e900ee0068b21020e17f2010c0010042174c0018245000e1bbc18f82b68043008401ac03f063d00c602e81e3214900b61368d851af209cc5ec40218006000415b8031004200b400182cb00020ff401d82c509ba40fc01a402da1e600b201dd051228609c417383bb1a01008600082190b9a454c010403584ca34045ec826b1b0900c600182cb001a227452c82b7014e000410c80310b46329c5bd8057006a3bc40cd8fb10416007c0d184c3028a091c3518ecb03c900c600182cb001a296400085cd027e34041b58d78802b0054405818280332f646178d791b02361434886888007000400180190ba63fc43fd401980320be401840338432060a018c01905ee006400182a3054e00c41d68ce68063000400c827d0d86) (ReplayFast.packedGroup 6 0x284c0a581630e2e384c6458f1115ee032c03a415f9226234c4da89e3028e25e20a8c99b045a26aa0a3cf3d02d23aca09fc8d3122625e40ea8996826f26944ca8807136504ce31d8842825b3ad46f38f10825714646f4412985ce24d203ec8c71196232446a88d1045601f2091c8e507a22362090d03f16a104765328007130d0466420882a821f1c8470e810f035504560b484b0822732a418b8caa8223177c57640a39ff6028a087c01314dd03ee491891b0e562462051c0a3066603ec08781b302a6141c2ab8fed099a1e947098b07083e2a2a07dc33301f6043e326810d874e1b0a07dc507000e3fb450840e5a15208a2057c7211169028e05188f5228a001c5088949066620241d483a705f60fda00cc32f18a1001e0038103001a2b9a003c00d000e040c44c40078206006407286af0fce064404e83030746155c35d864d000e2eb40a390610e4e1d9c19f83730071001e05780190ad6040c07281910aae00348928007147a15b42888b0e800f003408180af0ad6449400c86af0fce1aec6d680e50cb6064404e8303074603bc00385211fce12f40dc81790ad2155c3e087c30eea2fc483081cb01f602dc55583bf072a0a4c0388f6f096e11dc6d184610aea106a057c0190ad6040c0728191000e14840bc801503e238c40f787e88033001c0728521097a15ac08181790ad2155c00685fd09b2197c8028147116a1004564801920c234cc5f887c3147a2c4420a80af1ebd00662fe88b5003203cc2a886ba81cb043435780e50a0e15ba086c56b020617f40818007001a30d4086864d116a2b243958b28821b345461a410b893e2c52079c1f103d103ae0bc81f11c6215a4079906701d504261df827e8207040c17b800703e6042a081c00703e6040c084810b874e0ff2084c3ef0451040e00381f307f1037e1d18000815f19dc2124007815e001c06f8102800f04242b58007015e0882084c56b015e17f408180af01be040c2b58007015e155c006801915ce06e424a83a3224a20142ad858082070154057cffb015e040c28980070aae04240858e9f074e02740b68f8906e21c5c38d8f3b10061f14780849f160e2bb457a86bf0cda3f543528a8b0c460f34366410b8a261c9c38d8f890139042663a88f4820715ac08183a70002041e1d18bd4820702bc0a5818507a6001c2b5867922420da40ae83a700020e8c081804d11ea2944082c38300d22ed207fc0ff0665040e17b8456815f2524051c56b07460e9c0004007814602bc00386af0fce037e0068c7515cd02be02a80a3800e07dc1eb914a800f001c0068b290146001c057800d16522b9c20b85571d3e1c8c40184950ad610741e386a70bfa00340da90ef0d9a156c27283630b0103163ff84f31d3902be02a8007800e02bc04e80c518462f52062c007015e02740fb8132815f001c4b5809d126a25243bb86230c5220544b0400783ee15ac1e98f0b1c6a0fec06f8637000e41445ea810311762d0424a80af0936031459a41038db60f1c0af8b3e800f07dc1fd80068203255c36d895881ff179c5f881b1034e04da07ec24b0c1503ee00688248143003405040f9a26621ba07bc2fb083903d6193866081e705f418240eb9e8206f2073c4c307d5035e01b8198819b13e456f40bd8cee3ae205dc85f061d009e0068026815705e40558efc817328640068976815f07dc1af40a78a0e40da017c02f0139028e006895509c62b9a050c37f06da243204cc14709b22752027c14709b229ca007c51902960e1c3884005800a398c10082ed0132003c02780050a4e3fac7428201032e1abc0068b2714362c3458a86750bd1026600282011cc60bb40cb800504023a142938feb001e00345948a1b161a2c540d98098813f05f41b34099883a01460548f2d0621003e02780050a4e3fac1008e63032e0264028800f138a233c4dd89bd0cea26b40dd86af0d19003e00282011cc60bb400285271fd6274c04c80d100a2013c00285271fd6003c2b884990402065c01c8849139a26d433a81bb0db21a3438386b50d6e01b48af8f4b1309014600282011cc60bb400282011d0a149c7f5804f013215c424c8197073a07b44f18039109227344e989b5039203440dd86a713aa16b42848e8700a20e6433c811881330014030ce8512f1013e00285271fd608047318197009e0034030809903661abc1768b0d162a05945734099809e00340028e850402286a030c04f032e001473182011d0a149c7f58099036600342b88499073a0bb4594889711362c3458a86690a2a0344210853702e205bc030872303ae2b9c1f485ad0d4e029c39a8e870f420e6c2428f1301421824298821320c21d4c0a886ea8133003450d404f800a080402789c280a706ec4d6404f800a149c7f58e850402398c0cb80530d5e0bb44bc89cd13a6013c04e867f0d1a06ec4da404f8a2a03446d94005800a3a5c8be82030a4a013c04c8915001a255a04cc04f000a45f42928e9703f2080c2598df9073a0264006806f105e247204cc913009f00148be85250a0a3a5c0fc8203096637e41ce804f0132027c0068559029a287443387dd127e0ea474d8b2b07a22a5a04fd17d0a4a3a5c0fc8203138a25ec2e089b6809f00148be85251d2e07e410184b31bf20e74027800d00de031c11386bb0c9a020669c87d303722832027c00522fa14942778e9703f2)))) (q (q (ReplayFast.packedGroup 6 0xc8b483a7004a448433c815b07a60614199815d06d20134033800100ea001c1d1815303920414527402580920bdc0018ffb00c60e9c000806902ca0ccc0ae80670d8619746d6802520aa016c04781c9029e04141e1807c811f040c03ac91301c62612034c3a7000607cc072404980060e9c1fe81f300c605941fb84571ff607ec0f186c30cba1934199882b0d7e01d42a686b3033641b423a8471093206f404e8f4506e20122033c08f11a5016e1f9831c804b42cc07a8329062631aa001c06904020e9c03181650666057470087f70a4a158c7fd811900b6019c33c8e410a461a843268657004a0fcc05e80750312115400180bf125214341c78fed13d102fe0a980bf020a04a205fc8c10a1a0e3c0cf406780b601a47fd8201074e018c0b2833302ba14940d386c30c9a0f8c0a9807d02463c540338e290329019e03380fa80fb325c64483131921019e78a8fc880b701a47fd811904020e9c031816502ba1494700856300b619e472085230d42195c01280bd07e61154033818900e9019e1db898480b701a47fd811904020e9c031852507c607bc17b86c30cba016c1218183103a20e441e8837021220ca02dc67703361a8404a80bf03da172c033805b0d7d019e1f180e900fa019c4c283e302a23c546138bb104b6310203ad093030501a61d38069040e0392034cffb02320e9c031852d00d201d41d3800100c60f8c1fb82f7036e032c0b280a281970f8c1d18a89157a283c527836f0315023e00083a311e901a67fd80630a5a04641d3806900eb3d040be8ecb0a4607a435f4069874e3fec469897900c60f8c323819307ee1cc470982f70bce1f040db8985026e01a432f81c3034501a61d383330d8615542838f830c9a132435f84991e51019e23f821501a625d2031c3a703ea01a40338111074e04340fa806305ee3fec065820101ca0fcc03a89ff142628cc4f883c707460e0c6d24075969e29a41c181a100e9019e1d381f500ce01a60fd80e480cf07d410080631ff60e9c08682f70196019c08c81110ac6052c1c38115097a3c3428d86b10cc60fcc06780ff06c2060c34080251a1a023c453806913ce27a41d18da480d301a45f281050c02134c7e640ff874e36b40b48f150329033e1c3814b0a3206cc007812d1d6a279c06780d10e3204ac0a380ff1549019e47a88dd00ce0f240e54115870e052c199815d1d4e006c64787af11ba0e8c1198f9313d104460fa820112d23fec03182f703ea080449483a7021a032c1c2811503f63c342b9833302ba04cc04a8163022104567fd806305ee07d41008929070a23041d3810d0196158c08c892101ca0fcc08a84bd0a361ac4331813f06c2060c3408d0d114e08fc0c0835902bd06861d183c91b49057e28d86bf1fd60324074892f1e7230fc26985bb201904fe0af8920822b1934199850b1fda2522065c0cb13c1038e0a78104819708044c280e303f63c342b9833302ba3ecc06540e3827e2612031c3a703ea0ff40fd83f70752018c0718ffb03620684517814b074e0ff40fd897f07ee0ea47dd87310e662fc4743871b03fa073408a81f903a907f67438bf1029623d448581f987461a9c1cd81c5052602dc15d41a183422824509900b146506867dd87330e3607e408a81d50342065c56841f991ea242c80588ee8363038c0fa820112d1038e0fa8201074e0ff40fd83f70752018c0868ffb00ce19340b481190362248428c814b070e213c50889fd07463fb46478d79066629dc54e82e70cc6038c4f78183187e08f41648d4083630e9c1fb83a9040206cc007894912d624d41d186691ef23f7439c8333101a146c77b8feb12c105a610083a71b5a05a4490819509c628420caca150362282a0b4c201001e057e49e8fb71291019e460800f11b9018e4f08ffb074e0fdc1d481f507fa07ec100810d0c9a234c4da806302be244c4bc81bb130a05a428c838716d611a408c873306661ef438d86631cfa06540339149030608f414785db0bda05ac4e741f5874e05d60008ffb03e9018e4da8175122a018c4d4417582ea02720fad047020f041c1d18afe82df277404e816f136502f610e835710be02f40c1405b8a9a186424b884d00b507be1d383f71ff60f8a0f6cfa30c8107a62a585471f5638ba0ebc1771b31067e46d8fed118d00961fb8d0d05ee009442f88a48247048c0cf41d5832e2bba0e6ce8d169d072e47483c511f103fe2528df901fd072648880df128d070e29085bb1dba426c32c41bd92ce040c48941b79022090a0dac4a3082506c61d188a8825b052c28c8387025906b60e682a0834f0c2c6d6875083470c6c37e86f0831317ac88a417b80f605ea091c18911ae0f34091419f91e223841e588e88327064c7bd8f43131904261bc810882a305444d5412b836601a4545812b1609066e33b85292225066661481aa82a3245c4cd897d02a20de41e58f7b0e661c6c3b88ea910f904fe09f89b48257033c1c6812a832726747bc898a831b30a40d2418b845a0f2c6a14189879e048a0bfc7330e3621fc4a44097957a283c04b894680e71a9c336807280c725ec03189e517663d0a0bacfb712f105c67fd904682df3edc4bb416b8cd21a4a0b3c3a70666059632f86c282c7054c1d1876b176e09ac64d4111960e19a408887da8197092c04a90871226234c034814f177501d64bf88f71296) (q (ReplayFast.packedGroup 6 0x13440ae86250cc9008600d809d0d5e1aec3268ff10552011c27383d90616031c036821700c200840f880a908f604c403c808b072e0512054c0070932270c0288f450dc227540708038814302844878371133d027600d86af013a0f6482286bb0e0616ec29986e704ae1c0204ec04700361abc06385690b7611e42a4854f1dc619f436a406d80ce01ae002812a8043085c010812f00f21c0a033cff10035011e22f84a701ba006c35780c5037e011a031c58b08c2040a030c0c1037e02d2023c5691a4e085c00f80e5008e11ca028c2510002255201fc0af0df9006e000803f0036270c57386a7074606e4030856b0aae001c50d877b092617f404e8955116a137c32691b11635006e01f80510dbe006a028c03f0dbe014409540618256006c028c061007e018c07781d10b12129458a8197161a270c0d980511529018e03186dd077a00e43fb84990a4a00340028197094a27344e980d11dea1c1c036898503121b0c07f86b30d7d01860cb8067007e01ac0068061001a273436e80390fee1264099812d00aa0034077814f05d21502033c03f00d61b7401c800d00c2001435f8197016e04cc002800d01de0d7409680550d860574033814f176e3ce47038f3480d700144e18a1b015201ac742805501e202dc0cb86bf161a257c79c8b15080e02b2078c9c31d0a0154078814d0ab2071c39389c300721ea4753406b80d63a144aa406b938602a401f806b032e2c32035c52500d63fac58a406b80d6053428684b9093a108409a809d0cf21a74326843d0f561e5c7228ebe826b157c336816d1cba2202054c12d015204ce0028164815300fc01c8e851bf201542578b0d094a2c540358133026a02a43c84135884214646fc84991d7e10e4348840711d904ce38b80a98f3602a454a401b800204ac00d82ed007e04cc2048a1a8267003436e89790d1e00e200dc03f05da45fc70c812d00721b7473189c300362552096c9d5001a2c6a095c0010df504a67f280071fc5048e00c8e1d0195048635c855281931844074407d80fa0322055c07d0155008e03e802280e301f4038411980fa131a066c07d0199045603e8534822701f47af407980fa01e2088c07d1e11043603e8428821301f42e2410780fa3d2a082c07d1b69040e03e8f2a810701f404140ff80fa2fda07dc07d1cb103d603e87ca81d301f42ce401f80fa007a072c07d17b9038e1358caa81bf0dbc1c28aca81a724941b7837d070624e2067c20b00330064067832d0661033e67183391955032e06586cb0225032e62c8c5b062a314200cc01918cd009612580248187206c29e8a5a817f357c67c832118f502f65dc8ebb02b9028e01b8e74812f19d433c83dc80b7016c0008898811f0ea4723846280fb212c0068001113901d633787d0808319fc0be908503b6007435784bd0a422a0433f85670fce204c03a8dfb0c5e010407381c080831abc33f881303b612f4290801d00ea159c187817d06a23a3435787e700fa3ac4020820a80fb1abc00286be80eb3f9c1dc859c80d32ba400689b680c7226402dc00d10910076031805b003a000417f406793860e7c4da4063803a1a042c6817d047a04d41b3806307e61a6c74c406382fa019c2c68681047a0d9c031869b0291019e2c6817d0d0208f41b3806310aa1a6c26c85fc80c7160c0be86811c06174411e8367026a16442c7858d0b161a6c31e81d3002e0f84150828080b7000429084bd09be398c2fe868115021744409404d800a17f2018c9eb001a25ba00ec01d0d0205f429084bd00622d5411e85cd03862dec026869f0ace00148a1404d8ace001432f914280630074002852102fa1a042c6836906ce1a6c0d58e9907e200c42b4854509d64062018c01d0d0205f41b4858d06ce1a6c74c83f10a42136400284bd0a0617440f2401da022162c83684bd0a4205f43408503085a2d547d58001076a16442c781c3026a0d9c1478087009a0aac00e803100b60ba403181550191018e006817d097a14843408503085a00042c8858f09ae11b406481430aa61abc1f08df9000e2c8200ec0c3019211bc00e84d680b712f4290817d0d02140c2e88001083a016c6198d9105b2357202dc00105da05f425e852121960ed459685710df50136290817d097a2d5434083670b1a162c3a782ba8033006462d40498a42055c8644003932a260c4d9913913490006034800300b641c40fb91450002013402483a700c6156c0e480750002016c00191450b660ccc17d83a7071e193403340639ff6018a034c00320e207dc000804d00920e9c03a800100b601a48908333074e000c8a28049009a0bec0e483f70752202203ac0df141d01a600182fb074e016c1fb83a920e207dc8a28001009a01242d9833301be025c5274067818e1b0423a82be80c70e9c00182fb20e20fdc0fb83e280b70e9c02681748003013402483a700060bec000914520e20fdc0fb89b312220ea44bb81bb16d61cc42f3805b02ce14340a784690656133c20380c71e721afa02dd0471d1a05ba026c451000501260268007014615ac1d3800305f601241fb85b30752000408383a31d1a284455f81b302fe3c0a026c56b074e000c17d8049009a059c83883f703ee0ea40008979122626d40a781bb1cb60cac840404d8ad605c2024d145000500960908756803b002c00e813d0959000e02482f700c6) (ReplayFast.packedGroup 6 0x16c400e80010d72204c7758bfb0bf2018417c80ac803b16c402d802b0c8a1ae4185801d0ace2fec02a90bc803b000401587930b621914185866510be18f40a0801d060200141ce8049041212a429d8aeb0096052c62d807f070e2f5c595404b8202254a024c02b0b621914332804921f217fa024c02b0b62191418580010f2615a4332885f0c7a050400e8017035a0ae435c8a430016004c23684d70a3a109c08a8090803b016c002801d01f6218c29081ab0892018c2b48148805716c43268001000a176c5e48127095214ec35c8aeb037200ac0248665163e190c025910300b9012e002839d1fba0322015c005000214ec2548c73024203bc0658001000a0e74104800701922c944a9814b070e1464636816b0b561fcc3fc8bf10e3e07140c7802b04c6012a024c4bd0002016c431852100ee15a40a28179016201247d581ab003e01ec22440778a42001402e817d0292007422481aa80bb01741ef8076824f16c43268001000a1abc5fd809d007217e409589c30a22001c0658083005e08240a4806e8243001410680ca823f254c013891e819f001406740b1814a02c208ccdf7035211048188578816302c415c41158ad2005c0a181ad057200a45ef407d80b604ec0ef912902f601f2085c2e114ee0a82084c52b0a3a0572060c8610571011e0068005019203040038047153e2a4a00cc00504120062083c9d7001a2c72081c99f045a263a07ec6b9016608e2058c0b11c1903ee331865b003a03a2079ca57001a260a078c52d0311013e006804e81bf037c1be838106da292206fc0df14b60dcc52240ed841603460688a5681cb09741398bc081c30a1c35040dd90b61a8206dc00705d1018e2c2806281b30004079409d87ca0272061c21b0185035e10e864501d100ee33d803a81ab0d044c740d1800e2602064c9c5000e2c8a061c5c7019103065638007133d02de07e80c2813f2df45cd8315173d020e006839d1fda01943f0402d805a020a035c0a900d6003439b408380020f6c040ce3f003501de5298a66805b14b4011817d0102195c32f86b9013e0004002820b1d9605f433c852d005a020c0d5402d82fa00040148077016640f41b485af07c200b441d409f9d9619e471980838d3630a481e809e8103436c38181aa8053049c08f82b88047020c011808100523b2c04ccd99061a466a040c0010c9a197c01f407996d22dcc18a8b6e8053008c0418001005216e403c864f01023d4400d408180b6197c5fa80cd203901e6326801b0cea2b5401fc39d01a201440968081138500a604180290cbe02da014c0830196008c02d8005000214b40bd803f09e201e419b84b70052159422f886100fa04ec090403fa30a02340bb848f20e500a604180cb000a0e5c8824023810617ac2fa802915460a1c04c803f0046069204cc5f500520be400285eb1546020c1598099016e032c2699104813300a413e80c10d2a016c0008645020e1e4c322830b1a1a1ae406a83e08053030402d80290c8a1e4c08386b901aa006a01fc03f0d2e38ec5fc81d68053020c0008029013206947a9885b0159026604180290bea0e5c04c900501ad02660148023818217ac34a86970be2020c02d80010cbe1ae40118bf501aa440c04c40d78446216c0b081391bc900a62fa802902ba0e5c80240d58ace37ec7a74029800217d404180cb05520ad413c84d908ea03445398c6318ae2ffc62f8c5300523152068c00d018b009c4bc40c18d2a020c25e85430a92152c52180c102ba2dc45b6831716c903062a184f309ee38ec06b8de4816f05740654083800a0004104820b0a5a0be405b867902fa0c6404184bd10c23ddc5388043007e0ae486b86392231020e00080050416082429680b70632030406285f502fa19e4296805b007e195c32f90d7030e2fd404140c5800a0824540801a8183000400282091d9602de00086b907b63a8c00d40b586aa449a057c1e102b902b6002820b019501e600290f7004e01e405c40a992de009c4c0409d82561b8401c409980ba0f7c3cc4089821623ea03cc8dd09422882039c027138101ae00289ed004e295a030c5b10c8a016c81185c700ab02ec0744035982e307c1908c36804f01cc1f2802700c201ac0dd805b0dc200d41bf837d00aa0f9401c867f001a0f9476588b5083a1c042d88657206604544e682fd13a500d601383e500c219fc409806b0d5e159c0e8800d00b6001403c817d008200d40848ecb116a14b420e820b0b622fec044865701fe06ac08a860f185229c44e9914d01da03545af8552806b1b8401a407987ca01ac370803900d601cc1d7800d00a2170404c8e5a804f009c0354061813a07441f283db00d601840068e3f00f102760358061001a1b7c4d540838ace17c47d5810701f6428c21740798dc226a2039c00d136901b60a78c5a80c30184013806106da0034002839d13be01cc4d94061801a0014030806d13ba3edc4d9406d80c21abc0b9834303a200341f286e1136e3d0c399877103b24312030c6af1d460d0c0e887f080bf3d44317863101fe3ada023cae5001a26ca019c1f11e8d008600d8021055e3fc2010c09d044601b400d8217004238fc04181f10d5e001c2b587e70c920c940508d95006604a2010c04709ce006c04e86af044a088c10b86d107b21aec185802101b603640f1801f0be6130c0a2805f0232))) (q (q (ReplayFast.packedGroup 6 0xaa009cd131a86094c6d7400b8046000400285fd0066008c00a8001000a1ae4106809d006a002c1468013024236b405a835b0da9004e35c8501097a159c02d8a7709a22a745aa845900fe42f4775914d1bf5002e0008023000a083404e8035098a159c019824b001600dc268815909a62fa48948139086201f407c867f0096167a005c00100460014106809d006a12f435c85670242048c3c98dad0026002c0a0867f217a024484b851d230100d60ae8a730126316a019c0230056159c00080b7002a001435c820d19be33846558b7101361f8c71083930a3e2ef404a84310bc632e402b8501007613bc33f824680632f1c0188a83178500c6135878e805b337c0718bbc804f002405f803505a23072011c0270002006c3578f4f0cea007c01680311b5a01840118eeb05f201c2018c00100361abc7a7801f0012048406582f90236008c82280d3017e307401a82d101ed009e00f800100120ae400d865f005a009c0638120804f19340008dad1dd600fa00cc0051646007c4a94017805a44aa008c97b004e2712004c01b002e007c15482a5000a0064004801105161d5c08e800100220aa400482a50032005c019817903ce0a2c0f880050eae03b437080f2802300240268583007a006415482a500221d5c01840118012006415482a5051500260268583007a161c00c803320421abc02d85010c7200440048eff14e2092481580530cfe01141b2404d808600cc31c86af0ace005c00f82a9054a01340584031802e007c000839d006202a401381b314b63f7452a4045802e0aa4152800105220a2c0438355015900f6019861100b601fc89540338d5e000436b883b002e007c012c001000a027409580071385006600b801f0552005200bc01700363bac2b482a9003200f47a8865d01fa13a401940198166005c00d8eeb0d5e15a415482ad054a000400280f9002a0064369888b09de19f404e8025198a296200cd02104720d245c68ba117022d7c3dd8b5a802f005c53b815d229a011425e80050002082415482a50b66005465385970522056409e80790359005e02c800500020824154801902461e4c00b804500350166002800104120aa406540458ace06b431c888a808744ac00d403d803e006c3578f4f0c220a8400b8309021500ee8158812805b007c0d74023803e001401683f500460822016c02d055e007c08b80ca805b008c1578679003e00b405e8001003100b600f864d0c8a02041f790070b6601ac32b865d0d72217c157834f16b20cd434b8fab01ae02ec41d40239dd6006a00fc02d0076007c01e802302f214b40008dad0cf23b2c322869b10be0464087403b804600f407581f10131008e01d80230d5e0e44016403b804614b402d803b005a0364082813b028900ee01e801f0a5a19e4765817d06ce1734820903d0cbe0662011c001003e0bfc00f80050a5a008c5c2803d21b600b47a385690cba1ae402d801b1ea238fc02f878d17f600cc0ef80c11dc500ce33a803b0f1900b6016803c804700f400f8703000200b401182ff00c5008e0bc8569007a007c296805b033a00dc7bb80ab00b2025c350401f8a5a00cc00f88b51d760f9c26a867303560a1418582e0803f00cc0008043008a021c0118569010a02347ae80f10a5a016c07f86b90cba195c02e8145003e06fc233829f0c2e018c06680dc80c700145e480db02550176296830b0c7a290c33c846501cd01160198044808700cc02180458f1605e401140438a5a038433a801a806700cc01ec52d1d6e006a019c0330566017401986b9056603c402d80ff08c211e41cb804520663ddc83e403381e2016c01984f509f2018c04486950cbe03fc148804300790226078805b0111018e01980f100b60214031808987ce17c4089406389f213d402d865f01fe00f60b0813b00c500ce819852d0d3a0e5c078805b200a03fc35c80331fb2218401e810d027602246f283a701160494791408ba062018a044c087033a3a74230877d08e100ce296869d20660e5c0028033010e4412019d0330a5a1a741cb8005005a00cc882407f8cb6198c074407d9956103466d4073800a01cc05c407b804e289203bc005023d01c601180af019d01965e3826901c90156002829880a73b9c1ec818501e9013625e90fe802b0054895802a809303441a980070205011e1ce822f1385007600e81b900c900760298972802b000400285fd003a012443082ad05661ae439085b1000200142b38bfb014a00548a68553013a37743ec8109008e022c1448501009a12ac21f867f005d011e002820b08be11ac19b80890255005600e804910c21ae42b380a500b600f408885b11dd62fec15682b30002001404e8ddd0fb2042403b801500e2011c0da862f039e3ba2023c03d05661c84000805b00aa01f489480ab008e077406a832505d230c203bc1eb01162a743fa4049803a012402ec54f027628d2024c01d009200ac35c8bfb054a16c402d8ddd009a01c42b385b100b601543178487097e154a02acee309ce12f4332404d8212012c2b3805b01463ddc74e8ee300e1012e2b384ff09fa13cc21191811025012600e872100020ae4024856909f6159c27c90d70ace15a481683df013d012635c85b10166292c87f85528077204c06180b300750076015801d225500ae000804c803b001400085fd003a36b4093401d8cfe) (ReplayFast.packedGroup 4 0x5c77586af1e9e007c0018005001e0084106400f803e02844ea806d00a100260058e3f0752005c00480c51385002600f84d900120e74006855700a244bc50d4009800a0e7403980b900ee1dcc004400b8072001404e89c30026001404e802f0016001404e89c30d5e0104047800f0a22014450d809321c1003e0028a19001e01da005c005013a270c03786af0022002c28586531fda020c7758abe8023270c002839d01922c8c4bf85071bbe1f82005c003043e0e741b9876a8013001403d8b188007010c004800300220be40054011800200140118003002a002429c8011004a00a400e402580ca00c200ec011000a008c0008539002a0cd2008c0230002001429c801b013a0054326887b0cfe00ec02b8011005a0014011800100360274775801d04120104023803880233bac00280b7070a0104591801100d23454083400b818e0ae2001c025000600ac00580230c9a0004002820b013a00bc002809d003a3ac40208047164600440348107014e3fb2012c0230049004e003812a800700ac0058023006600dc77580351b5a000477580df002a001443d87570062067460e8049001a0c9400180130dc21ba40138998806f008c015803300160004002820b006b0054653833510f61abc02090bd20561ff40c640338002001429c402b8046)) (q (ReplayFast.packedGroup 1 0x3c006804f000e224c44a8019158e2b942158b190dc601541b881b90ab214347da880f0676195432887630eda1dd4657829700e9003e004800b0322) (ReplayFast.packedGroup 0 0x19c00d8001001638fc1d4801f0d0a1b14001821f000a0e740048eeb0322))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23647 : (runProg 6 (evenMask 217) (s23647,get4 s23647 0) p23647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h86 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u118 := (R u126 (R u102 (R u86 Z2780 86) 102) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z822,(R Z5247 u93 93),Z822,Z822⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6923 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2680 u120 120)⟩,⟨⟨Z178,(R (R Z4500 u56 56) u120 120),Z178,Z178⟩,⟨Z1027,(R (R Z5532 u87 87) u93 93),Z1027,Z1027⟩,⟨Z2018,(R Z7228 u92 92),Z2018,Z2018⟩,(R u107 Z3045 107)⟩,⟨⟨Z372,(R (R Z4890 u56 56) u120 120),Z372,Z372⟩,⟨Z1254,(R Z5744 u93 93),Z1254,Z1254⟩,⟨(R u107 Z2240 107),Z7425,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3378⟩,⟨⟨(R u107 Z554 107),(R Z5078 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1426 26),(R Z6362 u92 92),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u49 Z2505 49),Z7653,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨(R Z906 u22 22),(R (R Z5281 u56 56) u120 120),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1789 43),Z7073,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R (R (R Z2760 u22 22) u38 38) u56 56) u62 62)⟩,⟨⟨(R u1 Z213 1),(R (R Z4608 u56 56) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5566 u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2067,Z7263,Z2067,Z2067⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z391,(R (R Z4933 u56 56) u120 120),Z391,Z391⟩,⟨(R u26 Z1315 26),(R (R Z5779 u56 56) u120 120),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2272 107),Z7456,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3439⟩,⟨⟨Z606,(R Z5129 u78 78),Z606,Z606⟩,⟨Z1522,(R Z6550 u92 92),Z1522,Z1522⟩,⟨(R u49 Z2523 49),Z7703,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z983 u87 87),(R Z5339 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1873,(R Z7129 u92 92),Z1873,Z1873⟩,(R u49 Z2902 49)⟩,⟨⟨(R u102 Z277 102),(R (R Z4747 u56 56) u120 120),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1149,(R Z5660 u93 93),Z1149,Z1149⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7323 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u126 (R (R Z3209 u110 110) u118 118) 126)⟩,⟨⟨(R u65 Z446 65),Z5001,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1333 26),(R (R Z5849 u56 56) u120 120),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u45 Z2312 45),(R Z7522 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3495⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5152 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1584,Z6779,Z1584,Z1584⟩,⟨(R u49 Z2586 49),(R Z7778 u118 118),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4386 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1000,(R (R Z5404 u56 56) u120 120),Z1000,Z1000⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7183 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2986⟩,⟨⟨Z341,Z4783,Z341,Z341⟩,⟨Z1174,(R (R Z5704 u56 56) u120 120),Z1174,Z1174⟩,⟨(R u43 Z2214 43),(R (R (R Z7358 u16 16) u92 92) u118 118),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 Z3283 64)⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z5038 u56 56) u120 120),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1407 u92 92),Z6134,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7585,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3551⟩,⟨⟨Z756,(R (R (R Z5187 u56 56) u78 78) u120 120),Z756,Z756⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6839 u92 92),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,(R Z2650 u56 56),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z826 u78 78),Z5255,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1746,(R Z6992 u92 92),Z1746,Z1746⟩,(R u49 Z2693 49)⟩,⟨⟨Z185,(R (R (R Z4539 u56 56) u93 93) u120 120),Z185,Z185⟩,⟨(R Z1036 u92 92),(R (R Z5537 u87 87) u93 93),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2028,Z7240,Z2028,Z2028⟩,Z3061⟩,⟨⟨(R Z378 u16 16),(R (R Z4900 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5751 u93 93),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2244 43),Z7435,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3393⟩,⟨⟨Z559,(R Z5087 u78 78),Z559,Z559⟩,⟨Z1430,Z6428,Z1430,Z1430⟩,⟨(R u113 Z2509 113),Z7657,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4100,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z933 u90 90),Z5300,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1827 107),Z7092,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2807⟩,⟨⟨(R u65 Z227 65),(R (R Z4680 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1126 86),(R (R (R Z5573 u56 56) u87 87) u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2080,(R Z7296 u16 16),Z2080,Z2080⟩,(R u45 Z3124 45)⟩,⟨⟨Z397,(R (R Z4948 u56 56) u120 120),Z397,Z397⟩,⟨(R u26 Z1319 26),(R (R Z5785 u56 56) u120 120),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2276 107),(R Z7484 u118 118),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3455⟩,⟨⟨(R Z614 u92 92),(R Z5135 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1572,Z6664,Z1572,Z1572⟩,⟨(R u49 Z2528 49),(R (R Z7737 u92 92) u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3710⟩⟩,⟨⟨⟨Z87,(R (R (R Z4174 u56 56) u78 78) u120 120),Z87,Z87⟩,⟨(R Z988 u87 87),Z5360,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1879,Z7140,Z1879,Z1879⟩,(R u113 Z2937 113)⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4754 u78 78) u87 87),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1154,(R (R Z5668 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2176,(R Z7338 u16 16),Z2176,Z2176⟩,(R u64 Z3220 64)⟩,⟨⟨(R u26 Z465 26),(R (R (R Z5008 u56 56) u93 93) u120 120),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1368,(R (R Z5859 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u109 Z2322 109),Z7531,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3501⟩,⟨⟨(R Z694 u16 16),(R Z5158 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1588,Z6794,Z1588,Z1588⟩,⟨(R u113 Z2603 113),Z7784,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3762⟩⟩,⟨⟨⟨Z158,(R Z4398 u87 87),Z158,Z158⟩,⟨Z1004,(R (R Z5412 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u102 Z1970 102),Z7190,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z350 u87 87),(R Z4825 u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1209,(R Z5714 u93 93),Z1209,Z1209⟩,⟨(R u107 Z2226 107),(R Z7367 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3320⟩,⟨⟨(R u43 Z519 43),(R (R Z5051 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1411 u92 92),(R Z6236 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7599,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3569⟩,⟨⟨Z773,(R Z5197 u93 93),Z773,Z773⟩,⟨(R u64 Z1638 64),Z6850,(R u64 Z1638 64),(R u64 Z1638 64)⟩,Z2662,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3890,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5264 u56 56) u93 93) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u102 Z1768 102),(R Z7005 u118 118),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u113 Z2720 113)⟩,⟨⟨Z189,Z4568,Z189,Z189⟩,⟨(R Z1041 u92 92),(R Z5542 u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2043,(R Z7249 u92 92),Z2043,Z2043⟩,(R u64 Z3070 64)⟩,⟨⟨Z382,(R Z4916 u78 78),Z382,Z382⟩,⟨(R Z1306 u93 93),Z5760,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2248 43),(R Z7444 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3399⟩,⟨⟨(R Z587 u16 16),(R (R Z5106 u78 78) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1473,Z6457,Z1473,Z1473⟩,⟨(R u113 Z2514 113),Z7675,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4124 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z954,(R (R Z5309 u56 56) u120 120),Z954,Z954⟩,⟨Z1837,Z7110,Z1837,Z1837⟩,Z2830⟩,⟨⟨(R u65 Z237 65),(R (R Z4695 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1133 86),(R Z5578 u87 87),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u102 Z2088 102),(R Z7301 u16 16),(R u102 Z2088 102),(R u102 Z2088 102)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z402,(R Z4973 u87 87),Z402,Z402⟩,⟨(R u26 Z1323 26),(R (R Z5807 u56 56) u120 120),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 Z2299 45),Z7503,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3462⟩,⟨⟨Z618,(R (R Z5141 u78 78) u93 93),Z618,Z618⟩,⟨Z1576,Z6740,Z1576,Z1576⟩,⟨(R u113 Z2550 113),(R Z7754 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4240 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z992,(R (R (R Z5369 u56 56) u93 93) u120 120),Z992,Z992⟩,⟨Z1885,(R Z7173 u16 16),Z1885,Z1885⟩,(R u26 Z2956 26)⟩,⟨⟨Z309,(R Z4761 u78 78),Z309,Z309⟩,⟨Z1160,Z5677,Z1160,Z1160⟩,⟨Z2197,(R Z7345 u16 16),Z2197,Z2197⟩,Z3255⟩,⟨⟨(R u26 Z476 26),Z5015,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1383,Z5972,Z1383,Z1383⟩,⟨(R u109 Z2327 109),(R Z7535 u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3519⟩,⟨⟨Z724,(R Z5172 u78 78),Z724,Z724⟩,⟨Z1592,Z6801,Z1592,Z1592⟩,⟨(R u113 Z2613 113),(R Z7791 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3769⟩⟩,⟨⟨⟨Z162,(R (R (R Z4406 u56 56) u87 87) u120 120),Z162,Z162⟩,⟨Z1008,(R Z5522 u87 87),Z1008,Z1008⟩,⟨(R (R (R u102 Z1990 102) u110 110) u118 118),Z7194,(R (R (R u102 Z1990 102) u110 110) u118 118),(R (R (R u102 Z1990 102) u110 110) u118 118)⟩,Z3021⟩,⟨⟨Z354,Z4848,Z354,Z354⟩,⟨(R (R Z1224 u22 22) u56 56),(R Z5732 u93 93),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R u107 Z2230 107),(R Z7401 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3326⟩,⟨⟨(R u43 Z530 43),(R (R Z5059 u78 78) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1416 26),(R (R Z6254 u16 16) u92 92),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R (R Z2482 u110 110) u128 128),Z7609,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3575⟩,⟨⟨Z808,Z5205,Z808,Z808⟩,⟨Z1654,Z6857,Z1654,Z1654⟩,Z2669,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4036 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5272,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1774 102),Z7044,(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R (R (R Z2756 u22 22) u56 56) u62 62)⟩,⟨⟨(R u1 Z195 1),(R (R Z4574 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1064 u22 22),(R Z5553 u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z2049,Z7258,Z2049,Z2049⟩,(R Z3099 u128 128)⟩,⟨⟨Z386,Z4925,Z386,Z386⟩,⟨(R u26 Z1311 26),Z5774,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2252 43),(R (R Z7449 u92 92) u118 118),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3433⟩,⟨⟨Z593,(R (R Z5112 u78 78) u87 87),Z593,Z593⟩,⟨Z1489,Z6476,Z1489,Z1489⟩,⟨(R u113 Z2518 113),(R (R Z7693 u92 92) u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4142 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,(R Z5331 u87 87),Z960,Z960⟩,⟨Z1859,Z7119,Z1859,Z1859⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨Z249,(R (R Z4712 u56 56) u120 120),Z249,Z249⟩,⟨(R (R u86 Z1144 86) u118 118),(R Z5585 u87 87),(R (R u86 Z1144 86) u118 118),(R (R u86 Z1144 86) u118 118)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7310 u16 16) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3191 126)⟩,⟨⟨(R u65 Z434 65),Z4992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1327 26),(R (R Z5839 u56 56) u120 120),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2308 45),(R Z7512 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3467⟩,⟨⟨(R u45 Z628 45),(R (R Z5147 u78 78) u93 93),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1580,Z6758,Z1580,Z1580⟩,⟨(R u113 Z2557 113),Z7771,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4310,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,(R (R Z5378 u56 56) u120 120),Z996,Z996⟩,⟨Z1889,(R Z7177 u16 16),Z1889,Z1889⟩,Z2975⟩,⟨⟨Z328,Z4772,Z328,Z328⟩,⟨Z1164,(R (R Z5698 u56 56) u120 120),Z1164,Z1164⟩,⟨(R Z2204 u110 110),(R (R Z7354 u16 16) u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z5020,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1400,Z6012,Z1400,Z1400⟩,⟨(R u45 Z2336 45),Z7554,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3545⟩,⟨⟨(R Z749 u16 16),(R Z5182 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1617,Z6820,Z1617,Z1617⟩,Z2626,Z3795⟩⟩,⟨⟨⟨Z173,Z4496,Z173,Z173⟩,⟨Z1019,(R Z5527 u87 87),Z1019,Z1019⟩,⟨(R (R (R u102 Z1994 102) u110 110) u118 118),Z7206,(R (R (R u102 Z1994 102) u110 110) u118 118),(R (R (R u102 Z1994 102) u110 110) u118 118)⟩,(R u107 Z3035 107)⟩,⟨⟨Z360,(R Z4858 u93 93),Z360,Z360⟩,⟨(R u86 Z1239 86),(R Z5738 u93 93),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u107 Z2236 107),(R Z7413 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3357⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1421,Z6304,Z1421,Z1421⟩,⟨(R Z2486 u128 128),(R Z7643 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3593⟩,⟨⟨Z812,(R Z5225 u87 87),Z812,Z812⟩,⟨(R (R Z1674 u92 92) u128 128),Z6871,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R Z2676 u120 120),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z823,Z5248,Z823,Z823⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6950,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2682 49)⟩,⟨⟨Z179,Z4510,Z179,Z179⟩,⟨Z1028,(R (R Z5533 u87 87) u93 93),Z1028,Z1028⟩,⟨Z2020,Z7229,Z2020,Z2020⟩,Z3047⟩,⟨⟨(R Z374 u16 16),(R (R Z4894 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u26 Z1255 26),(R Z5746 u93 93),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2241 107),Z7428,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3385⟩,⟨⟨(R u107 Z556 107),(R Z5083 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1427 26),Z6366,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u113 Z2506 113),Z7654,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4076,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z921 86),(R (R Z5294 u56 56) u120 120),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u107 Z1815 107),Z7074,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2787⟩,⟨⟨(R u65 Z221 65),(R (R Z4660 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1122 86),(R (R (R Z5568 u56 56) u87 87) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u102 Z2076 102),Z7278,(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z393,Z4936,Z393,Z393⟩,⟨(R u26 Z1316 26),Z5780,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2273 107),(R Z7457 u118 118),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3451⟩,⟨⟨Z609,(R Z5131 u78 78),Z609,Z609⟩,⟨(R u26 Z1525 26),(R Z6552 u92 92),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u49 Z2524 49),Z7706,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4166 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z984 u87 87),(R Z5352 u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1874,(R Z7134 u92 92),Z1874,Z1874⟩,(R u113 Z2921 113)⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4748,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1150,(R Z5662 u93 93),Z1150,Z1150⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7329 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z5002 u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,(R (R Z5853 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R Z7523 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3496⟩,⟨⟨Z688,(R (R (R Z5153 u56 56) u78 78) u120 120),Z688,Z688⟩,⟨Z1585,(R Z6783 u92 92),Z1585,Z1585⟩,⟨(R u49 Z2588 49),Z7779,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4388 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,(R (R Z5408 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R Z7184 u16 16) u118 118),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z347 u87 87),(R (R Z4795 u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1201,(R Z5708 u93 93),Z1201,Z1201⟩,⟨(R u43 Z2223 43),(R (R Z7360 u16 16) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 (R Z3287 u62 62) 64)⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z5042,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1408 u92 92),Z6148,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7588 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3563⟩,⟨⟨Z758,(R (R (R Z5189 u56 56) u78 78) u120 120),Z758,Z758⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z6842 u92 92),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,(R Z2651 u56 56),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z827 u78 78),Z5257,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1754 u38 38),Z7001,(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u49 Z2694 49)⟩,⟨⟨Z186,(R (R (R Z4540 u56 56) u93 93) u120 120),Z186,Z186⟩,⟨(R Z1037 u92 92),(R (R (R (R Z5538 u56 56) u87 87) u93 93) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2032,(R Z7244 u118 118),Z2032,Z2032⟩,(R u64 Z3063 64)⟩,⟨⟨(R Z379 u16 16),Z4902,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5755,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2245 43),Z7436,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3394⟩,⟨⟨Z565,(R (R Z5103 u78 78) u87 87),Z565,Z565⟩,⟨Z1432,Z6450,Z1432,Z1432⟩,⟨(R u113 Z2511 113),Z7658,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4104,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z936,(R (R Z5303 u56 56) u120 120),Z936,Z936⟩,⟨(R u107 Z1828 107),Z7098,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2809 u56 56)⟩,⟨⟨(R u65 Z231 65),Z4692,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1127 86),(R Z5574 u87 87),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2082,(R (R Z7297 u16 16) u92 92),Z2082,Z2082⟩,(R u45 Z3125 45)⟩,⟨⟨Z398,Z4949,Z398,Z398⟩,⟨(R u26 Z1320 26),Z5787,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2277 107),Z7492,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3456⟩,⟨⟨(R Z615 u92 92),(R Z5137 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1573,Z6722,Z1573,Z1573⟩,⟨(R u49 Z2529 49),(R Z7738 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3712⟩⟩,⟨⟨⟨Z88,(R (R (R Z4176 u56 56) u78 78) u120 120),Z88,Z88⟩,⟨Z989,Z5362,Z989,Z989⟩,⟨Z1880,(R Z7141 u118 118),Z1880,Z1880⟩,Z2942⟩,⟨⟨Z300,(R Z4756 u78 78),Z300,Z300⟩,⟨Z1155,Z5669,Z1155,Z1155⟩,⟨Z2177,(R Z7340 u16 16),Z2177,Z2177⟩,Z3222⟩,⟨⟨(R u26 Z471 26),(R Z5009 u93 93),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1369,(R (R Z5863 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u109 Z2323 109),Z7532,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3505⟩,⟨⟨(R Z695 u16 16),(R Z5159 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1589,(R Z6796 u92 92),Z1589,Z1589⟩,⟨(R u113 Z2604 113),(R Z7787 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3763⟩⟩,⟨⟨⟨Z159,(R Z4400 u87 87),Z159,Z159⟩,⟨Z1005,(R (R Z5414 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u102 Z1973 102),Z7191,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z351 u87 87),(R Z4838 u93 93),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1218,(R Z5716 u93 93),Z1218,Z1218⟩,⟨(R u107 Z2227 107),(R Z7368 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3321⟩,⟨⟨(R u43 Z521 43),(R (R Z5053 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1412,(R Z6240 u16 16),Z1412,Z1412⟩,⟨Z2435,Z7600,Z2435,Z2435⟩,Z3570⟩,⟨⟨Z774,Z5198,Z774,Z774⟩,⟨(R u64 Z1643 64),Z6851,(R u64 Z1643 64),(R u64 Z1643 64)⟩,Z2663,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5265 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1770 102),Z7006,(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u113 Z2725 113)⟩,⟨⟨Z190,Z4569,Z190,Z190⟩,⟨Z1042,(R Z5546 u87 87),Z1042,Z1042⟩,⟨Z2044,(R (R Z7253 u92 92) u118 118),Z2044,Z2044⟩,Z3076⟩,⟨⟨Z383,(R (R (R Z4917 u56 56) u78 78) u120 120),Z383,Z383⟩,⟨(R u26 Z1308 26),Z5768,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2249 43),(R Z7445 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3403⟩,⟨⟨(R Z588 u16 16),(R (R Z5108 u78 78) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1477,Z6458,Z1477,Z1477⟩,⟨(R u113 Z2515 113),(R Z7688 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4126 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z957,Z5311,Z957,Z957⟩,⟨Z1850,Z7112,Z1850,Z1850⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u65 Z239 65),(R (R Z4696 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1135 86),(R Z5580 u87 87),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u102 Z2090 102),(R Z7302 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z404,(R Z4974 u87 87),Z404,Z404⟩,⟨(R u26 Z1324 26),(R (R Z5811 u56 56) u120 120),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 Z2300 45),Z7506,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3463⟩,⟨⟨(R u45 Z622 45),(R (R Z5143 u78 78) u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1577,Z6742,Z1577,Z1577⟩,⟨(R u113 Z2551 113),(R Z7756 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4252,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,(R Z5372 u93 93),Z993,Z993⟩,⟨Z1886,(R Z7174 u16 16),Z1886,Z1886⟩,(R u26 Z2962 26)⟩,⟨⟨Z310,(R (R (R Z4764 u56 56) u78 78) u120 120),Z310,Z310⟩,⟨Z1161,(R (R Z5689 u56 56) u120 120),Z1161,Z1161⟩,⟨Z2201,(R Z7347 u16 16),Z2201,Z2201⟩,(R Z3258 u128 128)⟩,⟨⟨(R u26 Z478 26),Z5016,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1385,Z5984,Z1385,Z1385⟩,⟨(R (R u109 Z2328 109) u110 110),Z7536,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3521⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1604,Z6809,Z1604,Z1604⟩,⟨(R u113 Z2614 113),(R Z7792 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3773⟩⟩,⟨⟨⟨Z164,(R (R (R Z4408 u56 56) u87 87) u120 120),Z164,Z164⟩,⟨Z1009,(R Z5523 u87 87),Z1009,Z1009⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z7198 u118 118),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,(R u107 Z3028 107)⟩,⟨⟨Z356,(R Z4849 u93 93),Z356,Z356⟩,⟨(R Z1226 u56 56),(R Z5733 u93 93),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R u107 Z2232 107),Z7402,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3327⟩,⟨⟨(R u43 Z531 43),(R Z5063 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1417 26),(R (R Z6256 u16 16) u92 92),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R Z2483 u110 110),(R Z7633 u92 92),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3578⟩,⟨⟨Z809,Z5207,Z809,Z809⟩,⟨Z1659,Z6863,Z1659,Z1659⟩,Z2670,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5273 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1775 102),(R Z7059 u16 16),(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R (R (R Z2757 u22 22) u38 38) u56 56)⟩,⟨⟨(R u1 Z200 1),(R (R Z4575 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1065 u22 22),(R Z5554 u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z2054,Z7260,Z2054,Z2054⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z387,(R Z4926 u93 93),Z387,Z387⟩,⟨(R u26 Z1312 26),(R (R Z5775 u56 56) u120 120),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2269 107),(R Z7451 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3434⟩,⟨⟨Z596,(R (R Z5114 u78 78) u87 87),Z596,Z596⟩,⟨Z1490,Z6504,Z1490,Z1490⟩,⟨(R u113 Z2519 113),(R Z7695 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4144 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,(R Z5333 u87 87),Z970,Z970⟩,⟨Z1862,Z7120,Z1862,Z1862⟩,(R Z2839 u87 87)⟩,⟨⟨Z258,(R (R Z4718 u56 56) u120 120),Z258,Z258⟩,⟨(R (R u86 Z1145 86) u118 118),(R Z5653 u93 93),(R (R u86 Z1145 86) u118 118),(R (R u86 Z1145 86) u118 118)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7311 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R (R u126 (R (R Z3205 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4996,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1328 26),Z5842,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u45 Z2309 45),Z7514,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3488⟩,⟨⟨(R u45 Z634 45),(R Z5148 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1581,Z6759,Z1581,Z1581⟩,⟨(R u113 Z2558 113),(R Z7772 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4374 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z997,Z5379,Z997,Z997⟩,⟨Z1890,(R (R Z7178 u16 16) u92 92),Z1890,Z1890⟩,(R u126 Z2978 126)⟩,⟨⟨Z331,(R Z4773 u93 93),Z331,Z331⟩,⟨Z1165,Z5699,Z1165,Z1165⟩,⟨(R Z2206 u110 110),(R (R Z7355 u16 16) u92 92),(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R u64 Z3270 64)⟩,⟨⟨(R Z507 u78 78),Z5028,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1401,(R Z6062 u92 92),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7569,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3546⟩,⟨⟨Z750,(R (R (R Z5183 u56 56) u78 78) u120 120),Z750,Z750⟩,⟨(R (R Z1619 u87 87) u93 93),Z6823,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,Z2628,Z3799⟩⟩,⟨⟨⟨Z175,(R (R Z4497 u56 56) u120 120),Z175,Z175⟩,⟨Z1021,(R (R (R Z5528 u56 56) u87 87) u120 120),Z1021,Z1021⟩,⟨(R (R (R u102 Z1995 102) u110 110) u118 118),(R Z7217 u92 92),(R (R (R u102 Z1995 102) u110 110) u118 118),(R (R (R u102 Z1995 102) u110 110) u118 118)⟩,(R u107 Z3037 107)⟩,⟨⟨Z365,(R (R Z4864 u56 56) u120 120),Z365,Z365⟩,⟨(R u86 Z1241 86),(R (R (R Z5739 u56 56) u93 93) u120 120),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u107 Z2237 107),Z7414,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3359⟩,⟨⟨(R u107 Z547 107),(R Z5070 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1423,(R Z6312 u92 92),Z1423,Z1423⟩,⟨(R u49 Z2490 49),(R Z7646 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3595⟩,⟨⟨Z813,(R Z5230 u87 87),Z813,Z813⟩,⟨(R (R Z1676 u92 92) u128 128),Z6872,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R Z2677 u120 120),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z824 u78 78),Z5253,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6962,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2688 49)⟩,⟨⟨Z181,(R (R (R Z4537 u56 56) u93 93) u120 120),Z181,Z181⟩,⟨Z1031,(R (R Z5535 u87 87) u93 93),Z1031,Z1031⟩,⟨Z2021,(R Z7238 u92 92),Z2021,Z2021⟩,Z3052⟩,⟨⟨(R Z375 u16 16),Z4897,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1257 26),(R (R (R Z5747 u56 56) u93 93) u120 120),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2242,Z7429,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1428 26),Z6406,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u113 Z2507 113),Z7655,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z922 86),Z5298,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u107 Z1818 107),Z7086,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2803⟩,⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1123 86),(R Z5571 u87 87),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u102 Z2077 102),(R Z7293 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3105⟩,⟨⟨Z394,Z4940,Z394,Z394⟩,⟨(R u26 Z1317 26),Z5782,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2274 107),Z7458,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3452⟩,⟨⟨(R Z612 u92 92),(R Z5133 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u26 Z1531 26),Z6582,(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u49 Z2526 49),(R Z7733 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4168 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z985 u87 87),Z5353,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1875,Z7137,Z1875,Z1875⟩,(R u113 Z2928 113)⟩,⟨⟨(R u102 Z286 102),Z4750,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1151,Z5663,Z1151,Z1151⟩,⟨Z2155,(R (R Z7333 u16 16) u92 92),Z2155,Z2155⟩,Z3211⟩,⟨⟨Z455,(R Z5006 u93 93),Z455,Z455⟩,⟨Z1362,Z5856,Z1362,Z1362⟩,⟨(R u109 Z2319 109),(R Z7525 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3498⟩,⟨⟨(R Z692 u16 16),(R Z5154 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1586,Z6784,Z1586,Z1586⟩,⟨(R u49 Z2591 49),Z7782,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3760⟩⟩,⟨⟨⟨Z139,(R Z4394 u87 87),Z139,Z139⟩,⟨Z1002,Z5409,Z1002,Z1002⟩,⟨(R u109 Z1930 109),(R Z7185 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2996 u90 90)⟩,⟨⟨Z348,(R Z4814 u87 87),Z348,Z348⟩,⟨Z1206,(R Z5712 u93 93),Z1206,Z1206⟩,⟨(R u43 Z2224 43),(R Z7365 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨Z512,(R (R Z5043 u56 56) u120 120),Z512,Z512⟩,⟨(R Z1409 u92 92),(R Z6170 u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7594 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3564⟩,⟨⟨Z767,(R Z5191 u78 78),Z767,Z767⟩,⟨Z1625,(R Z6843 u92 92),Z1625,Z1625⟩,(R Z2653 u56 56),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z829 u78 78),(R Z5258 u93 93),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1755,Z7003,Z1755,Z1755⟩,(R u113 Z2718 113)⟩,⟨⟨Z187,(R Z4549 u93 93),Z187,Z187⟩,⟨(R Z1039 u92 92),(R (R Z5539 u87 87) u93 93),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2038,Z7246,Z2038,Z2038⟩,(R u64 Z3065 64)⟩,⟨⟨Z380,(R Z4909 u78 78),Z380,Z380⟩,⟨(R Z1304 u90 90),(R (R Z5757 u56 56) u120 120),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2246 43),(R Z7440 u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3395⟩,⟨⟨Z573,(R (R (R Z5104 u78 78) u87 87) u93 93),Z573,Z573⟩,⟨Z1433,(R Z6454 u92 92),Z1433,Z1433⟩,⟨(R u113 Z2512 113),Z7664,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4108 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z941,Z5306,Z941,Z941⟩,⟨(R u107 Z1830 107),Z7104,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2810 u56 56)⟩,⟨⟨(R u65 Z232 65),(R (R Z4693 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1129 86),(R Z5576 u87 87),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z2084,(R Z7298 u16 16),Z2084,Z2084⟩,(R Z3127 u62 62)⟩,⟨⟨Z399,Z4951,Z399,Z399⟩,⟨(R u26 Z1321 26),(R (R Z5798 u56 56) u120 120),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2278 107),Z7498,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3458⟩,⟨⟨(R Z616 u92 92),(R (R Z5138 u78 78) u93 93),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1574,Z6725,Z1574,Z1574⟩,⟨(R u49 Z2530 49),(R Z7739 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4188 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,(R Z5363 u93 93),Z990,Z990⟩,⟨Z1881,Z7142,Z1881,Z1881⟩,Z2946⟩,⟨⟨Z307,(R (R Z4757 u78 78) u93 93),Z307,Z307⟩,⟨Z1158,Z5671,Z1158,Z1158⟩,⟨Z2178,(R (R Z7343 u16 16) u92 92),Z2178,Z2178⟩,Z3237⟩,⟨⟨Z472,(R Z5011 u93 93),Z472,Z472⟩,⟨Z1381,(R (R Z5865 u56 56) u120 120),Z1381,Z1381⟩,⟨(R u109 Z2325 109),Z7533,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩,⟨⟨Z696,(R (R (R Z5161 u56 56) u78 78) u120 120),Z696,Z696⟩,⟨Z1590,Z6797,Z1590,Z1590⟩,⟨(R u113 Z2605 113),Z7788,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3764⟩⟩,⟨⟨⟨Z160,(R Z4402 u87 87),Z160,Z160⟩,⟨Z1006,Z5416,Z1006,Z1006⟩,⟨(R u102 Z1976 102),(R Z7192 u92 92),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z352 u87 87),(R (R Z4845 u56 56) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1222 u22 22),(R (R (R Z5721 u56 56) u93 93) u120 120),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨(R u107 Z2228 107),(R Z7374 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3322⟩,⟨⟨(R u43 Z522 43),Z5055,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1414 26),(R Z6250 u16 16),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R Z2457 u16 16),(R Z7601 u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3572⟩,⟨⟨Z775,Z5203,Z775,Z775⟩,⟨(R Z1646 u16 16),(R Z6852 u118 118),(R Z1646 u16 16),(R Z1646 u16 16)⟩,Z2664,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5267 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z7042,Z1771,Z1771⟩,(R u113 Z2726 113)⟩,⟨⟨Z192,Z4571,Z192,Z192⟩,⟨Z1056,(R (R (R Z5547 u56 56) u87 87) u120 120),Z1056,Z1056⟩,⟨Z2046,(R Z7255 u92 92),Z2046,Z2046⟩,Z3080⟩,⟨⟨Z384,(R Z4918 u78 78),Z384,Z384⟩,⟨(R u26 Z1309 26),(R (R Z5770 u56 56) u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2250 43),(R Z7447 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3405⟩,⟨⟨(R Z590 u16 16),(R (R Z5110 u78 78) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1487,Z6459,Z1487,Z1487⟩,⟨(R u113 Z2516 113),(R Z7689 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4128 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z958,(R Z5328 u87 87),Z958,Z958⟩,⟨Z1853,Z7115,Z1853,Z1853⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨Z244,Z4708,Z244,Z244⟩,⟨(R u86 Z1138 86),(R (R (R Z5581 u56 56) u87 87) u120 120),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z2093,(R Z7305 u16 16),Z2093,Z2093⟩,(R u109 Z3143 109)⟩,⟨⟨Z405,(R (R (R Z4975 u56 56) u87 87) u120 120),Z405,Z405⟩,⟨(R u26 Z1325 26),(R (R Z5813 u56 56) u120 120),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 Z2301 45),Z7507,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3464⟩,⟨⟨(R u45 Z625 45),(R (R (R (R Z5144 u56 56) u78 78) u93 93) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1578,(R Z6754 u92 92),Z1578,Z1578⟩,⟨(R u113 Z2552 113),(R (R Z7764 u92 92) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4258 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,Z5376,Z994,Z994⟩,⟨Z1887,(R Z7175 u16 16),Z1887,Z1887⟩,(R u26 Z2966 26)⟩,⟨⟨Z320,(R Z4767 u78 78),Z320,Z320⟩,⟨Z1162,(R (R Z5694 u56 56) u120 120),Z1162,Z1162⟩,⟨(R Z2202 u110 110),(R Z7351 u16 16),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z3260 u128 128)⟩,⟨⟨Z489,(R (R Z5017 u56 56) u120 120),Z489,Z489⟩,⟨Z1397,Z6006,Z1397,Z1397⟩,⟨(R u45 Z2330 45),Z7543,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3525⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1605,Z6812,Z1605,Z1605⟩,(R u113 Z2616 113),Z3793⟩⟩,⟨⟨⟨Z165,(R Z4412 u87 87),Z165,Z165⟩,⟨Z1016,(R Z5525 u87 87),Z1016,Z1016⟩,⟨(R (R u102 Z1992 102) u118 118),Z7200,(R (R u102 Z1992 102) u118 118),(R (R u102 Z1992 102) u118 118)⟩,(R u107 Z3031 107)⟩,⟨⟨Z357,(R (R (R Z4855 u56 56) u93 93) u120 120),Z357,Z357⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R (R Z5734 u56 56) u93 93) u120 120),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R u107 Z2233 107),Z7405,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3328⟩,⟨⟨(R u43 Z532 43),(R Z5066 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1419,Z6298,Z1419,Z1419⟩,⟨(R (R Z2484 u110 110) u128 128),Z7634,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3589⟩,⟨⟨Z810,(R Z5223 u87 87),Z810,Z810⟩,⟨Z1665,Z6869,Z1665,Z1665⟩,Z2674,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4050 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5274,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R Z7065 u16 16),Z1781,Z1781⟩,(R (R (R (R Z2758 u22 22) u38 38) u56 56) u62 62)⟩,⟨⟨(R u1 Z205 1),(R (R Z4576 u56 56) u120 120),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1067 u22 22),(R (R (R Z5555 u56 56) u87 87) u120 120),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2056,(R Z7261 u118 118),Z2056,Z2056⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z388,Z4927,Z388,Z388⟩,⟨(R u26 Z1313 26),Z5776,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2270 107),Z7453,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3436⟩,⟨⟨Z602,(R (R Z5127 u78 78) u93 93),Z602,Z602⟩,⟨Z1519,Z6511,Z1519,Z1519⟩,⟨(R u113 Z2521 113),Z7697,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4146 u78 78) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,(R Z5334 u87 87),Z971,Z971⟩,⟨Z1863,Z7125,Z1863,Z1863⟩,Z2893⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4720 u56 56) u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u86 Z1146 86) u118 118),(R Z5658 u93 93),(R (R u86 Z1146 86) u118 118),(R (R u86 Z1146 86) u118 118)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7312 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩,⟨⟨(R u65 Z440 65),(R (R Z4998 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1329 26),(R (R Z5843 u56 56) u120 120),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u45 Z2310 45),Z7516,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3489⟩,⟨⟨(R u109 Z657 109),(R Z5150 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,(R (R Z6769 u16 16) u92 92),Z1582,Z1582⟩,⟨(R u49 Z2576 49),Z7773,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4378 u87 87) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z998,Z5381,Z998,Z998⟩,⟨(R u45 Z1905 45),(R Z7179 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u126 Z2983 126)⟩,⟨⟨Z333,(R (R Z4780 u56 56) u120 120),Z333,Z333⟩,⟨Z1166,Z5701,Z1166,Z1166⟩,⟨(R u43 Z2212 43),(R (R Z7356 u16 16) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3271 64)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z5036,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1403,Z6102,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7572,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3547⟩,⟨⟨Z752,(R Z5184 u78 78),Z752,Z752⟩,⟨(R (R Z1620 u87 87) u93 93),Z6824,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,Z2642,Z3800⟩⟩,⟨⟨⟨Z176,(R (R Z4498 u56 56) u120 120),Z176,Z176⟩,⟨Z1022,(R Z5529 u87 87),Z1022,Z1022⟩,⟨Z2015,Z7218,Z2015,Z2015⟩,(R u107 Z3042 107)⟩,⟨⟨Z366,Z4865,Z366,Z366⟩,⟨Z1244,(R Z5742 u93 93),Z1244,Z1244⟩,⟨(R u107 Z2238 107),Z7423,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3372⟩,⟨⟨(R u107 Z548 107),(R Z5072 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1424 26),Z6320,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u49 Z2491 49),(R Z7647 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3596⟩,⟨⟨Z820,(R (R (R Z5231 u56 56) u87 87) u120 120),Z820,Z820⟩,⟨(R (R Z1677 u92 92) u128 128),Z6892,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,Z2678,Z3867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z825 u78 78),(R (R Z5254 u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1731,Z6973,Z1731,Z1731⟩,(R u49 Z2692 49)⟩,⟨⟨Z184,(R (R (R Z4538 u56 56) u93 93) u120 120),Z184,Z184⟩,⟨Z1034,(R (R Z5536 u87 87) u93 93),Z1034,Z1034⟩,⟨Z2025,Z7239,Z2025,Z2025⟩,Z3056⟩,⟨⟨(R Z377 u16 16),(R (R Z4898 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1260 26),(R (R (R Z5749 u56 56) u93 93) u120 120),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨(R u43 Z2243 43),(R Z7434 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3392⟩,⟨⟨(R u107 Z558 107),(R Z5085 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1429 26),(R Z6410 u92 92),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u113 Z2508 113),(R Z7656 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4098,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z928 86),(R (R Z5299 u56 56) u120 120),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u107 Z1819 107),Z7087,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2806⟩,⟨⟨(R u65 Z226 65),(R (R Z4678 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1124 86),(R Z5572 u87 87),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u102 Z2079 102),(R Z7295 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,(R u45 Z3121 45)⟩,⟨⟨Z396,Z4942,Z396,Z396⟩,⟨(R u26 Z1318 26),(R (R Z5783 u56 56) u120 120),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2275 107),Z7459,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3454⟩,⟨⟨Z613,(R (R (R Z5134 u56 56) u78 78) u120 120),Z613,Z613⟩,⟨(R u126 (R u86 Z1560 86) 126),Z6584,(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u49 Z2527 49),(R Z7736 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4172 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z986,(R (R Z5359 u56 56) u120 120),Z986,Z986⟩,⟨Z1876,Z7139,Z1876,Z1876⟩,(R u113 Z2934 113)⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4751 u78 78),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1152,Z5667,Z1152,Z1152⟩,⟨Z2175,(R Z7334 u16 16),Z2175,Z2175⟩,(R u64 Z3216 64)⟩,⟨⟨Z459,(R Z5007 u93 93),Z459,Z459⟩,⟨Z1365,(R (R Z5857 u56 56) u120 120),Z1365,Z1365⟩,⟨(R u109 Z2320 109),(R Z7526 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3500⟩,⟨⟨(R Z693 u16 16),(R Z5156 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1587,Z6788,Z1587,Z1587⟩,⟨(R u113 Z2602 113),(R Z7783 u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3761⟩⟩,⟨⟨⟨Z141,(R Z4396 u87 87),Z141,Z141⟩,⟨Z1003,Z5411,Z1003,Z1003⟩,⟨(R u109 Z1936 109),(R Z7186 u16 16),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2999⟩,⟨⟨(R Z349 u87 87),(R (R (R Z4822 u56 56) u87 87) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1207,(R (R (R Z5713 u56 56) u93 93) u120 120),Z1207,Z1207⟩,⟨(R u43 Z2225 43),(R (R Z7366 u16 16) u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3318⟩,⟨⟨(R u43 Z516 43),(R (R Z5047 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1410 u92 92),Z6182,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7597,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3566⟩,⟨⟨Z772,(R Z5194 u87 87),Z772,Z772⟩,⟨Z1630,Z6848,Z1630,Z1630⟩,(R Z2654 u56 56),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3889,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5263 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1756 u38 38),Z7004,(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u113 Z2719 113)⟩,⟨⟨Z188,Z4566,Z188,Z188⟩,⟨(R Z1040 u92 92),(R (R Z5541 u87 87) u93 93),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2041,(R Z7248 u92 92),Z2041,Z2041⟩,Z3067⟩,⟨⟨Z381,(R Z4911 u78 78),Z381,Z381⟩,⟨(R (R Z1305 u90 90) u93 93),Z5758,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2247 43),Z7442,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3397⟩,⟨⟨(R Z586 u16 16),(R (R Z5105 u78 78) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1471,(R Z6456 u92 92),Z1471,Z1471⟩,⟨(R u113 Z2513 113),Z7673,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4120,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z953,(R (R Z5307 u56 56) u120 120),Z953,Z953⟩,⟨Z1833,Z7109,Z1833,Z1833⟩,Z2827⟩,⟨⟨(R u65 Z233 65),(R (R Z4694 u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1132 86),(R (R (R Z5577 u56 56) u87 87) u120 120),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u102 Z2086 102),(R Z7299 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z400,(R Z4972 u87 87),Z400,Z400⟩,⟨(R u26 Z1322 26),(R (R Z5803 u56 56) u120 120),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 Z2298 45),(R Z7502 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3460⟩,⟨⟨(R Z617 u92 92),(R (R Z5139 u78 78) u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1575,Z6739,Z1575,Z1575⟩,⟨(R u49 Z2532 49),(R Z7743 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4238 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z991,(R Z5368 u93 93),Z991,Z991⟩,⟨Z1882,Z7149,Z1882,Z1882⟩,Z2949⟩,⟨⟨Z308,(R Z4758 u78 78),Z308,Z308⟩,⟨Z1159,(R (R Z5676 u56 56) u120 120),Z1159,Z1159⟩,⟨Z2179,(R Z7344 u16 16),Z2179,Z2179⟩,Z3252⟩,⟨⟨(R u26 Z475 26),Z5012,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1382,(R (R Z5870 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u109 Z2326 109),Z7534,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3517⟩,⟨⟨(R Z697 u16 16),(R Z5164 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1591,Z6800,Z1591,Z1591⟩,⟨(R u113 Z2612 113),Z7789,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3765⟩⟩,⟨⟨⟨Z161,(R Z4404 u87 87),Z161,Z161⟩,⟨Z1007,(R (R Z5521 u87 87) u93 93),Z1007,Z1007⟩,⟨(R u102 Z1982 102),Z7193,(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u43 Z3019 43)⟩,⟨⟨Z353,Z4846,Z353,Z353⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z5722 u93 93),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u107 Z2229 107),Z7399,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3325⟩,⟨⟨(R u43 Z525 43),(R Z5057 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u26 Z1415 26),(R Z6252 u16 16),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2479,Z7602,Z2479,Z2479⟩,Z3574⟩,⟨⟨Z776,(R (R Z5204 u56 56) u120 120),Z776,Z776⟩,⟨Z1653,Z6853,Z1653,Z1653⟩,Z2668,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5271,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,(R Z7043 u92 92),Z1772,Z1772⟩,(R Z2731 u118 118)⟩,⟨⟨Z193,(R (R Z4573 u56 56) u120 120),Z193,Z193⟩,⟨Z1057,(R Z5548 u87 87),Z1057,Z1057⟩,⟨Z2048,Z7257,Z2048,Z2048⟩,Z3092⟩,⟨⟨Z385,(R Z4920 u78 78),Z385,Z385⟩,⟨(R u26 Z1310 26),Z5771,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2251 43),(R Z7448 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3432⟩,⟨⟨(R Z591 u16 16),(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1488,Z6460,Z1488,Z1488⟩,⟨(R u113 Z2517 113),(R Z7691 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4134 u78 78) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,(R (R Z5329 u87 87) u93 93),Z959,Z959⟩,⟨Z1856,(R Z7118 u92 92),Z1856,Z1856⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨Z247,(R (R Z4710 u56 56) u120 120),Z247,Z247⟩,⟨(R (R u86 Z1143 86) u118 118),(R (R (R Z5583 u56 56) u87 87) u120 120),(R (R u86 Z1143 86) u118 118),(R (R u86 Z1143 86) u118 118)⟩,⟨(R Z2100 u120 120),(R Z7309 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3145 109)⟩,⟨⟨Z429,(R Z4978 u87 87),Z429,Z429⟩,⟨(R u26 Z1326 26),Z5815,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 Z2306 45),Z7509,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3465⟩,⟨⟨(R u45 Z627 45),(R (R Z5145 u78 78) u93 93),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1579,Z6755,Z1579,Z1579⟩,⟨(R u113 Z2556 113),Z7770,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4266,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,Z5377,Z995,Z995⟩,⟨Z1888,(R Z7176 u16 16),Z1888,Z1888⟩,(R u126 Z2973 126)⟩,⟨⟨Z321,(R Z4770 u87 87),Z321,Z321⟩,⟨Z1163,Z5695,Z1163,Z1163⟩,⟨(R Z2203 u110 110),(R (R Z7353 u16 16) u92 92),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z3261 u128 128)⟩,⟨⟨Z500,Z5018,Z500,Z500⟩,⟨Z1398,Z6008,Z1398,Z1398⟩,⟨(R u45 Z2333 45),Z7552,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3540⟩,⟨⟨(R Z748 u16 16),(R Z5180 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1608,(R Z6819 u92 92),Z1608,Z1608⟩,(R u113 Z2617 113),Z3794⟩⟩,⟨⟨⟨Z172,(R Z4418 u87 87),Z172,Z172⟩,⟨Z1018,(R Z5526 u87 87),Z1018,Z1018⟩,⟨(R (R (R u102 Z1993 102) u110 110) u118 118),(R Z7205 u92 92),(R (R (R u102 Z1993 102) u110 110) u118 118),(R (R (R u102 Z1993 102) u110 110) u118 118)⟩,(R u107 Z3033 107)⟩,⟨⟨Z359,(R Z4856 u93 93),Z359,Z359⟩,⟨(R u86 Z1238 86),(R Z5735 u93 93),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u107 Z2234 107),Z7406,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3339⟩,⟨⟨(R u107 Z542 107),(R Z5068 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1420,Z6302,Z1420,Z1420⟩,⟨(R (R Z2485 u110 110) u128 128),Z7640,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3591⟩,⟨⟨Z811,(R (R Z5224 u87 87) u93 93),Z811,Z811⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z6870 u118 118),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R Z2675 u120 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4052 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,Z5276,Z883,Z883⟩,⟨Z1784,(R Z7072 u92 92),Z1784,Z1784⟩,(R (R (R Z2759 u22 22) u38 38) u62 62)⟩,⟨⟨(R u1 Z206 1),Z4598,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1078 86),(R Z5558 u87 87),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z2058,Z7262,Z2058,Z2058⟩,(R Z3102 u92 92)⟩,⟨⟨Z390,Z4932,Z390,Z390⟩,⟨(R u26 Z1314 26),Z5778,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2271 107),Z7454,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3437⟩,⟨⟨Z604,(R Z5128 u78 78),Z604,Z604⟩,⟨(R u26 Z1520 26),(R Z6540 u92 92),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨Z2522,Z7700,Z2522,Z2522⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4152 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R (R (R Z5336 u56 56) u87 87) u120 120),Z982,Z982⟩,⟨Z1869,(R Z7128 u92 92),Z1869,Z1869⟩,(R u49 Z2898 49)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4740 u93 93),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u86 Z1147 86) u118 118),(R (R (R Z5659 u56 56) u93 93) u120 120),(R (R u86 Z1147 86) u118 118),(R (R u86 Z1147 86) u118 118)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7315 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u126 (R (R Z3208 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4999,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u26 Z1330 26),(R (R Z5847 u56 56) u120 120),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u45 Z2311 45),Z7519,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3491⟩,⟨⟨(R u109 Z659 109),(R Z5151 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1583,(R Z6770 u16 16),Z1583,Z1583⟩,⟨(R u49 Z2579 49),Z7774,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4380 u87 87) u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z5403,Z999,Z999⟩,⟨(R u109 (R u102 Z1918 102) 109),(R Z7181 u16 16),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u126 Z2984 126)⟩,⟨⟨Z335,Z4781,Z335,Z335⟩,⟨Z1167,(R (R Z5702 u56 56) u120 120),Z1167,Z1167⟩,⟨(R u43 Z2213 43),(R (R Z7357 u16 16) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z509 u90 90),Z5037,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1404,(R Z6130 u92 92),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7578 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3548⟩,⟨⟨Z753,(R Z5186 u78 78),Z753,Z753⟩,⟨(R Z1621 u93 93),Z6833,(R Z1621 u93 93),(R Z1621 u93 93)⟩,Z2648,Z3810⟩⟩,⟨⟨⟨Z177,(R (R Z4499 u56 56) u120 120),Z177,Z177⟩,⟨Z1025,(R Z5531 u87 87),Z1025,Z1025⟩,⟨Z2017,Z7227,Z2017,Z2017⟩,(R u107 Z3044 107)⟩,⟨⟨Z369,(R (R Z4872 u56 56) u120 120),Z369,Z369⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (R Z5743 u56 56) u93 93) u120 120),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2239 107),(R Z7424 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3375⟩,⟨⟨(R u107 Z551 107),(R (R Z5074 u78 78) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1425 26),Z6332,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u49 Z2495 49),(R Z7649 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3613⟩,⟨⟨Z821,(R Z5232 u87 87),Z821,Z821⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6901 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2679 u120 120),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23647 ok23647)
