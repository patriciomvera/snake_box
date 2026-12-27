import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506746634698944) (lf 7231979452087373643814) (lf 57349)) (node (lf 31338833174565) (lf 878307492667850806) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412128261) (lf 7600923341861002149928) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 7231862342004387381256) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111943) (lf 3391803) (lf 882802290967740464) (lf 110512261111943)) (node (lf 7449600049) (lf 11275468840) (lf 7449600049) (lf 7449600049)) (node (lf 59928820162629) (lf 131954818023496) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792429645) (lf 1153055654153191432) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1812111379) (lf 3285391) (lf 882809987549134910) (lf 1812111379)) (node (lf 100617327796375) (lf 1144026465202847820) (lf 100617327796375) (lf 100617327796375)) (node (lf 132505178579145) (lf 8855446067257749012544) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 7674584203072756809742) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1548443) (lf 819744752982736926) (lf 1548443) (lf 1548443)) (node (lf 35738356244535) (lf 6862945487022662680606) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 1004407181917274154) (lf 5973286937) (lf 5973286937)) (node (lf 8389615731) (lf 7231871364596804927524) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 1335435) (lf 3293449) (lf 6936768498711723900970) (lf 1335435)) (node (lf 57728186064937) (lf 1144021520621748288) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 9372026945722454507560) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 6789167505832317108232) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 3260741) (lf 1153055656837546032) (lf 1006739467)) (node (lf 4362477609) (lf 139649520631934) (lf 4362477609) (lf 4362477609)) (node (lf 1062963875027697860) (lf 138552693194836) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130307497500845) (lf 1071946878649925644) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954846693886673028) (lf 3391869) (lf 1062957271447568452) (lf 954846693886673028)) (node (lf 101717107875993) (lf 6862900447727854010392) (lf 101717107875993) (lf 101717107875993)) (node (lf 1745107) (lf 9371900865823608832078) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 7674638246268285353998) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302681) (lf 864783498371137576) (lf 1302681) (lf 1302681)) (node (lf 4228309023) (lf 112160789856286) (lf 4228309023) (lf 4228309023)) (node (lf 614427) (lf 116011094048828) (lf 614427) (lf 614427)) (node (lf 14020088513050675347516) (lf 1153018272636338212) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10000343173) (lf 3473689) (lf 7674728333653995716650) (lf 10000343173)) (node (lf 828759099802173576) (lf 1135030264486920288) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 57729259970569) (lf 1080987067414872160) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 6936804508817045258248) (lf 16040911047) (lf 16040911047))) (node (node (lf 147339658502148) (lf 3391829) (lf 8707746009480191049784) (lf 147339658502148)) (node (lf 1466419) (lf 954863186225037366) (lf 1466419) (lf 1466419)) (node (lf 131405666967695) (lf 8265042165009354391606) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 101162049536012) (lf 8523735119) (lf 8523735119))) (node (node (lf 1253401) (lf 1335440) (lf 1099009158747635816) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 102264782405656) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1098995421161226388) (lf 950373879711924232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 7231979438893234110478) (lf 16443547861) (lf 16443547861))) (node (node (lf 417827) (lf 12215148598) (lf 417827) (lf 417827)) (node (lf 1144019321196298398) (lf 9371783745845017919518) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6241820749) (lf 17181696104) (lf 6241820749) (lf 6241820749)) (node (lf 14093884494345342271550) (lf 8707745998485074772004) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 8707691961886615994416) (lf 11208417415)) (node (lf 103915728511141) (lf 1080947483117223960) (lf 103915728511141) (lf 103915728511141)) (node (lf 972891882211819656) (lf 123157785346106) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315742763) (lf 855758702970912776) (lf 7315742763) (lf 7315742763))) (node (node (lf 927828394321764490) (lf 3514795) (lf 8707746011679214305340) (lf 927828394321764490)) (node (lf 34638441930791) (lf 954868683783176256) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750395977) (lf 9298113878533520130106) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1071964470836232204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14564139161) (lf 13087473688) (lf 14564139161) (lf 14564139161)) (node (lf 173727132655674) (lf 7822284261949826400280) (lf 173727132655674) (lf 173727132655674)) (node (lf 1728711) (lf 1004407180038225934) (lf 1728711) (lf 1728711)) (node (lf 16577781943) (lf 8781713106670514438158) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026913085091496068) (lf 13825761358) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12953575601) (lf 9371954882630858309662) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457348688) (lf 6936615357632695353352) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 6789194543922755797030) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 1153025969352065062) (lf 155659)) (node (lf 26940786663433) (lf 900827140340645946) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 9371810772940340330536) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 8781388844198808289288) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325701) (lf 3244349) (lf 936845486496284720) (lf 92919001325701)) (node (lf 7449436199) (lf 900812294115098664) (lf 7449436199) (lf 7449436199)) (node (lf 59928551661581) (lf 116561923440716) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 882783596853706764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 3482023) (lf 8781587032269226901566) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1135020365459718222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 132505178579089) (lf 7600977402648716738632) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347121) (lf 6936723447322287325198) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1302559) (lf 900827138461597726) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 9297915704756752678942) (lf 4362592311) (lf 4362592311)) (node (lf 14564368537) (lf 950367285326413872) (lf 14564368537) (lf 14564368537)) (node (lf 16980599027) (lf 8781397866791225835556) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 1153018273038991402) (lf 7158066364012550996100)) (node (lf 101716168335525) (lf 1008916280780783688) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 13423181896) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 6789194527430081380360) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 3457353) (lf 1153035865762168882) (lf 2885804043)) (node (lf 106114751766697) (lf 13422952520) (lf 106114751766697) (lf 106114751766697)) (node (lf 129756332400836) (lf 139653010145376) (lf 129756332400836) (lf 129756332400836)) (node (lf 8855504637150434525356) (lf 140748628738060) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691192343) (lf 3539325) (lf 1153051260133146692) (lf 3691192343)) (node (lf 12953526425) (lf 8264852997332330070040) (lf 12953526425) (lf 12953526425)) (node (lf 1744981) (lf 9372081009808703979598) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1153018271159943182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953313433) (lf 1008898681950724136) (lf 12953313433) (lf 12953313433)) (node (lf 106115691405495) (lf 131951999451166) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056415) (lf 140751649865788) (lf 2056415) (lf 2056415)) (node (lf 141304224768237) (lf 8707691955289546227748) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 1153035865225297962) (lf 13221666949)) (node (lf 10994736881380117200906) (lf 711652313672171544) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754491495030974873608) (lf 112162400469046) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 62129454243913) (lf 8707691939896383438856) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2080497671) (lf 3424599) (lf 1153035866164822072) (lf 2080497671)) (node (lf 11289920815357025861650) (lf 1144014370574942262) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8781650092566125297862) (lf 8265096208204882935862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192058063) (lf 882808885621522444) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560988180) (lf 107214867136570) (lf 1153055660864077932) (lf 10330573028832560988180)) (node (lf 138001528610995) (lf 113259898847256) (lf 138001528610995) (lf 138001528610995)) (node (lf 974931) (lf 1071972718918615048) (lf 974931) (lf 974931)) (node (lf 8523800691) (lf 7674728318260832927758) (lf 8523800691) (lf 8523800691))) (node (node (lf 1466531) (lf 12483584058) (lf 1466531) (lf 1466531)) (node (lf 35738356228145) (lf 8265006123018195828766) (lf 35738356228145) (lf 35738356228145)) (node (lf 778319) (lf 792708304429219848) (lf 778319) (lf 778319)) (node (lf 141304358985919) (lf 8707800041680603316260) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 40133852209159) (lf 3522863) (lf 7674692308155511570480) (lf 40133852209159)) (node (lf 8707709976289488486564) (lf 94568604368926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 109964048269376) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 8707745983091911983112) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 3309923) (lf 8707800054874742849596) (lf 97316511015049)) (node (lf 93696104730989123407757334) (lf 1144019868133081152) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396716465226540220488) (lf 9371954898024021098554) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856716849) (lf 1071971067906097164) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080595979) (lf 954870333587488792) (lf 2080595979) (lf 2080595979)) (node (lf 106115557187757) (lf 8265042148516679974936) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023647) (lf 1071979316391034894) (lf 2023647) (lf 2023647)) (node (lf 17248985305) (lf 8707601874500905631764) (lf 17248985305) (lf 17248985305))) (node (node (lf 88859811120682653817520134) (lf 15033172003) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953526449) (lf 105564391079976) (lf 12953526449) (lf 12953526449)) (node (lf 17248821457) (lf 639585920856735752) (lf 17248821457) (lf 17248821457)) (node (lf 141304359002305) (lf 7674638259462424887334) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1153035864956862502) (lf 1204357)) (node (lf 57727112241161) (lf 1080971125435793466) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 8855364989270316662824) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 6789149491433807593480) (lf 1925283) (lf 1925283))) (node (node (lf 110512261243017) (lf 3375425) (lf 1153035865627951152) (lf 110512261243017)) (node (lf 4228177935) (lf 1008898685172187176) (lf 4228177935) (lf 4228177935)) (node (lf 100344827885064449117683724) (lf 139651667968076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 846758097832804364) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46730922074131) (lf 3228021) (lf 140750239891518) (lf 46730922074131)) (node (lf 1515577) (lf 1080987065535823968) (lf 1515577) (lf 1515577)) (node (lf 132506252353681) (lf 9371954905720602493000) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837104) (lf 1153012773601722382) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10551960982613777367054) (lf 1008913529518686238) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523358271) (lf 918828892587393054) (lf 8523358271) (lf 8523358271)) (node (lf 14564270233) (lf 116010288742448) (lf 14564270233) (lf 14564270233)) (node (lf 17114816747) (lf 6789194542823244169252) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 7674692304856976687146) (lf 2483101701)) (node (lf 101716705222821) (lf 954875284275494988) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503777927) (lf 15033794656) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 7674638242969750470664) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3391821) (lf 846777891995222072) (lf 11476885643)) (node (lf 132504104607917) (lf 15033565280) (lf 132504104607917) (lf 132504104607917)) (node (lf 100948774286038799349235726) (lf 7084387493895012302902) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211051) (lf 936845484885409804) (lf 7584211051) (lf 7584211051))) (node (node (lf 10671562903) (lf 3441023) (lf 1071971067906293840) (lf 10671562903)) (node (lf 34638710399027) (lf 7084306412609045069848) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974726248130400632852) (lf 9298240000213807661152) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675403390463279188) (lf 828740403741523982) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1581201) (lf 1144021519011135528) (lf 1581201) (lf 1581201)) (node (lf 140200551866551) (lf 7084369466302363254814) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728667) (lf 140752455188542) (lf 1728667) (lf 1728667)) (node (lf 1153060609606975676) (lf 8707709969688055742500) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 1153055656434892842) (lf 2617319431)) (node (lf 837764100167843978) (lf 819738704729260056) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 110514274869385) (lf 131953610063926) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040680) (lf 7231970428395444469768) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 113809185431691) (lf 3440987) (lf 1153051259327840312) (lf 113809185431691)) (node (lf 133603213598867) (lf 927843787484020794) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 8265006138411358617658) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 1098981670956531724) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268893321) (lf 123156242235488) (lf 10268893321) (lf 10268893321)) (node (lf 7010609527555859234970) (lf 138548666662936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 581655) (lf 116011630624780) (lf 581655) (lf 581655)) (node (lf 2023667) (lf 936826794798612494) (lf 2023667) (lf 2023667))) (node (node (lf 10773348921001831055364) (lf 12886237248) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1441187619047702584) (lf 8265060166213724373022) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827023) (lf 936823494652559368) (lf 1827023) (lf 1827023)) (node (lf 140204578889967) (lf 1071946878650482724) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 9740205152082650513412) (lf 3359031) (lf 1153024870511509552) (lf 9740205152082650513412)) (node (lf 3288686631) (lf 864777999537930270) (lf 3288686631) (lf 3288686631)) (node (lf 15772278987) (lf 123158187999296) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 9002947931467330224136) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559503) (lf 3260777) (lf 1071960072790016060) (lf 114910844559503)) (node (lf 105015777091751) (lf 1008916277358231624) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858316945) (lf 9298077853035035983936) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129454063665) (lf 140753326931980) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269899) (lf 1135014318682636312) (lf 1269899) (lf 1269899)) (node (lf 139100906021037) (lf 8265096191712208519192) (lf 139100906021037) (lf 139100906021037)) (node (lf 2023575) (lf 950373881590972452) (lf 2023575) (lf 2023575)) (node (lf 140753999134936) (lf 1153024868632461332) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 127005875298439) (lf 16107044899) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 123156577386536) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1152999579059339272) (lf 876647) (lf 876647)) (node (lf 141304358904033) (lf 828753597881057318) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8781713119864653971494) (lf 1204359)) (node (lf 31338833158153) (lf 954870336271843392) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 9298113868637915480104) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 747672311913824264) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793297612932) (lf 3522881) (lf 140749300367408) (lf 7379454317793297612932)) (node (lf 11142328850567661961254) (lf 1409168) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912724082885) (lf 138552290541646) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 855774093314916364) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1243039678253408260) (lf 3449251) (lf 936856481612562500) (lf 1243039678253408260)) (node (lf 35737953443865) (lf 1144046256412147824) (lf 35737953443865) (lf 35737953443865)) (node (lf 8855446076609906966672) (lf 9371954907919625748556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1990771) (lf 6789194530728616263694) (lf 1990771) (lf 1990771))) (node (node (lf 12819095703) (lf 1144021518340046878) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705591) (lf 100066161770526) (lf 69823216705591) (lf 69823216705591)) (node (lf 761883) (lf 1071979318672736304) (lf 761883) (lf 761883)) (node (lf 9372081034555501134010) (lf 7674638258362913259556) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 1153024870108856362) (lf 4630618117)) (node (lf 6789194545579406164104) (lf 1008922877850550356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453641) (lf 927841590339813430) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 9002803816279254106120) (lf 1892455) (lf 1892455))) (node (node (lf 1207006482449645572) (lf 3490127) (lf 855785091249979448) (lf 1207006482449645572)) (node (lf 864788446778294416) (lf 837769595913191478) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405666967755) (lf 7822284278442500816950) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 1098975073886666764) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671546503) (lf 89620399390744) (lf 1153052360450097232) (lf 10671546503)) (node (lf 67624059232299) (lf 11543969816) (lf 67624059232299) (lf 67624059232299)) (node (lf 1098997070630109380) (lf 1004399483054063624) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443662549) (lf 846754802251038734) (lf 16443662549) (lf 16443662549))) (node (node (lf 1008911880251703440) (lf 1597612) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1144019871287689398) (lf 7527109338470707314718) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1126021966727823514) (lf 140752455237700) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2089087) (lf 855774096133701668) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 1153019372953288752) (lf 13355786375)) (node (lf 97318390292645) (lf 918817896531591192) (lf 97318390292645) (lf 97318390292645)) (node (lf 972891882211819716) (lf 109963645616186) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13282160193960214593576) (lf 8781496930589865377800) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113810124955783) (lf 3408225) (lf 8707718990081450033212) (lf 113810124955783)) (node (lf 1089973376418857106) (lf 1144016569598197818) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 62127843434573) (lf 8265060181606887161914) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144046262788341966) (lf 104460584468492) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12416393365) (lf 139651064135806) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 8264979098121896673304) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1827033) (lf 17181696012) (lf 1827033) (lf 1827033)) (node (lf 17114783987) (lf 1153035863346249742) (lf 17114783987) (lf 17114783987))) (node (node (lf 125905692565637) (lf 13423370312) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575613) (lf 8265096195010743402526) (lf 12953575613) (lf 12953575613)) (node (lf 53332555800657) (lf 6051171642093026263048) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099734106334) (lf 1153051257985663012) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 92918464454791) (lf 3178809) (lf 8707718983484380266544) (lf 92918464454791)) (node (lf 4228259879) (lf 1008893187614048286) (lf 4228259879) (lf 4228259879)) (node (lf 1679437) (lf 112163608428616) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 140746616012808) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 3195245) (lf 1153051259596275772) (lf 14027202705)) (node (lf 135802102669479) (lf 927853683088670796) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353743) (lf 9298086860234290741312) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312604388730732592) (lf 6125057700878335901710) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12550660251) (lf 10603487262) (lf 12550660251) (lf 12550660251)) (node (lf 16980123837) (lf 9371954879332323426328) (lf 16980123837) (lf 16980123837)) (node (lf 5973385289) (lf 1004399485067329574) (lf 5973385289) (lf 5973385289)) (node (lf 140753998905528) (lf 6494001601647080685604) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 8486322021408760414342) (lf 16912769148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 9371765736944066543656) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 6493992579054663139336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050817) (lf 7674692302657953431590) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 90117) (lf 3162371) (lf 7674701309857208188966) (lf 90117)) (node (lf 22542605918217) (lf 918841538581725238) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 7822284270745919422504) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 7674584199774221926408) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432581) (lf 3506491) (lf 8707746005082144538672) (lf 84122371432581)) (node (lf 7449485327) (lf 819747500822282280) (lf 7449485327) (lf 7449485327)) (node (lf 44535388872717) (lf 138551887888456) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314408036) (lf 738668406630367244) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 3375473) (lf 8781532989073698357310) (lf 3422724115)) (node (lf 105015642742935) (lf 954876380364570702) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912724066449) (lf 9298167925027583557696) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419363505) (lf 8707601871202370748430) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12684845205) (lf 878301993499017246) (lf 12684845205) (lf 12684845205)) (node (lf 4362592315) (lf 7084306415907579953182) (lf 4362592315) (lf 4362592315)) (node (lf 15101272277) (lf 1071979318270083114) (lf 15101272277) (lf 15101272277)) (node (lf 8389615675) (lf 7674593222366639472676) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597579) (lf 3326217) (lf 7231916403891613597738) (lf 1597579)) (node (lf 57727649128457) (lf 918844288233209928) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302198343) (lf 12215222326) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 7231889363602151653384) (lf 7315693637) (lf 7315693637))) (node (node (lf 1812045835) (lf 3293509) (lf 846774593460338738) (lf 1812045835)) (node (lf 7583703081) (lf 12214992950) (lf 7583703081) (lf 7583703081)) (node (lf 114362968260804) (lf 139652204838996) (lf 114362968260804) (lf 114362968260804)) (node (lf 139104127393965) (lf 855775192826560524) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 3416479) (lf 1071964470836527172) (lf 1237015)) (node (lf 12416639145) (lf 7084261376612771282968) (lf 12416639145) (lf 12416639145)) (node (lf 1728707) (lf 8855446074954330406990) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 792711606722494478) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302673) (lf 918841537642201128) (lf 1302673) (lf 1302673)) (node (lf 8523341879) (lf 113260301500446) (lf 8523341879) (lf 8523341879)) (node (lf 1007643) (lf 1062965523153518652) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675216444) (lf 8707664933691781955620) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 882798992432857130) (lf 11074084997)) (node (lf 828759099802157192) (lf 1144037463741677664) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 57729796874249) (lf 102266795671606) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 7010591485112017682440) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3424597) (lf 936849884542795832) (lf 1171471)) (node (lf 11289668611578869858322) (lf 1008906381753581622) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 113813078204559) (lf 7600977392753112088630) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735787) (lf 1062950674377408524) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 31337759285257) (lf 1179715) (lf 140753461166184) (lf 31337759285257)) (node (lf 105016045559987) (lf 105563317338136) (lf 105016045559987) (lf 105016045559987)) (node (lf 729159) (lf 936823495659749384) (lf 729159) (lf 729159)) (node (lf 139104664461525) (lf 7674701296663068655630) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 12214362166) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 7527136360068471586846) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 140753327775852) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 8781532974780047196196) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 8781478938181588418608) (lf 13356032135)) (node (lf 130304007577765) (lf 1134990678645768216) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211803272) (lf 131953878499386) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449960491) (lf 8781505937789120135176) (lf 7449960491) (lf 7449960491))) (node (node (lf 927828394321764486) (lf 3539297) (lf 8781532987974186729532) (lf 927828394321764486)) (node (lf 34638307680295) (lf 1008911879311720512) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843418185) (lf 9371900854828492554298) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 140750642249740) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7969822186296669536392) (lf 878307490654584856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1423205656265465914) (lf 8265006119719660945432) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 2023635) (lf 936826793389326350) (lf 2023635) (lf 2023635)) (node (lf 17249001717) (lf 1153051256509267982) (lf 17249001717) (lf 17249001717))) (node (node (lf 1026915284114751620) (lf 13826023502) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744817) (lf 11544100904) (lf 141300197744817) (lf 141300197744817)) (node (lf 1585320401457315920) (lf 7010402333927667777544) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067261) (lf 6936768496512700645414) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 8707745999584586399782) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 918841538850160698) (lf 57727649128487) (lf 57727649128487)) (node (lf 125907840344261) (lf 8855337967672552390696) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1153011673687425032) (lf 1892515) (lf 1892515))) (node (node (lf 92919001391241) (lf 3277117) (lf 8707800048277673082928) (lf 92919001391241)) (node (lf 4228210703) (lf 918826692624613416) (lf 4228210703) (lf 4228210703)) (node (lf 59929625468941) (lf 123158993305676) (lf 59929625468941) (lf 59929625468941)) (node (lf 132507057873101) (lf 936826793187459084) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013756563) (lf 3506545) (lf 1153035866567475262) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 1144027564714475598) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353737) (lf 8855355999663247949896) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 7010510423617259749390) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960965571011592206) (lf 918841536971112478) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211743) (lf 9371702681051725103134) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 1004410480854859824) (lf 15101272265) (lf 15101272265)) (node (lf 16980599019) (lf 1153012775078117412) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3260685) (lf 1153019372550635562) (lf 1089541)) (node (lf 92919941079177) (lf 1135017070347386952) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 13691617356) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 6936768480020026228744) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403045515) (lf 3490121) (lf 140749434585138) (lf 10403045515)) (node (lf 97318390276241) (lf 13691387980) (lf 97318390276241) (lf 97318390276241)) (node (lf 1695823) (lf 138554572243056) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 846773490995822604) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080563219) (lf 3359103) (lf 1153052359644790852) (lf 2080563219)) (node (lf 12416524441) (lf 9297870665461944008728) (lf 12416524441) (lf 12416524441)) (node (lf 64327135043605) (lf 9298167936022699835476) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 7010564466812788293646) (lf 2007157) (lf 2007157))) (node (node (lf 1253521) (lf 1008913530189774888) (lf 1253521) (lf 1253521)) (node (lf 140200686117051) (lf 138549069316126) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826971) (lf 140750105600060) (lf 1826971) (lf 1826971)) (node (lf 139105067245805) (lf 1153022670682914852) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 140748897714218) (lf 13221798021)) (node (lf 102815948431499) (lf 756688309945958424) (lf 102815948431499) (lf 102815948431499)) (node (lf 99135754527527676485877768) (lf 113261912113206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454227529) (lf 8781478916191355863048) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43432789794823) (lf 3490135) (lf 1062950674377801784) (lf 43432789794823)) (node (lf 92487031319406406267060242) (lf 864793392700719162) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191291231262545068174) (lf 9371954895824997842998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 936852081955274764) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330573028832560988168) (lf 105564056191040) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015911211163) (lf 116558433779736) (lf 105015911211163) (lf 105015911211163)) (node (lf 679959) (lf 140751649439752) (lf 679959) (lf 679959)) (node (lf 7986896951) (lf 8707745986390446866446) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351717) (lf 12482797626) (lf 1351717) (lf 1351717)) (node (lf 35738222010417) (lf 9298023791147809767454) (lf 35738222010417) (lf 35738222010417)) (node (lf 1040479) (lf 828737101985054728) (lf 1040479) (lf 1040479)) (node (lf 141304358953199) (lf 8781587017975575740452) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 40133852209157) (lf 3162419) (lf 846773493948710960) (lf 40133852209157)) (node (lf 1062952877965025450) (lf 10604380190) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 13893214411) (lf 112163071557696) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 936823496263729160) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 3178857) (lf 8781587031169715273788) (lf 114908697059465)) (node (lf 105015777091763) (lf 918844284810657864) (lf 105015777091763) (lf 105015777091763)) (node (lf 114912858317001) (lf 7527172407557188288576) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695761) (lf 140751447654412) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959676955) (lf 1008895936929988632) (lf 3959676955) (lf 3959676955)) (node (lf 12953559227) (lf 8265060162915189489688) (lf 12953559227) (lf 12953559227)) (node (lf 1826967) (lf 1004393987374891044) (lf 1826967) (lf 1826967)) (node (lf 17248985273) (lf 7674638249566820237332) (lf 17248985273) (lf 17248985273))) (node (node (lf 100616656707719) (lf 15033720928) (lf 100616656707719) (lf 100616656707719)) (node (lf 17248559289) (lf 112161460944936) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564909264) (lf 8707502788712033533960) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 17249067249) (lf 792724800862027814) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1062940778773151782) (lf 1335429)) (node (lf 31339370061861) (lf 900827140743299136) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377247941) (lf 9298086847040151207976) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 6936723444023752441864) (lf 1990851) (lf 1990851))) (node (node (lf 6198790635083801870468) (lf 3408193) (lf 1062946276331290672) (lf 6198790635083801870468)) (node (lf 7449600039) (lf 1080956279210246184) (lf 7449600039) (lf 7449600039)) (node (lf 100344827939109294114947084) (lf 116562057658446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 882786895388639244) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46730922074117) (lf 3277173) (lf 8781713133058793504830) (lf 46730922074117)) (node (lf 35737953558569) (lf 1135030261064368224) (lf 35737953558569) (lf 35737953558569)) (node (lf 8855446076609906966728) (lf 8855365009061525962828) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919390896) (lf 6494019603950962294798) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 86441664369572064459407374) (lf 1080971123556745246) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 927836091842150430) (lf 69823350956063) (lf 69823350956063)) (node (lf 1777817) (lf 122607358509104) (lf 1777817) (lf 1777817)) (node (lf 17114816699) (lf 6936768495413189017636) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 846770195413827626) (lf 4630585349)) (node (lf 97318121808009) (lf 1008918479804039244) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 16107536496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 792708308187611144) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3457357) (lf 8707709980683172020280) (lf 13624500363)) (node (lf 132503030833297) (lf 16107307120) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644900102929465358) (lf 7822257256844736544822) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 96764002959372) (lf 7584211047) (lf 7584211047))) (node (node (lf 12282175639) (lf 3473791) (lf 140751447851088) (lf 12282175639)) (node (lf 34638710399019) (lf 8264898033328603856920) (lf 34638710399019) (lf 34638710399019)) (node (lf 119311307415701) (lf 9372026976508780085344) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724936101522781798484) (lf 8707691943194918322190) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1843345) (lf 1409059) (lf 1843345) (lf 1843345)) (node (lf 140200551866527) (lf 8264961087021922041886) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056395) (lf 950373883738456132) (lf 2056395) (lf 2056395)) (node (lf 1153060609606910140) (lf 1153024869706203172) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 7674647272159237783600) (lf 9597689991)) (node (lf 1053944578930204834) (lf 837753103238774808) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912455598217) (lf 138550679928886) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 7674692286165279014920) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113809185431687) (lf 3539291) (lf 7231979464182001549372) (lf 113809185431687)) (node (lf 837769598262853778) (lf 1008908580776837178) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1712209) (lf 9371810782835944980538) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374758) (lf 140750105313292) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12416393367) (lf 123158389719136) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 139648178307096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 974871) (lf 116012436029452) (lf 974871) (lf 974871)) (node (lf 2089207) (lf 8707800029585975410702) (lf 2089207) (lf 2089207))) (node (node (lf 1315106069256880132) (lf 13087801408) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1441187619047702576) (lf 9298077834343338311710) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2089183) (lf 1062924286097981448) (lf 2089183) (lf 2089183)) (node (lf 140204578889919) (lf 140748495061028) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9740205152083657170950) (lf 3424567) (lf 7231979457584931782704) (lf 9740205152083657170950)) (node (lf 4228259883) (lf 900806796556959774) (lf 4228259883) (lf 4228259883)) (node (lf 13893197963) (lf 131954281152576) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1153035862943596552) (lf 16846250155) (lf 16846250155))) (node (node (lf 11879456905) (lf 3309929) (lf 140750105673788) (lf 11879456905)) (node (lf 105015777091735) (lf 1080973871396290632) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573321) (lf 7822347334334842257472) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488510992464) (lf 140753461166092) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1532059) (lf 1144021517937393688) (lf 1532059) (lf 1532059)) (node (lf 16980091067) (lf 9298113859841822457880) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002143725928598) (lf 122606553202724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140753999134904) (lf 8781587009179482718228) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 819747502366670982) (lf 16107462768) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 614467) (lf 131952670539816) (lf 614467) (lf 614467)) (node (lf 942183) (lf 7674512142180183867400) (lf 942183) (lf 942183)) (node (lf 141304358904001) (lf 8707691956389057855526) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1153051258119880742) (lf 1335431)) (node (lf 57728185999397) (lf 1008911880586788928) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 8855446054063609479208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 8781397851398063046664) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793767399558) (lf 3547567) (lf 8781713125362212110384) (lf 7379454317793767399558)) (node (lf 11142328842870677880846) (lf 109962706681928) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 130306155323595) (lf 139651802185806) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091565) (lf 882795691481792524) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295408787) (lf 3187075) (lf 8707800059272789360708) (lf 14295408787)) (node (lf 1405158271937331240) (lf 1144052853481914492) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8855446076609906933904) (lf 9372081008709192351820) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986913395) (lf 6936768483318561112078) (lf 7986913395) (lf 7986913395))) (node (node (lf 12819095695) (lf 11275624488) (lf 12819095695) (lf 12819095695)) (node (lf 4228341791) (lf 102265185058846) (lf 4228341791) (lf 4228341791)) (node (lf 1007699) (lf 140751649767472) (lf 1007699) (lf 1007699)) (node (lf 2072701) (lf 792723701350400036) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 7674701312056231444522) (lf 2483200005)) (node (lf 828759099802173604) (lf 1080980471888609364) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 57729796874309) (lf 918844286689706056) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 1153018270757289992) (lf 7449944167) (lf 7449944167))) (node (node (lf 1207006482449645572) (lf 3539279) (lf 8707718987882426777656) (lf 1207006482449645572)) (node (lf 1080961228892078224) (lf 864791193677463606) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858300559) (lf 8265006136212335362102) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438324303) (lf 140749299908620) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282224791) (lf 107212585435160) (lf 1153055658985029712) (lf 12282224791)) (node (lf 34638576115755) (lf 927836091439497240) (lf 34638576115755) (lf 34638576115755)) (node (lf 972894631594852500) (lf 950360685572194312) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 139104664576213) (lf 8707709957593427836942) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 102266125443130) (lf 303139) (lf 303139)) (node (lf 9371810785588751548574) (lf 7822257243650597011486) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321749) (lf 116012436226128) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529118) (lf 8707718976887310499876) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 7010591507102250238000) (lf 10134610055)) (node (lf 130304007577771) (lf 927825095786348568) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 112162668904506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 1153024867827154952) (lf 1925227) (lf 1925227))) (node (node (lf 711647915559436422) (lf 3440993) (lf 1153025970828460092) (lf 711647915559436422)) (node (lf 8929061901273685835922) (lf 900825488254632000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 9371864826031473524794) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 140750239547404) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 101715094446217) (lf 878288798956634136) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227823600260169882) (lf 9371783742546483036184) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777863) (lf 1004396184921784334) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 1062927584633618446) (lf 16577880247) (lf 16577880247))) (node (node (lf 774711505958748292) (lf 13690830883) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 106115691389105) (lf 9298113863140357341214) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 6124958618387998687240) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099733975230) (lf 1153052357497307172) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110510650499207) (lf 3211577) (lf 8781505959779352690736) (lf 110510650499207)) (node (lf 3288653839) (lf 1080950781652107294) (lf 3288653839) (lf 3288653839)) (node (lf 44535388921925) (lf 113263120072776) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478797) (lf 8781713103371979554824) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936845489248256136) (lf 3244397) (lf 1153052359107919932) (lf 936845489248256136)) (node (lf 105015642841255) (lf 1008918476381487180) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573265) (lf 9371873836529263165504) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419363565) (lf 6493992582353198022670) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12550627475) (lf 10940039198) (lf 12550627475) (lf 12550627475)) (node (lf 16980091053) (lf 9372080980121890029592) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 1004407181648838694) (lf 5973385241) (lf 5973385241)) (node (lf 140753864687800) (lf 6789149506826970382372) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1035927981061849222) (lf 16913031292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 7084387486198430908456) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 6789140484234552836104) (lf 1892581) (lf 1892581)) (node (lf 141304224686273) (lf 846767996390572070) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 855775195645329446) (lf 90119)) (node (lf 57727112241189) (lf 1008913531129298998) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 8265006128515753967656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 738665112659066888) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454789) (lf 3178813) (lf 8781532981377116962864) (lf 92918464454789)) (node (lf 4228210727) (lf 837761899331797032) (lf 4228210727) (lf 4228210727)) (node (lf 59928820162573) (lf 139651399532616) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144652) (lf 747675606019325964) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10134659219) (lf 3441009) (lf 936853183077679166) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1008919575893114958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132506252353741) (lf 9371954901322555981888) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 8781388847497343172622) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1548437) (lf 878304192522305566) (lf 1548437) (lf 1548437)) (node (lf 35738356244511) (lf 7822176178857304195102) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 950363986791481392) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 747687705076613156) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1335443) (lf 3178765) (lf 7674638261661448142890) (lf 1335443)) (node (lf 57728185999369) (lf 927851487487967304) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899528711) (lf 12483657786) (lf 4899528711) (lf 4899528711)) (node (lf 7315693605) (lf 7674611221371986198536) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 3342661) (lf 1153024870645727282) (lf 2885787659)) (node (lf 7583834161) (lf 12483428410) (lf 7583834161) (lf 7583834161)) (node (lf 129756332400842) (lf 131956428636256) (lf 129756332400842) (lf 129756332400842)) (node (lf 9298240007368016167116) (lf 936839987327189004) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080579607) (lf 3441021) (lf 140750642544708) (lf 2080579607)) (node (lf 12416639129) (lf 7526983234382605828120) (lf 12416639129) (lf 12416639129)) (node (lf 1990867) (lf 9298167932724164952142) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 8707655914397899292686) (lf 16577880243) (lf 16577880243))) (node (node (lf 1581215) (lf 1008898681950502947) (lf 1581215) (lf 1581215)) (node (lf 69823216672799) (lf 116558836432926) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 1062972120223285308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 7674674287159932289060) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221568645) (lf 3359007) (lf 1153029268155433002) (lf 13221568645)) (node (lf 1400875) (lf 1135039060579942512) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 105565330604086) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 7674674271766769500168) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080497675) (lf 3473749) (lf 8707800052675719594040) (lf 2080497675)) (node (lf 11289920815357227327522) (lf 1080963975791640630) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 131405532717199) (lf 8265060179407863906358) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 1071957873766367244) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10330428896601853558792) (lf 1597584) (lf 140753863868520) (lf 10330428896601853558792)) (node (lf 138001528627387) (lf 109961363914776) (lf 138001528627387) (lf 138001528627387)) (node (lf 974937) (lf 1004417075240370184) (lf 974937) (lf 974937)) (node (lf 1135041812513980628) (lf 8781505941087655018510) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1368227) (lf 13087719478) (lf 1368227) (lf 1368227)) (node (lf 35738356260921) (lf 7600923336363444011038) (lf 35738356260921) (lf 35738356260921)) (node (lf 8389369933) (lf 140753462091886) (lf 8389369933) (lf 8389369933)) (node (lf 141304358985975) (lf 1153029267752779812) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 7010609521500759752752) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 1143997877900525592) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1153025967338799112) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394254614662) (lf 3162467) (lf 1153029269363392572) (lf 927828394254614662)) (node (lf 93694038668630720082395158) (lf 1080969473349779520) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192781) (lf 8855446063959214129210) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 114356189265932) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1269787) (lf 900827138058944536) (lf 1269787) (lf 1269787)) (node (lf 173731159187514) (lf 9298023787849274884120) (lf 173731159187514) (lf 173731159187514)) (node (lf 1728663) (lf 936826794194632718) (lf 1728663) (lf 1728663)) (node (lf 16577896633) (lf 1153052356020912142) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368103) (lf 14228414548) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 100066832859176) (lf 17248559295) (lf 17248559295)) (node (lf 15101272273) (lf 7231763262812585050120) (lf 15101272273) (lf 15101272273)) (node (lf 141304359002353) (lf 7010555472807673069606) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1153029267886997542) (lf 1106053)) (node (lf 31338833174537) (lf 954865386523361338) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 8265060171711282511912) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 6272640657369000624136) (lf 1990891) (lf 1990891))) (node (node (lf 110511187435657) (lf 3309885) (lf 8781587024572645507120) (lf 110511187435657)) (node (lf 7449600043) (lf 927833891879370792) (lf 7449600043) (lf 7449600043)) (node (lf 100344827939109294114947140) (lf 131955086458956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 1071934784021839884) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 1062953972912685118) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1080980468466057300) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085524113) (lf 8855365006862502707272) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419117745) (lf 7674593210272011567118) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10551960982613777399830) (lf 954870333990141982) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956087) (lf 11544018974) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843417) (lf 936845485086998576) (lf 1843417) (lf 1843417)) (node (lf 16980598971) (lf 765702103586127908) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 872488965) (lf 3293453) (lf 828755796904312874) (lf 872488965)) (node (lf 97318121824393) (lf 1144024269602144328) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503843527) (lf 13825835086) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 7010555456314998652936) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3539273) (lf 1153051258925187122) (lf 11476787339)) (node (lf 132503030833321) (lf 13825605710) (lf 132503030833321) (lf 132503030833321)) (node (lf 61028331806735) (lf 139654083887216) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007367613317292) (lf 855780690384781324) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3691241495) (lf 3383707) (lf 1153055658179723332) (lf 3691241495)) (node (lf 864792845495894168) (lf 9371657641756916432920) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 102762974726248130400632900) (lf 9371954912317672259668) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415253) (lf 7674647253467540111374) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1581209) (lf 1134999476013858856) (lf 1581209) (lf 1581209)) (node (lf 140200686117047) (lf 139648580960286) (lf 140200686117047) (lf 140200686117047)) (node (lf 1728715) (lf 140752455172156) (lf 1728715) (lf 1728715)) (node (lf 141304224719085) (lf 7674692301558441803812) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1105927) (lf 3490079) (lf 1153051258388316202) (lf 1105927)) (node (lf 129205167038635) (lf 94568201715736) (lf 129205167038635) (lf 129205167038635)) (node (lf 99135754527527676485861384) (lf 116560447045686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1153022668803866632) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301854223) (lf 3359067) (lf 1071957873766760504) (lf 5301854223)) (node (lf 102816619585683) (lf 900822189719748666) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297806) (lf 7600923351756606799930) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 103361072824332) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10330573028832560971784) (lf 107215269789760) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001528610987) (lf 123155503644696) (lf 138001528610987) (lf 138001528610987)) (node (lf 778263) (lf 140752454746120) (lf 778263) (lf 778263)) (node (lf 8523800679) (lf 8781532962685419290638) (lf 8523800679) (lf 8523800679))) (node (node (lf 1315073083908046852) (lf 13087752250) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 11806208975238779568176) (lf 9371810767442782191646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 778271) (lf 855758700151930888) (lf 778271) (lf 778271)) (node (lf 141304358953151) (lf 1153035864822644772) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 40134926082057) (lf 3227955) (lf 8707709976285125509168) (lf 40134926082057)) (node (lf 1062952877763674276) (lf 819742003264143390) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 113262583201856) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 8707800026287440527368) (lf 16846282987) (lf 16846282987))) (node (node (lf 11879456911) (lf 3211625) (lf 1153035866433257532) (lf 11879456911)) (node (lf 101717107957927) (lf 927851484065415240) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085573325) (lf 7822320312737077985344) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722695729) (lf 17180721164) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302683) (lf 1008913529116033048) (lf 1302683) (lf 1302683)) (node (lf 139101174472891) (lf 8265069170114444247064) (lf 139101174472891) (lf 139101174472891)) (node (lf 2023623) (lf 950356289404665892) (lf 2023623) (lf 2023623)) (node (lf 16443449529) (lf 1153018271562596372) (lf 16443449529) (lf 16443449529))) (node (node (lf 127005875314855) (lf 15033172035) (lf 127005875314855) (lf 127005875314855)) (node (lf 17248559281) (lf 113260972589096) (lf 17248559281) (lf 17248559281)) (node (lf 843877) (lf 8781289765007005958152) (lf 843877) (lf 843877)) (node (lf 17249067233) (lf 8707655927592038826022) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1071947978162110502) (lf 1597573)) (node (lf 26940786647049) (lf 918841539252813888) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 9371873823335123632168) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 7010510420318724866056) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 3440961) (lf 1071953475720249392) (lf 7379382255801213173892)) (node (lf 7449403407) (lf 1134999474738790440) (lf 7449403407) (lf 7449403407)) (node (lf 100344827939107644646129676) (lf 123159127523406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 747687700647411724) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1243006692703223812) (lf 3309941) (lf 1153051259730493502) (lf 1243006692703223812)) (node (lf 35737953558553) (lf 1144037460319125600) (lf 35737953558553) (lf 35737953558553)) (node (lf 8265082710607389065360) (lf 8855446073854818779212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1153054011731607728) (lf 6936741461720796839950) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10671579279) (lf 1134996726899245086) (lf 10671579279) (lf 10671579279)) (node (lf 4228341815) (lf 1008900885134966814) (lf 4228341815) (lf 4228341815)) (node (lf 761931) (lf 1062965522348212272) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 7010555471708161441828) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 8707709972986590625834) (lf 1409392645)) (node (lf 101716168319113) (lf 1080976073842098252) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 16912842876) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 8707655911099364409352) (lf 16443547813) (lf 16443547813))) (node (node (lf 909820593553129611) (lf 3359055) (lf 1153024871048380472) (lf 909820593553129611)) (node (lf 132504104607913) (lf 16912613500) (lf 132504104607913) (lf 132504104607913)) (node (lf 100949364644900102929432590) (lf 7527136373262611120182) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 1062946276330831884) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546515) (lf 3506559) (lf 8781713142954398154832) (lf 10671546515)) (node (lf 67624193466427) (lf 9297915701458217795608) (lf 67624193466427) (lf 67624193466427)) (node (lf 134704738771093) (lf 1004392885984198664) (lf 134704738771093) (lf 134704738771093)) (node (lf 1675407238955302996) (lf 7010609502809062080526) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 1843393) (lf 1409187) (lf 1843393) (lf 1843393)) (node (lf 140200551833759) (lf 9371765731446508404766) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 1062965523690389572) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703804) (lf 7231979450987862016036) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 801737497674924080) (lf 10134560903)) (node (lf 1053936882281627786) (lf 864774701003046936) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119310502109321) (lf 139650191573046) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282128667113555558440) (lf 846751503716155400) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 113810124972175) (lf 3318163) (lf 7674701321951836094524) (lf 113810124972175)) (node (lf 1089973376620322978) (lf 1080966174814896186) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535523156041) (lf 8265042167208377647162) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796814) (lf 882809985133166604) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 101715094462601) (lf 131954482741360) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150620029082) (lf 9297978751853001097240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511432038938879508502) (lf 130856044576780) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023655) (lf 8781587005880947834894) (lf 2023655) (lf 2023655))) (node (node (lf 95119098552453) (lf 13422362659) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047669808) (lf 8265069173412979130398) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826975) (lf 1071931485486940168) (lf 1826975) (lf 1826975)) (node (lf 140204578824383) (lf 8781713118765142343716) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205152083657170948) (lf 3506487) (lf 7674701315354766327856) (lf 9740205152083657170948)) (node (lf 3288686607) (lf 918821195066474526) (lf 3288686607) (lf 3288686607)) (node (lf 15772246155) (lf 138551351017536) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 1062924286098735112) (lf 15772246187) (lf 15772246187))) (node (node (lf 14026940553) (lf 3342697) (lf 8781713131959281877052) (lf 14026940553)) (node (lf 135802505339063) (lf 1135017066924834888) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595529) (lf 8265069192104676802624) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510795824) (lf 140753863868428) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671579283) (lf 756694358199435294) (lf 10671579283) (lf 10671579283)) (node (lf 12953559213) (lf 8855446045267516456984) (lf 12953559213) (lf 12953559213)) (node (lf 1777753) (lf 140752454975524) (lf 1777753) (lf 1777753)) (node (lf 1153056760913395896) (lf 140747421319188) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1035927981128999074) (lf 16107044931) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1614019) (lf 138549740404776) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 6125057697579801018376) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 1153022670817132582) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1153052357631524902) (lf 1597575)) (node (lf 57727112224777) (lf 1008913531800387648) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 9298167911833444024360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1153012773199069192) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399556) (lf 3195205) (lf 1153051258790969392) (lf 7379454317793767399556)) (node (lf 11142328850567661961230) (lf 112161729937484) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 130305886871749) (lf 123159530176596) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 936838887815544844) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295441557) (lf 3219847) (lf 8781587035567761784900) (lf 14295441557)) (node (lf 1405154423445192728) (lf 6198817661073102192664) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8855446076609772716176) (lf 8855392031758801862734) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8255348851) (lf 7010555459613533536270) (lf 8255348851) (lf 8255348851))) (node (node (lf 105014032031887) (lf 837761900606865448) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 105563719991326) (lf 8523341883) (lf 8523341883)) (node (lf 679963) (lf 140752455073840) (lf 679963) (lf 679963)) (node (lf 68727329366077) (lf 8781442902787499622436) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 855777394668585002) (lf 4630683653)) (node (lf 792726454291169416) (lf 1135023667417153620) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535120437257) (lf 1008918478260535372) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 6789203534629336137736) (lf 7047274535) (lf 7047274535))) (node (node (lf 147339658502154) (lf 3211601) (lf 1153025970560024632) (lf 147339658502154)) (node (lf 1080969475564863632) (lf 900819990696493110) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 131405666967751) (lf 9298023804341949300790) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735147) (lf 882806686598234124) (lf 8523735147) (lf 8523735147))) (node (node (lf 12282159239) (lf 107212988088350) (lf 1071986461069115496) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 1008900884732313624) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1098997070630109332) (lf 950362884595482632) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16980549861) (lf 8781496933888400261134) (lf 16980549861) (lf 16980549861))) (node (node (lf 319523) (lf 112161730093132) (lf 319523) (lf 319523)) (node (lf 1144019871287689374) (lf 8264979101420431556638) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510321741) (lf 140751650029648) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 1153025969217847332) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208351879) (lf 3162407) (lf 7674674293757002055728) (lf 11208351879)) (node (lf 103915460059301) (lf 954846693550620696) (lf 103915460059301) (lf 103915460059301)) (node (lf 936859236700815496) (lf 113262180548666) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 7231979435594699227144) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600770206283894702214) (lf 3473761) (lf 7674728343549600366652) (lf 7600770206283894702214)) (node (lf 1499191) (lf 918839886764146752) (lf 1499191) (lf 1499191)) (node (lf 62127843434569) (lf 8265069188806141919290) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 936856480001851404) (lf 1974385) (lf 1974385))) (node (node (lf 12416393353) (lf 10200834072) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 7527136356769936703512) (lf 1548349) (lf 1548349)) (node (lf 2023641) (lf 1004399483456716814) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 1071934784022577166) (lf 17114783975) (lf 17114783975))) (node (node (lf 1026915284316102818) (lf 13691543628) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 12953575609) (lf 8855446048566051340318) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 6493893499862860808200) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 6936741474914936373286) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 92919001325703) (lf 3277113) (lf 1153025970023153712) (lf 92919001325703)) (node (lf 7449485351) (lf 1134993977180651550) (lf 7449485351) (lf 7449485351)) (node (lf 42336231399437) (lf 116561655005256) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930661) (lf 1153051256106614792) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3309933) (lf 1153055657642852412) (lf 1204243)) (node (lf 105015642841239) (lf 1080976070419546188) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178595473) (lf 8265096213702441074752) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107217) (lf 7010501416418004992014) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12550627467) (lf 10603749406) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730668) (lf 92369580261406) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6510288969) (lf 122606687420454) (lf 6510288969) (lf 6510288969)) (node (lf 2056315) (lf 6936723459416915230756) (lf 2056315) (lf 2056315))) (node (node (lf 1384489) (lf 17046986878) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 8264979106917989695528) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 6936714436824497684488) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 8707709970787567370278) (lf 17248952545) (lf 17248952545)))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 8707718977986822127654) (lf 155655)) (node (lf 31339370061863) (lf 878307492936286266) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115943859833552900) (lf 9298023796645367906344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 8707601867903835865096) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499205) (lf 3195197) (lf 1153029268558086192) (lf 110510650499205)) (node (lf 2886000655) (lf 864783497096069160) (lf 2886000655) (lf 2886000655)) (node (lf 51132458639373) (lf 113263388508236) (lf 51132458639373) (lf 51132458639373)) (node (lf 13429788191944845590604) (lf 792711602964119564) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12013707411) (lf 3457393) (lf 8707800055974254477374) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1080977169931173966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556881) (lf 9372081002112122585152) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419347153) (lf 1153011674090078222) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12617728148) (lf 878307491057238046) (lf 12617728148) (lf 12617728148)) (node (lf 69823350956091) (lf 8264898036627138740254) (lf 69823350956091) (lf 69823350956091)) (node (lf 1777877) (lf 1004407182319927344) (lf 1777877) (lf 1777877)) (node (lf 17114833147) (lf 8707610890496253411364) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597587) (lf 3195149) (lf 792726999885283370) (lf 1597587)) (node (lf 97318121824421) (lf 954873085252239432) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 12886310976) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 765686710423339016) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033271307) (lf 3424585) (lf 1153025970157371442) (lf 5033271307)) (node (lf 62126769446953) (lf 12886081600) (lf 62126769446953) (lf 62126769446953)) (node (lf 129756131049668) (lf 138553498501216) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298240007368016167084) (lf 1062940778772611084) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677910023) (lf 3506557) (lf 8781713136357328388164) (lf 1677910023)) (node (lf 12953526441) (lf 7822131139562495524888) (lf 12953526441) (lf 12953526441)) (node (lf 1728659) (lf 9371954909019137376334) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 9002803819577788989454) (lf 16846315699) (lf 16846315699))) (node (node (lf 1843359) (lf 1008898686447255592) (lf 1843359) (lf 1843359)) (node (lf 8523341855) (lf 123155906297886) (lf 8523341855) (lf 8523341855)) (node (lf 1827019) (lf 140750105501756) (lf 1827019) (lf 1827019)) (node (lf 14020088509751603462204) (lf 828752498369429540) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 936842187961401386) (lf 11074183301)) (node (lf 7181131819) (lf 1144046259834699888) (lf 7181131819) (lf 7181131819)) (node (lf 99135164195684672269221896) (lf 109963377180726) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1108016365720617126) (lf 828737105206640648) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 43432789794827) (lf 3539285) (lf 8781587028970692018232) (lf 43432789794827)) (node (lf 11289920813158002606098) (lf 1135007171320184886) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405532684431) (lf 9298086854736732602422) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735783) (lf 140749836845068) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330573011789929414664) (lf 107214598701110) (lf 1153052362329145452) (lf 10330573011789929414664)) (node (lf 105015911276715) (lf 112160387203096) (lf 105015911276715) (lf 105015911276715)) (node (lf 729111) (lf 122604674154504) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 1153025967741452302) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 12482723875) (lf 1400995) (lf 1400995)) (node (lf 35738356260913) (lf 7822284265248361283614) (lf 35738356260913) (lf 35738356260913)) (node (lf 794719) (lf 639585914816921608) (lf 794719) (lf 794719)) (node (lf 141304358985967) (lf 936838889426518052) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1122313) (lf 3506479) (lf 7231970450385677025328) (lf 1122313)) (node (lf 846773498580123812) (lf 756691608480841758) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 7674728314962298044424) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956873) (lf 3195235) (lf 936852083566051388) (lf 9731956873)) (node (lf 93696104730989123407855654) (lf 1135012668878323776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192777) (lf 9298167921729048674362) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 1062963868517138444) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2080595987) (lf 918841536568459288) (lf 2080595987) (lf 2080595987)) (node (lf 173731159212093) (lf 9371810764144247308312) (lf 173731159212093) (lf 173731159212093)) (node (lf 1827015) (lf 1071972719321268238) (lf 1827015) (lf 1827015)) (node (lf 17249001657) (lf 6493992585651732906004) (lf 17249001657) (lf 17249001657))) (node (node (lf 3691323431) (lf 14228676692) (lf 3691323431) (lf 3691323431)) (node (lf 17248559293) (lf 102265856147496) (lf 17248559293) (lf 17248559293)) (node (lf 17248821465) (lf 7674485120582419595272) (lf 17248821465) (lf 17248821465)) (node (lf 141304359002337) (lf 7231916401692590342182) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 936839988938145830) (lf 1138821)) (node (lf 57728185999399) (lf 1008913531397734458) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 8265069178910537269288) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 6494001586253917896712) (lf 1925315) (lf 1925315))) (node (node (lf 110512261177481) (lf 3350935) (lf 9002947953457562779696) (lf 110512261177481)) (node (lf 7449436175) (lf 954855489643642920) (lf 7449436175) (lf 7449436175)) (node (lf 100344237589254090412032012) (lf 138552156323916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 140747017928716) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220629) (lf 3195253) (lf 1071961172301643838) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1144030863249358932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 132505178546321) (lf 9298167929425630068808) (lf 132505178546321) (lf 132505178546321)) (node (lf 1153054011731837136) (lf 8707610878401625505806) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10551960982613777399822) (lf 1008895937332641822) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 900814494077878302) (lf 4362592287) (lf 4362592287)) (node (lf 1777865) (lf 950373882396278832) (lf 1777865) (lf 1777865)) (node (lf 17114816755) (lf 6567833613938326896676) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 7010609518202224869418) (lf 1409359877)) (node (lf 101716168335497) (lf 927853686511222860) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893165191) (lf 14228488276) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 7231916385199915925512) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3375437) (lf 7010609525898806263864) (lf 13624270987)) (node (lf 106114751766673) (lf 14228258900) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929465414) (lf 139654889193596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 882802288551657484) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3408255) (lf 1062963868517335120) (lf 10268893331)) (node (lf 1531963) (lf 92369177608216) (lf 1531963) (lf 1531963)) (node (lf 102762089264516544363790356) (lf 9372026969911710318676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329300565) (lf 7010591488410552565774) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1843353) (lf 1135014319756378152) (lf 1843353) (lf 1843353)) (node (lf 105015911309471) (lf 6863008537417445982238) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 1071979319612260414) (lf 2056403) (lf 2056403)) (node (lf 1153060609606975724) (lf 846766896878944292) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 1153052357899960362) (lf 1006706695)) (node (lf 129204227498123) (lf 10201727000) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912455614661) (lf 123157516910646) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040712) (lf 7010609499510527197192) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961593097067773902854) (lf 3391835) (lf 8781713129760258621496) (lf 9961593097067773902854)) (node (lf 133603213631667) (lf 918836588229263418) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 7822284280641524072506) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 1062952873400696844) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893333) (lf 116559172468820) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 131951596797976) (lf 102816351084699) (lf 102816351084699)) (node (lf 974919) (lf 116009617113100) (lf 974919) (lf 974919)) (node (lf 8523800631) (lf 1153029266276384782) (lf 8523800631) (lf 8523800631))) (node (node (lf 1315106069458231330) (lf 12885426211) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 11806208975238779568176) (lf 8265042151815214858270) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843423) (lf 882780298318807048) (lf 1843423) (lf 1843423)) (node (lf 141304358887615) (lf 1062939679261524004) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9740061028098481635332) (lf 3309875) (lf 8781496952580097933360) (lf 9740061028098481635332)) (node (lf 1062952877965025444) (lf 837756401773658142) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13758980235) (lf 116561118134336) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 8781587002582412951560) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940559) (lf 3228009) (lf 1062952873401057340) (lf 14026940559)) (node (lf 101717107957911) (lf 954873081829687368) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178595533) (lf 8265060184905422045248) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722499121) (lf 1071986461069115404) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269907) (lf 1080971123154092056) (lf 1269907) (lf 1269907)) (node (lf 12685107373) (lf 9298086838244058185752) (lf 12685107373) (lf 12685107373)) (node (lf 1630359) (lf 1004399484933111844) (lf 1630359) (lf 1630359)) (node (lf 17248755897) (lf 8707709960891962720276) (lf 17248755897) (lf 17248755897))) (node (node (lf 127004935774343) (lf 15033983072) (lf 127004935774343) (lf 127004935774343)) (node (lf 9445602264933595545776) (lf 116559507521576) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 942181) (lf 9002650693891923230728) (lf 942181) (lf 942181)) (node (lf 17249067201) (lf 1153018272770555942) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 140748629278758) (lf 1138823)) (node (lf 57727649128485) (lf 954868685058244672) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 8265096200508301541416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 7674593206973476683784) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 3506497) (lf 1098975073887125552) (lf 7379454313395251101828)) (node (lf 7449600015) (lf 1144006673993547816) (lf 7449600015) (lf 7449600015)) (node (lf 100344827939109294114897932) (lf 131955220676686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 792723697592205324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1243039678052057092) (lf 3252619) (lf 1153052359242137662) (lf 1243039678052057092)) (node (lf 31339772715033) (lf 1135039057157390448) (lf 31339772715033) (lf 31339772715033)) (node (lf 8855378520966094717072) (lf 9298167931624653324364) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011597390000) (lf 7010528438015769264142) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10671546511) (lf 1135014319085289502) (lf 10671546511) (lf 10671546511)) (node (lf 34638576148511) (lf 1144008873956327454) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007709) (lf 1071972721602969648) (lf 1007709) (lf 1007709)) (node (lf 16846250171) (lf 7231916400593078714404) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 8781496949281563050026) (lf 2483134469)) (node (lf 101716705222793) (lf 1144026468625399884) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729259987013) (lf 17047060606) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 8781442887394336833544) (lf 15369543845) (lf 15369543845))) (node (node (lf 147335430619140) (lf 3457359) (lf 7231979461982978293816) (lf 147335430619140)) (node (lf 132503030800529) (lf 17046831230) (lf 132503030800529) (lf 132503030800529)) (node (lf 100949364644899552838074382) (lf 7600923349557583544374) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523751535) (lf 1071953475719790604) (lf 8523751535) (lf 8523751535))) (node (node (lf 12282159251) (lf 3539327) (lf 1153051260938453072) (lf 12282159251)) (node (lf 33539064487979) (lf 9371702677753190219800) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704470204565) (lf 950356287525617672) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549875) (lf 7231970431693979353102) (lf 16980549875) (lf 16980549875))) (node (node (lf 12953264273) (lf 1409091) (lf 12953264273) (lf 12953264273)) (node (lf 864796144299327646) (lf 7084387480700872769566) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056347) (lf 140751649931332) (lf 2056347) (lf 2056347)) (node (lf 1153060609204256956) (lf 7674701308757696561188) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 8781451916583824146480) (lf 11208302727)) (node (lf 1053944578863022218) (lf 900803498022076440) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311039013001) (lf 105565599039546) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960348811304) (lf 8707709954294892953608) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113810124955787) (lf 3375457) (lf 855787290273235004) (lf 113810124955787)) (node (lf 1089971177395601554) (lf 1135009370343440442) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412365) (lf 9371846811632964010042) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374734) (lf 936853181466918924) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10268876937) (lf 138551552508028) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150619963546) (lf 7084387477402337886232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777875) (lf 17181597708) (lf 1777875) (lf 1777875)) (node (lf 2023607) (lf 9002947934765865107470) (lf 2023607) (lf 2023607))) (node (node (lf 125905692598437) (lf 13423108168) (lf 125905692598437) (lf 125905692598437)) (node (lf 1441187618913452080) (lf 9298086841542593069086) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1843297) (lf 140746615259144) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 9003074047650059616292) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 84122371432583) (lf 3522871) (lf 855780693203468336) (lf 84122371432583)) (node (lf 7449485355) (lf 927828394321231902) (lf 7449485355) (lf 7449485355)) (node (lf 8634004080183119200394) (lf 139650862661696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 1071931485487693832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 3178861) (lf 9003074060844199149628) (lf 114910844559497)) (node (lf 101717107859607) (lf 1144024266179592264) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912858284177) (lf 8855365002464456196160) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577312605488242360368) (lf 7674512145478718750734) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671579275) (lf 107213927727134) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472877) (lf 9298167903037351002136) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510288981) (lf 950356289538883622) (lf 6510288981) (lf 6510288981)) (node (lf 135256306548920) (lf 6272640672762163413028) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1035920284480454790) (lf 16107724912) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1630403) (lf 139649252048936) (lf 1630403) (lf 1630403)) (node (lf 942115) (lf 6272631650169745866760) (lf 942115) (lf 942115)) (node (lf 17249050849) (lf 7010609516003201613862) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204363) (lf 3227913) (lf 6789194546121779052586) (lf 1204363)) (node (lf 31339370061833) (lf 1080971125838446656) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 9371954888128416448552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 6494019600652427411464) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3227973) (lf 1153052358302613552) (lf 1138699)) (node (lf 1450033) (lf 131952939237488) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 131955623329876) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 1062939679260966924) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295408773) (lf 3375485) (lf 1153035866970128452) (lf 14295408773)) (node (lf 12953526455) (lf 86871619387416) (lf 12953526455) (lf 12953526455)) (node (lf 696403) (lf 9298113889528636407886) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 7231916388498450808846) (lf 7852679219) (lf 7852679219))) (node (node (lf 8191210140077751713934) (lf 878304193193394216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 109961766567966) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 950367286131720252) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675347548) (lf 9002803831672416895012) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 1153025969620500522) (lf 4630814725)) (node (lf 828755251310133384) (lf 1144030866671910996) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 1080976072298594380) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 7674647250169005228040) (lf 16577847527) (lf 16577847527))) (node (node (lf 1207006482449645572) (lf 3375445) (lf 7674728341350577111096) (lf 1207006482449645572)) (node (lf 1080969475564830864) (lf 927841588460765238) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 114912858267791) (lf 9371810780636921724982) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438291535) (lf 936849882931986444) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 6715326495144419672198) (lf 1179683) (lf 140753326932072) (lf 6715326495144419672198)) (node (lf 94905178124558541550600218) (lf 100065759117336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9002984002601856041108) (lf 936823494854443016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980549845) (lf 1153024868229808142) (lf 16980549845) (lf 16980549845))) (node (node (lf 352291) (lf 131952938975299) (lf 352291) (lf 352291)) (node (lf 1144019871287656606) (lf 9297996769550045495326) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 8389402717) (lf 17181597800) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 7674728330355460833316) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 828759095439196208) (lf 13355835527)) (node (lf 130303739125925) (lf 1008889889079164952) (lf 130303739125925) (lf 130303739125925)) (node (lf 972888033719779464) (lf 116560715481146) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315742795) (lf 7674701293364533772296) (lf 7315742795) (lf 7315742795))) (node (node (lf 927820697673220230) (lf 3490145) (lf 882808888037507132) (lf 927820697673220230)) (node (lf 31339772796967) (lf 927847086018904128) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192783) (lf 8265096210403906191418) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1062957271447273484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14563877001) (lf 10939990040) (lf 14563877001) (lf 14563877001)) (node (lf 68723839311931) (lf 7600923333064909127704) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777815) (lf 950363984509779982) (lf 1777815) (lf 1777815)) (node (lf 17114783927) (lf 140747018665998) (lf 17114783927) (lf 17114783927))) (node (node (lf 8412490009117514285188) (lf 13691805772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744825) (lf 9298167906335885885470) (lf 141300197744825) (lf 141300197744825)) (node (lf 1585320401457348696) (lf 6789041405042750504968) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881518900173848766) (lf 765703203097755686) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110511187370119) (lf 3359035) (lf 7674728336952530599984) (lf 110511187370119)) (node (lf 4228259855) (lf 1144001176435408926) (lf 4228259855) (lf 4228259855)) (node (lf 59928551710733) (lf 123158724870216) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 1153052355618258952) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1543675923) (lf 3342701) (lf 7674728344649111994430) (lf 1543675923)) (node (lf 135802505322675) (lf 1135019265948090444) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085556937) (lf 9298113881832055013440) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107185) (lf 7231862345302922264590) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269909) (lf 13087522846) (lf 1269909) (lf 1269909)) (node (lf 1564735) (lf 6715371534432717832222) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 1071979318001647654) (lf 6510288921) (lf 6510288921)) (node (lf 8523849851) (lf 7010510435711887654948) (lf 8523849851) (lf 8523849851))) (node (node (lf 26940786663461) (lf 17047249022) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042086981) (lf 9371783751342576058408) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 7010501413119470108680) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 1153024869840420902) (lf 17248952513) (lf 17248952513)))))))
set_option maxRecDepth 524288 in
private def p37046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e740ed8e310dda32ac5f9820b1c2e47dc3fc87b6a3ef14fc72291f31ca6076c7188c73078e397c1788159065914fe8f48e7103b638c46a091f70096011c7338df30a5639ac023804b044214fc5f751f7a3ee480631891ff838607828fec05f0ae5107e1fa841ea3f7018c2b951f783b638c48f98e53079647a47388e6d0f3a47da450c3f1080e1ccc45089139202244a8fcc91b110947de73681db1c6239ac376822117e62fa45fa87fb0e2d47d6450880f12261cc28f9d1e11cce47d43188e6d1ba212a424491f3185547d60e181dd23e709748f251f180ba07da8f7c1db1c62070c302864304ae39bc05682831bcd47b60f981f5002e181412b51e9a3ca47a431a825f038607846e88e6d03b638c40258e67095212245f582a123d72aac0d88c6aa3d318d48f3c1c303b9479671281db1c62462413a91e500ba379a8f2ce2503b638c40e1918904ee07dc3218e6ea34b070c8d248ff820e46ca40ac81511fd478e48d885ca33b0294244919d049147860e1804b0c6e07828efc8f70d09477623c80be937b1bec739485f901a217a356c1c303c618dc73386311cda076c7188dd1095212244de86aca3b71a148ecc479091245fc73351d7898a16e28eac3f700be131c3208432a3a71b7436987cf1ce5474635291cf8cce19a42dc51cd8cca1b4a8d8ce251c62462413982fb1cbd07c630a802903e218540148761234304f418646878cca39b20edc687044e076a130c227038609840ef85fb0bfa4682130c00d001e07dc302825483b709848d58e67038607748d881daa39719ac12a51bb82060b0a41cc17306a91a1e13091bb1cda1a1c41c8e710c6a09848e4c1c303c51a1e02586871ba1471e435891b10f146ee70b88391ce239cc31a82610e121eb435386650cd639bc1448e24a3730fd402586370835243e1fa804b0c6e107241cc90f1be609840e188390a5645ea41cc261038620e48bdce67009645ea41cc3fb04c21cac4878d41185e14fe2c3853e9027204c41c51b592362182487c2610386011c4878e6d0c62078a487c90f1ba146860fb801704a9243e33c804704c2070c0f186370d0f399c24484a9185509860e1826304c209647368e531ba2389433080a5236a468473383f50c6e07840fe82270462385c7228e6b0c7a46e46f991c90d0e10748dd91c68d0f18641fa85290a6e39c43ce8735121e2444404880d11da23ec32a8687086a11e420d51c787ea471c20f51c9837e03f40838e3f066e0b7c1248863122e21b416151c78052470e23784a4a377006421581210b2211828dcce6b0c320fd43308dd11ca6043c01a91b9237638fc8e184790836107c2c28461085647168bc8186a3871c8c0528661037e02fc412880510c2092419782d90216061a8ddce710f3a37cc01a80a50cc235048dd8687238302fc8dfc8fd237b235441651bb87ea11e420d841f0b0a14f28dcc03507ea02940df8337020609244308805104a20cc05f811708f214a420f51b79052468e48b889ea343374401c82631cda122431183f104c2394c12c8e25236a029433081bf038646840f085ff0c6a39c43ce868711ee23ec402880d10c2227c1248407065e0cdc2958e3f234637ca8d0cdd10072098c736848904c2096471280a50386089c1558e171cd618f48db8805234146de7368dd10c460fc40528661037e394c43088e5050e09242fc8de7050a0cbc19b87191cbe38fc16c8019003e066c06d51b5814a19840df81c3002200ac02580471cce37cc1f88623091202fc4128829100a2034430889f0492101c19783370a5638fc73891b38e460b628d8c0471be63744015800f07e2070c2fe86170c6218d47368e71091214ac203889f101a20a412a8e25235f029405f51ad8386076a8d5c1c3009618dc0ef51a991f6469e48b8854a34b18d439182d90022078a8d1c10705b126f605689bd03c617f412a51a1904a02fa8cfc67104a946763428861123623da356c29f01f62a72355c6ab0bfa1ab2071c92d10890386070801701c546668ce919909c61354583519da3322bcc26c8aeca33707240b7817305b1466657c8afd09ba2baa8cbc171232b02cc2dc51938ab2155c0559191815e16e28c7c0ad0cd6095a8c6c6650db5462e2e785e70bca1f642d984c89153242445451899c2e38c41388e24a30f1c3415f51858b9e14842c18572a307082c0ff8e04a2db17448b64d8b8ce21b526c4cd8b1b1215ca8c0c67304a9118e1ac81778f2e1e5430a417582ea067c0bb802888bb118c2ad845ca2ff0fd429b8633083d45f60e1917b8c6e078a336c66f0cda16e28bcc16f02e200a28bbc8d90cb3248c46046578cb217b432b517582ee02d28b9c92311b145c60e181c5047d1f162e985730f8a16e245cc5d30ae61f4c2dc4817902e22e22a6c5530a9a1ef28b7c5d1084e11ac27584caa2db109c267516b8f261f728b4c5cf09fe17aa8b3c78d0f69459623584a0a2c71e4c39382d88db319c412b46d78db2181436b5161908a24b441d515f8ebe0ef28aec7bd22b721344708934917b094412a81730ce619d42dc4353913a247445e435186a616dc1a84175826a05d40cf51598d1e1a7c30a5157871645428aac6e50dc243ba8a9c5c70aee16ec2ef5151825a06328a7ce6f1cda1b8c718514d8afe176a8a5c10705ad3a6e0dd81d09c03380401b80311b9d380674d802d1c01) (ReplayFast.packedGroup 6 0x1734490c5bf137a45fc4908545124623642ef51d9884e11828e9ce710f4546ee4918920a36317341c2816b0319230e48c88c2a317147c2bb8531231345dc8a9517f8b961dfc4de87bd1242248c497517b8a620524460c8c1124620f28b9c18d0aa61ef28a7c7930ea6174c3f783ab0fb539c68b989209c7f14843a0866d0c29385e39b873d0c2937ce470884c9a8b21146a1c92d112134fe099875f061126f63bf87a291ff11d42dc41d1807e074247cc5850a752176204853a903701c442e891b103523de33886d291e31e4c477c75f0fb5078e0e2864503c520d60e288ef05f215cc322883491df07140fa81db8eaa076a085c60d0c22042c16c48eb8c861b4a42ac0b10b711c6638c885491a719ac12948a3839223fa450c66504d9227e05784c31117036c43ec05b0ae521e62ad855d231521ae480888a87c71c0c1f182be90c31d5c421c58f0eed20d603181f6905b02b412a480f82b20482203c3f10912101a406c8d5105a02da404c1c90e460b5a403c8d5114520168f1885083a706ec0e94803885211823bdc2051c2d1dce31e86548e670e7c5ce43db87b60afa343c6df23f117d621580288a7f0fc4295840487bf072400c82d685c7028405b4273878e0d82132c6dd0d4909762c28572848f00dc0fcc1bb0c3e074a0f1c06303f1076e322857281ff01248bf400783c603fc3998e6b045239140038e2503fa076c71882731006397c16e91b10d0e38fc12e82e3066e091c72982651cda374430c831b10f621f4404880f11f223c4342865708f2122421a853e85c709740ed8007100646c471f8e2505ba078c0df82e30bea19841628e6d10d6099440283df1ca50b8e12e800710060b7407f87330452391471281bf03fa3744052824910c2201443c831a84bb076c0038803236238fc7128e3104e6397c34382dd04ea379c13b8e6f01fe078c0ea87331cd608a472281bf07960974729832f04ca39b46e886610c320294124886110c6201440688f710da1a1416291bb0e3e37cc8ec8e7083c71ccc0038e2503b638c40e182e30cb619843318e6d1cde18c432181e3001a07ec1238273184a397c1d889bd0da50f663b9855d0ef50b8e07f8733045239140ed8e3107b2397c1e488071ca60b8c61343d9900e394c73580071c4a06fc0ed8e31038609dc13a86871cde379c61983d904ba39cc19786fb1cda374430c919d22f50f661ec8c26904f245c47748038e66001c71281db1c62070c40146878e66001c71281db1c6209dc73786431cd61bb434391d2902705f40bd8028900f076c71880ff0e6608a472283cb06ba001c71281c3184e201c71f8337184a0d441d48802900f076c71880071c4a201c1398e5e900f1ccc0038e2503b638c40e182fb100709dc13a8e6f1bce190c02e81fa8e67076c00391888d5b247441343df910a0d82171c3e71ce50b0e401800a84bb0f0c739819b0f9e0ef2003c00703b6070c12e82550cd619c48a782c284bb1ab4003c0071c8a076c718825d04be394c1e583df0496093c0568de705c603ec70b8aa704fe0a0c8f78e5f1cde474c55983e50e2d0f7e0ed8e31000e391412e8e530796097c7368e6b0dda0f7c6f380fb15662a9c13f871707ca397a1efc1c307be385c07f81db1c62001c722825d1ca60f2c12f8e6d1cd61bb46a28d4103ae075440987330e2631cc73782811cbe0f94739473380ba190c33886d903f61ccc30a82cf100d204e6e88e6d07ea399c254848913bd201e3098795005205ec1aa473380ba190c0fd86d9069a0d2c1d791d701c90f7e0ed800701fe079412040078386001c19783df0ce2095c07f82291c2e02b417146ad801e1ab238ec8070015001e1ef80071c7e03fc1148e1705c603fc1148e1703b638c40e180ad0db20d1c13c8e5e800f03fc1148e1707be001c17143df83b638c407f82291c2e09f473742e383b638c413d8de6800f03fc1148e17000e0b8c72f82dd07be39ca38cc91711110f7e1ef87cf03360efa161c7131865001e38c80ff1cd608a470b863d037a07f40ed8e3103860b148dd82c30bde17d438f8df3000e39c402381e90c6a078c42e825f100a39b46e888f70dda476a38cc0ff03fa08a470b8e6b0c7a21ac40288eb03b638c40e1827b04fa379c73780ad0ce2095412f8e6d0dda1864328453fa372399a175c6730b710786488891711f507761f886270a56101a08cc49d0b7103fe8f48e7123e6394c29f81e1002200ac02580471ba2399c6f980ff0f3a39b431891f31ca647a4738853f03c200440158dd10096399c0238df301fe1e7473681c303ba097c8f24101923621aa07fc52b0c4e39140ed8e310386350c69f80ff06ce0d941e3832f1cbe040440981031c7e0bac169410183861c6438f8e3f05d60b5a07fc52b0c4e0fc4444880d106a227c488811702321014203873301fe04042c0848708fa1c742d288d31033052c341c819108507868f48e7123e6394c9008e6d0f3a18840f08df303b638c445085f523c2399c2958e6b0dda1a0c47d880d12221cd2450d1e91ce247cc72992011cda1e7431081e11be64784733852b007a22842448dd0922b16cc25248138e66045c4098914a3f3197431d86830bf223dc48d88e4a3ef47e443541e1a3e6394c8f48e7103b638c40e181e10c6239ac736879d23ee1c5c3fa8bf50ffe0a8463a51f7a3d239c48f98e531cda)) (q (ReplayFast.packedGroup 6 0xfc4201440587e210120e7c1bb039d12c62e484b08a63147c298452d8a3e14b22f0c5c70bc11ef62e587bc832717340c9418b8b9a062a0c8c5cd03211efe2e587be8f77172c3dd47c38b961f0a25bc5c9096d12d62e484b4895f172425744b38b9212ca0e6c1bb0399202e470880a91572384455400b922e002a40fc917103d233648e88cc8e3b247438e489d923a2272443c91d110d214e48e885291672424459455592321552464c923119122c649188b0919724b4465487f925a21fa432c92d10c9223e44788f4914b223c452482191aa208241bc901106d17e648d85f88587246c1614831923620c22fcc8e50bf1233e47485f8919b239c2fc45a591a21692465c8cd0b49232646785a48aab23242aa480b91961552005c80b001549c63c2816b24e14b4e31e81e9837a07a22edc5c70bb54b46096818d8b9a0632967c57f0bbb171c2ee52358b0a48d23e0c5cb0f81455e2e69156a52b164c94a52278392489a47cc52111f1077601e81dc905b071c4164861864621828f8c1c523e1463e0e3918ea36707248d952cd8c86362a8c0c1c7230145ae2e9916aa2c707248b146d9838e1b6220bc3f5082d10761fa841c8e531494394410d8a4e04320efc1c303bd07ee0e281fa84a3071c12845eb8b9e17aa0fbc1c503ed07d60e281f483e707140f945418a42150229dc5210a7511de1fc847688330fd420c441b87ea106a265c5d1099510ce1fb843284af071c12b4253838e094a12ac1c704a913362e884cc8993174426444cf8ba2133a268c5d109a11f862e987e08fb3174c3ec47dd8ba61f72701c0071c050b660e482d885b7072416d42d783920b5a169c1c905a50b560e482d4a29707248a547db8ba61f6a3efc5d30fbd49be1d7926ea4ff1e1c93f525d875a497291dc7592475098612c8260a2d3162c8b452cb808a128a0cfc5d5033d4b262c3873f0ee94b1e2148572a58b0ff422352c389ca19fc89b52c1884e13dc23052bf88ce123295ec01902414536094857f0b8e052c923914ca57715fc95b9152a57311ac25252b79032238a95ac58f0fea1dc2959c0f501354a06290874325014ac62e884270ae54abe3bf87a3255b1cac3bb52ab9102211a482c3af02760c22453c905114d14162e78504a553079c7ff45df8b8e177a953c5cd024a0632952cd4307a94a8e44883d2a5431e2c3c48614a53f16dc3da529d9232229a94dd24702891a263498688a53316040a546898d121852495c92d0b9624ac3de486d922e21b20f1c1e30ae50e663c285cb07321d3c3de5215a42a4a5e2a3854522b94a563ab83250ef14a4e293857291df17541da88ee8a5f147c29745398a7248d420786a8a4d7173493552918846112a482c91912094a3e087853d8b0e14f2946c73f185d4a2e3a98774a5130ff422248f18ba61f8c47848118016235440851ef8b9a47ba8cfc1c7233d4a1e0928148a2a317341d29150a50b174c47851cb86322ce270dce771c12081470d48b5925a22d254fc2a7153d05360e391ca828b05342a38144a4f30e8c93c453d8a4214f291ac52124692176290885c920f242448352838eaa1dc2940c40f0a7149fe2e987e30ea61f6a93ec2a107220f5229ec73f0a7949ee44883d491371fd49024869913621a293cc1e705d149de27a916ca4eb0e1409283d11a8a46c2939d1bb112549c61cf915d8b9645728f4c5cb23d149be2ea813b02f2067a92dc46b0b710c1e2e385bf0efe496a182c3050ae20c1a8aed15d031949763af85d30fd24972936c35f07a123c61d888f0a4d706346a283d4a4d3130407040839a860f4a03bc08300ee00a2440c9231101499e28f83fd0a5921c64968870a4631d643ae8614908b0e2c4229230a4cb48441ea526386e60d52907c5a323e5476e2e7850b0b1617aa422c84506be476a44cc89b1131237e46f835f241d498649988b7921222da92fc509094949763c387daa4b71ef490485dea437172c1d3921a8bb715f427385daa4b314942dc52578a4e148409052558f121ec2929c4fd099d49463ab8774a49f1dfc8f945058a0a17aa926c0470051492e344878b0f5d488e4488897125a238442288df244606328f7d1ef024a238c0c6884f9136213a439c91910e549260a4924791b620fe48c883ea48b1d543a88614a2e724b48b952438f1a0dcc3d8520fa41e0f42920c891112e24b4470884511be06342cc85dea3cb0e348f292029a87350c4954911922e244290bc5c702d6177446b892d024a0e6c90b5219a432211291fc4c10da948f63c8878f0c2948ee292878f0e512136426920f07a548e6147906ea46f148429e5235881214e2919c4f108d6128a918c12d236148be2df85c71122235c48f83d30bc21bbc3d2522d821e0522915c5210a7148a647088dea44f041c1695161a2c2052204ec1252361026e04d800d013948963c9878706f9488e2a385dea4430a941ea521f8f060d7c3d1521d8d861b1c30a521b8d6e1efa90ac5cb2429486649688d6a2e7172c8b95217908a063290ac5df11ae24b48b9c845125645ca490c5cb124145ee2bd851f22f521de44d8876a427454c1e8921191be483e4708896a41b163c3bc520b8efe454c8f9920991ae481e496892aa40b1a643d952038b961d3c1c687bca3f3235c8a951f38b961d3c1d287bca3df15fc2ef51e98f7a479649591db925a22441e8517f8726) (q (ReplayFast.packedGroup 6 0x65405580daa8d31e1c3d9546782ae024aa32c01b003a48c2a31c17f0b715186102820b1f294b8e19b903ea07b15dc9715033a07a0cec1989032a07b435c19b903ca8bf05fc29d545d89da17aaa2dc67104a551661088f78a3cf18c48f353658c864d92a2bca6109ca2962a2ac4b328a716542ee54518fba1f7c3ae923ca89f16f42ee544d8b7a13942ee544b836229aaa24c71709821c42a23c1c5038608f2a22c047009614eaa21c6090c1e1b52a20c5fd0da950fe1d0943d819a06429dfd3bf0bbd50ee2df85bd191d4f969f288d8a87316fc2ee5437906e045aa1ac50f08c150ce0d88ab0a863076c0fd542f88e600a242ec58510b950b63348476a85713f464a533f86ae4cfc1a85429a4621f7aa13c08500f200a2a12c7830f45508e2bf85dea843194ca0fc88f10b54ece9d992d0a83b10bc06984caa837023c9fd5419a4324b3aa0bc74f060d4aae955833ca7334e6420154158d461ecaa09c65300e2504641088f2a81f130428c540d89ae502e23384b2a8131a6c3d9417b82f60b5a09cc129024a2e6209ac1390269348635c8d20a80f19fc3c187a4a80b019c22d540382de11dc2dc53c1a782064a8b0c12d22c24b42a00c7910fc14ffe8d38828a7fb099c8c7826ea7f7143c22e53f98d3609ba9fbc105027d4af600692bca7eb4fdc9fa83a7073a2eba9fbcc5527eb0e841ca83a317814fce007801f02414fc634d8268a7df04948b092a6a7db012420f53eb80d64b729f4c5970bbd4f9e3e092090bb94f9645884928e331c641b3492b925617729f1c5c122f54f860948148a7bf041c09053dd87fa14ba9edc72322954f660078254a7af093430a487790ee24da9eac42709ea11829e9c38b025a171c1e853d182e64e8247cc411023e23e29e1c36d27854ee618f8757277124ae49588d6a79f1a6425053cd8b1e116285ec31721794f2e28480faa79346ec42353c7801e0252928c31f24a122ce2bc88b2a78b02b401453c387520fba9e0d32709694efe90788d6a77b13bc26653bb87f216e29dcc7ff24194ede2dd85dca76b1b2c26453b3a432454a9d8d15b0f814ebe1ce9322a75b48f43ec53ab8cea02cc12a53a982d60e6c0c7487590ea21cc6f99151926245429d3c16b073e1e1490a4a6994d2309a1bcc7e90f0e0de43d853a58c5a199430a53a3801e47129d0c79306a94e7e8db8402a73b4e5c613534182d64d029cdc1b1154129a60d881a514d14e66452885aa72f06c454c53958d9e1b3430a53938c5e106a9c6c7d90fb61abc1bf938d09694e462198572a5d304b4974538f8f06232a9c6c8bb109e063a9c5c12d249e1d3c2aa8930a7130fec25353878c66105a9c2c46f094d4e0e91485dea7031e4c3f0537f8ada11829bec42709914dee91485e0a6f31b2c3ec53778ea21ca29bac5b509494dce2119252a6e3164c1958778a6df16ec2bb84e107fa4bd29b6c0d300514dae919846b26d3107431784a4a6cf1fd41ec536580ba07ea9b1d3370f6945962779164a3bf17e48ef536187621f829afc7eb26bb1d4c3bc535b8fc61e1c9acc7530fb14d5e1678728a6ab1d3c97953538b260cac0b153518a1e0adc22e824300924d3e31b841ea69b22dc46e534b89ae494a9a4c39702d64b429a3c6b5096a12cc2a885a103154d1633286a8a68716cc3da5341873e4a9a99fc72722954cf64918242a62713d498948c1918214c299dc4930b3e1e7a99cc13b0ebe0ed418453378b66129a99ac1ed0ec2191a999c5850e82103c91553318ebe0ed43f0532582e60dcc3c69324a5d305ac974532f80a60252996c3b326571e4c3ed52f982e61e4c97c53298fb61f641bf86af032212cc993c8b710954c963d987b10b7218b433486a8a6471adc3df53218b3e1eea98fc5a30f79483e071920722a3483c8a8531d8b0617aa98dc615263311c436284c8a62f02b48cf5309874a4c248f953158cda131423b5313884e132a941d28325421ec2988c46f09454c3e21184b0919b194446688eca61b011420c530b88da16e248cc13d12314c2649a93079be60642982c58d0ffa17aa981c58d0fee17aa980c0e311ae177a8bbd1770a594bf604792fca5ff48242ef52fd8b1e4b02462c52f0cb223642ef48b387fa14bc24688b311894bee2a78446a5f31f6425c85b8a5ef12d493087bea5eb14bc32c88d90bb9205e40b890a826b04d401452f38efe1ef2978c57f0bc54bbe319841aa5db11ac26452eb8d7212d2974c785072e4572973c46709614b9630f8e9aa5c717748bb8530a5c3190c0fd52df8cda1b5296ec811119d4b6e3af87da918323040a351a183d6468296cc67f0de545f6025917ca5af038c46b85e2a4c71e3493152d58d9649e63c387d8a4a7119c25752418092106a911c46b0995485e35b83a30f8147b624d85b8a33b1dfc90d518b90b246f406051838fd6483271fc7570eed1c76017811100e21c7440e492d884e1162491c041008a14ea48ec13d123701642b94919826e00a248bc48d095e22d445749098e7238fa29cc5210a712406311919c8b8f171c92048f58b8e488a0bac5d502e922f60e388bc91d31d3c93c48e78afe485a472c5bb231523862e8925283a318ac0e848d5838e47b2469c1c711a5101e311840691a308248c1418f8b9a063a2f1c5c70bc50b2e0e082ca858f070416342c583820b12164c1c1059109260df82488807) (ReplayFast.packedGroup 6 0x4f762c493dc8a73161429c55838882125aac0d5030f7955fe2de9422aafb4a1cabdd247284555e639587b4aaef06c455955758b46063a938c12524e155ce1af9274902f1ae4ab888170de955c635c940aaadf49cc1e9556d801a003c06d556b8b1613cc8ec51f3854e2f8a8b0c1290292458441d85a3240e47caab4c16b070a49aaab3c2d9061d559608d811f0051558e33f87a0aac343e42f490e8aabf122483f555d87ee148c2b9555b8a424fcaa01c01f0a4e500aaacd4790b124bbc9ee55579cca444410e8fbcaaab05c423980b4aaa707240e2830aa80f158c29282d9061542a61c98387173501d682490a9066e43b2039c4e509b22c12000c073000201d29c7c16b271d26064c08983005126564ca899700514f7608e9236a61317049ee4d0d8b8a501a60ac12d2611304660a8c109a13342468654678082519aa54c21b2951485e3a79216a07b16ec81e55418ba65502a83c6332a0d269e3bf920284a30fa44d340d788e6035a0e8c0ad04a106ee0dd81d0880f00e420355518e4a183430386d50e4e1f8297ac5770b764bd2aa7c5830a754a062c29280aa5b1dfc1c9921491070cf444188811be624bca96554d909a063aa17c4cf099a10bca17554b8bb6139c46e89070df155263ae8759247a48743ee425d8a420972aa3c4db084612baaa2c5212a8716e498ac0af2629245e2338916a79f05e42ea93cea927119ca4955418a460fdc2c987530ae554fe1af9406914f01b4453553d8afe15ec51c553b87ea0fe428484a2aa73161c9155537925e3e268dd879e9c37160c9154e199c32386c108821d1f1154d6281951caa671e642dc553187ea0fe4253552f8ba25492898d12f21121b8c89855198a06128a80ac6d309a13f4611981de9c3339dc80a82031fa12346a2c951911a23e1410a8e18aa5b05aca95c39f2a531ef4a93c55303190d2e1a585b8aa271d7ca89552587f2148ca91c173279f1e342dc4a2f89a64f349e78a25945e135c2708a24945f28bc26d8a22a79f0fd41fc93cea8f31624a3c55218f0e174ca8fc3f90a4605b42dc53e58b7a135c23393e5276d54761fa83f7011a164422d551b89fa0fe41fb93b4aa3351647198f9b04063faa9e6c3f507ee4f32a8bc5870a7554562c9852307ee1d5ca89c1330ae5544609d830caa1f28541fe8a18aa1b28dc51683fd147d229e26e9291114e1be2a85c0d108e6132aa84c7eb26b124b6a4886a50cce1f6227ac4f51259541e29b841ca6bb1cfc92147a78b1a1fb49ae47a18f42165c3d35505a4120e62a81c5970b4647baa80c00d001e03926d7c28f1b5d53fe07f8458a9fb07240e38358a9cf015c0494d359a6a539aa7dd41f0ca153e62e383d4a9ef03b407054eb85e20efa4d5c03729d5269e2e785d502ba03cc0dc40779356269c03b54f582d64a9aa79d4af29e321648de82e2a9df01c46b9c82110b1351e2e985cf0e12200269acd351a8e08546b94d35842e34d2a41c4670efe520aa76c037014253aea6c81d2a9d300e417154e79ade34e410e8d92a9930e1456c4cd38baa532466983a7073a2eda669c5d30baa2f341cd8cd29a6b088c69a54e58c8607d2a71c367016e53868de888c9b0701740f94d7d8cba1a126bcc05703ed35ae02b81f2984330846bc8d6b042e35f26bcc20b03fe35ca610cd6f1b2608146bc4c158ba2174c60a4c118ba2174c61086c11821305635c8c1497f3013c038406f809e01ba5bfcb7f17160e845fc4b7f874e0e8c5bf4d5ba9c2356c14b8d82a9c30a341458d68a9bf469ca5752e98e9e4ba26bdc4350a253576a6f8d7b050235726bdcd7b1b0d537e6b48daf04fe3662a6ec86b06c1536e2df93a6982b1adc60a54d9901a2162a6bc57d277d53562dd93a6a95b0ef41844d5d852e0a4c6ae94ad1af135ee141827d1ac252b46bd54d3845a534602b94cf8c8607daa66c71f0589532e2e985d5077953262e985d5298f0e441c783831781531602881e8a98717442e986d6a9831b9c31d865297ff0e4c5ff54bf8dba5242a5ec6910c2952de33894b6a97702b436c53b78aee4edaa5cd219032152de32186daa96b2a3426b8a8aa96717442e986dd0dad52c632191f0a95f00dc0e654ad8ba21754a55c0ad00ba0392173c5930ef10b96173855305c952a610b821d1c51529e2c78593013152967198e770dc639d2a51c039080646dc05c54a180623a6aa4fc06300ba132aa4ec66b04b620b28d4c625293646a434254218c76187ca10949aa47f199432186fd247d526e01b8e9aa93346e420d85f1808a090a2f6c5ed0be21a12a4bc071114a208aa4ac6c10f7d524e21184db0961344e35c84df096534366868d0b09b6344a684c4e509be139c6844d0d89ae138468654918cca1a92a47c0eb0a3952362c3873f2455522e364842d0991104e23584ef0d2a104c25040d781ae45d2a44c62d0ee1521e2be84db0bb950e62be9438a90b15f42f146878c321a1a9d7c785275d520e26f86b529021eec2a2854f0bba4d342575481926624d445b9229095e150c2ee547f8afa139c495547d84de094aa3dc66b0c62097c3545479823a14eaa3bc25704cd51d6a3a8fa71f0a08347025475a8ea080410c8e18a8eb391c1018ff0a8e7241c46e54718c5e18cc3db5459a8b2085c10582231be95166a2c821d040a383aa2cd4591bf151be36585150e2d51b608382daa8d7)))) (q (q (ReplayFast.packedGroup 6 0x496a20ac4150a755c3e0d68a4ead2f11ac2759696ae1b1adc14e570b8cd609549f99658ae1343b43ce9136ae0f29949d38a52ae0b1a8c94f8186ae0716d425357018d46061c9c4c10f27124bd2b7fc56d00c95bf644e88ecadf71e7c33f8aaaadf3154425a56f78d4209bc31b84a6adeb4b2c0c356f3a43259e2b78c39b23dd5bbe23584eb26f95ba623586a30f661edc25284eb2dd1514e42580e3116e235ca2984b0addb1744a459258add716cc25285012dd316dc2d996cd030d59363ec87db0d5e0dfca2a818f0b3216842ee934d0965104e209964ca63313bc235948b0ba2109c98c92590d2a102c8b252598c2a05dc92c56e78b321772b72c75f075a1f7ab71c8d7259d515642580e3116e235ca2a53b589fa4ed2b10d62109455b864e889d322f15b7e7358fc70406403ab6ec42d0ae556e62de95b8adb748ec90e52058f0e1f949025549aa921f6ab6cc86911c55b5e317841eadab05cca7e56d38062189474d56d187fa2dc29b0c75f26c15b3ea6a8c9ead9b129ca83c0492a0d5b2e0f58064ad93225c9149484ad83139cb6056c791ea0f4ab62c4e70bc55b0e9b78ca2ad83235ca4256bfa7de4a1c2cc957a97ff0e145ff56bd8a764bbc91b56bb8846521446b88b526955ae69c18896a35b011c8d6536b89e24daab5bc0c32c215ad6096838b03215ace0e481c5061d5ac620092dcad5f51cc37b4cd7870a0e4c66b56ad8392071c1a856ab808e56c2b54c40924655a9e1c79220ad4b1a74159826ead47108c26a8446ad4318bc316922aad3f4af4072569989ba108c0669698a44713c4911540b89ae0334a05569d872e47ba965c5b5259645e2b4dc5b524bd5a661cd86b927814bae21192eaad2f1024251487d80be21f28f7c5bf23dd55f62df957ca6d34da4251490d854a2c5a2fcc5f9121911fe23f88c8a3e711ac27884a4953f2a7c8f98a92ad2b18ac0e95693853e0f4a426c05d01b50636426818ca6e713549b95691871e0334152954cad1f1024a3c568d8ac216e2b45c4090b0a17d403d845aabbb102442e93112bb95a262e1921ead0f0d7c3c1956f0f455a169089678ad070a94559568182e616e2b3fc4231559577647c95dd2ac959f62cc9156acf71a7425256798b7e177a935c38f054a49aab3bc4bd0ae559d61c9830688ff11fc3d25673824a062ab38c5c50f4a167c246566f854e0f5a973c4d725cd59b61c2838b188559ae1af8aa4aca359442dc56698e060afa664c3fd1991599e08e8186a7ab02449ea56658ec24b1ab31c75f07624e02b30c62f082d597e099832102c559760668c94acb70decb0652738f0e1f941db87da879f49cc1e7565982e60dcc0c356578b8a487ab2ac1ab1561459e1b99166aca7138c944458b8b1613cc2f556518f26562c1ab964f8cea11dab26c1770b71592e0d98a4eac930dbc0c3564781c650f2b22c671232a09542909643a7e6061ab20c1b3155158fe2c19236ac7b06cc556563b83662aca2fac3f70be94cee45891bb267558e6125826aac6f18bc22c5635830a48dab19c6ad103958c60d98ab49f130e3c15283d524d6224c2d18f88ac5f19ec96e562d8fe21b2c27c88790bd558ae90e87f10fb158a63af87d8ac4f232442356258fe2476a8cad1951179306e15082a51835588e033850f01f5582eb0580288ebb1d743f056218b6a061ab0fd14b06b1587604780faac37043c0c356198b0a4b02b0bc1eb0ec210c43235615856609aab09c7430d3e1ed2b08c4f722d9583e1528ca4ac1b1e1c3f29408aae313640669570ac1724640f5807901a610bc032419389b203340c993272ae1582636c95df2c0f05c42dc56058b6e061aaeec9192bb9580e2d684d0ac0307ec216864309a157fe3218240aba317ecae855338c26183c1fc9532a02b18241fb860f07f24052afecc9d07fa31faafdc3fd19a957e6099830cabef096c35555f580a6036aaf9d2070f814d3e025934e8be310648dc85f0abe31bf43ec45a58aaa1692af7c04723fd0d060df81c1068157b608382d8abd71d843ad9158abd31b9c86355e7a5d2313aaf2c1f303ea01840ed55e38b0648dc977954eabc30f7493f55df8166095aaeec42b04b9125e6088dc483e3072416681f0892312442ca84968fd31fa4a3455dbabaa18bc2dc87970d4957660838308abaf05cc3c98356abab18bc33486a4aba719ac35255d18c0a1a92ae7c66b04ad57360238120ab971e7489f55c98c1a095a865c05301253ea68658fa9043a39228fbd1f706c1571e13186aa826f0c14186813705b1418683090cb0dce433aae2c23b2b0e090aae1c1b52865570617f82fd0ae556fe3af87deab7b15642dc55bb8bfe1834352538f8b9a4e3aadcc46709ae1b04a4087c0ab6f135ca275351811e4d428e4c631239145861d29160a6db03449b655b584960d5aad9c1ed048156c631a91feab5f0e9c1cd8ce8ab5b13f4266515190924542ad5c5d1084e09728b5c39b21b50eae1d5916aa6f3138455447f38fe64de2ad4c173030d569e15883eeab4b1a043cf55a38d1a1852a37d46f0e21568656c959f873653d2acec3ab2655566e3bf892aab0716f42709582ab3318bc9f65597884e542aacac22d2b27015c04b517789c20ff48bb85dcab23133426884270a39563e316958da9225004352558b8ba61e4c8ca8356ab131474264558780ae07eaac2c4e115e5) (ReplayFast.packedGroup 6 0xc4418c835d030e5ab41ab82452c8a092c14c829d03ca03141b2830d1112223448c91a7237a00ac02381cd01723a62926c79318a6270492f87e31896490c9ac86cd0d9e385a911ccab11e231425f6c1732e2e15fc09285d30f264eecb3c88d711b6238c0718865107e2264a85925f2de61d7c1d893610d5e0e3c15296a703220f4c188831901860d740c396ad27a20d5c0878107048a591412581470532019c0f2924d061a2fb42b79222ade7312c1c784f108d606442dc80c30ac2132a92fc57f024a497aa85c79313e631441c793610322033464b941d89e211ac36686cf2783174c3c993bb094a128c3179258a5fb48140c485d70bfe0f0c0dc81732e460e3c97e8b5312c2257c5a88b4f0f1a59649a38b490ba213c4919846b283a01242dc85610a4e542a9a3c6b7019a137c9e08933126a22dc6f99346a7831efc3e085a30aa6153c9e052fd871e05cc092857f2a065dac2e389352ee232b465796f32d4e1e34b2c8c9b06321744919846b25fa2fdabb8c7bf0d5e486c65593070f1a325c2e8968d89e211acb46567d8e9e0e4c35a84df0f8224d49148df32cfa1782b91d2050312175c2ff83c3037216fc1c7972316a62d3cb49919d169224d491491530bb62d2cb4b8b44ae470e3c2df81250afe508c46b80e3240e5c8ca8181910186486cb798c9b09e211ac2658c37094a133421686910da55c8e2df942311ae481c0718125195a0e4c3bf87bf2d2606443578c9701865c8ab8bd3d32e2e5dc2bbac31307a95dc62bf831507165afa92fc38f2de548160c485d70bfe0f0c0dc953b02e6497c3c997772a1248145a897750b765dc2902c37324095dd636385d313f232842c39774aeef0e3c3c985d32a7605cc2df977112be54243f586c70d964a145a48b3f019a04b40c880e311ae454cb3c8b4b0aea5dd64849768aee30e3c2848173024a508cb2388d701c6064406187eb250a5dc40879649030e0d74bb9d3d318455dc62bf8125250e051c18c831500ce2f9415b80faaed31fac3a98770ae7f1fac942543d819a5cfa92fd25f0f1a0dcc44d525f8bfe06242eb83c3037254ec2848173287a2d4c4af8b51071e5a4c92f8b48ad271dfca4a9307126a151cabed2292cf150f6a9d850902e60494a1e8caf13f20e4ca81930724be3262983d307292950f62bf81252a7614240b9967911ae038ca1e89fd071e06440668c9b24bf48cc23597552dda18bc92f543d8afe59e4471889911b620fc46c91bb11ae481c07185bf024a14241c98191018655f41ae943d030d55f61c996932ed150f6087957d028e0c6403380fb056e50f2bb7c1872ec20d74395917eaed314241c9877f0f7e1e9435786790e254f4e2bf831527a54c1e49a80cd260d5d963bf87beac8f20ec41f80e311b65da2a1ec191018603ec1598be289634d34258536b885a132a18bc31711d117fe0b996470ba61e4cbb281b1168604942bf9771021e0614a1e8c730bfe0dfc1d896bf188a0c5c5f496f318da48cc23592fda5fa01242dc852126d55bce26f80cd0d7251540c845ff968604942bf943d18e65dc4087875313a205cc3c985d3277649fc9c093d106ae31d43578107048a591433896792afa092c46b88db11ba0c44432883f120e051c03385ff229649345f482a3044a083403686f7053631a426f80c322de31b2926d1a1249a5dba2ffc7930ba64eec2ff86072aa211ac92c543da40a50f4b798c74aee35924613543d8ea61e4c3f5950926561b2c1bf943d18d930060668c00aedf0aac1215765ac8e175c0c4914f0371591eb23878d06e65d940d88b4318ee226c639976d874e1adca8187bf126a5dae9148df32ed3508c2cc92a6aecf15fc09283a50e9e4efca81859922b95d96b23878d06e606242eb81b90ff21ecc351939caec71d3c8ae5647ac8e06c463a8b4318ee16fc3bf81252846235c0719207074e46740c887bf292a31cc06186af277a31b2957c58f255d5d862c39236aebf15fcabe5647ac8e293c55a8ab7156615fcb3c88d7240e46729bdd37b12695d360358113028d233e396872f119d591e0c485d703720dac0b9974d07525ab45278ab5156e04942bf87ff063e59e4bae88d7155a0e9cb23575d8ba211ac277948b2eaa5d4c92c869507b218cc250574d949e2ad455b974d15455d6e2f185e10afe16fc5a85759a40e038cbac943f825a50fabaccac715921dfcbabc3a729295d563cb86c52e955d4e00e802307ee036c2655751824a0642ba7c57f2cf15d362df857f277d5d2e2e8846b09de5a36b4692ecae931cb439792dcae8f16ec6445745821e5962ba1c0c70d7e4b72acbc4f72b2d5d060d58ab4ae7f0e3c0c8573d873632c2b9dc46f01695ce634e84a5095211b4aef826d04d60ab48f0550baa1600a2b9bc6a304d94eee29193baae6b03345b757338b7e1e92b98d3a715495cbe0d58ab6abe757cc46b56e986f65ba2b96c10f2c915ca6b948adaae57190436a565f894e12a4235851aabe31c1caf8407d80fa597ab94c4e715c95c9e2df89bcae4b06ac553572389e25c8623584ccae3f1a8c3da53438952129429b9342ac9305ccb24571d8f065c062df96791ce21e92abcc6a306f65c0481e85b32af15c6e2dd852cae3311acb4684d0ad371a74b4d5717821e5c561ae8186ae27033452d571181864ef623593bc882714842e8846b09de522c209525b8ba2)) (q (ReplayFast.packedGroup 6 0xb430c848929af110420154b9868e1b62a3fc2fb26c9472612f91c8a8ab08a40f942d385a60b5400c860703f54dee9bd9216a4db0e0493654058ea61fac9b853bd80ae08b40fb538b8ff6569a9c4c13d06114d860b58385031d1bee1c986faa63304cc3ab9318a6af1a8c1bd87b4a68f0edc93f5319864a554a94bc16b0f0a4a5c2f146fba40e038c37d53158322063c2a396e6a627212ca2a88b70a8612d2984c5bf0bc14be602d93f6a5af4b5ca7a52518b6a4c52905c5772e3545ce3ad9356a2cb1274aea51098af24c2233ac6752bbd3c462e892f89c7316fca964077811601da480c5cb271523062bd88c0837f06fc4804b0f8b8a54fa586c42d09a12c2e20488f910ba1614988810f023617d4a02814695c31e7471c4aa18b0e2a82560c7230e892a863fc873f24a1062e0b5920701c61e14a95402b8056062c788818b005606ac0d6841306e61e3444d817315422b8455785bb22a6235c55b920701c617441c995270d5e5c6456080c32aea1532570cae915ca2b84581d153074e2c3a550c18b005606ac0d6841306e61e3444d9109161a2a845858b03071e454c587c6b72c892a8601581ab03160dcc3c681ad1136104c8848b0d09be2c3c8a9916511ae2a848b7c3930d6a549a587cb0f071e4d1a586cb19160e2c341c991530d8259128b2c1732c92043cabc510988260dcc3c6889b15d22b945708adf0d6a454c46b83a72a4d3c463a987e305ce0564b2c4ceda212441c36f91049873190c47b4abb825a5d8a2ffc0ad1099104e08e853c831700acba08413005606ac3a981730ba61e4c9dd818b02660ec49b083252d6634fc18682cf0c8617fc235925b0d9a4e549e084d318722aec54c4c398a422aba2ffc4130f26062c9b0802b035617fc3a983b102660c941868173259a0d5c562c36f1531253e26f8aac831733b42df8413005606ac2ff87530f2605cc0c5846b24b614845628c390d9a1b3c1c78f110f9e45942f0915309a6253c9e051658ea6164c47188992d4e0c443bc4f11835a06ac06293d106de0af41528d84987316fc0b98c39025a2a8a562c02b035617fc559418b8b7e062c2df8ac507163c420c5c18b0bc2454c2ed84df16065a3c576418b91ae2a8c096818b15593c465838ac5025a03340c880e311ae454ca438b0d2d1e2bca61cc7930ba64e041bf8ac1a4b61584b8c92ed0186134ca5c85e09577592435093889213108425b45ff82e6104c3c985d3277600ac0d585ff0ea61fac9ac9371250a1f6c363837f12122a8c0968aaf150215dc18982a129f124269ee8941121117fe2098793005606b40d581890ea61fac9ac9371250a1b1c36581f501c22aec56f8a87019a079c7884413805606ac0d684130bfe5cbc01545ff8bfe2ad42eb8801252a05cc61c839322ca2b049058aa295831dfc2df8ac1161a2c0c3a78c1528fe030c8b78aeea2cb0474bb74c3998722aec9058ae0987316fcb4797290bc2235c9078c44942f483c92645ff8bae200414c929515ce2c5cb3e8ac6882700acba0802b0bfe104c94a45ff805606ac55b8413005606b40d5817303120a64a6b8a1718720dbcb2483bf2de605642ff4c3987261dfc61c9153262530e61c9877f11ae038c903920f0f7e1534357819101864ef461c4413805606ac2098ab499e70e4c8b946fb831e06442d1854c882700ac0d586fb2d1a104c19287570266554c2c9817303122c2c23584ef2eaa5d4cb7686950eee18cc8b2441399da00ac37d968d0356104c1c9877f19e615dc8a9967511ae154c071920703221efc06186af277a2ab2679c3930efe33cc989d6790a8e15142be87bd126a37cc581819108d64c4a679c3930efe235c07192070a9a1efc58181910d5e5c42676c02b035a5c92209c3250eae04ccaa9817328f204741fa9649082630b414c8c368df700ac0d681ab02e61bec3be85b329ae5a346768ab70b7e33cc90593bf182a15f4989c0c316064c4c5774cf387262b042bb91532cea235c2a980e3240e06443df80c30d5e4ef4b794ced95d2285e2df8cf31576482c50b8a19263233b2b46c02b03560a6455b54d782e60474553976f156d1bee01581ab2d1a1beca6b8b0b2de72c0c9058abea9af0a6458796f322a51bee0b9846b09de5d2c37d84a499e7535c67956f3aeb2235ab49c3a7074232faa6bd20b196d33b665c94d719d95a360b9852124b600ac08e81ad03565a4c9ee872b2d1e16fcb79966706ba5a348bf948719095bce14c8c76ad2731b4bb78c9aad1b23648dd85bf137a2adab26c0cd2c99492692485e2ac8b235ca93c0e3240e1efc3e085a32a4d587e31a8744a7d30e4c44888970b8e481c91493e90a99542e1918776a83b1934aa552fd84d64804133525f8eaa1de2926c8d70bc1481608395cc9d331e343fc94149a271fe49ae4beda48e051a446c62d0e89062e45a80e3019a062c2d08d1283e30b3c0f848898efe1e92433c78d113517feb56975c85330e9cb4940c58a4e149416b402ba40a06242eb85ff078606e40b992fd0f2600ac5a7838f018a0dccb2c88f10fc64d7492187b30e6e1a8cb85961e818b1e4c2e98299018a5a345a440c58d72031214cc95f0d5e0314a0e8b48818b137c066975b11ae038c45a96f9032100ae0b985d30f264eec1978479024a15fcb8b8bed244649343af83b126c21abc1c782a52ed6171c1ea83d310ce) (q (ReplayFast.packedGroup 6 0x161c94158618afe505ac2fcfff29ca43eac2ec3152441616e35a97ca81070a9404158598fea60ba499c933116e4dcabdac0c32f69247639f87b0812724744918092b0af080482f585583662a62c29c7570646613ac28c75b059e0c228fcd82323f121d609688752d1949ee1c6920f062a49eac27c58d0ffa1de2951c18b2545020e04187beab7f0ed4adf584d838a070c11d53918336038298dc56d0ea24c6a8fdd1fb27212a6e54e84e11535612e3ab8572b0931d543a88717274a1c5218bc129062d611e16c8308a6cf1cfc9b3538d832613642a8938ca9af00cca6b5845803a009c09f955cb087161c3bc58419fe2085c7f0583f8ea60b9a94cc06d25313f8e7f18f1b050e4082c1ed1d5033d60ee2e994e52bca60e62d79358b06f085c7bf53ef82d64fbac1ac2f129c960ce0208120b063012420c582f8b0e1cfc3b85283a91a1cfca389282b05b4db4a175247a48e4f822f9c6650dfe1aa2055c19d01565c5c070453f807a14fa081c1030be507a6028863d042207a20aac05502aa024a7e8c0431fa160ae0229392b05315b43b85827805a120ca6b51e78462479ac12c48315d55bf6b7e8656af4f1a6cbd358238726549a8aece6f088244722a5d559083115262a5854922b9608649788470f0a15348d8581f8b1e60763ab83230ef15026ab2853c8ff71fec1bb9408b03704d42b958198726062c1af92a2b02f05ac1af818cb02b1d4c3f18778b02704742c48162a5ef1b0497b58118f0a1efabdec59f2f7922ee2dd85bf194121a643488baad935b241ea568586be5a141e9580f8eae0c2ac06c6a32f4d602e290853d0e7e52343d7804902324e4a093c04f024e051ac04c7ed300f1d4c9955261a4c2494ac02c6af0f7d600e1d3818eb0030dfc1e955b9872256e2337c66f08ed5ffe2a39678affb05ac8f757fb8bf61d143b852b18b1e4ac2bdfc5bd09ae5efa9b1c6a326c55fe62c78460afef130436b57f58392071418254d78c3a535abf9c1790f260ecc1ab41cb83963e0c10896de8397072c10e96de9bcf379c7a84f5d9eba3d342208deca08339fc8a184412255379e6f384411e91389682084411c495fc62208fbe9c0300cc700475d83ea53943ae57b98d6e5ee4b5357ef8d361fd4bd3529ba1f640e41448ffe8e4f0d7cbd840c5818a452c39385b8a46b4a6c2ef451b8a3248d428d57ed8fe20dfc9958baeafd71f242dc554d82d65532bf4cbab06be2e6abf3cb9f07fa2e92bf2c52505b15f8e24686df08895f8637187a0953f2a7c61357df815e037ab36c02303ae48f25d7d66d07120e0c5d757dda0ee41ec36f9078afb71104a5155138ba6544aa30d4611fc95f6631494a0ae5715cc336972aafaf04cc09883b6a32b05cc1a69194afab161c20e57d3afa6455487386df21d15f4e87590f10dd643d2ae5d0b51f6608047ff54f7ab9645128e3c029102656d218ec19b29ed0b1e18e91c7058d5f46b7e8654a98b05840a98572900b00c4a6288051d3520d641a95e4af9f1894a4d57cdaf9a3f243118fbeaf9b18ac312911aaf9722d490392530a9e1eeabe4c57f060d5f1e27285e0af8b17ec3a28776aafb55f449357c38ea2452abe0ce71289d220e3c2816b073e220ab78c16b2de14e2e1bb938aa6471dfc99157bf8d82119ca409494ad735ae41e953838a8a4e0a2fcc5f90e615ef62a784b6af770c6493a57b9aa4e2242bdbd30b0c295ed62769720af67018c0fb526d8b7e15fcb5c926caf630a941c183d2af5f0cac42157ada6921e0c1af80e3245d4fa644893e911ea481c98fc545263d5eae2be84e70df2242c91496c4a3cb0c548f25297a52e062c46b414f829e041409057a99b0a1f3c6cd57a78f1a0dc43d957a58726549c95157a38d2a1852bd0c9232bc52bbe3a987de951f1f3c36b4a5d94ba2a3c0368aeea3eb14ac8fa853e906b0bdc41a579f82661644b32579d8cc20922bcdcc672152315abccc00d23fd5e5e34e84a8af2b005c0078092af271b846be54378c4e074c295943710ad0b1e38f82c69ae700cc6b980708be70b7c2f957918b6e067a936c31524d94f8618a93e0af1f0334bc6c12d03215a2e28188f910ba1024988811b2d165592bc5c16d033d04560818114af13396c22090e4af0f10a422f57858b1e163428e57838032007c06f57818dce1bb48a3577f891246a26b9cd73037517ce8f18101298a17cc163500983ce4022bbed77d21321b94848577d8dd21b9c899577ba6f22aaab3dc72305a913be23584ef2cf55de63c387e511dd5dde0279771805a01c2bb7c6190c7a110c3758652aec708dcbaec15d01255d6e0568256aeb31e4c2e996508897151c2a8844aaa3f1754a8f44b3916a481c259575387261dfc3df915b254d5ca63aa8e1707b15c8e36587872a115c6e84890c904263f32b8cc58d0bd55c5e26484cd085e036a3bac5930ee95c46a8b8744ae1700d405b56f9842e526ab79c0a101755b9e02b822b01315ace7c88fa704163dea9c8c1db27211f9e3c387e70f615a363a782e8acfb1e341b987b2aceb58143d956459206242c45a92290bc2178c2ca8543095d577e3c387aeabab1484ad3c5250e8948861c49220a6431d7c3f044b3896a12cc2a79320aaf30b34176802903aa08f2abad2850ebe095c33987d8aa7f06440c785510aa616842d184b724c21f0aa96c7930fb151561789454aa57) (ReplayFast.packedGroup 6 0x26044c9898b13c628944cc86b9141128964c984d72906544a504c93d13c6262c2e9875309ae0fd41fb96bb1312163cc22808d08bd24f630786091326278c4c58131130a28244c386d509ae598c4cc94830d6a24f49db88d7116a4d2c2a795b89413183c304899313c6135c0988985063e0ea48a786d11332520c35a899706da1fe4a4383ee92e32514a2f813113c628fc5128971259e28244c294810d822662504c9e30262517c4a28a3f144a25c49b98a08a817088410d8df8a6e7520451f9533146e28b49b99484941328fc5058a090afa56dc9b9c8d7116a0334a4952cf947e54ec9b9940b0afa5aeca9992cea81728fca40953314594dce51f937292e328fc512813113c61abca9d897126e7262cb5d898892e328fc4b88a230afa28944f1860f0c124b3c3dc86daa59f28dc3a987930fd659324e2d4853046235a4b8ca3f144a278c3578a3f138a0fd4a4694790b7a25c446b88b526e627624b8d2cf261225c24e2c6dd281622d446b95b7276e15f44e2540b8d5e502aa9dca0b141225a62be9373116a25a2a40c7530fd654b23ddc5bd08ce5204be587bb11ae15142ee55358b1e117aa99c0cd0d820e9c989953ea90716f4a41545fa8be2512a8fc31107b1517ea2f81311399517e0d1945f2a3d54c60669802aa3f278c1fa83f9036254eca988679094600ac2698999130e264c35a951dac8a546615286f4aa271d3c4c38993127a0e3435a95f3276d4cb63a987eb2659521e07c9138a8bf1e4c2e99884a8a71b041d18f44a79b068c55752738bae06e28f2c381311545de26f93b711b64a7446c88b10b7615f4211846707fa5f8cb5d4a4582765e2a51ec5092f2d28c60b59698945f0ed4477813b2f2127ee2c783270ef1279e2bb9176938b28ec51f8a26826304c44a2498d8846136ca29496f87ea0fe4a8c496991ae56da4b0c5c50b82279a4aac3f90a46060c2dc4131826206c44e9493d87ea00540138023003a2634a4689948a93087c1068fee826315244b081af02611e663f687fd148d04c609889ee83c315e42aa4131826207844bf45c9870e624a0f0c9e302621e640f0859307860cbc1fa852307ee17244ff87532a82544c09191b11096038c45b88d722a624f44e285e1291a49ccc4b493d87ea16542de9479147a2abc518935b2a6a1abcaa38a268b930e144f181310f32078494b93a709be24f42dd85c883c31e0c2df81e112fe0e140b5921513fd0786aa0812312fe16fc1af8783070a05ac8d8884701c622048dd88d7245e0cf419f87a5243e454c2f0871f0cc2188426b873103c21a123ccc1310a92278c4ad87990b7e2554a43896f0bc125560b5838511ae038c066818e8f331524098895b070a278c1fa897112aa523494b896912e615dc3a987e30f0e5932098c5490f3204c44b0496f92ca134c9e64799865e183c309951f065e183c309896f0f3127164f194871456178426984df127a547458b496f8a92278c1fa948d034225cc4b48785070e2554c4a93b692ab278c26f893d12dd04c60989540927b278c26d84d3145e4f3451545c987ea28eca468a448a17142c9e64549938a278c4fd953d13fe0e1c1af878323ca55742a485c9024a4c1a2e4c783070e26442bf98952cf1152629189fb0f360cbc4e285cf13c654cc0b2953d13fe1e0c2e4895508ce17142a481b3127915261c398210a9223224aac52313f61e6c19789c50b9e278ca9981650b1a54f44ff83f512aa61d4a2f898cb0eb55ccba983190d6a27dcc2985051345557600a802700460074aae89810e8e49c24aac5c312aa262cab99881063228d4c2989a292ab06cc4aa85058b1a1ff428249558b8624f4c408954aa7b184c4e2832f0c1e27eca8fc79b0f3128fe28793cc93f72714197860f0c2627ec51f89970f331e64a8f4a3f93f625fc51f83870f0a278ca9e8937292954f64f183f5291a28fc1c3878530ea6244a9e8a27312a454aa9ec3f5291a278c0d3953d070e1e1426d85e3312b235c9039494b123069c4f758758d060fd4a4681a72a7a163cc3a89ef07ea52341c3878513c66244c4a89352452454c2f1989789be28eac4ac39931263142c48c58f07ea0fdc3fa8a2f0bc6117c46b8067240e1ef42a6874702960c449064a3f938a27fa4fdc9e3138a0e1404e80e3109e235c49b89fb311a6244c498a4322a628fac49c7850d6a1efac48c09d01c6235c4fd988d2a7a27bc8a985e3147a28bc51d49fb87ea52344fd49e787ea2904a468a38938b279c4e2838502d647bcc47c9ef311b06cc4a249c5938a25faaaec141002a009c011801d027e5574c46898124da2642c46c35f070a05ac93a91ef062a2812c45c16b2765279e1fa860f0c1227ec9ad948d0daa622c4f789e7138a454c46b80e3013a25fac45d65b30a961f61da927eaa431fac1ec49c5aa4227141da8023003a04ecc3e5521834e622ca9089faacdf0c64b37588ba4da27bac44c793310f173cc42c1732775620e3ab955cb1030d7c0c5981902d6247cba986e3111161fe1fe879d091961f60d180df2f1561ee1c69416b0f3173ca92555d8b9e1634aae58778746505ac3ac7570baa04ecaae58738b5e16a42b94cfb8d7233eaad1c6972b4561c630d84410a7d61be2c687ed0ee161b631a8ac0b0d7066cafa586984b23f42c33c2352b6161969149308a5074a0c1fa948cb0c759e42a292f2a507))))) (q (q (q (ReplayFast.packedGroup 6 0x1e34261819b07c203b40dc81332ada152caac80210ba20afc3ab851d0642164c3bb85730f5a2bec2c48db31aa212146da458995e20ff455744bf9b6611046dd41818042066c07680db27d255b41f0831d077a457c3e787c90b1206040dc8133097e1f9415e82bf0a3a0dec19087d32aa60c2c8d987b504c6510c11f44bf83360f841de8589030203b425f8b128b1300843e487cf033603b4ab6831d0ba20f8429095590372578c0bf93a302b112fe0cd83e101da0a7c1bf80c3097e0606010819b07c20ef43e780ed27d255b418e85e9035e06040909373030e16d4b8b4181804217a40cd83e1077a1f243e7831d03024e842c447d381da0174426946b015e162626184c8897f29e45718ad306be55320acc5210b71036e00e802301b5008618e8159097e066c07692692ada0f842c487d30fb254b42d785b7076e54bc27c81af09e6179445c8879057a0afca9d830301b6025499a823f004259b23e9c589063a056425d819b0ba20f842b1915f0fa65a02933c57924cd16260cd83e1077a05cc1df831d02b212ec25f80ed0ba2520c29085b9068a16240dc85832a764b543bc553b85e60bd4c394589826604742c4987305ea50daa99c6fb11ad520e0cd83e1077e0c740ac80ed290613e4a97d2950371520e0cd83e1077a03b415e94832c92066c07693e92ada0482a89c3e101da0af40cd826d0bfe544aa92d37d23b211ccafa4159833603b41f081592a4a4b54b8c952d03724a541db552582b20f8418e80ed03361b2c3eb82bf2e324dc40dc551b8b2202448ec551387c203b415f82bd04da3fb411f550d8ada1f5c26451938c5a09b20acc0ed03360f841de83bf02b2520c0dc931d0bd6157c2ae817327d255b40909493232621341858343030d524eab68349068a0c2c9b9884c89031204771911f090a44a2a43c43d3049520e0cd83e1252a0efa261c5d10ac2130c2dc545f8ba25704a29c5ad0991510e029815723891206240913709063bc2240c48109123baaa1bd56d02c64dccafa5435868a4dca0acc19b07c20efc1de80ed2e3206e419081592c920ae2761c0ad01b53afe1ea8d430f7d3af675f8ebd1d85501e1db962907793af62408ebca7d3006400f80daa74721e423980daa743066c1f0915f077a03b418e85d10b5a16d423984c3098a036c02d88790ae6164c0dc4a25944a16e2062c17f0ba2031243cc05b00be21e445c48a18da623dc45053998b62061a45cc5d10ae61f3445c84bb0bd54dce00b8021004647129a5c5b923a21e343c383bca647490c07f9658a60f10d49c9515fa2be0eda96ac7570ea60efa1a5c34d06954b3e17d82d2a52f0a94588528382f24e82929c3932f7149469c38770a49b4e549ad521189f24c128fac4411cd94606a978130880b110420247198e32074a8b9c705281d40661c993e8807700eca1b5015870a4a5a4cbc03f132d01be016806e9fdb02b4c354fab8fea4a0a7c2c5832f413dee079976292df25bcb4549e78b7a279a512c527144928460118a109ef30864bec49618b7a25827a2c75330dd38060338e008a7f189c29f4f2f80865b9a3f2c7e525a93cae80a81309e4b16b49284f1d8086619a059c0b32c9d3c5ea8d81309e1f1aecba14e998ce2582240bc4d9102d0db61b68e989e1715ecba64b078afe5afa523c17d2b1528962b29406916717044594a1180424e8a0dfc661037d282e2be96c4941315fc9434a0386f65c124ffc08f286927be2fd86070eaa278ec218744936305ac2df835f2d8d267e3ca9172932f18ac9cc81ba9327264c9ff97ce932700dc24280ba93033e9c1088f7a92e3189c8fa495992e22564b598207041e3e6a4b8c9713082084c10d8fea92e33dec7bc82211f0925660ff820530ad255e72682031f55252626b8b06928f251c80c82831e1d251e13e827b1ec124f67f6909b052a3c92219c43508651e661c893228db7198c3df418f819a0e3c0c746b5874e4c1a285d133226e1b7c89c42db8d820e443e04131826224f44bf41318262274c0da86b482631ad409882db0366252216dc6db0d6a0b6c4f1850b0dba251c4ff450b8b9e54541fa8015003a1e649428973148e14142859853146e28b44d8809909aa01b44ac8511263a543473346db87261ad416d9883024604c44f186db129261e44ab877f260d1b6e0d986b485b71ad416d86da928f1ad430786090ea61fb436a952c8db706cc4a342db803a18240fd8023127a03941c583c30d6a16342e7813113c6183c3098027019a25c416d83b704ae3cac7858f1705be079c1448f2f133e3d1419586db0ea661124b8c9e3019a0e2c1e186b53112007430481fb004624f407286b513c6183c36d83bf28a63d1478586b904fa0a240f39887148e3c7478b89b1055a460235ac6b513dd24f635a98908da315fcc2e921128991ad64a281a30d6912ce259924c8bbb135c2de85450a9e17749a692528d6b2514a2f89710d6a1b444f18a3509be04c450586b92a66510c51b80cd0ea6598c9c08a0306fe2602368d45f128a25c4368893c93034c4cbc7493d927a278c26b85bd0d6a04c4508914f143e178446b80e32886598c06696b518a124f64f184d70d6a1b44a998a468da3278c26b85bd0d6a178446b88b52ae11ad609889e30c1e18244c58985132624f48a786d11332520c35a89970ff23714a92493d804e005400e8023127a) (ReplayFast.packedGroup 6 0x17e2952d203062a4a92b77c2051c215b9e13782672d42574ab72c0b306954cf6a22933cad9b0be417b91faad8f0e9c06692f6ad8b0e7cc4944c380be15842dc84c32fbd5afe0e3826713695aee2709484ad67396cb4ecfb3043a43cab4cc31306322cfab4bc4851d7948d62bf9234a77704c42e893ba8d271a4c34c948d248a012495a9392a827014431e9412a06f40dc1418f14ad171e341ac55af87f256bab40c3f707f21324098564d8ab660a29ecd3d903bd499e2e09266ac53003cad855af87ee5934098439dac5256bc1ce8be0acdb09ec7ee564f842a4262ab3c6070ec2559ab26c4fd099558de2c9925f1c2e5ca43ba5629ab5e2ef29c4c4e307fa1242182c17306ad01be410806e83530c14321938881bf014c07080df03525e52390c78f0e421f826bcc1db1af154dea9b919cac132a4c545867f152957d63c6971e983f2e1c1d38c1ea8532a4c2728a8aa71307d40fb875f27114b6ea1492daabe71d4c3ed55c18b661f542684f9bab82086410f8f9aab83417c10a8fa6a3bf18848ef55bd8d3a1424135867509494b6627292d8ab171e1c3f187b2a757481c914986284a709549d5825302fa16e2858d0b120be0f1c85c4baf975e562c1ca83a1176d562eb9e8bb091eb05ac1c288f507a156263ff83d9056a61243bc556f864e0f62ab5ce1b248258fa941c3b32505557602984c101d654f26bec6df1af955363118039080554f605680deaa77207435680b8aa5f187c10e8e9aaa4b20a48d381f8aa271cdc39454938b0e15caa41c2f30ae551ae1ca839b173150a63c787930ebe04dcb72864303ee006409e98468677436c19d90a4a43b1e3c3c8921d28510cee19d9038a3271394be08d0c9c275aac8c94dbb9b76384aa2fc67f1a01510eb5086a4a86b161ca1a40db87ee04c478b80db0d961342a1bc72b07b150d63a08770a7d301b495d53a582d65a729d1d78322c539c6738879ea743004404b5383aade1e929b9c3830712310a9b4c31917cd4d2e1c7838317354c0e3a9858d0ef136ee6dd8ffaa1471d04b1f4b2187062c82819d033214547a69b28ffea327478431a97109efb18c411e4f7b8706436a6ddc21d1ef936d629397e49b671e141c383d123d24e0c44b4d5182ba026a512c6e30cba122434242ed85da5392497c229306922e600b86d8914b14842b085572dae59840228460913f18a40e9488b8a4a148c9d24879845635e23f2c043046a5d723e9c8a5105e03023e6c0e7219506062908527008606022f3d6ab030d162631a877689e70114b6b44e98c3e081431e8652883f03e428e43538de2110c32b434582b660ca1a1c0571ef50c861338be2863b1bfc17ec6650da90af601894fb25c906060ab8120818b155cade40ab88060d4c274407d88865082010c021063a0f84076819b00fa109c062969709d65bbc05587030f9e0af4bfc83bd2c924fccafa40c5863a01f42138021033603b4ab685d107c203140dc84f32ad6179c22c952500a63dec8658233098a1c0c3e7946b057a0ef4b24836f2a2658dcacc85212695031618e807d084e00840cd80ed2ada17441f08591015612ec8c382fd0122117c96a825d083e18ccbd740ab8b22546c1f1952480fb00840cd80ed01b655b418e85d107c201f40c085d70372556496a8593018a0bf43ca80ab0b5e1f24c3983bd077e10b4263834b068a0c9498c817706861ddc3168635021e1cac13688e5185d02ae010819b07c24b54076807d0302175c0dc8593063a03142e882fd064215842c483bf064a1ddc3ca80ab0e060ef415e872b2ada5564b24810f11ca2aba3cac70d0a3916263e787eb2b110c862b985b900be51aa17ec56502665f5c1df81732fd503162e885ad113d02ae26480ab098501f618e846b00420f84076819b25aa01f427685e70fda14141de83bf057a0afcb2483230946541c3bb407d83360f8496a831d08d600842e880ed0372164c06283b7077a5f5c19287cf0f921fac9ad8777057e0bf49a9807d045a51ac51242fd82fe541c2dc965f0c5a5752062c19b07c203b40dc859325aa0084062832507621ddc17e878d068a200438496ea85fb05cc0cd80ed063a11acab685d102b20bf4934936885fb0ec41f080ed02e60c7423580212e960af440086a32d9a5922062c17303360f8407681b90b264b5418e846b00420efc3e487eb057a0afc1b79649065603143bb83592a0e5274b2f418180420c742e883e101da066c0c083bf076e1f343e787c902e6130c17e81b90fd6164c28e84c90b5a11cc44542fd863a00843e484c30f9e03b40cd85e9099216b49d1418183020bf4190434382e655b42649717286a130a17ec0ed033655b40d7932f0042179c2f481730762036c1f0831d06fe030c3fe92d526060af415f836f064645c43bb872b0686048c2b782fd123202b4057835909921df43578ab51556171455b87bf125e24d48dd8df30f3e064433f8ba886870f8407682bf057a05cc1d8831d0ba20d0c26185890ae657541a4c5fb0bfa1b4a1a1c36f033603b406d831d069a0d24c39830b085a089c8c98176864306040b983b10042066c076956d07c206e4aac81330642200438687090e064b542c983250eee0d0c0c28589069a1e543a2863504da30c22c4c31d0336130c3e9945f06150d0e099831d01da066ca4994370fa60d0c185432180421fd418e818102e6)) (q (ReplayFast.packedGroup 6 0x1c9a57fcacf121a2ffc0d98aff18822d645bb8b75070a1e0c2e29382988332940928c4119ce05acbdb4c418cfe43e456b8753125a18b4317948921ca54e42c78b17abf6337a57fccd916d605ac1c281253152063256bcb0f27920272567c90d159e06cc5e44acf921a2ffc0d98da719de34046818cd11882171468690f9123e1d4c9c7892d0c5e3b4c23e90e4921b2ffc0dc8d15121a2ea453a81b919ca29f2486cacf121a2c5c6318a6124ea027418888472376595c395858d251524365678ce5071e2b5c0b58a63024a24340c64acf95fa0e3c57f8acf14b2049415298169a2b06e456e8d1515c946668cc851721d934565738ce58cfe43e43a9858d2fb12ffe67281b317fd335e87c966121c92ffe68a8d3119ae3cbc5ff54c9870e29ba797c3932991335e6988a7115d20e7c56548898b8a22225e1c09b1cb662dc52a4b57978619fc5e54b2d965a2d5c5ffca6f070e29fa5abd8b716452cb65ab8bff19ae0e4c0368b2c96af62dc5b3839f16ad34c61de90da9a5f396c7d98f2f1ffd34560da8ce5ab6a62ec0d8867919ca2b4c58a8b1314f24ec457d4ce59a6634546728bdd1a6217140c58d2eb17b2f7c6868bd0b17756d487c81b1316962e60b5962685d719d417555cba16a3eccae5821929a6396ac5acb1315f619fc5884c3d987a30d2a2fc27721f53106a2f8cee987b310433f8c3cab6b0ef4c5c53b19a1a062c48f50af874e54c436093b087cb0f941ee98b49577204c01481772b690f9685a83e5215d0e961d28abab1730e7486d58b7950e01b456d4cf78d6e1b0467b58b587d6436ac49c177312523a6498887311d162ce3ff981c920b1adc3608c968eb71d6c1678904b1630ac43ff83ee972f0e445cb58af923256aac56c2a514f562ae1c7839117592f861c7839117c162a61528d14a3d343ec8f48f3eb14f0a9c5c458a589fa50ba66ec0cd19b9628e1508bf0b14304c406a95af1e55627e9c9826eb13b1084222406f80de2162c4dc3b721b5626612d8356b12f0a9458c5895831e0334987d30f1095624e9eb8356a4c30b6c360926093630e144d847bb89ae1eea43ac3a510e962463f5870e92e31a74b75403d807a25c2402c203100950beb40942ead7f070cb5f4d7d8c3235f2202c61d0809264e0508992a2e703c48b9576f84225dba0bcc79302f154be018952eaa9b1224aa655138ea2544a7f6c0e71fd9479e13191e6a8ab0174a2a56f98c3e5be2508c01714213c962d38f24b1171b1c36186cb02621852c44d35b0d861b1cb9181311c2d55e60789268a88f511cabc4f0f81963c3abe2c6072f8960fe39f83d8a6371d5498d58218fd660fa081c20d0205072e03381ca96b70e7cc1045f58bea1182596cb5b070a2cb2987c8b7261d5b168ad96c4ae971ae470c498d8a12470a362c57d131919de362824d0ced5b762e887612db94d36360934ca61f119c98752df87ee0fe4ba5524ba4b64b7a3d7c38503191a4e39f853d0fea492c3c686930f5d621e09e81eb0615621609884fd2d01620e2be85deb08f611c37d530f89aa4c3a5dac389176905ee1a8817b06ad5ede1c282a503194a961c692a4812714840495687ad0e1cac3b855098d965422263c05f098e54f2a06c1772f6d4c2e3aa924502ee4c2a9a6c4d7269a503290bc6410ae5350e90b8d43244162063ab85872a1524ce3608933292956e636085dd2b714dee272937ab0f31484b5091d0a69b4d342f0587586320a841eb586f998a079c606586b89be321ac33c4cb02615f9633f97e4a8ef1a44a3b586587fa43929eac59127a9618e046850f2ff14a8e1c992a2a5131384944430daa220c32189c313189d615e32b9411000149f618c927cb0930c8c1ec57bd87221b0416d97bd2929611e1419822b003544418557e795464ba453557b3afce2e82bbac893300154462b981db2f655416a829152847307140e18238847707b411d54bd854a5ae25dac3911769020e35b83910efe020a9c6c7db06fe4e32975c6a1297949e61c482a12ee948e626e92eaa04313b495c4f1b8ebe0ed4a8843b3a4f21a3c918435b9e3648e48104179876605e41ad49ffad662f8a484c90913fd474e5a48b4512d22d1a4c6c0cd131a063a06dc3f901b545c68e996788037006c0e28013038645c411d82b701296106a44873d0f5d60ce3039832b07b48f49ac431386262fc2c19c60d0da960a632686f6b04b190432185730ede0c32c01c44328255fae35c9546a71b03349c657e589ca1bd29c1c2a50cfe4e0a697c91f111134861528816915b0ed409d875f09fe17a42f288ef2b7e16dcc1e987290332064456467788e219da68ecd210d821adc68e4d219a4234babf1c60b0c221b52befc7532fb3522449657cb83da23dabe0c5b30b6a0d52bdcc5b30f615ebe13f82970de95526372906aa43b4874aa45763aec641c41f090daaec70f94bb157a3870e0d7c2fc57a182d60e7c8f757978b66128aadec2b32b795e4632e91deaf1f0ed490e88eeaec70fb4832575d86ee1a8c3f45209a4124c22975c0cd25d51a2e34597a2abeb0dc4afa573d8a125cf2ba6ca3d23c25a92ba5c4d102615d0ec328926ae7b1a643fa8716ae531d4c3f0571f874e1adca9352ab82d60e6c955959eae2f421c2208e3aae0b1adc15297a48bf31dfc2df857f124259e418388d711b21d243a6920723761efc44486210cba) (q (ReplayFast.packedGroup 6 0x3ffc838827120720d1c98b824b214a039416f805b00be01e485a8573047a1db40eb96da87d3527479f43e1998a332466042978cb2499a104c20900360a5c8388ed303620abc1f483e108f603bc8768483090a439487c862f0646607ca4c447ba50a41c41578f3f04f609d41418fff20725f2c87d43e1852e08240d8801b075605cc6d48dad077e1e4c1f0954326b10fa6c548cee87cb13046c543e1803641c40d882af1b523cfc13d8bbd05063ffc81c90fb25c24b343eb80791e2203ea157cc1b180a0a8c68042978412006c49682af0756008400d8209125a0abc1d582ab02e636a46d68f3f052e4a142f88f2b01f203cc72d83e121f6133c14a855b0ade15b4a888ffe87c34a1416e834907c23ffc0e282fb0c8623dc23143e1850e40e412d825911ee43e47d986390c4a201214bc92d055e0eac79f82ab1da636a46d683bf01f243b414b986f050e121481c825b21f10a5e7ff94e52bca1574a9642098036082414b9071252e2b8a14bc209052e0eae86d83ab071e0e9cc038d0487572f245f08389250a2eca14bc209057e06e496a9370841324b40d6829720e2453c104832707de0ea41d58f3f177a40e47f6824304be43e4b3e98b4875741c413d8bbd05063ffc81c8c3921f508268a79071129a163c1d58f3f2ada1f3472d83e121b60fbc60f831f0412360c7ff43e186fe0ea41f28d830a922a421d5d0710756436c1f7831f14950eae6d48dad075257944b54297835a11ec496829f05520fa4bb1894d216a109c14b956d0f9a396c1d58c1f044a43ca14bc3e107d20a7cbb1892d05523cfc3ae8c1f05160a5c81c90fb04b2572a525c2970522617a3aed2850f261d741488ffe875756741d5855d2af21182496cda91b5a4c94496401b8036069c00d89fb83462ac24b5c27b1ffd252e24290f8917322e4970493984fa3ffa486ccbb1b064aa460248c9af1243ca441c6732eb517c62f886d721f61b6e35b86b91a4d11ee23d8b108be3348c69986d70d8243ea23dc51921da01cc57d420799d20e54665401b88f6006c103447f91922d6a10fc3152ae5081e10f81af0366476c57f85f108fe1b6cc29809b1cb62cb486d820711062b340368a84910749d43f9c3191501081e5298a651496081c95146dba3b606cc0d79853178511fe0d981af23b611fa2f8caff043e476c0d981af2c5a038479f839d08fe614cb8980cd15a25eec546447f9492614c04d8e5b14e601b4533439d94e2033456f421f88fe56d2103c757073a42d4906821f040e084c697447f8db606ac3f9847f15fe0e3c86d890d19b22d6449c907111062ff4c0f8323303a33542c385f130ca337a49cc2b701da03cc5fe8f3f1cb601b466e8cd50d965842486c90d20e224e4c0f8323303a0f64c2685870e5662242f890e51296027442391bb12d63224b448d1692d7595c68783fd1a55252e5b596d116d124e649c97bb17e124e61508b32921b0a7c15987af024a2cf223fc6db03561fcc6d38dab19de33445b1816b2b3e211c8dd8c272cb6340c76987830b8a11fa441c319073a42d23f9cbd117922bfc5ca82b320e20a845c3981f064660741ec8bcf0b0e4e1c48646db83724a5457f439d85e21fcc7ff401b803611ec56781b50dba0e7486d83c127720c7c85a81ad03625d8c1f0894b03fa6124c59872b0b0e43cc2f890e515f62c5c0b5861d07e224e4441818b0f0a070445f896b268249c4423884f0e921d344408937119a1b6c19f496b96d2499c5b849399a5a0ff4688401b836a11ec0d8801a8fe7082c879401b81b606b449c87f30a2a253419382b500365624a3785872cc22abc8728af107fa2bea4a6c09b1cb6297c578806d15211fce3a997230d961fcc577878f06fe0f741f0976307ca252cab7935f28de161c446494b8136396c10f8a9092731d4c90693b90b1e27ec1f490f3307641c47ff820b17e12436c328bd88fcf033457c447b88f62434ae1896b0366263c4a587e71e5e34c23f3c58d03661f9c5308ad524ea0c44c0a47e78fce1cdc0d989391277049455296830f5d24e63a9858d0f0e61049ad81b314b224ec49c8a53272a05ac9c68a5a9297315c4c7894b077a45aa4a5c98f0b1a06cc3c387530fce610439b8a55024a2b9493f837f15ba252c565894d249a05ac0c98ade94ab06cc52a498f836629aa3d7c16b0f5d25aeada87872b161ec433c87370e7a263c4b58c61024a49fc1bf816b16ea583c0c64b75a4fe0dfc6778d0114362874926819319e925ae39e873726b62d8c4b6896b16d62dd49ca8b6d019a34824c7d58b0f0e1ec439e935b0cca1aa439b86791b5236b45e48991131e2f745e89159272a190c5ea8b131ffe0a9481c8287102d339e9748c5099cb0e7453c8b1114be2c5456994f5187b213c49b93ae97ff534c7ff4bbd84e209d413b91e8962719ac33a885590aa095a486c1af121a06b4ada4aff975e626a486c1ad08f6164c9ad927f0ea61e1c6d48dad0f661ec4a448737268a5f5c1db95410ae64c64320915888f724340d6847a921b243423d81af035662d487c85932fbd243623d81af2b6911ee23d890d159f06d40d88a7888f7243423d8bfe925b1aac61e90f888f706d40d88b1303622c440d88ad30362369c57d85c50cfe343487c891f271e1d4c49694890c5e5e14872847b21d9243657f8acf121a06cc5ef8bbd17ba62f4620c9291132) (ReplayFast.packedGroup 6 0xb4244847b818220a48d194d721e50ad61d58ed31cb600b4170907100360ad423d90e523723ecc10a868d10b246f441080c1016e138400297708d1b52bc7d9447b8dba41c421e90f304465bf4c1342b5836241c47698da91b5a0ad423d90e52372598431792412c0a061c0b98b1304ce14f4355447b887a120c67582a51a150ad68388ed321f21bbc2428c3f056a342a1d5c2e120e23b4c72d801b0bae36a46d683ab08f643b428e86fd21e643ec13b90390c9e439431792412c0a061c0b98b128c9f088c13b90390cd6110430e94c111da23cc42988212df25ddc7d98f3f04be20b223dced31b5236b4a4390e5237218bc9208a9b2c925814589826685730ae4272958487573b4c72d802d05c241c46d48dad21f20eac87291b91f6609bc10a96d310b246f405b809f014a22f481c43ab87f612244648aea856b09bc21e82b485c33b4c17083ab08f61c2c19090f321da60ac2f890e488f70eac36e82e11da6006c2eb90f908f643b407b87050a2a43cc87d865d0d1a3ecc32790e5008a152c977809b046e0f62346c2330086026c04b805900a613442da8157030d193e769977f043607f46a890b488f743e4269847b01d23cfc05090f30e1e534c7ff85f121ca46e47d98205132517c621d85f088f708248798aeb08764394022854b01360ab454e43e9818246fcbc943ab85c23b4c00d85d707d243b410483aa87d303dc28e43ab81e60ae2170ced31cb60b841d590f90e160c8487990ed08860fa415982b708f617c624185e78c3a528a1f4ce5b0e1643b487984430dfe43ec36e8aeb090643948dc8fb32d6650821d5c6dd1cb60eac876870507d243ea23dd0e5237227fa20fc61909125f6a1f4d0f30c76186472d83e921ca46e47d996b329f65b4a1f4c63b0c321104a95880711e6193a1d5c48507562bac1598c3a8757110c87942e18036175c170841f21d90b8676982e1064243cc72d801b09a6342422183ab09ca120c57990e5237218bc92081872d6616d460580ed099a0aac9a243ab805a02e441491a72346609c87291b92a5e3eca190c0a501420fa481c42e19cb63b4c00d90f905c20c8407c90ec864343e424290f30dd6110c68542e18bae1474876848505732bf42738aea8413121424190f9305643920dfc485091243b406dc45321c901f617092d2803708240d98209035e036c00d832123b6026c72d807d057241c40df8be2857306d415c407d841206bc06d801b0642476c04d8e5b02e601f483881bf0756099c2f391b91c36439452e8a8b07fa2a221d5d1db035e026c72d81bf034e06d45438a67100a0e3c86d41bf844643ca03ec1af23b6026c72d86dd037e1c2c37f826321da43ec8798ed31f665acc03e41bf835e476c04d86dd065e43e41d5847b207206fcb59447b84b25aca1d5d0f9035e476c04d8e5b0dba0cbc1d5903904da06fe8dc8ed3037e43921d5d0f90562476c0b98da91b5a09647d98ed3030e5b4c0d38859100e43cca9590e530624c7427c96e521b61a5c3ae432186420aec83881b5153d0c860d78173075641c423d85f110c61a3404d8e5b125a490c2f38fb3042a0c82496ce5b1b5236b4aed90f32f12088c544490d84ea3cfa431c2a10fb917c623d83ab04d511ee1d59071035e17c4a3d8fb3036a11ec3468bc288f706bc23d809b1cb608543eec2a5152517c60d785f10d1a06d45e1468d836a162c0d3875c8be359f487c83ab20e20a84b04447b82e636a46d6858b034e5b94c5690db08f60e4cc4b43ab836a0afa06dc2090036036c1d542b5a372439206dc0db056a06d461342b581b6069c0b98da91b5a0ad48ca90db0d1a1f7215ac2b520e240e4c298bbc81b7036c0d381b50be21d7206dc2b5034e05cc6d48dad01b6436c34bd8ab0d1b58b423d40db8786069c43186970d1a036cc2983be81b7036c3c996d5246257c4b8c48059b5236b440248639b5236b41358805adca17c627c9718856b0ab415a8c27055a069c2f890db02e620141ab87930fb9201686d8da91b5a22f452387dd871e2e5a2f8c2ad065e36a46d68021232a3cfc81c85f121f21bfc14790fa8be302a40fe979d050e218c7ff91a7044e08b48798fb31cb61864a50447b8f2659421d5c209036a006c10483ab303e069c2c580e11e7e0e740b98da91b5a11ec3c985b9016617c21d5c209075615262c6981c8757466400d8209034e05cc6d48dad0fba0eac2a447dda332006c10481a702e636a46d683ab08f51f5e0da8aa68f9b0a1c7ff475d81c20e7479f4549877e436cb498bb107462f321d5c7930b720eac3c985488be30d649ac8f450cde007c40445498fba4cac25c855d0bd511ee1e183bf21b60f861c78bb487575c6496a8f1085bf32ec0f38c04841327ec00d820928660b7a189cb4d062a313a16fcab107562e9c16f92d50626607cc0e98490b0e4e1c87295fd19150c4e6388313314641c2189d285062642d490681ab08f6610c07c90ed07c23b4a23dcc0d06322daa1f0c4850906335a189c29f05e23ffc01080f91e7e43b4769829521f65e9437f894b1a310b7e5d383ab15620efc3c996d525aa520436386cb05be0c4c15b940508f642d490687792b8a161c8dc8b4d21ca0c541f0447b86220eac1bf83d11122038c627965d2d690c4e18990b503560cb216fc3bf29021b2c96a8f171b5236b465d8cf5019a3cfc4869365056e)))) (q (q (ReplayFast.packedGroup 6 0x6c3178115008a074c8e490390a3241c413b90fb041309d41388f3f1ffe08aca5841d39f66040c872811521e6187c769803703a6114c876801b008a18bc1fa84351b5a082483882170de25be4a10885910b643ec8de888f0cca0b8c05b84e90ca63cfc04f80a51ffe18e40298f252072071436c917924b1082630f8ed3006e0c8405b8829234e3a6c10d8205216a0d0c7ff41159da6074c00d810321ca045402591c92072029472d862320e21aa40e1802d07ea10d432b90ed21e602dc414881f041201c430d804d21fa03fc8e246578036396c08a810321ca012c31190710d523b4c0e984350a2623cc87986f10cad1aa60fe92008c47040c87281150036098c8be41159da6396c016801b03a610d47d9811520e208543118fb3295e3b4a289c02d0a251a5e1718625ac662fe208ac1151cb506febbb94110ca5045676983211f6600b405b8829234e54bc879401b820643940e984351da643e400d845508a601140df90ed21e61bac08a86250e2e2bf404791e08c4b08cc8f04485814a19847b88685006a470208ad0f321f243b43758ed31f6612147ff811504de1c5c61f41159b5236b408a8f3f01d208b48f88d83219604cc0ed4485840a13a4a0f97ce822b00dc30c899307d208145ff90fa803743e408190e507ea074c21a8ed31cb600b408a81c300964d3c00d90710c4a3cfc87982230dda1864a098fff00ba4714ab280ad04d645f200dc10321ca3b4c0e981151cb6006c2eb8da91b5a121487686251e7e45cc87d869720720a247ff822723c11a5e12c80ad1179189608190e50c6e012c769802d03a610d41718829103e5ddc0fe91fe890b040c8728ed303a6045431b804b1cb600b421a8485018220a440f91ff03fa089cbb880511ffd045672d802d086a3ecc08a9071042a5b4c311c8590a2746f441080b70807001403841159f66396c01684350036175c08a90ed21e65acca978859237a0b8c79f917321f61b7ca1041159f66189472d802d090a030441491a72d663a6a081c1d3020610d408a85131da641c40dd90f90c46006c2eb865f20721a5c79f80eb0806517a34bc27b04ee3ffc32790fa8cbf010c8e446239da643b41d5861d21e506ee21a81ba8a270454081851321f217ce318851984c63f42289c1150206074c21a8ed3037e144c87690f32a9a201c47e86230036175ca518d7d014243ec8b98f3e8a27553440388fd0c46528cbc980a5014243ec81c8f3f056b096498b411582063b4c01c81d3086a006c2eb8fb30c56045487c82b520e20eac87690f32df2085c42c885b237a223c17194c11e7e43ec07584038dfa503a1d5c03905c3120c9cf80c0856b3b4c0e98103022a43e41908fb30c5610d400d85d71b5236b4a51848321da1c2c22b82b520720b8487d83ab1b5236b41448fff051a08b48f88d8321b60c0c0ed43aba1f60a3c79f42e1a2e6534c3e68f3e856b096c1d595f6822b00e421a81bf05c1040e76981d3086a040c8388e5b037643e408a8039056a43cc111861d041220a417180b71e7e001405280712072208c12f9317111e530487d42098446209c40f94c100e22fe487d80511e7e48fc7ff41bb8072100a08aced320e200e47d98215037635cc42c80051019040e72d8ed30072074c00d85d71b5236b4104851304c618c42f982b50e16571c35493250cce19a407c91cf0f6214640b8817f02da479c8d295911ee2213485a90a51ffe050c08188330229144e769803903a610d487c840389120b863e9954c856b0fec22e42099cb63b4c01c81d3086a3ecc315820921f20c8415a82e121d90eae99288d285c3006c2eb90f32a5e21648de82e31e7e45cca4e90fb2072008414690da856b120ca5142099f661224b59899683a73b4c1709071056a074c87291b9261a01147d9955921e600dcb7c8859237a0b8c32f8f3f21da03ac99741d3856a0b848388ed30756144c0e98043041243b437e90fb0506100a346c0eb012d100e79f805301d6025c1158938841300e4104865f1052468c879861d0876100a25dc2772071074e28983ab1da600e415a82e120e2006c2eb8da91b5a074c42c91bd05c6197c79f90ed01d61bf428a90fb097609dc1409039231e0d2c86d41d39f6618ac01c81d28a270eac76982b505c2006c2eb851328f640e434690ed01ea1472346c0a50be243ca289ced3007241c400d85d71f66144c42c91bd05c63cfc32f948f21d9197e10480c08a275be487943ab9da600e415a82e120e2006c87c862309120eac87685130dba1a3434b80eb09fa030479f8829105e02848d188152946101c5128685276e197c46b88b52a8e321a34bd0f90c4641c401c801b0bae1454a248f3f05c620bc40a8a2521f61b2443c896a8d1b0eac8768ed305c20ad413780f521f2122454e4513875643b476990f90912188c170907100720ad400d85d70a3a03ac0608f3f105220bc8d38815144a43ec289827b1ffe193e11594d08a27074c7d943ab9da643e42448039018220a48d1954d087643ca15ac2e120e23b4c72d802d07560ad4876851321ca46e47d9821501de3cfca78868c8a270ad48768e5b05c241c4769869721f2144c37e90f30c9e43ea289ced305c241c472d82b50d2e43e487683ab0036175c28986ab28f640e413b90fb09822432355ced31cb600b48388fb3042a18ac74d8859237a0b8c0778f3e8d2f) (q (ReplayFast.packedGroup 6 0xf6a417d0e71ca6110486e4729a5421ca48ac482d808647fa411c3f707f2619a40ac017278d20367488ec90a563b42403c4c92a1a10b49d641dfa462077a402c32f05b11f4e31683d887671a7c1d947cd830e05b40dc435b83ea07cc2fd9798829b05341ad40db81b63e4c715821d20d51d760cd85fe8d0b190c34288f68e2f010c02b82532f3e025a05cc21d01711c3e2b896fe8dff1e1ca0a46ab80aa246a190c3211fc51aa602195b08d4f0144bb8468d8b0e163c48746858c8653940fb8017250a1b62330c0e124d24ae232fc315168d195e7fc9031051243aa329d1c11af9194632890df0886394231ec2910c79194621d843d1ca90a461488f09050a3c52148c29105163f7231ecf351fee0a1c81745f38be636ea30cc5210b0e20d43bc45f38be608141088dfc857b187c10e82bc8be73ebc72a82031ff514562909492883f10b428a415f8142107a0a8c15f02a215ca2f6d2b92371179e05996e510a912ee9f986d8890b181c31f97fa87d32844b24825687b70d2c74c43538baa606a0cfc135033d0c861908f1504e23c22190c2752cd90aee2208bf884a7010ca73424792320c2a060c04b094d02f63568003817a000c06041bb8eae0cb206ec0dd037647f2104c7b72d5659d20efc647275907461ec93590ea61e3c4f141bb80b603720a6d03704ee09d479e40db81b637f41118fae81b7085c10a8e54817f3fb486c40b98882265a054c4350835006e06d80bf015206ec2f982630c62396c879801b03fa08440ef8fff001a533a00dc0db017e02a40dd826321e617cc72d801b08f23b4c190802d04123ffc028814d093e43b422180b92c6601c20a6c01b08f2036c05481bb0be6053487941bb817e036c7d981bb2d3a396ca698fff040a43ca0ddcfb3003611e40dd90391da600dc1238829234e3a6c30f90f2837702a405f80db1b5236b40cec6650dfe096c46982530f1a1e4c1a486a681bf4ffca5040a981b6006c23c90f921e6186476981d1015207f40ce8e5b01be43b425486eb0c6e61a4af784852071037e05f80db033a396ca698fff03a202a40fe80de833b02a40fe81d101b602fc8798211044a3ffc85a94b104c224bc79f90390516436a054c1d10036036c05f90f921e6186423c80a91cb6534c11980431ffe18f40ce90ed09521bac31b98692072198414386851e7e23ec0748053104e025c21a8652833b534c7ff823301bf03dc38280df1e7e06741439038833b096415d40df8e0a03dc26080df057d02a687c90f31da6186401680a91ffe067487686eb3005067687980a91ffe006c06d80bf21f23b4c0e88da91b5a067479f80a1083e439424c8287052240e486d82590696516a0cec0db017e1c1400d90f31da600b40e884791b5236b4abc97f7056a40e48d788292346535c14290e521b612640ce87d50b7102a606d80bf21f243cc76981d1044e52c41308f3f207202a420f81ba83a343cc05f80db1f660744b59820517fd08260338643044e07dc8d5804d21ca5e24a6b8033292d077612c867127b1074600d8ed321f211e401b918b2f9d02fe06d90fb03a202fc7ff82951e7e527494d40bfa1e6036c0e880bf0be6098c00d8479044e46ac0a6ced321ca5e2419085e6817f3ecc00d847921e6187c05f9039029a3ffc1028ed303a7091c9ff949a829b053472d90fb03ba036c1168be3043642d41478f3f051a074c6c1414d803611e4a97820910b102fe7d981dd03a23ecc879801b08f20534769809f006e549405f4209a37a0d4a0eec1d121f6036c00d847904b61a747699039048e20a48d3828f051a3cfc86d90f30c3e54bca4d8e5b03fa086c07483db2169074687d90f901b6006c23c90f31afa23ec8d1820903a2396c1f48fff03ba0a2481c41dd846661a412c86350c6e43f487281dd235a3dc21f4c043046636a46d6826100ae40e41478f3f01d247c486580971ad604cc2c881da83a3082487d801b08f235f447e91bd11f6468c41380db1b5236b4a6b90e507d23ffcbb7829521da4a6c1498f3f093209640e890da87d3036c00d847904c240e476980a5005a02fa104c20921f50d4e7698247806e46ba104c01b08f235f447d91a71f66091c76940dba0e217b425d80db06a60fa4104903887d318c4021825f262e0fa225dd07121f612ec2f680db0cbe0d4a2f6d071003611e43288fb287d3077c79f822b12d5036e1a99071003611e487c85ed21e6036c8768ed307d243ec3278fff04f609c479f903900a6039c95c953c87d318646be83e911fa000c8de80bc8377478487240dba0e217b41a980db21f6193c7ff82712072557413d8f3e81b743e400d83530bda3b4c06d907121e611e46be88fd237a24e4021801b08f208ac32b8f3f014202f206dc3530376036a32bc0530d1919468798ed3006e462cb7c45eda1f241c47d9801b08f23b4c137803721e61bb410b96f92352216432e8661237a43ec81c80bf013e467a23dc02d014254ecbbb43538bda396c838801b08f211ec8768ed3005a0304414882721e6088c1a9447b803611e424f90e51da600cc23d45ed9cb641c400d847921f23b4c01680c1105220bc413881508f243cc3768619044617b432841d18696074231cc0c129be20a2311c03129b254ba28cc85325c913a63658af686871bd417cd4732899074e17890da822b0be42b9410392922bf200dc10321ca) (ReplayFast.packedGroup 6 0xe6453f4abf957e2cba194c1a503622ad40d881b5063e0c5c1948aa3154a2b245584ae394de5d9c56c43298652293a564d3a514d52afe5be975f17e10fae13582572c5251f21d1d2e3214d081e1d1820687bb41dc198905486d30124571431787ba0fac18b878d02e60da41aa87232cb20c7c8a543eb862e0fac9214877885210b428b4317836a0c5a298c49f04dd0c5e0d8831687bf15ec2984317862e2ac20f9c1f503e6181c1ef4317834a0c5a43acef10f3a3bd218bc31f062d0c9e087975e862f0c5c43a8327062e453c43b81b114f921de01581b110ed2af6abd8a0890ef15fc58d97670b7a346a193c317064e06b45aa487583622b1a193c317229e21dc193831106522cd443a8b7a90ef06b45954317a29e21dc18b81b1064e0c445cc85bf177a2a0c2bf967911ae038c0368ac9157a0e9cb8f82992a4e5d446288abf0d5e2eca18bc1b110ee453c193857f062e2dfca0b8a96862f23a418b8a7e91d35d9c55b487786522cfc1948327163e2cbc194914f062223a45a9487583ce21d218bc317074621dc9aa48e9825a23a49274b1b96364efc5634bd98046005c007801f17852f3e38094b7293e533a5e1d6ad238d2ef62bf8125256e508a5dac57f024a2fb4a114b2d9e5603bc5964bb3818649da56bc4e525b251cc984494995ae25225d8cb9b173223f45d64b9780324e825cac36931612dd6c3987e096d72adcb8f8ab296330c7c9e14afd98a24efc58c4677ab4619dc57e4b69875e5ab259ec32b12d52cb6304860f0da65a022edc5db09ce1934b574b178dbe423257fc755258d2bf60eb861495e7148492d4ae985665cf2573d6190dad2b9635c8c9a95c746e4c4f4ad789ca5d0a568c7870fc61ec23ddc6c10f752b2e26c985a94ab1b7452a4ac58af2594a276c0132ac1135626a84ec90ab149c42a4a9d805a0b8a3cbc13d2d9519de3cb867684a708ac12947898f12544a53bc563261529763aa9824931f16f49a6496b8fea58da497c3ad25b524363aa97c48987159c2614869819a2a7230cc5712fae1f6a25ac3930c310a7614e886909690cf61c9833c91fb4bfc1cc481983ea25623f3c91f2756249a399c3870e6518661e9833d9122406407192070b32165ca9442c7aed6225c1e9412b867a151c09582c707cd13e61c794bc82eb071c9e28174895f16fc8b843e78b7e0f9a23fc5870ee10f9eabe9424852f0ed45224013836a004a09fc1af2c9503760d3898e802724bc0d98aa72c6212bc00981a7036606bc1ae8a4f156629ac4cb8aaa802706cc553847f2c5a04c41f391db030a16340d381b30ea606bc25785cf052e1484a1a853b2c7e578c7c283fb23721ce4006800f00260044c45962b01ba1de4a409225062204fc19686192aea206427c8a5314ae296c4b58a5889f31f9c5548aad024a13e4036896b15091f9e54587e715d601b447e481994e62924533806d1c32243447e429787ce11fc0d991db095e069c5558aa9035e0d74557962d0ea6163440c981d309e3d14bf683110e560a5c1e8493b9d7624ec84e44ed87fa17042764a31a122421c2418eba92d705acc4a447f836a06cc23f4929915e123223fc92f08fd20665278a6b155a2aa4540812507fa0c6403684f8852f0a5c44945c99b6e370c2448d5688ff11fc0d78a4e89f3160440c96a288ff1724257835d034e11fc56284f914622ba227ccab5156629ac56b8aa488ff2adc55383e72e3213e48ed858d030a069c0a084af0b9e0d7454c836f156a25ac2e2847f155e1484b1f954f21463e14af1872b001a00444de813f1252226452e447f8efe17142e5851f14d62ab4552816b08ce11fa52ec7f307a129361c98a6a827f46e4c0e82ad047a04fca4c876523f528c65738a5d15c924ee2449086922f081470e45c9895e2aaa276c423122d12be0d781b3036a2a9c1f397190a0a13b425781a71492296c530835d0b92294c0b596908b930dbc52644af8a0a12bc5598a9b024a0dcc1f3971909da45a45548aad14622a92257c5c90a0a0d745628ab512761d4c1f3858d2e3213b40d384d30a0a45a41ae8a7314de29dc2118a7b315a0e0c35c84ae8b930f9c0d3971909da14145628ab70b922aca54ed239264e4ea2257c3d3112222d425785952d0d297652e8aca9237170c48d40958b9e2a7202cc5831246016404a4acfa0b642ec37690b8953f1e1419f4a9d89fe577254dc1a714d5016602a80592309297653893b115b90f9e0d983e69273433481682891fe10f9e1f38939154d295667b8cfa94972f1c1cf8cce944b565cc5749ffad8a4d020f0c51f03c1278eb538d452879265e09282a50b8a0e3c9c185a3031925ae1c994c8927306cc49c87ed156d25360d78b52929722c48dd9670927306cc49c49498cfe222249ccac5129224e41ae80828b932a9455685c9126a37cc527934114d525260d981a712721ff45d48c632d06606249cc7f7034e1fb449c8caf03660d74b828a7c92731ff465542f585ea520a497c37b30a924b609287ae9237171464448fd91fa37a2486c28f052a383247ecddb040a376247dc443088242fa479c031043a23b622194ef2a5d20be070884d015e1322328c651105d23ae33288ea85ef14dcb02411585ee0452081c10316211016019840491a7156c2b69488917b028431148638a4a1e3c1ed87da90ab05bc2dc4853829e15ca1edc5d30faa))) (q (ReplayFast.packedGroup 6 0x38cacf45f9888a30da259c33d07260f42222ca9915fa2e3453d8445186a16fc9d385f91849111625984450a7a30ba2fcc5f903562ce22fcc4b3088a30bc29e8c35096611140d88c27072629ec0b989b3136e5c542fc44b3888a30bc53d810f023a047c08d81b1030a309c4bb8393120a00ac4c79767160e540cbb591cb126a26e44da8c2317c61efc2598b050d5e30d4bb68299186630b4b0584732b592c163c6873f291a1ed44309392920b1114617811d167206c4613897707261114617811b023e043c53d8b072a065dac1888935136a30943df84b3202a5ff435784d3186a50bc482498f888a30bc08e8b3892ef2bf45c644b38966043c53d8b05160d12ce2228c2f023e046c0618afd14f625dc9b68b930d82263c5c8896f171e108c26d92f70b2e12ca582c31114f615fc2228c2f023e046c06197512a065dac071893511ae1efcb3c85e30d5e30d4269968126da24169b389049607050c2234445888a2c060d58a9892a315dc2dd85df11c6226446b920710e20e343a789510f811c7627092c4891f15dc2dd85df11b620fc46c88b114122ef4089804f0e3a002c27083fd1052123a222ca7b0b762bf422293a7171911162228c24891f02dc2474445888a2bf60d18a98888b29ec9cb8c27088a2e348fc8afd0d822cea57eca7b0aee16ec2ef88d7272e309c071812515a750f4616444594f6175c9cb81b915a62e340158b3914f64e5c61391f9072615dc2dd85df11b620fc94e88d91162235c90380e3024a56049538c29136e26cc6158f0b0a9e1d343a485a102d2059c27083fd13ce1114223848d0c3601a4b17868695a729ec2bb85bb0bbe235c9cb8c27171a2b268fc86fb0d5e5ada55dc31927d12a7e2bb85bb16a929eec2a8c3094cb0e4c0b58b5b30320d7cba9888104ee2a7a530c31522c1297e18c83d491eb16fc1af88f492a304a418a968d04fa0f52497c5bf2b3523a6bab915b2a7d0fbe14f83ef0b11217622884550ae51ffe668839b17911fee0e393d68ff339e410190168dc31b943708fcf2026080c73a47ef9aea370410e8d4c8fd35df484f91430de244e23bdc77b2112424c37090948ef71dec37586e521351dee58b908a8b1344c437486ef22790fbe37386f122690f0607c85e90f29072e0e596df0ef6380a1d6c46d09490ea607a80e71046509a1cccaed10ba2be21bcc5bf0efe1f9c3cf417d82fa092cb454377854660a21b6c739133d0c5eb8f96c0802300440138107048d0b56a3b826e857303345b642b187ea48cc098417b836205ea154d67b24aa0b52103c2b9156106b65f28b7d25d22f9a0c5cac9154905ee0da817b05621fe41bb81a5040e2a8492e8aaf035a1a6c9dc87fb0f6e1cac4b887ff05522b4c53c818b11d10aa63db872b11ca043cb3a41ad834a06b467281a522a6235c90382a914de29ec9d78a7e8553454c46b80e30b760eb42c495a0840f06940d682b102f61fe41bb831706da1fbc1e083ef0552081c1bc983f155d081e52f820715850de60d2915311ae481c1bc8a6f073229b21bcd15311ae038c2dd857715fa0eb458195a086db0694158817b0ff20ddc93f975d2cb60de43f4837f0e6e1cfc39e8aaf06da2b4c4a88ac286db454c46b88b5162225144a0924c840f081c85e8a9082f706d48a782b106da344c0bd81a52fde0ea453c8a7f14ea29ec536831f26f505ee158878d06ee05cca7e8d13155e453c1b687f9062e0ea4921967d23025fbc395873702f645641bf8b050ffe23a490795270d6e3142474c8d722a62ac23ffcb0116290ea6158878d0ff20ddc58c83a92cfa05ccc4c41f183ae07540f8417b862e0fbc12d817a8fdf0c5c9c597a70781162658193a715a90ac60da82b0859758e448c42b185620b2a1bad2192ea10ac655882b115690c1e08d811f0b0e5fd43ab96e70b1247fc8d080291576092cae8826a85630c1c15885bf06ea508c46b80e32e625682158c2b107520c5c5ca85bf06ea508c5b588d686eb16fc1ba83ad835a5c1a1bac2b107520c5c5ca802b035a2994530945717fd0c1e1588375062e0eb43f783ef055224ba165c1a514d50ac60da81a511d22b1c4748c4f11d22ecc1ba831707862f745fe8c0b18a20ac43ff98b1078215fc1bf83070e920cbc2df85df11ae481c3bf87bf01c629b48f797510506059c147907120520d1c82c91f70595302e2df857f0bbe235c903877f1815306e08981110015302e90d8a6c97ff1dfc904921a97fb06b45284bdd91d22ecc62a48e9956206945ee88e917552fb60d08a4e97bb2fb45ee857f30ed2f764748bdc97db2ecc47481a517592f760d681a5149123a6b878bb311d12c0658089e715ed2ece55881ad034a453c5ee970f156a06948a78bb297bb2cfc563857f2cf2235c0718b992b3e310a5d9ca6b274a2a925bfcff51c3a08647c54b7b995e314cbb38baa96ab19fc738944c85d70bac12b4b1b8b9a62e4a7a43f7af82128a1aac3f707ea1162168c177102600a41aa82d131252c465358ab3155a55c45554abbad5a075c0ea8aba95ff163c57f4b058eaa4832529c2011c150c5e0d881a5062d0ca682c833720510c7e2de9746862f06d418f8329035a0c5c5294ae38d1e49143b84a539562294c564d7e7156d294e5298ae315710ca6af0832892a7139455549518d3e2c4453c895312a22bec0b5812d0766064c9ca8b048733) (q (ReplayFast.packedGroup 6 0xaae03b8c6319ce0aac03b8c6315425b3a155c07718c60446a6d8caa80ef2acc03b81b118e501de55982e90222327c03b83f5037901de0888c9f13e227d4197807718a22acc6559223195a00ac1c98c8d05561cacba28b0726de0c641aa8c808557454c46b80e307264a9c0b392072b021d2437d91f911b219644fa89f111ca279c905811319020ffc5648f0f192d0446088838b05f20c544c78caa82230f0c088879b055606f2088cc511956488c1b9948d0a7a32b40158049021e0e4c5828b0706322fca03bc315071615fc092915300ee171c1ea8b072766235c0b480e302225ad2155c2b1002a2acc639836f005632ac17c8c510eae175c1fa8c9f0b0e5924087975f06220c645f982ab060e0ec4400877887eb00ac64682f918a25cb49b7975f11ca320418c872b06ab21845f942f9837a09545a783152e5a5d7a174c1ab169d0ac65a7825583562aca0d4c891112e038c91497ff032104c600a81c7278903561b781bc80ef15fc092838b062a591c0a54027ae221502011c2f92fc900561fa8015291a008a00ad88f07f201dc4a282b1002a322451d8a270afa0d52011c9450562277c4a2802701f20fd4a9c951728f218044a282b1002a183c35282550262009c174988d0ba2184c01188230902035440087c70ec61dac2fc87cf2a8a25540b9919b04ae04dc0d4822704d90fe6c47807704aa1abc4a28027053e0ac400a85bb07f2288c51a85db134610e615581bc87f315dc00a89f706ab09543578027053e00544a2860f0c12513427288dd120e5f9437b86f5037a19e415586d300ee09ac515864d135d09ae1bd958a84ab009c4a2968101e24b7a013c2e913a6009c00a89f6804f009c4a282b1311e277cc46835d128a258412a857d09f2068c4bf425593b201de4a281310b1e13dc1aa4027928a00545968601128a0ac400a860f00ee1a948c0802304ae095430980270fc60b644fb82a500360ca44e64255928a0054158860f0c021a940d1918107ea5234174988d143e287450a8987140e2864272831f276e235c90388e7275e258c51087e30f0e1864aa041b78f0a601203bc60f004601dc135825702e604c42e8852307f2251400a8b2d0f2616e203bc60f004609541b5401d9c6a11048414015826248440db8077003a00544a295af01863c5cc5082b105d228744c38a15074e258427094192ea10ba60d88944836f00544a28f170362288203bc015128a01dc4b681b7143901de00e80150262251478b98a109fa17441fa82b100ee5454a3c81b7077e280450a950f09c243fc1d0898680ef251400a81b112c5007600a8945147e06c45094015928a62143578f17314228fc1fa801514522624516886f23f22594a3c8a26802b251478b8015003a06ac4b9401d802a0f0c4a28391003a0ba4c4286af1e2e6284158807685d30f0c00a8131128a0e4400e857d310a1abc78b98a10ba2258427089c527ce256c3a79515130501de1fa8967131651e48fc8c88803b172c0988945310a1abc78b98a109fa17441fa80270046182400e896d13225454a3c82b111be281417481fb077e28e4519812d0f86147c1fe8579126a400487f880b03ce10e403b8e5c802b2514ad780c3310a1abc78b98a10b0221c41c8801513225d4442789370f7e237e3bf8785148246045074015928a0e44c4286af1e2e628400a80270046007443782b1131625842ef88d7240e1efc3bf8785132a46044c24871928a56bc0618f173142290c4cc82b1071e5d4451b80e312c21384b71486f8afe0e4cbb59503126a1efc357968125be134c06195330bc51b1621d8e608bf304c42e887690ec66112222c2bf20d90df61bd81bc86d709ac0de42e9940a1d3c521426d84da06f658082e9037a0d742228a7b186e2ce4612939d07860df43f1836b23960c545f18c23303e61f46148b8d02d624b436282a5185a5c8c619436b8fc606f41ae8a7b0ea649fc1bf9213305e30ba174ca99136617e41749285167206f41b58c2706ba5dcc53d42e9967229ec0de8373186a16fc1ae836b184e15fc3f584f9186506f60de8b01167106f62228c3705d205cc19789b70f2606f41d88141277621bc00b800f148e556c8e2486f85d206f4b3183b1233e575a174c1bd05d2309c43788df10e2309246fc2e914d121c653d857f24ba30d4482967890df0ba46138445273520ce3c387e312390ba661282e914f620cc61a97fd12ed20ce6128445186e29ec4bb81252362038c46b9153251a2b423a5c8df2cf10ba61c18c2485cb043c91a42c3a48e454a0deca9918464e5c6138a7b0afe04a418a883322a64aec46b88db11c6038c438883f11324f84161926d13660e2c8ab96b507aa05a44da81bd05d204420dec1bd03820b92174d85d137d04460278111005e21c4094881110de09ec3a582e8936b29ec9cb8c27058649b441989b5136526de0e481c713761e4c1ac49b5a72e17e46128a7b22a6309c46b80e302521e4ca848ad29367068c5c642c3a72e20cc0d18b8d14f615fc613915311b620fc9f08111062a04a495d802f11ae038c9e991e522ae5ad41b28169009e0b0c442483383462e346179397184e0c540948a7b0afe0e2cb238b07029600bc4da8c352cf247bc46b816902ce038c08b96b51066013c161c9b3136e0b0a3a5c2e50e960b224daca7b272e309c18a838b131f4a3c583490591ae) (ReplayFast.packedGroup 6 0x293455349e198721f3c34249dfac661a9a3bdc1c307521aa22c4c6f928e6178a1f7c77b07de1bb42c449dd90e214524ecc013062631c24ebcb7b16a1274e8c4920a93a3161cc3c47518ea21d54304854d0f6905263fb81488a7341f4a2e93911e5106f629c81bc84d709ac0de417d82fa06f24e6d61303790fae1f581bc802b00540de47fb8ff606f2165c2cb03790b5616a81bc86d30da40de42d185a206f24e4d3fd037919de33b81bc8a6314c40de49c597b206f24b0c961037905ee0bd81bc93835a6c0de49bf95d206f2394c72903791bfe37f81bc87d30fa40de4945928a06f248ec91d03790ece1d981bc937750540de49b9ae9a06f24dbd5bd0379228645081bc903320640de49b5947a06f24b8c971037926cebf781bc935f4d8c0de49a3b01a06f2384c709037913be27781bc93374bf40de4999ad4a06f24cad35703792646b9c81bc931f59240de4989940606f24b6d6f70379258eb0681bc8c2b18540de46a3a7f206f22a6c54d03791a4634881bc8d1f1a3c0de426384c606f20eac1d503790dc61b881bc84bf097c0de425984b206f212dc25b0379093612681bc849f093c0de42b3856606f2156c2ad03791a7634e81bc84df09bc0de46a18d4206f234fc69f0379075e0eb81bc83b307640de426784ce06f2125c24b0379160e35181bc8a731eac4b64149a63a160c009853d0e7e52344c481490f6e01243c5849f2726258c29c498b827659924c4c01328e21d0c70d4987adce06f24c2c0130e7e5234a38956a93071e1458d497f9e7e1f3c79a497b88e6184a4bbc613246d25ce071889124f125b634f896292d75cdc0de49678bb22bca4b2c8710eed07c62ad856f0ada600200ac01503e11fee00a87fa859700541654963802a2b8a168c01505a119de00a867692c300545e1495f802a2cf20bac01502e9025600a809492b700545124729802a1ca20efc01503bd201e00a880692af0054b7a4955802a5142123c015048d0d4e00a8352833f00540cf4949802a60f24a2c0153125250600a940c8d270054349491d802a4baa48cc01514ed0ece00a83b28d1700543454905802a25aa46fc0152f1d21c600a924490df005490e4823802a493240cc0152b451a2600a86889027005498d480b802a4db209ac01502691f0e00a94088e130054a2346f7802a496234dc0152dd9186600a92ca8c2b0054af54613802a5592307c0151231182e00a93948c1300549504601802a385a2fcc0152461176600a923c8b8f00548e24579802a45e20bbc01502ed118e00a84628a9b00548ac4541802a1852014c0150051148e3e7834887f3314465e867f19690dbe00a856b0aca016c409919100510d56399839b17990d0e00a857306a6065c8ba431d8c5a2b02187c5930eed0c1e6ad8d811b5e358217cc643063909565bf8957041a294a11cc60d2e2103162dc80c50ac61de2081c10300e608e426f8afa847301cc57c414980261ec2041c69b037901de17c89d106aa020c4e4823913fa05244bd816b274e38e42dd89f913ca01dc209895e80ef01dc04189c9047227f41c38355029225ec19e816b1c7227e412a8311274e16ec4f292710e8e1fd496441498106272411c89fd070e0d540d0895f0afe0fe43a589f906aa15fc04189c9047227f41c3878500ee09544488895112e481c41f92290a9a05248a9810f0a7a279212ac1c703860f441ea835d053e4fc40de42398106272403b835504aa08e44bd42558106272403b83550386182c12a89f90a8226c447a895f053e0c44a0293191032266a12ac17900ed08e618781a11382257c93689f902f3596c0de40838106022c4fe408386aa0c1c4fc834312f601dc1c9833d01aa06f4041867906f21cacb5f829f0e12547c1ea408380ee071cb0a894080ef0d5403b85791392020c1ae96ad06de0dfc4fe817912f606845b4895f30c227020bcc0771392020c1ae835504aa18440e381c30c0600ac352826c81070ba403b89c90af20d54041897b011627f44a4802b13b9020e1748077139215e40e381c902f2020c4fe408b81aa0dba03bc25513f21e0c03b835505d206844af926d13820c3c4fe83870a4501de12a835512f615042bc89b111ea0a7c188807712be0a9c4a0899b011608e22bcc25513f115061c283552ffa27e212ac3f5068609541aa89fd05d225ec80a93a709ca137c27385bb128227744f089d72d522792291c3f902761d5caa9832313360a8c1ffc6b71d7d0fe60d0895f038a07241888315138204ecc0743f5860e27221a1c1a3128109569ad860b0c221b5435787e303060df4a348679037a5ba41aa807713ca2774152857709ca0d0a0c1c7e30a7a20cc0c18254860f0dcc183430f8ebe07140e483b502760c3a1bdc323057d0dbe3c996d486ab27ac0d9894084d309a40de43078f1a5b5217cc1b112810ba603b963b19490ac6afa81bc8223225441f8891240e038c953931f250d01de55982e92aee31cc1588c9f03462ea403b8111071e318c65697fd037a32ac1bd88328563454c55988d701c6068c5d4807718c6567c17442ab8bf6510212ac5d30f0e1484419873f2bbe602c8e7837b0a71044603b8c630222005403b8c630f0a0e7c0b589f3055631cc67993a7202a20ec2de85bb0bb2134c6468c9f04aa2d3c092976b161624d4640948d0a7a1efc26d804902361abc559982d192d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a646a58e4d10762104c11920f11521abc2568e732522179410587111c3a020cb668ac6936b2bd44d98acc92670c640928849107e4a6455446b5836648443bf81a7035e14144998a7514b21ad457c49338ffa06cc0d3921123b626d43bf8a4d12662ab247fc17711fe150250ac3bf267d26d60d381af24222e7c3bf8a570d6a2bb24ccc2051c291ad609286b4924b26d44878998919f1a7425448c39cb63a043ce8e7c902345b45cb942e8a5b171429688c711861a0c4928f0b10224b7446795a48a5b0ff42c085c5221214b40899748942707541374a0f88d61a5434d4a07885a4cd2502c5830951280e69c8d370b7128066c88d930b7127f609983250eae164c186430f8eae0c3a337c4b90cdd27ee40e86ad15391aa607188d7109622dcadb854325cd058eb5586a902c527de82f86df20c508ee191823a93e3007c00c80e503465e0a4ecc20b306d07ce17d81f2813310d404c40ab887600e430e8483015527067e184411c1126365578adb07fa2b724c5c5d90fc1056e0fe895911a2056c19649678baa262a497d08708764242109c2131c6524862c9812091fb10ec30e83aa90df1fac43748f999a636c2477d4d91d35125ea61849691bf17642dc43999f360e6410e8f908f4737143738dc08c431744b3b441f85e20cb220ac0ef03710e661118f9a86e753140dc435d811e0cb2160c7f5303907463a99380830b1facaf940d583562d32039c07300260354b2a8b4c81ab004c039817b02820b044ec8c71030a2e9c1ae80d503a10b060398013030a2e9c0bd8c7106ba0b0406a8c61013a49d41c2816b108e213c1888319110246ec49b8bf106fa329c3c1833f00e6004c06a8c6102f631c41be8ca70f0606145d383852c1e09dc3df8ca90fd64d7cc2485870e565a2464e42c180e6004c0c28ba702f631c41ae892d01aa31820e8d27518c1061600989fb00e7035403941838afe4b5a039c37d030606141cd817b00e631d4bfe97251685069663a97fd1686164ca0289f530762fa462283b72011061631081a3030906663f595bf145e23bc99c86cb274506160398aa7034a18820c1c073021b05ec62b4073833201cc310835d030604340c289b1058e03545a04185873207440c2837283a304340c1819900e618841ae80d5030a2d042bf974f27a6540c25788d718861cac0e8818d864654820c2c10d0b7e060c0cc80730c420d7447a97fd274e06141888b531696161c9af410d830606641be80730c4201dc1ae8b5101aa3194a7a80e31122235c1e9987527a6540c93a97b122a655fc14f8bf518a64aac1888ab505d2328464787570582161c99e869d131a2704c43860f0c260434014418386fa5d040cc80730c420d740c688d711c6038c43f889907a610540b58783030510560cc835d031a238c44c83d311ae10540e8c0730c42611c06a8c66831b16fc039862106ba454c0c6917f274e07420c6d72f031a01cc31096790a8e16fc2c9819906ba10543c191b1108e038c8dd922f284a0ba43959768882b0dcca028399854a0ba21b9c0d505422f9a0c6c0730c4259e42a391530b7e06641ae89b107a6063444985a323761e8c0e8c72b27ba035462f419980e60e3c31041858f0626c40b5838522a6235c071887f03074d8413a833e80e70624497852106e606842ea83c300ee004c3a9858700e61fac0d19859286a237c43797690e72622c0e88949065a0ab438887150d3a06642b98aff083d035e04791fe80e70dcc0c182e90b0e05b42ea8077002606140d192372d061cac3a0873901aa01cc305892101ae259c47c8415040e50ec1cc88fd18b5259e2c392370e821d4c2908353084e10b44b396bc924319d40ac85d911062c32039c01300e62a9447e85bf156923f61ae85e111c62264bd8439986ba16f42f088d911c646ec44c956307a60e0c632407389ce01cc26f839886e7062449781a113ee2d4c1b98b41070e23f41ae89f1124127de47e974f11b246ec4fb835d2e4e27c639585872c6923f647e81a3030a14f455a437386e627c40d18ab493e327dc0c4877f125e161c4f8835d0afe12bc395963493ef068c55b49f18342068c527492f8c4223f606a81a311fa069455348fd834623f449793cd15460d7418a9373242523f649781a113f22d2c0d08b3f16820e042dd81a106ba23f48a9921316a6238c18888992f620df41748b510fd650dc1f3492f8342068c4f889f913ee293c557838306ba16ec8a992132d72236c18883192d064a74540837d09de2ad455583e70e560f6443087eb15524de455b936f07fa24bc0a192fa93f315dc2bf8b4a93ef0e0c4fb838306ba0a84b418aaf155a2a041be915306462ad446b878307ce481ca4a872b2a422ada4fbc35d2d7216ec55749f183462a92310c9f10c4127d619298208c43004c5d3837d28962c7c5ce8bab2e9e238c44c862105d203543938b9a8c430df45d5944b173a004c5d38b1f2e9e238c44c857f13ea0d7406a8b9b07ce1cac3108bad0fd66124c3a8b7c8c43004c5d38b1f0afe0df45d5944b173a0d7406a8b9b07ce5c7431087830dba5d3c46d929d11b246ec46b920713ea1d5c2df897d12f242a4bd18db32f921efc39683110632153c3a6865d255e23348ef9289173d27d60098ba7173205ec5ce837d01aa2eac5cd926d13e72c7c4f8c1ab14d527ae63a8b9d16865e8462b49e5956e) (ReplayFast.packedGroup 6 0x25bcc40893519061ce43df84db0d5e3264389846b29161a2a156c31f137e22ea06ac199034605e40398077055a03540d58b1f16a605ac1c287851c7248545a885bb1f562d2a06ac2ad01aa05e406e894c858f2eb406e8ba6855b06cc0cc81a302f201cc1568ba7175a2df42bf90a906321d2c5d582b301061a8c3fa8208855b01cc4dc809d01c6235c1c2807300ee0ab4bfe957f2846323c7d5831e855b02740718891036605e45f8927d195106660d181791736319c1c780dd18c206ac5a0857f024a591c0cc8c5b2afe235c37d80c3055a0b1c5f3831905ce052cb118c58858f066462d817918ce037463081a317360e3c0d58b41058e0ab4abf88d70df6030c19f8c590a1e587219fc1fd18ca318463395030b7a48540b481670b420594bb589352b021d343a4854f2ece310cb23857f138e272c039833f18be62040c3872b021e0de40938bb50d0219ec9f5433f89c255fc46d929d11b219642bf848f22120ff458142e786324a62163c2ad02f2319c06e8c6103462e6c1c781ab1682540cbb589350f7e1abcbb38c430eae0494c2c87f518be1c5462c8abb030a2f9a156c1ab1682068c5cd817918ce0374630833d071e0a7c15b936907a906660cc89bf18c906660bc8c6701ba31840d18b9b071e06ac5a0964700e616fc71c974f02ca235c0c386fb021e030c5048bb50632019c5f382b7279505e60bc807300ee06640d49631194d06a63f581a8833301cc0cc8311055a1fac3a9817905ce4d7c1ec8b4d0626161c395973f193a3184b44835f0706247c86d80e3076a02745d342ad8fd64c0a0ccc7eb02f20ab44fa973f033206cc55281790fd60ab44fa973f0332163403b930526be01cc7a282c705e206cc0d3934b30a65894959879b06be1e0c1c488e90f1e384c1f5829f0e160f34448887f04da091419f816b14d50fae4688a8087131b0c37e870507d50b1e3f5875310de2bbc2fe94890c6a1c14403419980e6066463083b506be3dea156c179055a06840d79405174e313c4228c610f260b1ca848c94858f05e46278bf112e650fa156c17900ee0ab42f281b3192a313c5a687eb0ea601cc0d18ba703320e2c0b9952d0d5e1b0c36382c72ea20e24424884b191620fc45b85092782061c232810f096e150c9434389855a06cc0bc80770bca32540d182c7189e2e9c1c58b4d07120b042c78c7e871305e403b82ad0bca06cc64a84670ea61fac0d181992a5a1abc6278ba707162d341e1838905825d4463f884b241a22dc484832c871305e403b85e5036632540d182c782f203345d342ad8ea605e45278ab10a0a58b40d397ed2c4a2aac5568a6b155203341604199969a2e9cab98c6082f30ab40bc81a103320c44163932d07121a542bf8a4e8d2b4dcc3a58aa4858f05e499681792ef20ab455a8179076a0b1c1af80730fd63dea163c2ad1549066615682c7154a0e0c1c482ad058e59ac1c482ad02f2068434a967911c622641e88711062a0664551471182f206841568a4e8d2b15f42bf8b450ea6460a1c4c07312c60ab455a4375862a4992163d32d02f10ab60d1817883531e1cc4487b0831b109ca7f886082eb0ab440c8269142605d20c2c083055a1fd43884179831a05e4469838900ee0f0c1c782c7076e24cc25580cd03521fac0c2886f1e8e16cc34a80e101de12920d4c38f019a06a435483751892501493c8bea926706341e1817911a60e2416383b7071e01cc499835f0fd6436a499cc5d0fd61b2c57742c7871e1e4ca84802b058e0dd46258b490afe591c9f084af821e263a1bac38f019a1aa45a383752e9d0b1e01587932a1206ac150caab0d522ab20c6c17911a60e240c6835f2e7e01dc4fa8b41024a5d3c46b80e3287a31742f28aa4831b05e44698389031a27d403b8073149e17943f5973f169203343548f3f168e03bc4c8418d871e5ff42bf82c72a060a84257872b2e7e06345f3438982f2234c3f583892e7e27d45cd97e926962c7c3c1857f095e5a1439582a130922df21c4c7eb02f201cc5cc8389126605cc4f980732e9e15fc46d883f2c364f82499c3c32fd2626a469cbab1266326403b8ab50bcb54242d987eb0d9613f49da989111a61792499c0730d52323c55a802b136d1c5628787148d53119c26b838f019a1aa40c893150aa212c248cc7e30dfd23a63f69358915316f4be348638afa4a220f8c56703e1210603b8964847317f411c4011803e0042403d47d04d101f6107807c86fb0df44b543079aba0c1a1b8c03f2d2905f61b8817c8e47072439185408eb315e42dc4729a986492a38bc69f0e511ad63ac88628d1307b438b45e5900e25522ced6ad1289166e2b489188aab1cdc39e8110874b033436088e885834c3cba841e18d92281a088c6890c121eca06ec0dd0d6a1ff48ed81b3034e04441608a7d15ea04942c0921130a62c24563842303c216742cd83a485831ff48ed81b315521ff435a80dd0222476c0d981a70a0a48442c682c1130a2abc535851f0b020494551967f03c3172c3a7855522a104468ed81b3034e06bc2e5850514c6295c52492110b1a0b044c28a5b14a22abc211874f025a07848a840dd836606bc52780dd242258f43fe81af23b606cc04d8a8107261ff48ed81b300260c6449992a702ca17941ea961b022117963fe81b323b61ad41c98933013a5d4418c81250b9e0a7c4da858100da)) (q (ReplayFast.packedGroup 6 0x3560b6859d03ae05d2065c0c702f2037455b40c782f2031c0cc80c7058e03540b9807300ee03741c980cb10ce1424653877f01fa0e9464a40fda5725d5450740cb818e0b1c0d580dd169a04941c980d500ee0e2408780cb193a1a4c08d811f194e03f40338127028e20ec07198232ea21abc06180f5019a50bc64a412780ce15142c092f318fe24c4047883f17e20c640a240fd818e037403b80d5019632741c4811f0236161c29081ab169a05cc0d18179078601cc07e858118fe143c99997f90bea159c214842b11fe05dc4b0836d077d03f606380dd0712032c64e811f0236161c290810f058e06ac5a680d502e601dc5308c4f06da03f42879333055a5fe207ec0dd018e31fc06e80c70196327406a8c8b0712043c0d58b4d058e2984627836d00ee04941c9812710764a1c17380fd06222fc416082b30486090464a81ed0ced049e06e80c703562d34163839301c65d4406182b301f60334a1540fd81aa0db408780c7058e06ac5a6812500ee4a1c173831117e20adc121824103da19dcb2e40cb818e03746458389021e0b1c0d58b4d024a0e4c294857b01fa032c45f88c701c6481cc1186832ea24a9c943812702ce05a4188831917e20adc2d187bd26a21d243a68c7f0486322c1fe852913da27a49a786bd050614b484387f5194d032e2e0852f22120fec06540fd8b82031c0d580dd169a15ec2948389021e0b1c09289ed13d20e4c0338041028e2304090883b107a03f4071920730461964ba892a70a5e44242d183fb0c4e100463f87bd0b1e13d43a48f0f1929032e9fd8c7e818f06ac06a81790712043c065802b07ce06140638b5318aa0c5455e40c7830a0354065802b07ce0e2408780c70e5623940d5829913f24efc626429981960e4c0c28389018e01cc06a802b01fe1cac08781ab034605e403b869302361d0439c89d706f20acc33c826f06d65aac126824b0ff6506c4388613075210c40f782410c8e0c4435786c9160e474a0c2c0d500e6032c1c4810f018e1cac47281ab02f201dc14c8b5316960e4c349811b0e821ce45a883790cf20acc0c2836b04de092c3fd96ab0ef60c8caff429981aa032c01583e70712043c063872b11ca05e403b8abd176a0c4418c8067053232446518bf70e720adc120824303da1aa433b8c9a85330354065802b07ce508c46b8389021e2ed40338abd0632031c39588e50df6030c14c8c8917de0adc35480fb09fa324a14cc0d500e6032c01583e72846235c37d80c330461abc1c98389018e01dc349811b023e1d0439c8185314a0f320c2c72b06f219e4159836b04de092c3fd96ab2c2e184a065c0c70e560e2408781ab01aa068c0bc807300ee2eb458f857f07d6239446b88d911b62e9490391bb107e14843498587023e1d0439c93e117562e642df877f0f3e19e4159836b05960b6c3fd96dd1745031e0d580d5034601dc24780c70d26032c58f8bab2e9e235c47192071132269c5cc98810309032e06395390b0e123c1c4810f0726032c14c8b07062238fa14cc75700e60354015811f00ee1a4c0d58b5105660da44ad82991691032e06a807300560f9c063953900ee1a4c24783890356068c0bc83c313ae1dfc0658b47167e285c60a82b306d2134c26b80c306ba4ccc4098b488197123c1c981a3035601dc06a80c70d2605e44eb8073005654e41c4810f160e5f24188874710860acc1b440c7891e0e2408781ab01aa068c4fc80c7019600ac1c983e70bbe4efc46b8b3f189231349038b0726de56041888c470e8e210a065c9f9163e2e641618ba4818f06ac4fc8389021e068c0398757018e2c7c5d285bb22a6236432c852f07f6032c49297b28197210c9fd831100ce48d2063c0d50eae06ac4fc848f0712043c015839307ce177c46b88d901c6481cc1186fb0cb21414472852f07e20fec31385dd12ba2d1c9b78401168a2b2495a884327f62d245a8834501961afc35d80c70e5a03f496e45dd87e2030c3578757160e2ed49539581062200cc0b3874910861774470855b1c7d17762ee936f13aa3c3c63d45dd93b63c3c6434505891e06ac4fc80d500560f9c2ef88d70df6030cc1186af240e0e4c3ab8389021e32245a59503160e5604188854f108631f42708e3f2d8e156c4708c92891f0e2408781ab01aa068c0bc8bad16a600ac1f38c91157a0c4418a831918aa2fdc4308e3f190a161cb61435d8a1e210c1ae80fa87d701dc8a99679174a1a4c5d542db834605e45d686c131560354039949505b61dfc2ee8bab10ce2e821e6c0d500560f321f3c077063e1a4ca1d43cd991e1aa464c4389931e035219fc073030d0b1e0d18179058d0ab62fa8567085223fa0c2d27d16f903560d5817901aa06140ccc1b3195106160cc80d502f22d4c0d18bad013a038c46b838500e601dcbfe9423195e3eac15640d581ba0cfc5a681990f0a068c85480dd174e027442789370f7e1abc06a8a65030a329a19fc1990f0a068c85480d5056e07f40bc86dd067e25f44bc8b1f0afe0e245d285bb22a62ec446b88d911b6481c8dd929d0eae0c8c3df87bd0d5e153c3a4874d079a5fa45d583e72e3a4abc39786790cba2e7c38988cd0a12218c5d043cd830a03521c4c1a312f225f403980770a525e8c7d58baa867f06643c281a3215203540b593a7202a38e497482ad09a60adc03980771f562d44a1d8c532ed6) (q (ReplayFast.packedGroup 6 0xdfc184839d14e24ca456f4309ad0638ec75d8539213a42640af908685b71fb42d795f306fe60e4bd481b3018e5a0c0d987d6858f004cac542098412087e3f6858d0ea652247a28077018e5174bef8737104508260d787ed0b1a031c1048013043e099c16391690f4e17ac0da81b30ba60b6c04d8835065a23441749285115a2a245338a8510d22a3216dc7ed0b1a17ac06382090026087c13382c7093645a43d38323036a06cc06387ed05b62bbcc0492cd0db2205411e42db8ba60d2c0d383b6858f19ac2e997df0f0e179c93f421f8fda16343a987791e8a0c4410487ed0b1a06d40d980c70026174c2f582c710661ce4bef8e13093e126c191832b2a2e069c0bf85b90f260b6c55a8aa5043e2a9a16dcb4116a22c7c5a18845167d0b1e3f6858d0bd63d143a99489036601dc0638013058e5f7c44686910c0e1b544a442cb949e04940948a6c858f3c7437f935b0e6e15349a785170c82117a104c7ed0b1a1d4ca4481b31e8a01dc06380130a421494c1c85eb0c160b1cb0f82090dfe145a163c7ed307216347a280771116497c3a994890c8619942d885210a4e031c0098267058e5f7c165823d068a061a165c5b10a4206d400981af065a23c4b218256858f160caea42c3916e12da10fca6b043e2a8a160c0732071062e039907082232fb452782c10b7e1ee4088818b154629ac174802b12a6285a160c5bf0efe1e6c1e185d70f7229343f38757064a29ac06382e9274e2004552877500561cacb7d42b78b621aac2bc42b38a42149cae642ad8b923222154c227057d0a66039939883c316bc31a95d50ed61eca0c0c073030214849a785ad05320784150c583094907860f081810a4218dcad3429983c214840c086370a4a1d14104c52103024d3c27f850109d6140c22982090e5611e402584350a4e155c8f081fd302a4e64087812105d2068436b80e105420a646aa42a18db6239468e42999a9211ec6b34209830214849a786370b5e15842ab8f1d08c257543b5849f0f6507860c081e1009614842d88527101e061a0f0c5630aae1dda0d8c0b5005106062d8833f0ac2155c0c0845e835b0894a0541a99d821b7c76241a5a8522a420bcc4dd09ce32520bac55b0abe019206cd0ef1cae089485940d5a8d62e6c1d08c42818f05e406c80c701aa26cc63a40d5818e036406a817518ee06cc63885bf02f201dc0d181ab173a2d0ca1188d70bca5cfc0718c6d287e31120bac0d901aa031c3bf81750a2213f42848c7118da1eec63541758efe05e406c80d5018e01cc03b81a518e216fc0ba8b9d00560e9c63597bf18da06a463781ab1686508c46b80e32a4e5d4435780c3099e1334ad4842f12f506a606c80c70efe06946388175173a0e9c06a8179005631acbdf8c6d0ba201dc0d48c450eae06b42c792c1010e565c213807b0c1e4a4c01441ad818e03640d28c7102ea2e740398179005631ac634936f021e56a20d4c5770a3e0e9c2df877f01b20354063874f2ece24044958b4308421384c318c68834b06cc06a417981b203540638179036631c20bcc0c701b2315c0ba8b9d073601cc03b817918ee06a43f581a482f3036406381ad02f231ba0d6c0c701b205d406a807300ee06ac7d589ea82f303640638c5702ea53545ce41758346035207ec4d7257d03660d880d5818e032e0bd8aa6818f1b740bc80c701962adc07e8ab501aa11e406c8175005629aa0bac0c702f22adc1c880c701fa2ad406581a1149e5d3c46b920702f22adc06a877f09de525455640d98efe16fc49f8943154a0e1c9d3835f0fce29aca1297330342293cba797c911ae1d243a692072f221efa06ac0cb018e03f455a85bf02f22adc49f894302221b7455580d5154a0e1c9d3835f0fce29ac4448db303421a0433d83110eae293c957974f2f920c64bd18aa911b6153c3a4874d119a4a7443140d5818e2aac07e8ab5019604443ab80d522a655fc9848aaf149e4de426b81332b562ab206ac0c702f22adc06580fd156a2aac06a8a6b1c7216840b985bf00e6235c46c86fb304622c406186af308e0a8425a927715525dec06c9667155e61fc4f340d98196031c1e1927301ab0444063875702f22adc07e8ab5019601cc03b81a102760ebc9378a4f01865d3c46b88e3116a481c44c97bd24fa2ab454081e101b20c8c3ad8309059a035207ec11100e601dc07e80c700e605d40d68aaa82eb031c0ba8aad019605e4adc8ab682eb032c0638179156e01dc0398fab155e454c4718899149e04440ba927d150103f619280fc835b1a643fa889b2dd61eda0cccc9906be31720c2c3c520e905d63fa984903c215520a2cbed14d504460658179018e04440a2817482a315fc923974e828b161c2908185019605e408880c700ee2adc5518ab5028a269c2df857d0afe24d45548a4f24525a3c2f08aab09a6135c55685d11026109c0a891d8830b044406580c702f205140ba857d0afe4ccc3a093dd14ad05d65578577028b2adc551987b1569049e3a093dc82231fd403b80730786031c0bc89b301061ecc1dc878b26e604440d0895f01fa082455b81ad02ba555a088c07700e63eac06583c3018e1fd404187b70f6625c418f89b326e61df40bc83b905521e6c4fc8ab7214e444488a85df0382235c90387bf24061ef44e187490d0d032e06380cb156103f62c987f5120a497c2fe860d0221) (ReplayFast.packedGroup 6 0x21648de90f923ba0f02145c4352a0d05560398063008a114caca81be817701cc0e38f3b1d9e1abc03190e9095a02ec72b90ef2fa602ac870804502aa42cc10d82951ffa08b44088a8c82ab01cc02280631b46369411b815510222a341028ffd1af21154ac940bb80e63cec8748ecf017643ba0dfc2951ff902ee30f863b0dca087422181be80c701cc34a8e570c9e02ec87780631f6217b479d804f01f243a4767803711d902ee03990ef00c63ec4327821d0d25018e03986a301763b3c34a8e57005a17b479d804f00c63dbc023828b21de1a0c35a807123e6106a35ac0a1103a1ab405b468380e617b479d86951cae0a2c767864f0c6e43842209777103a2274c1386828d4701cc351807321ea193c2f68f3b04c21a661479034817701cc0318f6f008e193c06382ab01763ff411391fe817701cc34c40638c9e03cc039864f0d6a089c13090ef206a3b3c01a828b0bda3cec0508da51cae03e4874828f088643d4bbb94cf103a018403186ad113a02ecc1384790abb157487046b580e61a8e7fe86998bda3cec3278259050e40d234ac0f30c9d0a2e039864f05161a4e0798e56851701cc877807300ce07f42f68f3b0c9e084406c8ffd04c20a2c81a468381f243a2145c073051e0a1c14590f51ffa60d486c464f80e617b479d906d0c9e0a0c87a464f80e61a1c3418ffd20da17b479d80c721de193c72b804f04463b3c07d836b259a13dc27891b921c211044fd97708d171bc4202468780e609ba341c07320da17b413d8f3a8bdb03bc03990f900e643a476785ed01ce12a407686830a5a43ba341c07321d243842418e57087a031c22e8d0a8bdb01cc07690e920da17b487a86e9080917b62f680e70d06109cbfc468380e603b41b5906d018e1a1a2f6c07301da0dac137906d018e17b434190f50d0f2a3c96690d904f23ff2341c07301da0dac13785ed20da09f47fe81a3295515768dc934f0aba0972340c07303fa08a48778ffd0d4e106e03984350882106c870467b84fa3ff217bc073044643ba05ec0bd1039026e039809b05ee395a33bc0770a810c261848a8a8cbb01cc3da44ef9cce12247364139827219721ccc39909dd1976a3a865d2dde37ea32ec21d130118ae31585fc896f029425b461182325b5a306c2351059180e05085fc8bd717ac8a1913f0dc64262203c039080e46dc05b45fd806e23ba085c0b1021517d6c45860b259917aebc0909d0dbe1bb484f45e5a0d2552483745e18c061844352821e8a931fdc2a4455d8aba4dfa2eec7cf1002069c1df45c9880a253c55843eb87d63aa22c5d1290dda44920ffc1ff1f71158e6668bc511ce2d7a25ac4b50ae515562aa8e5f21fe110488245558aaa397422191008aab10f43624545928e24f229cc73b0e861502296c6eb0de241b226bd7dd09ae1bb4371910e89af135c88645178e721d04309824f0a81144612b86d9280107fe80281ff20ed14165908b228a032fec5988c072de22e0a27fc6eb0dbe431a27ecebd09065a5c86044f58afe492209cd475043604e2277ce47295237ea275c757291a161ca8591e0861f0c9418744e180661104028881b03d1135e3739112897712ec37586e51fa912ee7e486df1f95042e0858256897317e43f0402f805e00cc74944b7805a02da25ad1d52f15123e1528405818e0ba2200c0731da50fae13d8e8e87cf1e4c40043db88821874be88404879b1d84323856f2acd0f0e11496aa87530efc9ed8838874b19c43fd8871242d06f63db81bd0f610e764dd8583266d0e2603b87390e822774218854086f70dfc9908bae86f3099c589826e86d300146b9426980c60184c2595e4843f070c0e38268841f087c107435d864638fa195c3a707490c2654484e115210bde54b806d149d0b6eb028838858f08447bb4203858e3f7c1018e26858f08741028e0c843f087c80282031cc1087e10e8998841f3ee47bf82111bfd077e7e98f8b0422382a0ddc77103760f6209cc20f044a37d2062cf871f9e08447034013836a077c0d98f4500ee031c3f687530b1a004c06294350e7204e42a08949057e1b3417e8d8b041209b209cc0c503be1fb43a9813905b610b43ef88e90042570209cc7ed0b1a497c0ef80c703660afc1918311043e2a9a062c1b302721e9c1888aa7018a087e06382e9034e06bc0d982cb14d6278c556413983be06cc06382bf06461e9a062c7ed034e077c0d980c70ea603143ef952d0f4e0dec1db40c58ea61fb42c6945d0b16494410f82c72e32069c0d781df03663d14063801309720afc10487a7064603143c98138855b59ac55a413984da12ecb0240c58ea657cc39585d3076e05cc78880c50622061c08781390b922d1a09cc139055a32849f18c8e855b246c8bd82ac85b73d1403b87ed0ea650d439c860a841308c43bc41df8412004c13787ed0b1a17ac10482c703663d1403b80c70ea6004c31a877905b623a44a485b30b6e1e3c3c887451c2608a40ef8877094e14dc0c342db9e8a16343f686350bd6082403b801305b6182c25c86b506d50b6e7a2858d0fda0b6c2f58209058e06cc06380130612145c1b587530ef23c7431a8671016660cc36a83db0e8a5e1c17b95f286133d142c687530fda1de478e86350bd6134c10482c7036a06cc03b80c70026174c1b5867130661b543a2864113ba048c0d383e90a6e4cdc25395f308ca)))) (q (q (ReplayFast.packedGroup 6 0x52ec34d953c825f01cc03180d921f205b403e826f04a63ff4021836b20da087c04b806f21ea368c6d2812f03ae09ec79d819b00a63c9405694bb2a7a0b44a9186cf100104be3ee8a8680fb01cc03790f500c61c0c03e81c3008608cc865979507c6067a03ec07300de43d4a698ffd1d9e018c7d88037057e08dc85981cd21de214430f91e30bfa0014050807d02a503660398ecf00c6025c87c806f21ea395c06c8fb104de1c0c09790e9040e10d42898859295d04be039806f21ea43e4381802d00c645cc28e8f3b086a1a5a06cc07300c61f340398ecf1cae00b4031816d012e43e403790f51b46369406c8829153a02dc79d80a50336065caa1903521b21f1c15a84c729762a9c836878d0792200485987010ece1dbc23084b481b301cc03790f51b463694031816d0cda395c767809721f2207c06c870305523ff43538435078204ba06cc073008e043c7678063149e0dac06c90ee825f081c87440d980e6207c42f8e5721f201bc87a806301b22a1c5488a8b0b7a15fc2ef88db107e4f8454181e91ffa190ca58829724de1b4c33a8bce81b301cc0e18e5700de43d40eb841b0d025ddc1208f3b0c864d94a5d875b0a81025e03990f900de43d40318da31b4a11e404b843501b23b3c0018829234e468c40f8161025e3ec40e181bf03721f340b6866d032a395c23d94d70d4e3cec8708ffd0816102432194b126ca08a42a082270eb64fcc175836a832b01cc03182531ffa078c02980811e76065413d906c83c701cc0319467046641b413d827902a7054c79d41bf80e6070c21a81410002395c0ab804300fe171a0b0c07301b243e403790f500c607f40df81b902c202fe0398223044202fc72b41bf80e607f403181a1032a41b413782230416395c1298ffc832b01cc03790f500c659a20b0d66920d9025e03990f900de43d4031809703fa01cc0b0965f23c20afc137416180e61c0c380826f23c2233a04bc07321f201bc87a809720da1c0c06c815580e611e40318ecf000620a48d3812f1f620aa412c8ffd206a0a1c79d8021050a4362097c03725c9036603990ee815700dc31c409780e643bc039829f012e3cec039806f21ea475410f847900c63694767826f06d6000c33894bb1052263c33091a3008e065c0d0932f1cae535c870890f0c6e277204bc073053e11e403790f51d9e09bc1b580030ce220a48d1827b1ffa190c1f488791cae535c870890f0c6e541c29991e104522102037c073025e01bc0318da31b4a025c72b804301563ff411582532b2647c42c886892bc902ae03980aa812f01cc03380971ffa02ae0ca807300de09641449034812f01cc0978ecf01b2025c03786af00c605548368259044e47c481a8d830c8a0a3441790d9027602ac1da86c1152d02ae03980d921d24554877809700de1abc0318da5151a02ac976855c82ab01cc0978063053e0dac2ff828102a7066c86c412f80e601bc79d828f206a0964141906c81b301cc06c906d02a642cc04b817b00c604bc54383c921b205840aa8ffc82c301cc06c8194825f05ec0978063154d04be03980d920da054c85983c921b204bc031824102ab05541418f3a82ab01cc3ae836a82a701cc06c906d00de054c114867a82a7134c2768073012e018c0bd8a870622036483684d31522054c527857f0bc6238c44c828107a1054e039809700c605ec543831101b241b46d18da502a605840d08a67096609f454b8ffd0ea60c940f1412f80e603641b58073025e05547fe412f80e601bc02180d920da018c6d18da50456015c12995930b220a0c79d8131025e35e20aac0d902a9065613e906c82ab01cc8368279052a43647f68f3a81b301bc12c807300de40d40aa82270329025e03980971e76036403782590d310366039906d01b242cc11090ee81b301cc03780971e7641b406c8e5700c609ec7fe80570fc9036603981be812f01cc04b8e5701b206fe17b906c81b301cc04b8e5700de43bc06c82111ffa0984a2a9035051a436204bc07303fa01bc0318da31b4a08b4039806f037e01cc03181fd0086432c02980970b22368c6d2906d06d604c40978d791ffa082c877422da3e21a246c141bf84b240d40cac2891ff901be03984ad00de07f4137815582aa0fb205fc15d216501be039826f00de01cc31d90ee80df01cc877807302f601bc13680ad017e395c2568fb100c6368c6d2861f2a5e214442d91e3111e0af432a86dd086a110487c90e1037e1e5424c822d032a16e417593cf07cd08b603980ad00c6368c6d28ec3109a01347fe92d305260b7486c834b076d06fe25684d309d902fe03984ad037e01cc037815500c60afc1168ffd05120a4c05f9034895b01cc877807321d211563728404843701cc21a843b2a0e43820e6c073039a3ec20dfc70d21f102ee19791b280df01cc79d8fb104de09b405d807304de018c03781fd043501be039806f21c243bc7d881bf1cae013c2208d72837f01cc1378063037e08b410dc15504350fb603980630437461c87c41bf80e606fa0aac073043501be03990ef04de018c03781551cae114c11b8d5084370fb487c415580e63b3c45e8fb080df01cc7d890ef1d9e00dc13790b30436055472b804f00de3dbc2568071086a1154a8390f6895b01cc7d890b304363b3c01b8519103901be10d8037028601bc972445580e642cc01b80a11ef2) (q (ReplayFast.packedGroup 6 0x48e215ac6fb0569094e73082530666389a0e9c64d0c96074a3c8c36b02aa1dd631886a489b71ae426d83770bb6240c2ca88b52fd51cde39b840486eb0dd4978473795521e4439b8c470eea1e523d0c38b2f591dd63d987a107160a943b347378e6e1ed464247378f62004c39b82dd0f4231fc0958c592cc61abc3ca8775054a15fc0118c78870b0a9c52f412b93620e140b5835f0f0623d415397fd245e038c43f812b23611ede1c281828e6f320c39b86af26b51cde64187e31906004c3d08c7f0f6e0a9464186c30cf2004c63f86f52c8a1cda3dbc4df0e6f1cdc63d47b18f622e7a0dcc17b03710ee60bd83b88f6b1ed43cac79516891ed63d88405173e5db43d9d64118fd1ec60d18aa88f4f0a9c19e47a182f631a23cac1ab15511e460d18b9e8a5704a418a85c305d249acb53867f0b42168c0b488911126225407188b1237620fcb5a879f27c2032424ac52b18361254414970a879f0d7c58782a5079d1df62d9865c8ef7067c200848307cd1dd60158c7e8d3705ec34d4773875e0c1231cc0770c711d9e096857f062a53e20f8c56103e11d8643583648ebb2b8410344638e46118a3add017088240320ddc17b03750f6e81383db20451d460b984628e9f2dcc5ed809d19c11d360bd8c708e971d0439c824b0ff6184c0f782408e931f8c39b433d87260cf23a3c17b268d0cf619e83d4865b05ec196474382c24734b90473ba0ee38b422090728e6f4d6c3c386c308f618b439b80770c151cbe03b8017001e4fcc27447158b6a0cfa1dbc17b076d1c4e85f90c509123af2388c06303361b7c15e45e59d723ad43ce820a80e701cc2f2465180e61942386c0732c41178603985e083c301cc0f0437980e60de22f9c0730be51c2e0399032837b01cc0de439d80e60e7216dc07305b50ea603983a88e0b01cc509470380e62462380c07311851bfe0398a148df701cc4bf46e180e62322182c07306091b2e03987508d9301cc4d746c780e620ca362c0732d7d1b0e03994688d7f01cc4e642d580e60b5235ec0732bad0fde03983f68d7701cc4e4453180e614c232bc0730cad1ad603989c48d4f01cc4b046a380e65ee206dc07301b50a4603982908c7b01cc31e414d80e6053234dc0730f991a6603989568d2b01cc406469380e65d621f4c07307d11a26039929e8b3b01cc2ce468380e65f02340c0732d1519ee03989868cdb01cc858466180e6228219dc07306750dae039836a8c9f01cc941463980e63eaa190c073064117fe03997f28bdb01cc4cd45e380e64d0a2e3c0732c09157603997088a5b01cc4b6451d80e65ab228cc07329f901d603980748a2701cc9e844ed80e62842274c0730b8d118e0398462896b01cc76644b380e63682256c0731f5d11ee03987b0888b01cc86b441b80e63cda1f6c07321a50f9e03990e487c701cc72843d180e6419a1e4c07321b90f060398d9e86b301cc3db435780e61eca1a8c07321c50c2603990ea85ef01cc83742f380e63962168c07321e10af603990fa856b01cc79e42a980e63eca136c07304d90a4e0399064851b01cc86a427d80e634f2137c07306ad099e0398e4e84c301cc873425380e63952119c07320d508b60398f92844f01cc834422180e63fe210fc0731d95086e0398fac841701cc755420780e638aa0f4c0731e71078e0398358839b01cc1a841bf80e640c20dac0731bc106960398e40833f01cc876419b80e643ca0cbc0731ffd06560398f3e831b1b6c174418788de581a0b0c46b26d50556039826682a705c4b9d412f87626142081ce190dc2072a06ec4310ae6018432340d98e062a3a05fc3151a85026e30f82050ee5025e0399703030d024673e913f0422406a00dc073003501f63c9888280df4c9ca1e406380e601f403187fd21f1018e039807d00c606d40098aa7012e01bc86c8a4d071e29fa037c09700fa06d400983bd00e601bc87a8da31b4a01f40b9866d06fe025c03181b500262a9c174858d01220d2436b86d3077e5b7487782f324be21043fb872b09da17a4378852d07a60afc0aa88932376263c3d0818d04362bd204bc1a700f90246039806303fa05ec048807300fa025c3f890f8812f05ec0fe807d00c62a9c06e81af017e476c04d8af680fb05ec03990f900c601f40fe80bf088a025c0d0807300fa43bc0398063042e088c10580d8817f01cc03790f500c61c0c83690ef0446082c10b80bf01b3395c7fe82531f61025e039807d21f201bc87a80630372025c381906d017e43ba04bc07300c601f40fe8091954e0ba4153844480fb01cc04b90f900de43d4031810321d21c0403e8a8715222a2c54988a911ba241ca8c407d80e6018c03790f521f2025c08190e901b23cec380807d0372147421a81410122395c000881d0d5a2a74767410380c601f40dc809709a604bc10381a52a36040a097c07300c601f40dc809721f201bc87a870321de04bc1848a130a9655648708aaf131a10ec47e8a7315d62bc49f291f909d22bb2097c07300de43d487c90ef0dba018c0dc8141086a04bc0b081531521058603984350282018ca5a81538122615c72b412f8372050436593d5154e2a4454b81110fea2a5203ec1a100f90366380940e80fb01cc031816d012e43e403790f51d9e036403e821f20da09bc1b582530ce23ff4097870121d243bc47e827b21c23cec31b80531e4a) (ReplayFast.packedGroup 6 0x69c2a487f324a629aa11fc0590222268c3fb878d132a1cac0b9833f021e1cfc55788e5156106be088817300b20ebc93182cf0a42161494089670b39058e5558ab1154604ce3688404825f4864abf411181960164088801304d619e49ad86af0e922ac42028aad0b925472088caa5156e044406580590f0a04bc0998a4f15622a8c2bf920312a204a418a8931155e20fc916853c826704bc55b811100b2104c0d08aaf02c604ca097c405156e04bc02c81af052e1cdc430873f155e08fc8a94297835e2adc505823f91ae481c9d741af82222ac20b1d2e92a0a29e2099cab7022229b455c94d5158504be55b811101962ac42028aa515021e141c382a7025e29ac0d08a4f0fe60ffa097c059067a535418c8aaf0826293a088c111156d049e2c1868682232a6c06382e901962a940d78a4f187a027202cc0591546049c08882970282004c0dc4127852e29ac08880cb062a0a5c02c814105962adc1c68ab5134e24c4439968d0efe4a9413d8c148223293c14b8a6b02220e4c0658ab5080a04ac552411182e60444557811d067d04461c984c3018e00ac065915311b222c446b80e30aee2ad42df805912862a8c202893f15565a0c2ca91572d6a13941eb867f00461624246816702d2032431d86b10c3a5ac204ac6872ba60552044c0810e6d016614b8a6b0112004c55b80590196022406382e90b1a1d5c92983110eed01660448013156e1cac02c80c705d20a5c55a8a6b1556171408840598e56049c55787390e82148403b80cb0112004c09f80c705d206bc2e78757052e2ad404a8059025e224448f8a6b11fa0e141918133055a05cc4c789412a0e27bc0f685e9048208fc13184a8826726f41e985992fc25d4a097c0e301960224009813f018e0ba414b8a6b11fa04ba093c0cb0112004c09f80c705d20a5c55a85c314d62adc47e81111556049c071812fb04645bcba886af2f6a2ab2093cab50196022400985c3156e04fc45f891f07be26f4087898f055904463bf867f2a6d02260638ab501960a5c0dc81411562044455b85ff0e56032c55a8ab10b7e058c14b81b900ee0c9409987570ba6193cb3c88d92376487c26287930762598c35e812f1a7e57e48d085f5059a049c55788e5021e4d4c04486a682c72ac414b81b90282032c55a8111156e032c55a8757052e06e409983250ba6193cb3c88d92376031c2df80770b260afc2ff872b02c6487c26283b12cc657e4186864311161a1a327c5770afa2abc39b852128f22174c0945ff852e0c3c0dc44c581962ad42df8297055a2b5427c8a6e872706bc558438581960e4c20283851501130e14b8a6a87af1e043968a9e852f032c0d38ab1156a0684527829705371014ba788e31132617214bcaa301960a5c0d381a10d350a5e3ab81a1149e243c55a85bf05360f5c1bf8a452e9e238c44c857f027605b42ea82970ebe193c3c996630bfe031c16684c30d5e145495e81212a7a01242029683098a130401184a315551d7e0d384c7818e0b663fe801a852f0a5c16c43d78afe1eccb5c42d98722131a14bc16d052e031c16c933906225a0c1eb42d9876a175408382d91b6a458caa891d72661131e1c18ad885372ad41af890f034204ec2ea8799154a2adc06384052d0649bc1d7864f2cc617fc3af829b059a131c0f285151e36263c1918345240a2a0415f88d08f33293cba788d7240e1e62487c1a715611e663cc84049213031c3fe49058a6e1dda480d26525e11c4e092857f063253e2213c4270e6d0a6e061875f0ba6598c35e86af048a131c14d96d90e2523fe95887368f43043c19f47139416454c39b825d155d04ae3d0812a8d4b3f1c2fe8ee481c306cc0d3902101c111de35284772a4516562d085952602455a100d0c30402403a27ec4fd0e2505ee0bd94ca8a0b05ec282450182f614022eec17b0bb9158e0bd856286f705ec1bd43a982f60ea20adc17b02b51bfe0bd86fe91f305ec47c441582f6105220fc17b083d0dce0bd837291fb05ec4f2435582f60d521fcc17b07f123d60bd979a8fff05ec3ff48ef82f62952399c17b0e6523b60bd8a4a91d305eca7548e182f62d5a157c17b055d0b7e0bd82de91a705eca5648cd82f6501a464c17b22bd231e0bd8c00918705ecb7048c182f6351a45dc17b19a522de0bd89ce915b05ec60248a182f6268244ec17b14350afe0bd82be913705ec65f488982f632f2441c17b18d921fe0bd8bc490f305ec65b487782f633d2437c17b199d219e0bd8b6090c705ec65c485f82f633f2426c17b19f121160bd8d02908705ec67f483d82f633c241cc17b17d120ce0bd8b82905f05ec601482d82f6301a411c17b1811206e0bd8b5c903305ec5b2481582f62d8a409c17b16cd20460bd8b30901f05ec658480d82f631d2403c17b18dd20060bd8b428ffb05ec40047f582f6341a1dec17b07791fc60bd8bc88fdb05ec5e347eb82f62eda3f3c17b17951f960bd8bcc8fbf05ec5ce47dd82f62c8a1dfc17b077d0eee0bd83ba8faf05ec63b47cd8c2613a22aec55d22751efe30798008f7b14dc3a247bb8b1e5f523dac1c52bca183ca8841818a42060448747b3818e5a0a046c08d0e6d1ec622e8736896316cc1ab432b871e033426f86b9262606440c793150aa2168425842c38656168c066832b2a6242bc2cf884b0a9e0b0a3cac46b0df74df439b406f80de))) (q (ReplayFast.packedGroup 6 0x21e04380588223044402c408f811e016203dc07b00b1023604680588a13142402c45078a0e0162278c4f100b113ee27d805881f303e402c40f181e20162079c0f300b103ae075805881eb03d402c40f781ee0162042c08500b110e621c805880f301e402c40d181a20162073c0e700b103a607480588347068c02c450d8b8a4cea281c74f10850f3e1c183ce856f16ac15b44f78ca620ca279cde70f6113ae3cc881489c30e2c3b344db8546136a0ccc19911050ca6194818a895f21d420043c1ac1e1d321a7c583078108462bb86b081fb084427040258b7a03f2008c0250021042e1a7810a805f00b4017443582f623e220bc435082d107621a841c883310d420c446188c21cda22cc4590e6d116e22d87368823104439b445388a61cda204c4090e6d1036206873688ef140c39b445789ee1cda043c0870e6d11462288736889f113c39b408f811e1cda207c40f0e6d102e20587368857115c39b407b80f61cda214c5850e6d0ece215873686e710a439b436f8b1e1cda177c39f130506ae0d5805885870c541c584af160d0a5e1d986c284d31af40f183b1229509764508e7283bf077c3fc821d122d08de305966284031584b0141b98e6e143402c414984d207da09dc6c1058504d62c18296810301fc0e18637269e46e409d91e1045218e439f86c70a7a1b2c2758081244e1e2405784290c8e2b9c02c40af8c1206e2040d34f0e7e13ac29e86c722ce097c04085d50b561bfa040c04b0c6e4d3c39f916704be1a3c3c6813b09d6070c36591e10c72052429e8231010246e42c2818100fe02bc227825d020a0dbc09a92c11242005c23b41bd827a13a20dcc54d0cb905f60bf815881a7034c02c4157a0c227dc37186ed219904ee0e18637269e46e42c2813a815f16140e1880308c21c5c2158107005205c40ac80af01f703ec02c41358a3606e4aaa813482771cfc365877681034d3c040853c812716ac19f4081823a4d3a03fc08102ae0204022854b00fe01dc274408180b2020406b80f30d0d020e1008fc6810360ac2288453008a13cc06b873f00ee161448c80810c2a024c047895b03761ea4363807b011e01dc29080830f8603cc07385ed0dae465c125817b060d024e03b80810c2a161429088f50126097411b82ef0276183c0be8373121e0de2040c585246e01dc290869f0d1e0cb40de808f010208dc3d488f513ba0414014919702a9248691b81a327ed246634f85850d1e1cfc420490f8f524c7247ac5d50b9e06e206bd1b9008a18dc06b8058894316b40c084a088bb389421d84431c4510f68239043087a389a209c45d0e6e23d448784131c61243e21d84431c5d23d622e88f50e6d23f63288e3691eb4224719843d2101197e624865f23d5231624f96d6914344cc220911e911744fc439ce7d088244a2432c7f319292186220858881973b746e88ee508ba032a42eceb321261224840481b8f762414acc437b86f60d52405ce8304f63a523fbc40511062d24c2e8c4a8fe71014272986a8f673074ba58d2485d30ba435c88768f332ddc1af8b588ee7041c3af87771c7e5f0a3afc587124116462c887368eb72064422914d11111d06450899d06be26b2396c6332ba907fe0ff89d928c11c8632683999cf2593c7e94213a03e3c641479062835b0e640d68f9b042638120f1c17303c51c1e8fa911a8da339d421e91208aab15543d84355a98e0d5447a46bfaa6a1cda358c5bb11891a6e1af8bf4872f0e041cb88328ca72e241af8b808ca3425422090848c9f04342cac74d1002060c3ef42d3824a55a20d0c1a100c507be0f781eb01aa0edc169864f06d64b342ca464f923a0bf439093768c7715042ec873926ed17fe3fe873f22cd17d67f990cf052a3cca1c9c5d30725178e01587de803b007484945c98a8a0ba40d086ed0dc645043ce848f101916a62208e628b2b135c174458d8ba616a43fe873f132915266f88f4f08823d7a287c5eb080913163ad8e1c898723bc20244b38142194a22fc1c30e1a4c4425185ad0b4e12a42c1863108da1ff42fc83ff2d3d104e83f844121110ffe2c3887d0c25065e4ef8002832b065c0ca827b031505465c48b1d02a220ca1f7c32f2bd90f069ba85e3067d0ebe22f8736836706cc02c40ef81de016213ec27d0782110425943938f2605cc8f642f78f8e1ff2119c78d0ff906860d082f70dda0b420d7c207035e08ca1c8d1e10d0d03b60768058871b234469a8834870f1a1c3168094870b1d4c484435190662044456975f10590c964058058861b1c1c3fe4247876e232412342f397ca101441c8beb165e1b445f842cbae521ff215fc8ef222d0ab67798f650c063f6a14bc7870cb908fe40d867f103106be22083d0834f383c2208fe683431b8c36f823282c70bcc1a8844105a1051622e86510e6d04fe1f784048223143c39b40cb88821cda02cc0cb027e175c11f805902221e340a28aaf291a14f420986bf2482293c0dc81af02c505162028059022204fc2eb915311ae219445a814511e2069c0dc81a12e3e29aa0d3c05902221e349378773156e1ecc061824507225c320a2caa3027e454c471889911ae22d420281450342617452741a1847e016408889b303422adc3a48b10828b04fc8a988d712a2483c0a2413f80b204444d982e91562004c55b8297027e069c5518a6b0f6649ea14bc059027e) (q (ReplayFast.packedGroup 6 0x1aea1eac6e708090f162af856f08b10e3623087b1047a10a49a7438b86fe0ccc19ec6bd00210c8e1998010863f0ecc35584608617109c173c0c70da90ade19b8010839b598c008410d8dde101205fc6ab013102d63768404803f0734008c10d0366318400f915311c622642818011034602fc05a927d178104de213845708b502d605f81b318c2004405a813718cd02fe20281b318c2007c8a988e3113202d4281801103460a9cb3783d506fe49fcbf481b318c2007c8a988e3113202d4b53401f816a140c0d98c610afe007c0d1886f177602fc18f85df0477238c44c814bad4e101209bc33d02470a9c20240bf803e02fc659875703462eec50680b5036631840088503024601b41b78059026e3384baf810f05320cfc276870d0b56112a09bc1a3003e2eec43780b5036631840088703080a1e9c67141238a06068c00f8bbb024a21bc05a81b318c215fc5de814b0b32165c2df883b19e633843818ce2816b004428183190219007e00f8587016a048c07c813703e3159c2304137824603e405a81b318c2194c00f8587002207f409b823b067e0adc915845b114607c215bc0b5026e08ec19f8587036631843298757120908ee0d98c610ca61d5c03b85870a4200440fe817102de05fcbb09517236610443df4137824603e405a81b318c2194c3ab801f00ee1ec4208813702e215e430783b30a2904de05a801f024603e43d88409062204dc06389d10622148400881fd0b0e20d409b812301f2161400f80b5018e06cc03b826d0cea05643d881df08c2103c28d87fc826f048c14f80b5036631840d185030dfe1b1c29e8355021e2c1c3f58bb909ca2402091c01103fa161c2c2801f016a031c0d98c610ca61d5c03b852102aa1a1c35d96a12b9e03ec00b800f00b213a433d948d071a206a05ac4050022140c0d98c6105ce043200fc587124601dc00881fd0b0a140c0a080f501e60554343866b2d4221c415b833f003e54e405a809908a210243a380c70cf502d600881fd0b0e1614079868702aa005cae7401f80ee21c42c3852103fa1ce429b86770716026402b8c210d5500460d1850317ce02d42c081b318c201dc3cc87570646007c033808500f200441e284e90e72228c08780f3047608ac09b830b06fe048c0a39647173508ee0aa823b0a2d004600f80f317ce007c042807700f215e419f8be7003e021403b80790af21e6419187570346140c0a093f30242183c2938011020e234c11585d305d605521e2cbe731021e62085c3232b65007e281814102161cbc5f3847503ae075405a801f01520f14a468c64803f2f9c0d980b518c2101450588d701c6140c0d18b9b024a0434085801f08ea075421c8077064a50f462e43c597ce06cc63085bf016a101450588d92376139c23a81d50216005c03b84e9021e140c0d18b9b024a13d408681410e5e161c0eb80a918b648ac33f872b2ac61e7c1e2950282172f9c23a81d500ee1e641ed843906d60c8c3ab85030282042c159858f003205bc360817b05d5163e03b879917ce0c8c3ab8029310e5724af6410b97ce10e41ed836b08ea07543cc83230eae01dc19f84e90216621a1edcbe708ea075403b87990366318405a83db0b060204202948d18b6317c8bb936f18ba043c27480d30b1d0f6e086847504be19e45f381d500ee1e640eb843906461d5c0d98c610a0602d42c081a318ca16fcb3c88d711c6237420280e31132241c273848f2a961bd45cd8649024a09040f681eb0af200a41c7831700de5a9c27c85272ea2319c62e828f0bb2496c70f80a90c720f6a23acbe7087206cc630865306bb0c8c12140b58e9e0dbc05a86b10e560d743cc40b5811e10e41b785b10ca60c8c71f8241048618d40f681eb18be01dc39c833f0cee14dc30985170f6211d407780b48b63023c21c807706de02fc2d885ab0b6e0de40ea857907661e84347880e8f431d5c43e87968d63023c21c807706de274c1fd83af0d621e841d985788f431e8447244e589ca10123e1c0a1183620a23ccc0bf18851d9e33f8404817f06cc05f810c8e9f06cc630474788b201fc2304585a3c214ecb55922a889705bc20680290c1e1612173c06d1416139c32688db253a20fc22582e68e6f11ac23b4725808a106238bd05f0dd2430a382c67f1f111bfe204948c8ca7175c329810c8dc7109c22b84ce8d8300a430795d88d63003c38281d52b9e0552347c5d70ca702fc62146398aee050c97a88e5255a1e74430836e864b13c419280fa8c2b11041d7460989ce1934844458f885e1e5a2c2c3b30ae502fe63080bf0a0706ac5a044e18dbe101223dc42708b10e2e1b9845887031f8c3c3847a853719e41354129884e133a05fc29b080a02fc094850303460c545dd838122a504a620281a3017e0c54094838b0b0a163c5dc834f09a613822c7c12909ca138694784f48717101405f857f062a5d9c1c58b07021e0cfc0b2915701c6235ca268a0b085214ec20484e10d8e336a270c0bf0536140c2c2438191c6226491040bf8702101416e82a5017e068c270874717590e061c08503891e13821c0c4050346123c9368381062a05041ba83d509a6139c26f84e51122225c5eb8bd301c648a423584a322a61024281458583462efa1ffc52107fd152e1b7842708c10bfe17f872505ad146e1b985d888ef109c265405988ee016222bc45700b1) (ReplayFast.packedGroup 6 0xdac0d181c3269e0064040818101ae03840f780290f2e076a0f7c1c3030218dc02591e100b64d3c054842900be068c21c836b01f6113c22b80810222035c2e981ab002e093c8cb84e90bf261cc07f988127ed03862e980b302e60d2c34940d786fa101200cc019023613a202fc0d700b74784070807900b60cfc2da80c701c2006431b804b010247840e1805f03e2129402c81b308720c9420e9761067e05b42e3898f072e1ff43b581ef04810e5e00d898f067e05b40cc840483e3098c24f80fa80bf038402d833f012618dc0c081c301de4dd4348868d10e221f202dc0e103564af429b80c7003218dc02591e1038605fc0d9843900f20c940f880fb00be016c1cb869110e227742c6847e872f08c41cb41f18386478421c80790032012c19281ab257a14cc29b8405010218dc0c0849f093203bc0f885d306fb1ff41f641f180f210e41b581f10b720df406e82f708fd0df60e185d90ffa11fa0f8c5690e1e16e4114867310810386063804b0c6e070c27481f1083a184c1458081030203840d181b32386097c0a9869104c6101408d81c301a221c423f87fd0b1a061c3e387930f92458c0088199061201cc378870a81c310140258637038613a40f8841d023614cc30981ab010247840c0849f01ea0df42b5856f0ae2061c070836b049606cc0d1832527ee0d0c00d81998022066443483a5afd21f7a1a1c7fd02161762070c46f038609640a9834301c210521bec1c3009618dc27481f1083a184c24f81ab06fa141c0e1804b0c6e13a40f8841d0c260dac125824f080a046c2998579010247840c081a3064a0e9421a83bb07db1b5c2f543bb880a17e4b9585ea874b0dac125824f080a21c43fe858d0ae65cac0c384330f92042c06a84d686fb09640a980e1034610520f8c05907760df42ac81f086fb012c0e184e90812053c0d58579018e0e9413183bb01f612740909205010247840c0811913e206cc348825f084e4bb4119801b003e1f541be86d28777023c8f043a5818e478411892b908720e5e1b58d8b027d0cee11884a508da19da19bc8cd03910ade2248543089909c63ae8e3483f30ec40084081818202020d2d523002105de19d87b081e303c47108dcb080a069471481771c92097c6fd8e47035a1bc430f85fd1c8a03bc0508dde82ef06947148177080906961cb80f11c42096c72484050dd6391a0bbc6ed1c8d03c6138824503f203c40aa81c31a760dac332863103460adc3218541034a00443a88177060a267ca3f83bf01f61f3c1c986fd248652420d2c1a5065e0ccc19b8e43259e38f215bc1f91c8e38a470884050de2391407782871bbd09c612281f901e205540e181a50c6a09c4120864306d6199439182b71c790e8e3a8801084e303c40fc8e29074609c470843a3a96209d46ef41f99c8e07e472484050dd60e5e07c8e4483f3098c6e58dfb014a00dc05b8829234e07e472340f19c9603c472284050dca391a078ce4b01e209dc71440f1848a03c41cb439d814a18a44d543979bbe38841478e4a86471ec419d81450aaa0c14191433b88ba10f215bc751056d099e133844107d9072619d801f8392007a1c8d053066241d2184c07304c21b9c184438986261d3203ec5af015a01f21a9c0b3285a0daa175c80106be2d42119c7fd06de1f1203ec2eb00fa08ca1a7c0c72b7507261a783a2831b3474108818c833b07240e3851d00220cec0ce834f86660cc4815419d8392071c28e801107460cea08ec6ab10fa03ea030c0612a71042603c85ec80c314dc9888077023e181425185a70462184c1c4860f021214843aa853508620d4c03086ab07fe11acbcb811d01ba0d3c900832d02721de45f280fb033a03640f18555072e00421a7c43901f508c630385fb018208c43a29375095214dc19f423189520e441a781d50942129495c85a70c0a17ec3aa87bb108208c411a836b01f627c443e813087230d3c21c8686869f12a48f0826d069e4dd425292b9067e012423785a70b5a18142fd80770356095c1ce87550f761ed41d280490bf6191c06e8390874b169c2d686070bf601dc1d280d90c1e041416b8682873b030402486070bf61eec3de81ba804f181c2fd80c1004d0e461b9861308390df6060836f08c2116411a840912190d3e1c884a8826b3d547a886df1ea50306060858300ee12945029375069e16b42d3846d09621df419f86010ed21d8c024828b06e6214a060c05906fa030402581350c6a0a2c29e841c856352943768e3683df01dc0f741db876e035436c84d681830e7409a876906fa160c04b8047026a5aac253846d0b4e0e7427a80c104b201dc07a873f0ed618040a781db048104d609a82b106fb03e409342b1a3c21b2209ac0c706fa62042028583026a0ac40d184f108720eec9fa86d709ad0df61be89890b061df42538049083a10e4296437d9312160c3be84a70092265403b836f0812113c205814f0d9661ca060c58306fa016423a85170efa030428181d7083a129a281c58306fa145c3be85028a2f0df42c185172d56478404b44758b0e0df42c18475132a48ac3c5863723c20dac118884088eb0df42c184752b62145e2c1843906d514561b983ae8a074784253410980ee0424307880889eb160c2d68181094d11d6a22826c80cb0ecc032444b9cf61bac73b44119e8640ec1439002881f0dcc23043db865e))))) (q (q (q (ReplayFast.packedGroup 6 0x137427383090872012c36a8c0f0c86077a072c01909525e5c12d82f901da03cc191817701b2015626282870a9100660d18195018e091c00c870d09465e5c0bf85ad0b4e11ac394863f05ae01544f880e50ebe047202ac1a300321c34251846b032a031c2d6817f2f2e1ca432183370366084c202805504be0f045478391058e137427382a510ed0f06109825f094616b4bcb87290c8611ac2c1840504de0e960cc832080ab03ec0d180190e1a128c23582d7032a031c2d6817f2f2e1ca4321863f0dae0cdc2d3810f048e06cc1098583080a06ac16a83a507ee1f6c08386a700f2015408e8a5d0ede2564037cbe500be04b401588ad00de303a1d2c24705aa06540638019094611ac19b81b303462a3c18f8391925e426216bd501008203ea163d01120920a1c7ac4019832a084c332804b02aa0fa40ca821300320fb2123c19504261a84988846f09da060400cc5af0031084e1dd84a8832b016c0d981ab034606541b581550d3a012c38684a326225e5c235821308be03ea109c1b306d61a742c182cb02aa011c3fe86a103561b1430682132cc6078c08388090ee5084e02381a3240201e41158613240a091a05fc32f074901f603e80bf0425065618481b307d20b1c25184a9140a5e5c467867504be0b2c1a386c506120b1c25486a1119e06cc50287fd05ae598c251846b262206ac0d192bd01ca03ec0208195071a128c23588cf080a0c7c1c886b9192a00ac5d143918602425421d908c863f101415285e307810c0689190850de244720cac1ab0d8a247491d876b032a571404c42d780c218ea163c2c70092012c3438195083a148400c4195818e06cc1c8831f027e016c18083c505ae160c20287fd06de1d4c0ca43c5863e1b1427481ab24ad092e1258010872301ec1d9836f08c10c7e043840d0f610c062c185d312110b5e36284e9027e0b5c00c979685af1b142bc813f239e13a42c181b300b6068c08c87b1078a023c90083910d421a7443884050ffa0abc1b79663005654440ad82a5106506562e9813f0d8a0f740ca831f081e1ec4206840b093a15e446f419580b604fc0d586c501ce01ec34c8087011e0654b318d6b24020cb40ad82a91fc2418c14a8f18832b1b1430c85d3027e0f748e7869900220e44bcb87c90f1e102c228819505ae2dd4180946c87bb363c6c886e51b2d0e4658985ec832b01741ee83910dca415c198907a817f1bc4af4407d8e2e433200cc04b02aa0c24024817f0b06031c31781b303561b140ca87fd10e21eec2e9811900fa0bdc3c980fb05aa1aac00c872f017e10220cac049018e18bc0ca841d066e016a0cac17f0c5e1b1429b81950b3611fa0d8c42f01a6132a0cac0490d8a1024025815502fe160c063862f0356068c16a86bb086a005c07d8119013200640ca81610bb21d0a0cac405259a06640ca401981ce127436286990082023c317841d003206c4309824b080a160c0d184cd033201721f6c3bb093a18bc0c0c17f0092031c19b94c303010eee0258686866f016419b870d09465e5c0bf85ad0e520e361b9837d86de116219bc1ab081a102419b852702420a6219bc38d0cca01641b783370dae1b4c39b80e7081d0cde1c68409298610341be861108160cfc1b783370f1e1f44305814f2e550eb6008839b09ed0df61b7838d0b06103419b94c30366068c0b9857906fa03541d9813c871b0164252891526ea16b41c64397809619d4136437d866e530c02c840d06fa15e42db937500f6012c1bc80ed0e6e0bf417c8175081d0df602c837d122a0e36118872886fb530c204840d0c220bdc025840903560df439782d486fb016407680f30e6e070c3ea86d6866f016436297e301da1cda17ac409081a149c14c81ab024109566958bdb10862dcc1528712833b10d40ce8741076e0bd412a4325866e0042184c69107590c1e29e87fc85af17e432382d18bf2262a163c62f027d0aa65f28b2f062a20e20f8c62f03e1095ec5588ee827b04f4c25424f8a721972119d111222e1b7c88a4203840637dc1638f8c839337143f78c10822b0454af241518022044634d883880bf05445c3400f8392044422b805908a6012c07c80ef00be055434380b30c5e003c3d4824f11a208f40f88233298630446bf8d9904f635a2127c1c90222115c02580f902aa4b34343805900be003c3d4862f016603bc0d181f10466174c2b480930092206c47483068467548c58941f18a424fb414c409d81c6481cc088b8b1046027459b400f83920164025811100be4c8c0d1845701f20554059868701de114cae78435001e05c446281590f0e0ef41aa81c283df10041e38eba83b73e841e382a8839303e402585310d0e0554317866b0152003c024898f04ad070e7de8edb1e8e444445e8e648303056420e40898d6e2b92039c34d0779017e07c86870c5e025202ec30900e61bc437482d080b71fa4202404b83660174131808100b6097c0e1804b0c6e4d3c00c80a9085206ac8f08181018e56eca48944322ca199c0e481b1076602243cb82d703c6068c00883b700bd06c62bc81b08393524420281c90af247442ea856b0ace105411987e8839310a41d9808901de118202fc2cb039101760d991e108720dac02f81c3009618dc02d934f003202a40ed813107660174077838c83b718dc025805b0152017c8f0843901f604442028457089e) (ReplayFast.packedGroup 6 0xdfc0d581a3003203d42028059024e03f408a86bd0c9a0044129806d07361412093c0d506fe006400781a301f21b1407780f509e2142402c81d7024e097c04b9337094e11b433a84b90a2660cc36a810b2295049e1bf84050d7a0e9208ac37f0032068c07c80ef01fa1af41d6832081fb03541bf8019001e13c4284825f012e129c023867503a20aac8ff40d58032003c0d180f901ea13c428480590a0e11e4093868702aa1a4435083e901aa0454468818d0ba6058c07e86d9075a1b8413e82f7030d03f600c850700b2142407a80f9034606ac0b184f10daa190436285f902fe043c24d837f080a0e4c3c9851300de155c2b2852104fa2b0416e884106220d441e38d911b12280c07e8d7682c70dfc0e88162831b1b5c0c6411581aa1b1420292cd022a1ff4390818c822b0dfc2e9895503a212e416885af0c8a058c0d6876f0229058e1d681af0502058a06ac37f0d8a07f411e92cd031a25540e884b9068603520c6c4050ffa410447781db015607ba0bcc35f017e2d440c18ca682eb060c60e4153906622b4bfe8810827304e460e884516ee34941538581114d04e6a4297ab11ae038c09c94f5314e1f9a09ccb35054e206206cc34b16250196126801080c31644046845a8033006420280d900ca01842528915257212a438a828b035606cc0798995087204e428584dd09ce2db46928c0f00da1c0209cc061094a12a400c80c7080a03640d9804b04da19d421c891500ca1c541458995021e03cc0d592b903461ff4b31806f020608c40fa40e59eca413c143901c81bb06cc42240618b0619e40328019080a0a7c0d180e501ba16cc24e846b028a06ac0d9843904b60c8c1bf80610233063426e84e7023221da030c0dd093a039400c85b50d42031c12d85b30646098c21c871501da06cc0d5846d08de160c03280d90a32078c030831d03c6041c19182ff03e6054c2a0899f065a04e415480f111f624e20a9c6070c8e09a43fe964c80c3018430981f308c605d491540dd81ca1a842c1867900ca036400c80c7080a0a7c0d18479094606ac0d980ed2e420c2421c804b04b6054c0ce828b009205fc20e8521023614cc03b897702f2037446081c881bb01dc25185330a421bdc2cd80dc82f301dc2028179032a0dfc45d835501aa0b4409e8645079906762c1867908f2171c4c7801106f6065426e84e716da21dc5ea8119125906560c68261037e086c0e9821e831b00440c6835f031e21dc43487f0831f16fca0e8500831b00440c08119141615f42c488d70c9a038c27b94f516690606422884d09b620b2072c0f30031019600c80650816037a032c0c100ca1294254840900321c540d58231257a10e40fb80650952012c00c80f301b2101408180650952012c00c8439036612942048715021e039407681ab07f603643ca80c703020cb4b3187fd031a3bcc89c8f651fb6264c8a3418180ca12a4025801908721294204871501da06ac20680d90242053c0838405301e0aa42fa84ff03523e9c7988993218503961cb84a880cb06cc00c806501bf03cc3d840658032031c06c87950b061034204849d00ca05cc07680f3067e1eec0d583fb0612012c12d80df0ffa022c20793c081bf043c06f8793031a44e47b28e7f1fb6013c479914281bf4f7c0f14065881a1eec00c80f301da06ac0088409081a160c06c8795080a068c06f810f067e171c2768299012605941bd95cf00ca039440c87e7108a213426f818281cb00440638405053e10e4072811902c2454c46b80e3023a02fa0b0c25518310476a7a973526c1039620282d907a61d4c44888970f6a038c914811d22a634940c78bde80cb006406c8795035603b407980df021e004420485830cf20a7c0d1878301ca0194b8085470aee15fc59387af10cd019606c81a30b8e0dec049829909da0cfc008840d0f2a0064063835f061210e4025815100ca07142fc87b480cb01942b688c90bf20b2c0ce4151880a1ff41de82be80cb1f841db8077118606f403240e581b2068c00c8795035603b407980df021e171c1bd8093053213b40088409081a160c33c80e506be1d32072c783018e0a7c16c843900961d4c3da80e507a6224c8dd87a50b863272072c5f31159037e0088409081a0fec2c18679018e101414f81a30872012c12d82f502a6037c16c85d30ea61ed40a8816101ca21dc3ff87f105d2033415a41618f060584b80812b042215fc593416182c217cc60b41618f06170c62087a482a3047410887b2823b3064148825481bf004420280df06be04641088d1f06562f6a08cc01106be30742758bdf06320b4a06fc01101be039443b88ad10be13ac3ff87f105d203342bd93ef1bda086478240e584221fb4b78886681bf2114108884281b3031c19b801901b2037c076816081bf006406380d9257211ac251862f0cca10e40d894cf04b6012c0d982a12986198433b85250f1e04640798173002203b406f87cf032a054431e40df880a077c00d82c709ce30741af88ac81b306cc06398330dae0aac07280df0f8e036419f8181093a0cea06cc01901be03b406386d701e6036420281a30b6a05cc0b8937505421b6413182f9087204740cac5f3041e0e2c101411d802218f427b83ad10d210442738c0e81bf006407980e5080a11e408e8e7322663bac325864d0096000c06f8fcc823b039400c80c7080a)) (q (ReplayFast.packedGroup 6 0x10121c3c01910790dee00c8c0c86f300645f5436d80322c921aac6b908090d4600c8ba0869b006464542a3854610121a5c6f908090d2600c8c8e868f00648f543438032321a19dc5611a9636dc30a8dbe866f0064648432f803200440a88179064b4f6c0f1432380324c1a190c3a12f190c7e069861281fb161c2c240f181fa1cec1e580f10cda110485b431d96da04ec5bc4309821e051c03380fa860f003c0258304825f20643f3812f2b3d0c161ed80fa82a7054c41642cb87360b2a063c7cf018d0c0e850818b0f3a427217fc5cf0ba6031a17ec3b3075d04e61978138831f0cbc0c742f7865e0eb217ac32f0649038636e83068023038400842e98dba35ea161c2c3002108de11b801084d309a400841e383c6004216dc6dd0bfe004216cc6dd070d0b5e197835485ab0cbcae740958dba0252169c6dd0f210b4636e852a859f1d2c00842cd8dba1dd20bdc32f02f50b2e1978504858f0cbc28842bf865e140215ac32f0ac50ace36e85e085630cbc1bd42af865e0de2155c2db00210aa61d48010854f1b744e842a5860a00420e8c1d100210a8636e82fc85230db4008428b8dba2782143c6dd0a45022e045801085031b741fc427d8dba60ca00ac015002109c63fd801084df1ad400842678dba23aa12bc32f11d9095636e8c3884a71b74342424d865e22e2123c6dd055d08f636e83e48463167400842198dba61e210ac6810021084e36e867a8423459c008420f8dba563a101c6dd0cc107d619788cc83e70cbca5d41ef8dba47420f6c99f002107ae1a5801083b71b7454741d3aa5a00420e4c70900210716b3e80108387263c00841bd8dba57420d6d659002106a636e958c83431b748b2419d865e19d20cdd35d0021066619788ba832b144c008418d91e200420c3d2430021060619788d482f34a140084175865e228a0b9c6dd11ed058e36e8d8a82c31b74966415f865e1b620abc78d002105463c98010823309bc008411582e6004206cc3470021035e167801081ab0b3400840c78dba1ff2060c32f077902e619783b8812f0cbc1db406fa9ee066a02ccddd1e3e1104791402d8882375a015c5e90619009e063834880330304015801901f2009c34386a10d22055406a800f0d8a03bc07a84050a0e016401681c30e760c3443881d10a22027c03780971cc23b647dc82150c55025e37385a880df44043739102805b006407c80270d0e1a440aa83e902fe1a8424d800f03461b1407a85090a0e11e4016823d04860bc447483b70bf20e4c3c9831f0ac215942ab8d891406280405c8d6c805b006407c8027035603d401681ad083e2342016c01901f2009c343867901aa003c0d581a301ea101427880590a0e134c016801105aa0ef40bd811502a60d7c370827d0f92061a016c01901f2009c343869102aa0fa4087802d0056126c00780f50a12101428384f100b20ec41a687fd092e410406c88ef091e366a016c1ab0346006420284f100b2141c037402b803203e401386870d2205540d581a301ea142420284f100b2141c966823d11a20fa4015802d021e01be03783b6805b006407c802701ea13c40aa8509259a234411e86870cf2035400781ab034603bc202850700b21b5c0a8802b07621f3c27b81190a920a94463402b8032141c02c80f5001e035428484f101f2009c343869102aa0fa40bf94c3259a234411e849b034603bc20281c30e760bdc2dc82a51abe231c419402781aa006400781ab01f21b1407780f50a1210142788027012e129c1b59385008e11b406b86750056135c289983305561b543209205229647fc3cb86128057006407c802706d6003c25380590a1203d407780d70cea13c41d8802b259a17744458549098a09ec84c90871d76057c71d402b81ae006407c802706d6003c25380f50356025c33a83b10d8a143c015876b0ed25aac120874b121a4af40fd402b8032142401380f90a1e035c1b5800f094e016407a80ef0356025c33a83b10b4e16b402384052a724af40a7802b02ae1dbca1885c9003a00b432882b0805b1b7c7f582951e4500ae00c80f90a12101401381a101ae0dac00784a70a0e016407a80ef034606ac33a83b108f200ac18f801d04e21e742f2802d0ca23c9c259909680572034189802b1755035e00c802701f2142428384f101ad04e600881790c9d045609c864d022a2cd20a8c6e10f9e03f208ac1751711009e00c81ab004e263c08a82b30725045600c800f01f203d4284850700b21ff408a8127a10e38ec2209098822b068c00c85090a0e0c7a013c0d50346006407c850709e2142401386d70ffa0ef40a8848f20f9009e06a8019001e068c07a840509e20164013819901fb099c22240278032097c0d180f901de10142788059074a068c1db8631003203e436286910bf2174c24d867901aa003c0d580f50a12101427880590a0e134c18180fd022a011c0ea829903ee54440138575024e0abc08c81ae824f00440938161030216ec0bc94bc822b03f42e991ff09d215e40f682b311bd03f600681eb23fd035600c800f034603d4278850900b2141c26980d5018204540b180190182141c02c850909e203d407c81a3001e045407e837f094e0dac33a92cd03a1058e1bf84050cf2097c35e801107061ffca4288d7116a049c42692390fcd049e2be801103325c7208ac4050dae1ff412b904081fb) (q (ReplayFast.packedGroup 6 0xe4c0808fcd1f96062c7c181af04f63c020d7c0e700b1062e33584d704be3efc74e803904b6086c02b825525c2533c3e782dd045e3edc7d283c7063621ec44386ad06c20b8c1ed8f00820303d402c40eb87fa1cc202cc05307aa097c02c8101001e270407780eb04aa062c2208fc51dfe1f3c13f8fb48317376470587cf04fe37fa075c18b088203aa0c5cf8104f63bfa080c05900a60f5412f866b04b6013470180fb1ae23f2c22080c5080a3efa02cc05307aa097c335825b009a016407d8d711f961ec4056c0c508090166029825f04b6003c22b80ef00b20584a2c80ad01d7376413d8df4815b38040568f071df209e40ed8efc815b2fe440e86ad05c6202a02cc3d51f8638247828ea10072088c34b405384be096c02680531f32003c7cb80591bf2110422b80b301de003c7cb8df9088206e47d082051f3e3a5c6b68d6f1df62a7441491a330e23d9ca318fa1045a1ea41a7830d02a21f241f78f9506623e3a02cc25b00a6097c02680f51f31014e029825b009a3ac402c80f51b91016612d8053009a3ac40078eaf088208746b9804f01de3a1a029c25f0cd6096c026805300b2089c2098e310c5e54bc13288570f3621ac182836480b302b412d8053001e0284075805901de3c7a075c25b043a03aa02cc0a1000a096c029800f020203bc02c410184b635cc075c0ef1bb903a606d8207035e0f441b485fc80a7097c12d8053040a062c12f825b00a60b643cd866b09ae0134056809f014203a41b8885710d60b541b240ad8c3e26aa029c61f29da013412d866b09ae03a430f805301ea3c82029c03704be096c0e380eb015a423c44f89ab10a200240808052840b1eb416c405380a600ec7b580410052041c829871f07b60b22074d07f01d63c7a026c68b05c2013412d866b04be03a426b8eaf1f2e187ca7680e71e3d03a6026825f0cd6096c345845509a6104c21a862f04ca03ec0628eb71f3a38dc311800511e503161e681f3087a0692026c68b05c20ea402683bb21050136170825907560ea40268edf1f82187c06280e929a63d2c80580a1040a17f2062c3a909a60df4734404d887209641d583a9018a3a7c0798dd311e6013402894cf1d4d031621d80c50c3e53b2062c43b014210e412c83ab0ce20ea42508f692e1620a440f80f31c0e112c2218fd72eee18cc1128fa9018a0bb4a67825505160aac00b9465058d128612c83a9087610e407f8fd701e6112e12c83ab0752018c7038443153a20a4436881f2eee08947d480c505da0a2ca728fa31f760b7419894cc887709641d4843b01da3c0a21dc61f075226ac00288f301da03cc6f543ab88aa0ea42698eef0942187ca7689ab1ec2001407488f308950df622187b085c30fec269843b0f6203cc17083a90d16187421d83ab1d690b8621d861d0d16115412d83ab1d6e1a2c12f825b0c3a10ec1d58e97007e082c17084d306fa1e6c26c8ead06e21c6442b886b07060d92170cebb1f4200dc170437d87f6134c21d81bd0542109c1be44db814a17c226cc7cf09b212a61b784a889b30dcc213918c89af01fc202c62f04c9100e20185fc834318bc0d083e90df5061682e8185044d0a5e36182970cf21abc1cb40c7818e101217fc2ff0809063e0c7840480fb01f4202430186021012070c0e1080907c62858404803300640f8423384661012044c0890809004600c80108153006405442e9880a006417441038206101202ec05d08090d4e00c8352898b006432f44bb8c12101220cc019083112e600c8724882f006420b44b38e0a101209ac135080912c667684048897112c20244a980321d1a03fc01900fd0b6e16d840485b3101400c82d887af0f5c2024317862e1012179c01905e5129e00c87f2812b101400c8094847f006411f840485a700641698404894b0064432412b82561012195c32b0809128e388840485a30b4420243cf879e1012166c40500320b32250c4bb0809127e2c584048567101400c82b2893b22a4202449b8f461012153c40500320a9a150c2a108090a2e1458404850f0a1c2024281880a0064140427d84fa1012011c0230809126627c840486ef0ddc2024497aeda101223fc5db080911e656b840488eb5074202446f93fe1012236cacb080911ae00c891a84cf099c2024463932e101222fcacf0809095612a840484a7094c202445b8db61012229c01911c21012123c247080908f611e840488a300642f3444f958a1012226d71f08090866202801904311126bd78404888b4e242024213880a0064109443da9661012107c4050032083a101c203080910d600c88a48867464c20241ef880a00640f7443180325662214c019269d107e3938404883b494c20241db83b61012059c0190165104600c866e881b282c202440ba4d610120dec405003206f20c9c19308091026ab884048353101400c81a883430684202434f80320d3a200c81708090ffe00c940287f3552c20243f78032550a1f6d2c308090fa62028019297d0f9600c93ec87bb4ebc20243d3a33a10121e6c0191e4905ce0b9840481ff006407f416382c610120b0c16108090f16359840487831adc20243bd8cfa1012132c01904ca10121dcc01919110ede00c8bd0876700645a343b189b210121d6c4e308090ea63758404874b006466143a18de610121cbc6f508090e4e32684048723192c202438b89ce) (ReplayFast.packedGroup 6 0x1340fe823504521c0480d802d032d0136257836b0a1e094c026809120361c040288071005a02f201bc04b04c609640379129095e413426d8036809b057421581ba8007003433c83bd0ece01bc1d480b50aba0c0c007800304b212bc0268055014a528c22080f70e010156160879d20a10136896879d07cd000e006867900de0ea42ae800f016a0c0c3b384af01ee000c3808829234e468ca9794d71f8900fe25780ed29da3d8a01bc0f90ab900ce18083d52231008622b86fa803f3aec8148f6d210e029429f91b72e1500363b5876d007e0034396833a801b00dc019876b001a18b41a783e904b609943338669012622340ac811502da466c17a400d8ed6006c3b58033006e00fc02f87650eda0134242800d04da01640b18633082e003c2a5400d8c6a0824c36961f085256c40ee800d003e533c010827d01f204dc02a8176809b00dc2e3876b006600fc02f8077009a18d4c36961f0c0e09641d181a305e901363b587650b8e1f6438a805f04da01643198417001e1bec0f88089009a450a02cc76b01261db421c805880bf1daca8b85c7067e05c408a816d009609b40af82b103ea08ca01fc0f3006500de019876b0eda03fc01f80370a4e14841a2833a807f09446e08db90ace18546a64037806610e401980f30eda1dac3b28033006e00fc31680ff00b306cc07c8835090200ac3d881df07160dea01fc033087200fc1a782650cce19a40be888c807f00fc3b5876d0eca00cc01b8311094620d40d180f303be20e45be8111083a074c5fb403f8ed61db43b28033006e03fc1f4826d0ce2094c07981df00762fd41bc8767111500ee09b803a80671dac019862d07d2016c007803f0c5a0994aea823900af05fc0f7403f89363672019c68700961dac78e803f0eda143c29d848530da08e402f8059024e02d47ba90ab0382049c24f80b51cf200cc1f880570a1e0dac776823d091215240d583b92de60ecc02787c280b31dac287876d00b1017e3b5909d227e1a2c89b800f0ed63c7401f850f0eda14ec11c888b090a016618583ae807f078478e876b0eca1db407f83c3007e015e209802b0f621a2c08686d0807f06cc1b580470a1e00fc25e84c10c420ebc2a4814f024e222c29483eb093e0284203403f8ce20ba401dc51505cd00de10496aa806318b4132402d8d0e012c49d849f0d0e012c49d802d1de202d4776402d8d0e012c24080f5091224ec1b5850f1116115c0b0901b01de09ec7b1402b84ba1ec2004c0f5005603cc00486871e3a012c2ae835909020e1a015c0f301ea00248998017800a0554318860c801342440049137016a44ca004c00901ce3d62004ceeb00123f34b8d803729e50026848825f04ea4122002c04d00a60f5402c861f042e0014301801700123bac779800f1dc609ec13f8ea91db6058412a864303f2115cac3802c8013001402c8053009a0024015800f006100ae026805300b20014004861f042e180c13d827f005500c600b824b00b2187c0298217000a180c208843d006209ec13f8d4f03d63a8a018c0590c3e014c10b80050c06058412a84570f9e00c413f8ed48063187c10b8603088209fc07a8dcc802f005c02c861f00a6085c002860304be096c16c87ab040a355c6ac82ae802f00c4188801707b100c602c861f00a6085c0028603009a002400b8ec704f609fc7548edb05e2093200bc00500a6016430f804d29da09ec004827f005600c475180f5002d00c60ed87cf02be10f40ce84fb04ce24240588d4f0f5216e2015cea51dae1f3c12a401784b6097c0af801725c20d74a674009842e187c0e78859104253b41ea8ee9001e3b8401f80f505763752002c00501ea0014007805300b2085c30f83d501de002401885490bd200ac220952f1d12215c2fe886b013e057c20d836506c21e6c1e380c71e8100ae002803104b603bc00780530a9217a412f820507aa016410b80090c3e371c6f281b51bde5be42fe8857013e02ac435891307fa1cd43cd802b018e1f2c16382731bc500c602983d500b2085c002800f01de002430f845702c200c46e381b52df217f442b809f10d6123c0af83608063187ca97803110b22084201807100a23a12004cded1e9a3d7474683690c4500160298059042e187c1ea866b04b6013400280fb00765be401b88591042002420187b11a8202b4737400980a601641ea825b01f600ecb7c885710d619ac0268009028a09748ae81f300ae0314132828704e6155202bc4bf1a810026029805907aa096c07d803b2df2215c41b861f042e17f400480370cd6013421a862f0646105c13280490a52031408b8f72807719ac0268d531dd202b4065400580a6016412f866b04b601340e384d7000a01e4047808501ce085c30f86791d163d647a496f90bfa081442b8859013e00240538f57122646f4014803b00063bdc45981070e621c7c79640058cd6135c0298059042e187c1ea825f04b619e402680e7034606cc0d58f551aca3a2c7ac8d631e925be42fe820510a2215c42c885b000a002405380a31eae478c48991bd111e00ec0018ef7090e010404d8099086e10fc45980570e621cd478687810e361e6c96985a5025a017a04dc0e7009a01eca67809b1e19016612f804d00b2040407a80e71e01040602c810100f6023c02980f507aa097c0268fcb299e09ec7c1410180b2014c1ea825f009a)))) (q (q (ReplayFast.packedGroup 6 0x21342a5847500da0e4c24482b6803700542728009003600b407c80ed07da39cc7758f5906c6538454e4059802a557c84540558e0e1ec2027c00304d61f5a01fc0030fad00d634f873d0cb9000e0d580150366000c40a849d11ae11340d187dc800700543dc81b30346000c26983ad09ca0ec444e87f110ee0dbc0928427078211341d3891f0952242442287670b8a1dfc3cf97650e5624d46f98191018604a423b802708e221c43b8400383461f7c01f80030366125c0278529291a00d4007854b027621da027c015092e000c0d9885f0a3e1704027839f08de0bbc9a0887708ca213c22b86fb126e06da027c015092e06cc42f857b0b82000c1b78125007e06b4087813b089a21dc41d88bf028e14bc03383fb026d00fe01f8497007e06cc3dc89090012068c00187e700b2017a01fc015000606cc1b787b912120024422876700b621dc22b8137034244da001c1b30346000c027803f0346015406e83170fcd015600a81b3034600fc3b385c50efe003402a872b0f3e247c4939207245250e41e987f080ab161c02a403f800601ac01f819b000601ac01f87b903461ccc060910b001e523201fc00300d61ee40d981a3007e523439f811f0096003c19180a904da0b6c32e85fb02e601cc39984b080d7068c0d9804f8fda0c5c42f403f8f7206cc0d180e1035a1fb442f8257030500d600a81a30366019c03f948d0fda217c2de8bb5274e00fa001c0150f7206cc29483fd000603d4073800909723d2448483c91dba02843cd8079006a538a001c01503661ee42e58003098e006c03c810f035a0cfc3c28165010a0054089810f07fa1704294851f0cf21a7c3d6806b082e1a541f9846907c602dc0348829116e306a001c01507fa068c0d981410f72000c20a800f01f2013c4848f4f005a421c0de83c104ea44ac0b99044809f00540d98079021e0cfc0278679010b1a2439589e70e99013e00a879b00f20d9c4428831034605040d9810f067e05940d687850226000c17484ab001e10541fe85c10a3e172c035846929c63a246e78445009e22bc22680ce80d700544658928800700541fe852903661ee40018e67223e3b7403589090f3601e408781430b8e42fca71876b014a446432e800508b901e600a83fd034606cc88492f5117e11343f840038096105c00185fb0c5e18cc2e3826d0cba05cc48481f080e3118400783ae80bf21fc02dc0150efe17143b3836f08ce11b4457891f091a1e7c1fd872b2c9a0eba02cc01506de115c09b81a107d900561a381a300b2016c00a834880b70d4402f805b00e20cdc19582c30e9206341d240718f6e129c3a4833680b7017c24b8350807f043c0d64015802a068c1a840158366016c1a3879b00be000401f834d2e9e235c247838f065611343898343066e0de40a881f9039a10e40ca8ead04de1b3405580151f2900fe02f8141031206cc1a384c5007d01be34381bd2b89017e0d583b280b7016c1a381ab00be068c0d983b72e9e238c44c841e80bf016c0d1836c80b70d1c095805983660d3202ac777070a0f62028c0f9226d002e3b384e5093a2374483848f072e0f141a5838f11c6226446c91bb1162235c07185c525a20c8493c85a10b4605a40b380c9091a124c3cf83f10072189c05b8829104e244400586550bee03aa024c0bf086500363cd80018622000400f800d03660124484404d869e096c1344049834606ac008c011007e01245a58b4d163e08ec8a94049891e01245d38ba5026615dc5cc80230d5e0732024c76708d604941c7814b081612cc4488893112a225c2d0816901c622c441f976b032227a44f68c9d019215ec24a9286807f123c1d9834d06a215fc092838f29f100461e783b32ae60d42006c0010ede0034915804b04260034000801f2456012c17f803f06be045410c826d001a01dc125897727ba148417f843903660cb4484813d085e004201fc00d27ba0004915804b246e043c29082ff0622068c21c80f3106a17cc0d98abe807b0bf421782e8806f036c04a81550d0e185c00284b503d2180c25640258ece252a00fc1b3001a0c440d1874d0fbe007c40393dd2ec20c9c400401f868e1d3427285c50ece068c3ef93b711ae236446e80e31162241c00f83fd0356123440085a1254e1124b39401f868e1d3427293b711b222c42e2876703461f7c18881ab10025d7c5de8067003e009444184570a95007e1a3874d09ca0f5c9db88d9003e043c46b851f0b8a068c3ef847d271e070a00fc8b10ece143401e84908007012420c4001801a0004001801f006e096c01f91451fa63bb41ce904a807f007c21c81a3001a000c0008037037a0a7c18880f901da06ac0d981bb065a006c2ad836f07260e44088817904060ab426784550986116cc5596c8806f45240378fd90c3600fa00fc0010d0e000400f809502aa185c0028fd31dda53b40738f5e803f000404a81550c2e18bc00291251fa60e6477680ab29da120c7af80ef22650006001800d006e000403790990c62097c1f4904b04ee450a000c00d000600dc025804d0c62097c16683e90c1a196c02d80510002428484f9029003e0a24af782291fdd000626983d51de60af48278e7f014a12dc1118829104a068c0dc881f236a00041248141066604e2028d71707aa4102026c03700960c0c345855d009a03d4439404d895e012c8948039006e) (q (ReplayFast.packedGroup 6 0x5400181a306ea002c58e401b835600541d884a5002a0eb41b784d30f3624243a982ff0346008409484270b5a1c5497c8572802715ec168400180060d7c3cd801b0ea605e40e98001002a000c3b3879b002643441e580150ece434484e843901f203b407994e51de244dc7b18e7d20360eb454e820d13bd006e001802f0f36009c13286690cce0d7c0de834f04e20fa400d82a503c60bec247803f213e40a41448fee807f03e407684cd01120392017c0150006006c16e835f03461d9c0168ef101f203b407983ed09023d8c73e8be100962a7488a8fd904da20a4a7680d910da17bc16290ac804f00543b38027005e451c0178015005a1d9c89f845500a100be3cd80010fa5006e00a800306be068c3b3879b077e0f8488a81bd069e04541188edb0c2e18c48888fbd000a26ac052903e80271f4c1f44009802a000c2728767261211e446e8005120e018c1cb829f078e0f2c22f40038366004c00184391071000e00a81a300260a7c00d81fd0e9a13940d580030ea6002401f878300020214017400980264d6c3a4826b0fc60be4131800903bd000e00a84e50b7a006c00187e511ce204a01fc01509ca16f400d881911ce1f9a01dc015043e12241e4402f80ca127200fc3570ed61972009c015003e00bc01f80130e921b1c9ad86af04d619e41508641007613943f1927f0036068c004810b012d00ee00a887710be1354047803186de01c2017c03f00261d340d181ab003600bc1cd801500361f9c3ee857f009100be00a84e50026165400d401f8036017c018801f0356015400a81ab006213942de801b009a017c060935b0e9209ac3f186af0cca0ad40048969060e00ea00fc01b009a017c060817b06fe007c9ad87490f0e09ac3f183810cca5ea41ff845101760ca200fc0150062139400d804d00be0dfc00f87e7030606ac40c401f8062006c02f802f0eae1e0c00f808500ca01aa042c0150ece006c1b78593031d01ae24e801480cb00543b385bd11b246ec956879e8063006c026805f0062030202fc04d005e000c1da87d6809b0134001927f0fad01360d981a300361d3402681ab00ab0a8c15f404d8e9a017c0d1802f0eae006c026806505ae01540318085000a055202ac0650e9a017c0d1801b00aa0bda032c74d00be068c017801b1b0e0a4c6c2805513fa054a02fc01509ca16f40d1802f0036000c3b384530fea174c1cd88e71b0a27f411f4055802a1d3427285bd005e1d5c23a836f00aa361c6c2907d20ea41e418681bd010a05240ff40558e9a068c017875700360b5c0cc8055061e27f41078d9480ab005400d833509ca16f4165857f289e04bc46c91bb0eae1e7c00f92ac809b0054272802f00360d2c6c890771b26242c4fe82cb245255fa017c1a3009a0194009801b005e01ac93f81e528d607fc0d58152809b006c02f802f003601340c08154809b00bc00d81a302aa1a1ca358005200900be00a801b06b600bc02a806b24fe02441408767009a20b2048c35b005e01543a9806b24fe021400d9007034651aa042c631035101e63a98078805f01943a9802f0c6201ac03cd27f035101ae00d805f8346025a02dc289052a3c4a017c01500ca004c16f84e501fa017c9db88dd120e235c07185c1003609ac02d802f17ca4d240d18832805f005427282a303ce0e5c23a86af06aa00bc43c40658006208c0f3889a80bf20bc0f3886280b700543b3828103ce20b202ac01b0006208c05c889b009b0a8c1ca8fe48083005406684008037000c3eb801b0063004c3a6401b803600fc0a8875303860154018805b03f207340ca833d035209bc026810704be18bc1879539257a0484020805f299e234441c405f8392090a02dc01b007e1d4c0e180550062054402d82cd04ca013400a862f2a7206f42eb84e50b7a06ac95e81fb02b60bccae2800d1efa0c44033875a80b7006c02a834f038600fc0a8806504d100c60a88031041e01940fc832480ab00540e1801b007e13943f186c70e920e04218832f0aae36f407a833a809f03e406f402f88ae1b8c073854a8037013c406801500aa03d4077804f0bae006c484805b0d0e012c24e88dd120e13943b3802f072e38d41a590830d5e11040e6836f0d7e0bf41b981fb0a8900be00a876700c6015407a80ef009e016c343804b005e37ac6e98e6900d653a2017c0150bae013c00d8909022a016c1b580650d0e012c02a80f50ece017c07780850076054417f824b082205643e7819503564814031849d11b222c40179583088201e47a5403b86de00ea042c3d5224e3bbc7b08e7b00720b8c11184410c49017e00a805501de127446e890709ca0e841418f5a80ab005402785d70036242402d868700960dac272805f0ece021402a912e810b00543b38ee70096446c01c806301ce3d4c03cc2e300d75374415405f802a012c0d581a3093a236c41f929d11ae22d407187e7103204942bf8409109a017c07d830900ce1c54a8b84770996210c210871c80bf068c3f3806502a2030c069819106420dfc4449729032a035c06a86cf0cee0764098405b802a06ac0d1849d11ae22d4272829f087203e407680f300b63744773876708a608fc416840900da152c426405b802a127446e890709ca016c3b3834b1cda3d4c05086231f92012c02a405b802a068c24e88db253a235c45a84e50b7a1f9c40c882d0812) (ReplayFast.packedGroup 6 0x540d183ad0032005c343804b003d008e0008baa802f005400381a3075a006401b80170072009420b802b005e005401183ad04be00cc846907f204a0ff45c2822b05123fa2019c003002a017401183ad079600cc1fe80e7170a08d403e402b8076000a00bc0032122067c89983cb000a43240aa8017009600aa01cc003003200dc1f486c50ba21ea4017804b0072034406983cd10aa00a4021803b891e104a01cc019006e00bc12f80fb2aaa010c0848038805f005400183ad003200ba01bc631006d00e600a8665000e068c1d6801901f6135c33c86c507d200e43c48541085a523426584650e2a043c4598ba4807306ac07d86c50076055402187cd007100ee00180052972098484483c7220900e6021920509d1009636280250236047ca1780d1063d009601286c50ba2171c38a833f038606c426485790ab651141574019887200ec0d18007003206c4a67803904c62df400a83ad01e6072a01cc0150076001c00c81b1299e0eb401c8393225e3b9424491190096072c041804502ba026201cc001002a000c0d18007171225d401d80190d5e0a7c1d685d1036606ac07980ed170e132cb5d856111ae23740d289070706027414b87cf0071006600080150d5e0eb40d183cd007a00645c4877d0e2a03cc07f96ab09e6032cbe684ef01421a9430197f08033005414f83ad03460e4c8978ee5036606ac079848b003211fc594403d802a0a7c1d681a30cf206cc0d580f3072e242c91496bb170e0064594403b802a0eb40d1800701da133c266842f085a1194239803b0cf2098c21c871503ee03cc08781cb116625d43098b84807703b42668471099e10b421780070872000400a85b3034607dc38a81b301e6043c01d8103171225d45c3824f26de2e1201dc0012d5619745d54007802a001c01d803d075a03cc0768e7300563d6477591330142012c3118fcc807700ec01ec54b01e6001a01dc1b3000e03b40d5803b053e10e401e8749000200541d68b77166a16f4206857d072611fc23a88db1dca1abc244929d313a133a01ec001000e03cc00c874917e900ee00381b3121210e40d580f301da00ec00c803d062e2fda01ecbf1003300541d68393003100ee00a800100060eb40c4838f0072030401d839304c23b947358f51153a1d84415403b96660c5c59b4039802a0eb48828ed70aaa3d0c1c883930102180c7db401980da39aa003c007003200de00a8003075a1a1c017c155000a123c84440198006001c36281b3001a006437180fb08ee01ec04385ad08e61c540148613029e041c013848f0021009e34386c5004e24243e588fe804f1e241c6854c8033001c0068026802328c400a400d8d0e055433586c50ba2006426b81a101f60344069800d0c2610c2003c04b00221c540038477004f039c004c36f026d001e00180150366004438a81b10b8e0a6436285d1075a009c01781ad0eb2010c00380fb01864d8442580e3120e235c24e824720fe3ac42208008805f00540018001075a00bc1fe80370246545c60c40378002545c60c84bb1a5500be001848f20fd009e008871503621b140ea84e88047005400183ad02460e4c8444011802a011c00883ad084e1ec422c808f00f6529a008c015000606240118631002242443bd83cb21921834015401180060624011817f035617442478010804b1584a294011802a000c12f8631031241fc1138d8f1b1a3ac48128039090e11f40f780a50f5202dc41291b5002242341fb80fb0c1a06143e780248023198c147801104910096060948d240a0852011c015003f06cc016801b00060054011836b078e0f2c00984fd027e031c3e78073003d008e01d8062803701647584013802a43fc88384891dad004600185cd02d64d8419c9626801b171c15781ac801312241a540018366005400580090f361d9c0008063037a00340cf822704b600440a293bd037e195c11080c7050a0a32008c01500060004004800d0ece018c005879b033e24241fd862f004a5dd403c400d802a000c00487670002018c0d1879b075a13941d8800d03422f5423181ab16d9003600a8003075a0dbc1d884e5001200040d1814508f602345ea846316d9002e24780028013005400480ef0f361d9c000806307d2099433580f90299002600a87670002018c31886170f36002414f80f501de00da004c00f01f203d410580e90459000600a800306be00043cd890900161f3c357800d02a2068c3b3811503560a942478009169a2e9c1c7801106322fc421c907900a641da008c01500061e6c48482ff03461d9c00882a72175002e001835f0f360004484815105fe07440e6837f003606ac08a808b0026002c2c38159054e16140e1826d0d0e047c08d80b301f203b4a17400b8006123c3cd80011212068c00896990015004e00a8003091e0d7c3cd8001121206ac0458115039a006c00682ff0ece10e4037804b00260a9ca8b953906d6422c07a82ce8027000c00a81a30f3610e4037804b091e006c484801106264c244fc88e3004622641aa87f70026039c0778412802700543cd843900de075c17f87670402004c266908b00ae1c52009c2010f3610e403781d703aa012c07a82410026008626896010ab600f2009c0150f3624243a982ff0ece1c5439781ef029e0d4c00e88fe8017005400181a317ca002c5c389a9182e2ccc4d280128017))) (q (ReplayFast.packedGroup 5 0x52345b883c1000e003c269800b08ae000c01f8b33087241ca008c001001205ac0d9800d001600ac02080470cf215442a9826b00ae2de2004c0010366002c004800716da0c7414d8040801300040d9800b01de03e400487e30e920ae47944009800206cc007948d16e2045419f810f16f20c742268457117e0112001c39306ee240c485920711561f042a7805e8003068c0008679004600340d9800b002200a40d58003001e012c13682450012108c1aa80cd053900260038021003e01cc00b40038356000433c8023001a06cc00580110052000c00d801300a203b407980c7000e002c0088029026a032c066807b004201b400b4003800219e4011800d036603e407a80030012002c008802900920c4433c801100ce01e427080c711f90006011800b00220104000801d007211d4010800f003100860088029000e006c21c8024803b06cc00440198016004407c80f5003900060d980090366008c00580410002001c0078011005200e4c4183f911ba014c48383970d5e006407c81ab082a03d4169805b08e200840d34019801600440d980393106235c07183f9004615f403080410002002c0298007001e0d3c01181b3002203e40d580f505660554b8b8631121208dcacf82ea800306f4006800b0022007c150803931060c5c46b801901c606ac00081cd005900460d98010805b00b400f801700de00ba008c1a3002a002401180630021006e343804b003500b6013802b003d005622b8006800700b400a40018006000408e407b89de005203cc0f1000501ce389800280e32404001406f86ea000a033c85d002901963db800280c70054354800280c31264001405f889e005202ec3e1000501665f0800280af000c930801480ab111400a405189020052026d26700290126b648002808f064c00a4045a2120052021d36f002900fe1fe8014807b11a400a403b8b82005201cc5bd002900de18a80028067123400a402f8002331a015c3b1002900a61d68014804f139400a40258002304a00fc0011a4900660008d28802f00045b7401180023262006c38f000500260008ca6800f005c00380f30a95001e00a80010006005c0d981a3000e007c0048bdf09ca1a1c0aa800d000a0064047908902462e22004c003003e1b1400b81b30346001c0068009011e01ec04380e709d21b8c23b810f0b5a11cc3098029020a041c01380110d46048c3958b8711ca2e12004c01f002e0034004401f8d8a005c00f80810012005c047804300f6039c27484772d5648043be401f802a000400180170366109c0d1800717be16f4025806116560064033808f01ce2e2423b831905ca1c5200cc7b1002f) (q (ReplayFast.packedGroup 4 0x32a2003c00100060034009959f109220fc94e88470cb222c4440816b07360494003801509a6003c2c08017003200ec01f8045009a3c2c087872b0b8e197433c80550066167c1f9803d068202dc4148c1b00d2109422340198022327200bd48d0001004e5d380118006009c006806500122eb4006806b11ae481c1ee400d8002055c1fa81ad021e00d400983e5001a00445d2806b11ae00242268ca2802300040138043207a0dbc39581ed015e00641c6400d800206b4009810f193a005c395800d0021005e00081ad002632740ab803507ca043c1fa81ed015e005c1c6836f00330dcc07a83ae802f003402240138002055c01a83f5291a1cfc1488587023e01fc00780a9081e02ba008c00300760f7a006c009117e2e9c2268ca8801306ac00087870ba6002400685fb0c0a181c3a487e326b61b1c13583ff0c821cbc40282d500160ca4008807f082e00c2008c04f01f200a403a400d800201dc00680110f121532008c26b000100360008009001a05d41c0400d8002002419f816f01760e02004c0010e9200040e18115001207140c38179065e4f6c6df8005042900263f180008007000c0d189f28007002400181ab00d6235c22680010e922d4a004c0030356018c5a44003835600040d98189001a00240088b6d000e1d240078b790182) (ReplayFast.packedGroup 2 0x366068c0018001000a2e9c00395e6800b000c0048ca88003000400181a3000e00240ab8115035a0aa402c83bf04220464002825b001641da001c003004e00340d18007001201740058070801b000c0d581a3000e002401b83891732125c62a4007834600340098011000e000c0048c9508de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37046 : (runProg 6 (evenMask 217) (s37046,get4 s37046 0) p37046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 39] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h26 h64 h70 h78 h80 h87 h90 h110 h116 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3314,Z7539,(R u1 Z3 1)⟩,⟨Z991,Z4476,Z991,Z991⟩,⟨Z1749,Z5375,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z6786,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z177,Z3591,(R Z7668 u116 116),Z177⟩,⟨(R u23 Z1157 23),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1955,(R (R Z5621 u26 26) u90 90),Z1955,Z1955⟩,⟨Z2751,(R Z6883 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z411 1),Z3823,(R Z7798 u116 116),(R u1 Z411 1)⟩,⟨Z1400,(R Z4882 u8 8),Z1400,Z1400⟩,⟨Z2087,Z5779,Z2087,Z2087⟩,⟨Z2874,Z7076,Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4206,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1573,Z5197,Z1573,Z1573⟩,⟨(R u43 Z2251 43),Z6420,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3111 45),Z7404,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,Z7569,(R u65 Z29 65)⟩,⟨Z1007,Z4588,Z1007,Z1007⟩,⟨Z1784,Z5414,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6808,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,(R Z7687 u64 64),(R u1 Z195 1)⟩,⟨(R u23 Z1206 23),(R (R Z4812 u8 8) u22 22),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R Z1990 u110 110),(R (R Z5641 u26 26) u90 90),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2779,(R Z6943 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R Z509 u90 90),Z3874,(R Z7823 u116 116),(R Z509 u90 90)⟩,⟨Z1447,Z4926,Z1447,Z1447⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5842,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),Z7112,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4274,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u23 Z1589 23),(R (R Z5239 u26 26) u90 90),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2310 45),(R Z6582 u116 116),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3180 u64 64),(R Z7433 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3436,Z7612,(R u65 Z63 65)⟩,⟨(R Z1040 u116 116),Z4704,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1853,(R Z5499 u22 22),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z6839,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z3708,Z7750,(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1254,(R Z4843 u8 8),Z1254,Z1254⟩,⟨Z2032,Z5675,Z2032,Z2032⟩,⟨(R u23 Z2807 23),(R (R Z6996 u70 70) u116 116),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z565,(R (R (R Z3998 u8 8) u26 26) u90 90),(R Z7846 u116 116),Z565⟩,⟨Z1492,(R (R Z4980 u26 26) u90 90),Z1492,Z1492⟩,⟨(R Z2206 u110 110),Z6006,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u124 Z2986 124),Z7145,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4422 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1624 u87 87),Z5267,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2334 45),(R (R Z6688 u64 64) u116 116),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3236 u64 64),Z7470,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,Z7648,(R u65 Z128 65)⟩,⟨Z1132,(R Z4747 u8 8),Z1132,Z1132⟩,⟨(R Z1888 u116 116),(R (R Z5603 u26 26) u90 90),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u49 Z2688 49),(R Z6858 u116 116),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3763,Z7778,(R Z350 u87 87)⟩,⟨Z1365,(R Z4862 u8 8),Z1365,Z1365⟩,⟨Z2060,Z5741,Z2060,Z2060⟩,⟨Z2843,(R Z7019 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4072 u26 26) u90 90),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5015,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2232 107),Z6140,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3045 107),Z7167,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4442 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u80 Z1659 80),Z5306,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6739,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3263,Z7502,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,(R Z7545 u64 64),(R u1 Z12 1)⟩,⟨Z995,Z4520,Z995,Z995⟩,⟨Z1768,Z5381,Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z6790,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z181,Z3601,(R Z7673 u116 116),Z181⟩,⟨(R u23 Z1161 23),(R Z4790 u8 8),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1962,(R (R Z5626 u26 26) u90 90),Z1962,Z1962⟩,⟨Z2762,(R Z6894 u70 70),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z446 65),Z3830,Z7805,(R u65 Z446 65)⟩,⟨Z1409,(R Z4887 u8 8),Z1409,Z1409⟩,⟨Z2091,Z5789,Z2091,Z2091⟩,⟨Z2881,Z7086,Z2881,Z2881⟩⟩,⟨⟨Z724,Z4220,Z724,Z724⟩,⟨(R u23 Z1577 23),Z5206,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u107 Z2272 107),Z6466,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3137 109),Z7408,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R Z7577 u64 64),(R u65 Z34 65)⟩,⟨Z1017,Z4604,Z1017,Z1017⟩,⟨(R u107 Z1818 107),(R (R (R Z5434 u22 22) u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6819,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3656,(R Z7722 u64 64),(R u1 Z206 1)⟩,⟨Z1238,(R (R (R Z4829 u8 8) u26 26) u90 90),Z1238,Z1238⟩,⟨(R (R Z1995 u70 70) u110 110),(R (R Z5646 u26 26) u90 90),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2783,(R (R Z6958 u64 64) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u43 Z522 43),Z3879,(R Z7829 u64 64),(R u43 Z522 43)⟩,⟨(R u124 Z1458 124),Z4932,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2155,Z5852,Z2155,Z2155⟩,⟨Z2942,(R Z7117 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z809 80),Z4295,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1599,(R (R Z5243 u26 26) u90 90),Z1599,Z1599⟩,⟨(R u109 Z2320 109),(R Z6598 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3186,Z7449,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R Z7622 u64 64),(R u65 Z70 65)⟩,⟨(R Z1067 u22 22),(R Z4734 u8 8),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1860,(R (R Z5590 u26 26) u90 90),Z1860,Z1860⟩,⟨Z2634,Z6844,Z2634,Z2634⟩⟩,⟨⟨(R u23 Z317 23),Z3719,(R Z7758 u64 64),(R u23 Z317 23)⟩,⟨(R Z1279 u26 26),(R Z4848 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2043,Z5693,Z2043,Z2043⟩,⟨Z2819,(R Z7002 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R Z588 u16 16),(R Z4008 u8 8),(R Z7851 u64 64),(R Z588 u16 16)⟩,⟨Z1505,(R (R Z4984 u26 26) u90 90),Z1505,Z1505⟩,⟨(R u43 Z2217 43),Z6018,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3011 43),Z7152,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4426 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1630,Z5272,Z1630,Z1630⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6719 u70 70),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3241,Z7475,Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z150,Z3543,Z7654,Z150⟩,⟨Z1143,(R (R Z4769 u8 8) u22 22),Z1143,Z1143⟩,⟨(R u45 Z1899 45),(R (R Z5608 u26 26) u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),Z6865,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,Z3773,Z7783,Z385⟩,⟨Z1385,(R Z4867 u8 8),Z1385,Z1385⟩,⟨(R Z2072 u8 8),Z5746,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2850,(R Z7024 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R u45 Z633 45),Z4100,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1547,Z5024,Z1547,Z1547⟩,⟨(R u107 Z2236 107),Z6160,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3090 124),Z7198,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z960,(R (R Z4449 u26 26) u90 90),Z960,Z960⟩,⟨(R u80 Z1668 80),(R (R Z5342 u26 26) u90 90),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u80 Z2481 80),(R Z6743 u116 116),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3294,Z7506,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R Z7556 u64 64),(R u65 Z21 65)⟩,⟨Z999,Z4540,Z999,Z999⟩,⟨Z1772,Z5399,Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6796,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z187,Z3614,(R Z7677 u64 64),Z187⟩,⟨(R u23 Z1165 23),(R Z4794 u8 8),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1966,(R (R Z5631 u26 26) u90 90),Z1966,Z1966⟩,⟨Z2770,(R Z6908 u70 70),Z2770,Z2770⟩⟩,⟨⟨Z463,Z3845,(R (R Z7811 u64 64) u116 116),Z463⟩,⟨Z1413,(R Z4894 u8 8),Z1413,Z1413⟩,⟨Z2095,Z5810,Z2095,Z2095⟩,⟨(R Z2888 u116 116),(R Z7094 u64 64),(R Z2888 u116 116),(R Z2888 u116 116)⟩⟩,⟨⟨(R Z749 u16 16),Z4236,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1581 23),(R Z5214 u22 22),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u107 Z2277 107),(R Z6474 u116 116),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3145 109),Z7424,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z7599,(R u1 Z38 1)⟩,⟨Z1026,Z4628,Z1026,Z1026⟩,⟨(R u107 Z1830 107),(R (R (R Z5438 u22 22) u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z6823,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3672,(R Z7736 u116 116),(R u65 Z237 65)⟩,⟨Z1242,(R (R (R Z4833 u8 8) u26 26) u90 90),Z1242,Z1242⟩,⟨Z2018,Z5653,Z2018,Z2018⟩,⟨(R u23 Z2791 23),(R Z6976 u70 70),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u107 Z545 107),Z3883,(R Z7834 u116 116),(R u107 Z545 107)⟩,⟨Z1467,Z4942,Z1467,Z1467⟩,⟨Z2178,Z5864,Z2178,Z2178⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z7132 u116 116),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),Z4312,(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1611,Z5248,Z1611,Z1611⟩,⟨(R u109 Z2324 109),(R Z6628 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3207 u110 110),Z7457,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R Z7632 u64 64),(R u1 Z91 1)⟩,⟨(R Z1089 u87 87),(R Z4739 u8 8),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1867,(R (R Z5594 u26 26) u90 90),Z1867,Z1867⟩,⟨(R Z2650 u60 60),Z6849,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z330,Z3737,(R Z7765 u64 64),Z330⟩,⟨Z1299,(R Z4852 u8 8),Z1299,Z1299⟩,⟨Z2048,Z5712,Z2048,Z2048⟩,⟨Z2834,(R Z7007 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u80 Z596 80),(R Z4030 u8 8),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1513,(R (R Z4989 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u43 Z2223 43),(R Z6074 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7158 u116 116),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4430 u26 26) u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5287,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6725 u70 70),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3248,(R Z7480 u116 116),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3572,(R Z7659 u64 64),(R Z164 u8 8)⟩,⟨(R u23 Z1149 23),(R Z4774 u8 8),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 Z1930 109),(R (R Z5612 u26 26) u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z6872,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z389,Z3797,(R Z7788 u116 116),Z389⟩,⟨Z1391,(R Z4871 u8 8),Z1391,Z1391⟩,⟨Z2079,Z5766,Z2079,Z2079⟩,⟨Z2859,(R (R Z7033 u64 64) u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4116,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1554,Z5042,Z1554,Z1554⟩,⟨(R u107 Z2240 107),Z6326,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7264 u64 64),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨Z982,(R (R Z4453 u26 26) u90 90),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5347 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6747 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3298,(R Z7526 u116 116),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z7561,(R u65 Z25 65)⟩,⟨Z1003,Z4568,Z1003,Z1003⟩,⟨Z1779,Z5406,Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R Z6801 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z191,Z3619,(R (R Z7681 u64 64) u116 116),Z191⟩,⟨(R u23 Z1170 23),(R (R (R (R Z4800 u8 8) u22 22) u26 26) u90 90),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1970,(R (R Z5636 u26 26) u90 90),Z1970,Z1970⟩,⟨Z2774,(R Z6938 u70 70),Z2774,Z2774⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3861,(R Z7818 u116 116),(R (R Z485 u14 14) u26 26)⟩,⟨Z1430,(R Z4900 u8 8),Z1430,Z1430⟩,⟨Z2099,Z5831,Z2099,Z2099⟩,⟨Z2893,Z7108,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z756 80),Z4252,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1585,(R (R Z5235 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u45 Z2301 45),Z6484,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3153,Z7428,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,(R Z7604 u64 64),(R u1 Z42 1)⟩,⟨Z1036,Z4676,Z1036,Z1036⟩,⟨Z1844,(R Z5447 u22 22),Z1844,Z1844⟩,⟨Z2575,Z6827,Z2575,Z2575⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3686,(R Z7743 u116 116),(R (R Z269 u8 8) u14 14)⟩,⟨(R Z1248 u87 87),(R Z4838 u8 8),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2025,Z5666,Z2025,Z2025⟩,⟨(R u23 Z2797 23),(R Z6980 u70 70),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u107 Z556 107),(R Z3974 u8 8),(R Z7841 u64 64),(R u107 Z556 107)⟩,⟨Z1475,(R (R (R Z4953 u22 22) u26 26) u90 90),Z1475,Z1475⟩,⟨(R Z2202 u110 110),Z5984,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 Z2975 124),(R Z7140 u116 116),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u80 Z828 80),(R (R (R Z4320 u22 22) u26 26) u90 90),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R Z1620 u87 87),Z5260,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6652 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3211,(R Z7463 u116 116),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R Z7642 u64 64),(R u65 Z118 65)⟩,⟨Z1122,(R Z4743 u8 8),Z1122,Z1122⟩,⟨(R Z1884 u116 116),(R (R Z5599 u26 26) u90 90),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R Z2654 u60 60),Z6853,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z344,Z3759,Z7772,Z344⟩,⟨(R Z1305 u90 90),(R Z4858 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2052,Z5727,Z2052,Z2052⟩,⟨(R Z2838 u87 87),(R (R Z7011 u70 70) u116 116),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4048 u8 8),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1517,Z5007,Z1517,Z1517⟩,⟨(R u107 Z2227 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3037 107),(R Z7162 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z928,(R (R Z4436 u26 26) u90 90),Z928,Z928⟩,⟨(R u80 Z1654 80),Z5298,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨Z2446,Z6733,Z2446,Z2446⟩,⟨Z3258,(R Z7485 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z173,Z3581,Z7663,Z173⟩,⟨(R u23 Z1153 23),(R Z4779 u8 8),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1943,(R (R Z5617 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2734,(R (R Z6877 u64 64) u116 116),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z399 80),Z3811,(R Z7793 u64 64),(R u80 Z399 80)⟩,⟨Z1395,(R Z4876 u8 8),Z1395,Z1395⟩,⟨Z2083,Z5772,Z2083,Z2083⟩,⟨(R Z2866 u64 64),Z7068,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4201 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u78 Z1561 78),Z5050,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u43 Z2244 43),Z6356,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 (R Z3103 u116 116) 124),Z7399,(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z986,(R (R Z4462 u26 26) u90 90),Z986,Z986⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5362,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z6781,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u124 Z3303 124),Z7533,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3317,Z7540,(R u1 Z4 1)⟩,⟨Z992,Z4484,Z992,Z992⟩,⟨Z1754,Z5376,Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6787,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z178,Z3595,Z7669,Z178⟩,⟨(R u23 Z1158 23),(R Z4787 u8 8),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1956,(R (R Z5623 u26 26) u90 90),Z1956,Z1956⟩,⟨(R Z2756 u22 22),(R Z6886 u70 70),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,Z7800,(R u1 Z414 1)⟩,⟨Z1403,(R Z4883 u8 8),Z1403,Z1403⟩,⟨Z2088,Z5781,Z2088,Z2088⟩,⟨Z2875,Z7078,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z703 78),Z4208,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u23 Z1574 23),Z5198,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u107 Z2269 107),Z6440,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3115 45),Z7405,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z7571,(R u65 Z30 65)⟩,⟨Z1008,Z4592,Z1008,Z1008⟩,⟨(R u43 Z1789 43),(R (R (R Z5431 u22 22) u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z6811,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3639,(R Z7700 u116 116),(R u1 Z199 1)⟩,⟨(R u23 Z1208 23),(R (R (R Z4826 u8 8) u26 26) u90 90),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R (R Z1991 u70 70) u110 110),(R (R Z5642 u26 26) u90 90),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2780,(R Z6951 u70 70),Z2780,Z2780⟩⟩,⟨⟨Z512,Z3875,(R Z7824 u116 116),Z512⟩,⟨(R u124 Z1448 124),Z4927,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5843,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7113 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z4284,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u23 Z1590 23),(R (R Z5240 u26 26) u90 90),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2311 45),Z6586,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3181 u64 64),Z7440,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R Z7613 u116 116),(R u65 Z64 65)⟩,⟨(R Z1041 u116 116),Z4708,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1856,(R (R Z5587 u26 26) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2614 113),Z6840,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,Z3710,(R Z7754 u116 116),Z300⟩,⟨(R Z1275 u26 26),(R Z4844 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2035,Z5680,Z2035,Z2035⟩,⟨Z2815,(R Z6997 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z579,(R (R (R Z3999 u8 8) u26 26) u90 90),(R (R Z7847 u64 64) u116 116),Z579⟩,⟨Z1493,(R (R Z4981 u26 26) u90 90),Z1493,Z1493⟩,⟨(R u43 Z2212 43),Z6007,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2989,Z7146,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4423 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,Z5269,Z1625,Z1625⟩,⟨(R u45 Z2335 45),(R Z6698 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3237,Z7471,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,Z7649,(R u65 Z130 65)⟩,⟨Z1134,(R Z4749 u8 8),Z1134,Z1134⟩,⟨(R Z1889 u116 116),(R (R Z5604 u26 26) u90 90),(R Z1889 u116 116),(R Z1889 u116 116)⟩,⟨(R u49 Z2694 49),Z6860,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3764,Z7779,(R Z351 u87 87)⟩,⟨Z1371,(R Z4863 u8 8),Z1371,Z1371⟩,⟨Z2061,Z5742,Z2061,Z2061⟩,⟨Z2844,(R (R Z7021 u64 64) u70 70),Z2844,Z2844⟩⟩,⟨⟨Z615,Z4084,Z615,Z615⟩,⟨(R (R Z1543 u14 14) u22 22),Z5016,(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u107 Z2233 107),Z6145,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3079 124),(R Z7169 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4444 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1660,(R (R (R Z5314 u22 22) u26 26) u90 90),Z1660,Z1660⟩,⟨(R (R Z2460 u16 16) u64 64),Z6740,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u124 Z3291 124),Z7503,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,Z7548,(R u1 Z18 1)⟩,⟨Z996,Z4524,Z996,Z996⟩,⟨Z1769,Z5386,Z1769,Z1769⟩,⟨(R u113 Z2514 113),(R Z6792 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z184,Z3602,Z7674,Z184⟩,⟨(R u23 Z1162 23),(R Z4791 u8 8),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1963,(R (R Z5627 u26 26) u90 90),Z1963,Z1963⟩,⟨Z2763,(R Z6895 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z449 65),Z3831,(R Z7807 u64 64),(R u65 Z449 65)⟩,⟨Z1410,(R Z4888 u8 8),Z1410,Z1410⟩,⟨Z2092,Z5792,Z2092,Z2092⟩,⟨Z2882,Z7087,Z2882,Z2882⟩⟩,⟨⟨(R Z746 u16 16),Z4224,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1578,Z5207,Z1578,Z1578⟩,⟨(R u107 Z2273 107),Z6468,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3139 109),(R Z7410 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z35,Z3376,(R Z7587 u64 64),Z35⟩,⟨Z1018,Z4616,Z1018,Z1018⟩,⟨(R u107 Z1819 107),(R (R (R Z5435 u22 22) u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6820,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3658,(R (R Z7726 u64 64) u116 116),(R u65 Z231 65)⟩,⟨Z1239,(R (R (R Z4830 u8 8) u26 26) u90 90),Z1239,Z1239⟩,⟨Z1996,(R (R Z5648 u26 26) u90 90),Z1996,Z1996⟩,⟨Z2784,(R Z6973 u70 70),Z2784,Z2784⟩⟩,⟨⟨(R u43 Z525 43),Z3880,(R Z7831 u64 64),(R u43 Z525 43)⟩,⟨(R u124 Z1459 124),Z4935,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2175,Z5855,Z2175,Z2175⟩,⟨Z2946,Z7120,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4296,(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1602,(R (R Z5245 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u109 Z2321 109),(R Z6599 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3189,(R Z7452 u64 64),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R (R Z7626 u64 64) u116 116),(R u65 Z71 65)⟩,⟨Z1076,(R Z4735 u8 8),Z1076,Z1076⟩,⟨Z1862,(R (R Z5591 u26 26) u90 90),Z1862,Z1862⟩,⟨Z2640,Z6845,Z2640,Z2640⟩⟩,⟨⟨Z318,Z3722,(R Z7759 u116 116),Z318⟩,⟨Z1280,(R Z4849 u8 8),Z1280,Z1280⟩,⟨Z2044,Z5701,Z2044,Z2044⟩,⟨Z2821,(R Z7003 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R Z590 u16 16),(R Z4010 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1506,(R (R Z4985 u26 26) u90 90),Z1506,Z1506⟩,⟨(R u43 Z2218 43),(R Z6026 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3015 43),Z7154,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z883,(R (R Z4427 u26 26) u90 90),Z883,Z883⟩,⟨Z1636,Z5275,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6721 u70 70),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3242,Z7476,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z156,Z3553,(R Z7655 u116 116),Z156⟩,⟨(R Z1145 u70 70),(R (R (R Z4771 u8 8) u26 26) u90 90),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u109 Z1918 109),(R (R Z5609 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R Z6869 u116 116),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,Z3793,Z7784,Z386⟩,⟨Z1387,(R Z4868 u8 8),Z1387,Z1387⟩,⟨Z2076,Z5753,Z2076,Z2076⟩,⟨Z2852,(R (R Z7026 u64 64) u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u45 Z634 45),Z4102,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u78 Z1548 78),Z5031,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u107 Z2237 107),Z6296,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3091 124),Z7232,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z970,(R (R Z4450 u26 26) u90 90),Z970,Z970⟩,⟨(R u80 Z1670 80),(R (R Z5344 u26 26) u90 90),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R Z2482 u110 110),Z6744,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u124 Z3295 124),(R Z7507 u116 116),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R Z7557 u116 116),(R u65 Z22 65)⟩,⟨Z1000,Z4556,Z1000,Z1000⟩,⟨Z1774,Z5401,Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z6797,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z188,Z3615,(R Z7678 u116 116),Z188⟩,⟨(R u23 Z1166 23),(R Z4795 u8 8),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1967,(R (R Z5632 u26 26) u90 90),Z1967,Z1967⟩,⟨Z2771,(R Z6910 u70 70),Z2771,Z2771⟩⟩,⟨⟨Z474,Z3847,Z7812,Z474⟩,⟨Z1418,(R Z4896 u8 8),Z1418,Z1418⟩,⟨Z2096,Z5819,Z2096,Z2096⟩,⟨(R Z2889 u116 116),Z7095,(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z750,Z4240,Z750,Z750⟩,⟨Z1582,(R Z5215 u22 22),Z1582,Z1582⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6476 u116 116),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u109 Z3147 109),Z7425,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R Z7600 u116 116),(R u1 Z39 1)⟩,⟨Z1027,Z4632,Z1027,Z1027⟩,⟨Z1833,(R (R (R Z5439 u22 22) u26 26) u90 90),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z6824 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,Z7737,(R u65 Z239 65)⟩,⟨Z1243,(R (R (R Z4834 u8 8) u26 26) u90 90),Z1243,Z1243⟩,⟨Z2020,Z5657,Z2020,Z2020⟩,⟨(R u23 Z2794 23),(R (R Z6977 u70 70) u116 116),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R u107 Z548 107),Z3884,(R (R Z7836 u64 64) u116 116),(R u107 Z548 107)⟩,⟨Z1468,Z4947,Z1468,Z1468⟩,⟨Z2196,Z5865,Z2196,Z2196⟩,⟨(R Z2971 u26 26),Z7133,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R (R Z4317 u22 22) u26 26) u90 90),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1614,Z5253,Z1614,Z1614⟩,⟨(R u109 Z2325 109),Z6630,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3208 u110 110),(R Z7460 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z7637,(R u65 Z115 65)⟩,⟨(R Z1090 u87 87),(R Z4740 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1876,(R (R Z5596 u26 26) u90 90),Z1876,Z1876⟩,⟨Z2651,Z6850,Z2651,Z2651⟩⟩,⟨⟨Z333,Z3741,Z7769,Z333⟩,⟨(R Z1301 u90 90),(R Z4854 u8 8),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2049,Z5716,Z2049,Z2049⟩,⟨(R Z2835 u87 87),(R (R Z7008 u64 64) u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u80 Z597 80),(R Z4032 u8 8),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1514,(R (R Z4990 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u43 Z2224 43),(R Z6078 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7159,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4432 u26 26) u90 90),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5290,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6727 u70 70),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3250,(R (R Z7482 u64 64) u116 116),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3575,Z7660,(R Z166 u8 8)⟩,⟨(R u23 Z1150 23),(R Z4775 u8 8),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u109 Z1931 109),(R (R Z5613 u26 26) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z6873 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u80 Z396 80),Z3799,(R (R Z7790 u64 64) u116 116),(R u80 Z396 80)⟩,⟨Z1392,(R Z4872 u8 8),Z1392,Z1392⟩,⟨Z2080,Z5768,Z2080,Z2080⟩,⟨(R Z2861 u64 64),(R (R Z7035 u64 64) u70 70),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4120,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u78 Z1555 78),Z5045,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u107 Z2241 107),(R Z6332 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 (R Z3100 u116 116) 124),Z7280,(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4454 u26 26) u90 90),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5348 u26 26) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2496 49),Z6758,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3299,Z7527,Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,(R Z7563 u64 64),(R u65 Z26 65)⟩,⟨Z1004,Z4570,Z1004,Z1004⟩,⟨Z1780,Z5408,Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z6803,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z192,Z3620,Z7682,Z192⟩,⟨(R u23 Z1171 23),(R (R Z4804 u8 8) u22 22),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1972,(R (R Z5637 u26 26) u90 90),Z1972,Z1972⟩,⟨Z2775,(R Z6939 u70 70),Z2775,Z2775⟩⟩,⟨⟨(R u78 Z492 78),Z3866,Z7819,(R u78 Z492 78)⟩,⟨(R (R Z1435 u26 26) u60 60),(R Z4903 u8 8),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨Z2100,Z5837,Z2100,Z2100⟩,⟨(R u49 Z2895 49),Z7109,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4262 u26 26) u90 90),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u23 Z1586 23),(R (R Z5236 u26 26) u90 90),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2307 45),(R Z6490 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3158,(R Z7429 u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,Z7606,(R u1 Z43 1)⟩,⟨(R Z1037 u116 116),Z4680,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1849,(R Z5473 u22 22),Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z6828 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3688,Z7744,(R (R Z270 u8 8) u22 22)⟩,⟨(R Z1250 u87 87),(R Z4839 u8 8),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2026,Z5667,Z2026,Z2026⟩,⟨Z2801,(R (R Z6981 u64 64) u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z557 107),(R Z3976 u8 8),(R Z7842 u64 64),(R u107 Z557 107)⟩,⟨Z1477,(R Z4959 u22 22),Z1477,Z1477⟩,⟨(R Z2203 u110 110),Z5990,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2978,Z7141,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4326 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1621,Z5262,Z1621,Z1621⟩,⟨(R u45 Z2330 45),(R Z6654 u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3232 u64 64),Z7464,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,Z7644,(R u65 Z125 65)⟩,⟨Z1125,(R Z4744 u8 8),Z1125,Z1125⟩,⟨Z1885,(R (R Z5600 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2681,(R Z6855 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R Z347 u87 87),Z3760,(R Z7775 u64 64),(R Z347 u87 87)⟩,⟨Z1306,(R Z4859 u8 8),Z1306,Z1306⟩,⟨Z2054,Z5731,Z2054,Z2054⟩,⟨(R Z2839 u87 87),(R (R Z7015 u64 64) u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z605,Z4056,Z605,Z605⟩,⟨Z1518,Z5011,Z1518,Z1518⟩,⟨(R u107 Z2228 107),Z6120,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3041 107),(R Z7163 u116 116),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4437 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1656,Z5301,Z1656,Z1656⟩,⟨(R Z2456 u64 64),Z6734,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3260,(R Z7487 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z174,Z3582,Z7664,Z174⟩,⟨(R u23 Z1154 23),(R Z4780 u8 8),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1944,(R (R Z5618 u26 26) u90 90),Z1944,Z1944⟩,⟨Z2742,Z6878,Z2742,Z2742⟩⟩,⟨⟨(R Z402 u70 70),Z3813,(R Z7795 u64 64),(R Z402 u70 70)⟩,⟨Z1397,(R Z4878 u8 8),Z1397,Z1397⟩,⟨Z2084,Z5773,Z2084,Z2084⟩,⟨Z2868,Z7070,Z2868,Z2868⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4202 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u78 Z1565 78),Z5056,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u43 Z2246 43),Z6372,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7401,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4464 u26 26) u90 90),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1731,Z5363,Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z6783,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3305,(R Z7534 u116 116),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,(R Z7541 u116 116),(R u1 Z8 1)⟩,⟨Z993,Z4496,Z993,Z993⟩,⟨Z1755,Z5377,Z1755,Z1755⟩,⟨(R u113 Z2511 113),(R Z6788 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z179,Z3598,Z7670,Z179⟩,⟨(R u23 Z1159 23),(R Z4788 u8 8),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1959,(R (R Z5624 u26 26) u90 90),Z1959,Z1959⟩,⟨(R Z2757 u22 22),(R Z6887 u70 70),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3828,(R Z7803 u116 116),(R u65 Z434 65)⟩,⟨Z1407,(R Z4884 u8 8),Z1407,Z1407⟩,⟨Z2089,Z5782,Z2089,Z2089⟩,⟨Z2876,Z7079,Z2876,Z2876⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4212,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1575,Z5202,Z1575,Z1575⟩,⟨(R u107 Z2270 107),Z6462,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3121 45),(R Z7406 u116 116),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z7572,(R u65 Z31 65)⟩,⟨Z1009,Z4596,Z1009,Z1009⟩,⟨(R u43 Z1793 43),(R (R (R Z5432 u22 22) u26 26) u90 90),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2529 49),Z6812,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,(R Z7704 u64 64),(R u1 Z200 1)⟩,⟨(R u23 Z1210 23),(R (R (R Z4827 u8 8) u26 26) u90 90),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R (R Z1993 u70 70) u110 110),(R (R Z5643 u26 26) u90 90),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2781,(R Z6953 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u43 Z519 43),Z3876,(R (R Z7826 u64 64) u116 116),(R u43 Z519 43)⟩,⟨(R u124 Z1449 124),Z4929,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5845,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2934 113),Z7114,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4293,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1591,(R (R Z5241 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u45 Z2312 45),Z6588,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),Z7447,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R Z7617 u64 64),(R u65 Z65 65)⟩,⟨Z1042,Z4716,Z1042,Z1042⟩,⟨Z1858,(R (R Z5588 u26 26) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6842,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 Z314 23),Z3712,Z7755,(R u23 Z314 23)⟩,⟨(R Z1276 u26 26),(R Z4845 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2038,Z5682,Z2038,Z2038⟩,⟨Z2816,(R Z6998 u70 70),Z2816,Z2816⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4000 u8 8) u26 26) u90 90),(R (R Z7848 u64 64) u116 116),(R Z586 u16 16)⟩,⟨Z1496,(R (R Z4982 u26 26) u90 90),Z1496,Z1496⟩,⟨(R u43 Z2213 43),Z6008,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2997 u90 90),Z7149,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4424 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1626,Z5270,Z1626,Z1626⟩,⟨(R u45 Z2337 45),(R Z6708 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3238,(R Z7473 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z139,Z3536,Z7652,Z139⟩,⟨Z1139,(R Z4750 u8 8),Z1139,Z1139⟩,⟨Z1890,(R (R Z5606 u26 26) u90 90),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z6862 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3765,(R Z7781 u64 64),(R Z352 u87 87)⟩,⟨Z1381,(R Z4864 u8 8),Z1381,Z1381⟩,⟨Z2063,Z5743,Z2063,Z2063⟩,⟨Z2846,(R (R Z7022 u70 70) u116 116),Z2846,Z2846⟩⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5019,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2234 107),Z6147,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3082 124),(R Z7171 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z936,(R (R Z4446 u26 26) u90 90),Z936,Z936⟩,⟨(R u80 Z1661 80),(R (R Z5340 u26 26) u90 90),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u80 Z2479 80),Z6741,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3292,Z7504,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R Z7551 u64 64),(R u65 Z19 65)⟩,⟨Z997,Z4530,Z997,Z997⟩,⟨Z1770,Z5392,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6793,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z185,Z3603,Z7675,Z185⟩,⟨(R u23 Z1163 23),(R Z4792 u8 8),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1964,(R (R Z5628 u26 26) u90 90),Z1964,Z1964⟩,⟨Z2764,(R Z6898 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z455,Z3842,(R Z7808 u116 116),Z455⟩,⟨Z1411,(R Z4890 u8 8),Z1411,Z1411⟩,⟨Z2093,Z5798,Z2093,Z2093⟩,⟨Z2886,Z7089,Z2886,Z2886⟩⟩,⟨⟨(R Z747 u16 16),Z4232,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1579,(R (R (R Z5209 u22 22) u26 26) u90 90),Z1579,Z1579⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6469,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u109 Z3141 109),(R Z7418 u116 116),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R Z7592 u116 116),(R u1 Z36 1)⟩,⟨Z1021,Z4620,Z1021,Z1021⟩,⟨(R u107 Z1827 107),(R (R (R Z5436 u22 22) u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),Z6821,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3660,(R Z7729 u64 64),(R u65 Z232 65)⟩,⟨Z1240,(R (R (R Z4831 u8 8) u26 26) u90 90),Z1240,Z1240⟩,⟨Z2006,(R (R Z5649 u26 26) u90 90),Z2006,Z2006⟩,⟨Z2786,(R Z6974 u70 70),Z2786,Z2786⟩⟩,⟨⟨(R u43 Z531 43),Z3881,(R Z7832 u64 64),(R u43 Z531 43)⟩,⟨(R Z1460 u90 90),Z4936,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2176,Z5856,Z2176,Z2176⟩,⟨Z2952,Z7122,Z2952,Z2952⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4306,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1605,(R (R Z5246 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u109 Z2322 109),(R Z6600 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3195,Z7455,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z88,Z3465,(R Z7629 u64 64),Z88⟩,⟨Z1077,(R (R Z4736 u8 8) u22 22),Z1077,Z1077⟩,⟨Z1863,(R (R Z5592 u26 26) u90 90),Z1863,Z1863⟩,⟨Z2647,(R Z6847 u64 64),Z2647,Z2647⟩⟩,⟨⟨(R u23 Z320 23),Z3733,(R Z7760 u116 116),(R u23 Z320 23)⟩,⟨Z1292,(R Z4850 u8 8),Z1292,Z1292⟩,⟨Z2046,Z5710,Z2046,Z2046⟩,⟨Z2827,(R (R Z7004 u70 70) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R Z591 u16 16),(R Z4012 u8 8),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1507,(R (R Z4986 u26 26) u90 90),Z1507,Z1507⟩,⟨(R u43 Z2221 43),(R Z6028 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3016 43),Z7155,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z4428 u26 26) u90 90),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1646 u16 16),Z5276,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6723 u70 70),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3244,(R Z7478 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z161,Z3557,Z7656,Z161⟩,⟨(R Z1146 u70 70),(R Z4772 u8 8),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z1924 109),(R (R Z5610 u26 26) u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z6870,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3794,(R Z7786 u64 64),(R u80 Z387 80)⟩,⟨Z1388,(R Z4869 u8 8),Z1388,Z1388⟩,⟨Z2077,Z5755,Z2077,Z2077⟩,⟨Z2853,(R (R (R Z7030 u64 64) u70 70) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4104,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1549,Z5037,Z1549,Z1549⟩,⟨(R u107 Z2238 107),Z6302,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3094 124),(R Z7237 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z971,(R (R Z4451 u26 26) u90 90),Z971,Z971⟩,⟨(R u80 Z1671 80),(R (R Z5345 u26 26) u90 90),(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u49 Z2490 49),Z6745,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 Z3296 124),Z7508,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R Z7558 u116 116),(R u65 Z23 65)⟩,⟨Z1001,Z4560,Z1001,Z1001⟩,⟨Z1775,Z5402,Z1775,Z1775⟩,⟨(R u113 Z2521 113),Z6798,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z189,Z3616,(R Z7679 u116 116),Z189⟩,⟨(R u23 Z1167 23),(R Z4797 u8 8),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1968,(R (R Z5633 u26 26) u90 90),Z1968,Z1968⟩,⟨Z2772,(R Z6932 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3848,(R Z7814 u64 64),(R (R Z480 u14 14) u26 26)⟩,⟨Z1419,(R Z4897 u8 8),Z1419,Z1419⟩,⟨Z2097,Z5828,Z2097,Z2097⟩,⟨(R Z2891 u116 116),Z7098,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R u80 Z752 80),Z4246,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u23 Z1583 23),(R Z5217 u22 22),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2299 45),Z6478,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),Z7426,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,Z7601,(R u1 Z40 1)⟩,⟨Z1029,Z4636,Z1029,Z1029⟩,⟨Z1837,(R (R (R Z5441 u22 22) u26 26) u90 90),Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6825,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3680,(R Z7740 u64 64),(R Z244 u70 70)⟩,⟨Z1245,(R (R (R Z4836 u8 8) u26 26) u90 90),Z1245,Z1245⟩,⟨Z2021,Z5664,Z2021,Z2021⟩,⟨Z2795,(R Z6978 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z551 107),Z3885,Z7837,(R u107 Z551 107)⟩,⟨Z1470,Z4950,Z1470,Z1470⟩,⟨Z2197,Z5972,Z2197,Z2197⟩,⟨(R (R Z2972 u26 26) u60 60),Z7137,(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R Z4318 u22 22) u26 26) u90 90),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1617,Z5257,Z1617,Z1617⟩,⟨(R u109 Z2326 109),Z6638,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3209 u110 110),Z7461,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R Z7638 u116 116),(R u65 Z116 65)⟩,⟨(R Z1091 u87 87),(R Z4741 u8 8),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1878,(R (R Z5597 u26 26) u90 90),Z1878,Z1878⟩,⟨(R Z2652 u60 60),(R Z6851 u116 116),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z335,Z3756,Z7770,Z335⟩,⟨(R Z1302 u90 90),(R Z4855 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2050,Z5720,Z2050,Z2050⟩,⟨(R Z2836 u87 87),(R Z7009 u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z599,(R Z4036 u8 8),Z599,Z599⟩,⟨Z1515,Z5000,Z1515,Z1515⟩,⟨(R u43 Z2225 43),(R Z6090 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7160,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z921,(R (R Z4433 u26 26) u90 90),Z921,Z921⟩,⟨(R (R Z1650 u16 16) u64 64),Z5293,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6728 u70 70),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3252,Z7483,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3578,Z7661,(R Z167 u8 8)⟩,⟨(R u23 Z1151 23),(R Z4776 u8 8),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u109 Z1936 109),(R (R Z5615 u26 26) u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2726 113),(R Z6874 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z397 80),Z3800,Z7791,(R u80 Z397 80)⟩,⟨Z1393,(R Z4874 u8 8),Z1393,Z1393⟩,⟨Z2081,Z5769,Z2081,Z2081⟩,⟨(R Z2864 u64 64),(R (R Z7036 u64 64) u70 70),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4190,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1559 78),Z5047,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨Z2242,(R Z6348 u64 64),Z2242,Z2242⟩,⟨(R u124 Z3101 124),(R (R Z7286 u64 64) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4455 u26 26) u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5350 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),Z6779,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 Z3301 124),(R Z7530 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R Z7565 u64 64),(R u65 Z27 65)⟩,⟨Z1005,Z4572,Z1005,Z1005⟩,⟨Z1781,Z5410,Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R Z6805 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z193,Z3633,(R Z7684 u64 64),Z193⟩,⟨(R u23 Z1172 23),(R (R Z4805 u8 8) u22 22),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1975,(R (R Z5638 u26 26) u90 90),Z1975,Z1975⟩,⟨Z2776,(R Z6940 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u78 Z498 78),Z3868,Z7820,(R u78 Z498 78)⟩,⟨(R (R Z1437 u26 26) u60 60),Z4921,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨Z2101,Z5839,Z2101,Z2101⟩,⟨(R u49 Z2898 49),Z7110,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z764,Z4270,Z764,Z764⟩,⟨(R u23 Z1587 23),(R (R Z5237 u26 26) u90 90),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2308 45),(R Z6492 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3176,Z7431,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R Z7607 u116 116),(R u1 Z44 1)⟩,⟨(R Z1038 u116 116),Z4688,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1850,(R Z5483 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6829,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z3690,(R Z7747 u64 64),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R Z1251 u87 87),(R Z4840 u8 8),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2028,Z5670,Z2028,Z2028⟩,⟨(R u23 Z2802 23),(R Z6994 u70 70),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u107 Z558 107),(R Z3984 u8 8),(R Z7843 u116 116),(R u107 Z558 107)⟩,⟨Z1489,(R Z4961 u22 22),Z1489,Z1489⟩,⟨(R Z2204 u110 110),Z5994,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u124 Z2983 124),Z7142,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4338 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1622 u87 87),Z5263,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2331 45),(R Z6670 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3234 u64 64),(R Z7467 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3498,Z7646,(R u65 Z126 65)⟩,⟨Z1126,(R Z4745 u8 8),Z1126,Z1126⟩,⟨(R Z1886 u116 116),(R (R Z5601 u26 26) u90 90),(R Z1886 u116 116),(R Z1886 u116 116)⟩,⟨(R u49 Z2682 49),Z6856,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z348,Z3761,Z7776,Z348⟩,⟨Z1360,(R Z4860 u8 8),Z1360,Z1360⟩,⟨Z2055,Z5733,Z2055,Z2055⟩,⟨Z2840,(R Z7016 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4069 u26 26) u90 90),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1519,Z5013,Z1519,Z1519⟩,⟨(R u107 Z2229 107),Z6124,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),(R Z7164 u116 116),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4438 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u80 Z1657 80),Z5303,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R Z2457 u16 16),Z6736,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3261,Z7492,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z175,Z3585,(R Z7666 u64 64),Z175⟩,⟨(R u23 Z1155 23),(R Z4782 u8 8),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1950,(R (R Z5619 u26 26) u90 90),Z1950,Z1950⟩,⟨Z2745,(R Z6880 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z406,Z3816,(R Z7796 u64 64),Z406⟩,⟨Z1398,(R Z4879 u8 8),Z1398,Z1398⟩,⟨Z2085,Z5774,Z2085,Z2085⟩,⟨Z2869,Z7074,Z2869,Z2869⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4203 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1567 u90 90),(R (R Z5195 u26 26) u90 90),(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R u43 Z2247 43),(R Z6384 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3105,Z7402,Z3105,Z3105⟩⟩,⟨⟨Z989,(R (R Z4466 u26 26) u90 90),Z989,Z989⟩,⟨Z1742,Z5368,Z1742,Z1742⟩,⟨(R u113 Z2507 113),Z6784,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3307 124),Z7535,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z7542,(R u1 Z9 1)⟩,⟨Z994,Z4516,Z994,Z994⟩,⟨Z1756,Z5380,Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6789,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z180,Z3599,(R Z7672 u64 64),Z180⟩,⟨(R u23 Z1160 23),(R Z4789 u8 8),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1961,(R (R Z5625 u26 26) u90 90),Z1961,Z1961⟩,⟨(R Z2759 u22 22),(R Z6889 u70 70),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,Z7804,(R u65 Z440 65)⟩,⟨Z1408,(R Z4885 u8 8),Z1408,Z1408⟩,⟨Z2090,Z5788,Z2090,Z2090⟩,⟨Z2880,(R Z7081 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),Z4216,(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨Z1576,Z5203,Z1576,Z1576⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6464,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3134 109),Z7407,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,(R Z7573 u116 116),(R u65 Z32 65)⟩,⟨Z1016,Z4600,Z1016,Z1016⟩,⟨(R u107 Z1815 107),(R (R (R Z5433 u22 22) u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z6813 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3654,(R Z7711 u64 64),(R u1 Z201 1)⟩,⟨Z1219,(R (R (R Z4828 u8 8) u26 26) u90 90),Z1219,Z1219⟩,⟨(R (R Z1994 u70 70) u110 110),(R (R Z5645 u26 26) u90 90),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2782,(R Z6955 u70 70),Z2782,Z2782⟩⟩,⟨⟨(R u43 Z521 43),Z3878,Z7827,(R u43 Z521 43)⟩,⟨(R u124 Z1457 124),Z4931,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5846,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z7116,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4294,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u23 Z1592 23),(R (R Z5242 u26 26) u90 90),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2319 109),(R Z6597 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3184 u64 64),(R Z7448 u116 116),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R Z7618 u116 116),(R u65 Z69 65)⟩,⟨(R u23 Z1057 23),Z4720,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z1859,(R (R Z5589 u26 26) u90 90),Z1859,Z1859⟩,⟨(R Z2626 u116 116),(R Z6843 u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z315,Z3715,Z7756,Z315⟩,⟨(R Z1278 u26 26),(R Z4847 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2041,Z5691,Z2041,Z2041⟩,⟨Z2818,(R (R Z7000 u64 64) u70 70),Z2818,Z2818⟩⟩,⟨⟨(R Z587 u16 16),(R Z4004 u8 8),(R Z7850 u64 64),(R Z587 u16 16)⟩,⟨Z1503,(R (R Z4983 u26 26) u90 90),Z1503,Z1503⟩,⟨(R u43 Z2214 43),(R Z6012 u116 116),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R Z7151 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4425 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1627,Z5271,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6713 u70 70),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3239,(R Z7474 u116 116),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z141,Z3542,Z7653,Z141⟩,⟨(R Z1142 u70 70),(R Z4768 u8 8),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨(R u45 Z1892 45),(R (R Z5607 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),Z6863,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3767,(R Z7782 u116 116),(R u80 Z384 80)⟩,⟨Z1382,(R Z4866 u8 8),Z1382,Z1382⟩,⟨Z2066,Z5745,Z2066,Z2066⟩,⟨Z2847,(R Z7023 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z631 45),Z4092,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5020,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2235 107),Z6158,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3085 124),Z7190,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u23 Z941 23),(R (R Z4448 u26 26) u90 90),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u80 Z1667 80),(R (R Z5341 u26 26) u90 90),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u80 Z2480 80),Z6742,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3293,Z7505,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R Z7552 u116 116),(R u65 Z20 65)⟩,⟨Z998,Z4536,Z998,Z998⟩,⟨Z1771,Z5398,Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6794,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z186,Z3613,Z7676,Z186⟩,⟨(R u23 Z1164 23),(R Z4793 u8 8),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1965,(R (R Z5630 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2769,(R (R Z6900 u64 64) u70 70),Z2769,Z2769⟩⟩,⟨⟨Z459,Z3843,(R Z7809 u116 116),Z459⟩,⟨Z1412,(R Z4893 u8 8),Z1412,Z1412⟩,⟨Z2094,Z5809,Z2094,Z2094⟩,⟨(R Z2887 u116 116),Z7091,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨(R Z748 u16 16),Z4234,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u23 Z1580 23),(R Z5213 u22 22),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6470,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u109 Z3143 109),Z7423,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,Z7597,(R u1 Z37 1)⟩,⟨Z1023,Z4624,Z1023,Z1023⟩,⟨(R u107 Z1828 107),(R (R (R Z5437 u22 22) u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),Z6822,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,Z7733,(R u65 Z233 65)⟩,⟨Z1241,(R (R (R Z4832 u8 8) u26 26) u90 90),Z1241,Z1241⟩,⟨Z2017,(R (R Z5652 u26 26) u90 90),Z2017,Z2017⟩,⟨Z2787,(R Z6975 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z542 107),Z3882,(R Z7833 u116 116),(R u107 Z542 107)⟩,⟨Z1466,(R (R Z4939 u26 26) u90 90),Z1466,Z1466⟩,⟨Z2177,Z5859,Z2177,Z2177⟩,⟨Z2963,Z7129,Z2963,Z2963⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4308,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1610,Z5247,Z1610,Z1610⟩,⟨(R u109 Z2323 109),Z6620,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3205 u110 110),(R Z7456 u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R Z7631 u64 64),(R u1 Z89 1)⟩,⟨Z1078,(R (R (R Z4738 u8 8) u26 26) u90 90),Z1078,Z1078⟩,⟨Z1864,(R (R Z5593 u26 26) u90 90),Z1864,Z1864⟩,⟨(R Z2649 u60 60),Z6848,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z322 u8 8),Z3735,Z7763,(R Z322 u8 8)⟩,⟨Z1293,(R Z4851 u8 8),Z1293,Z1293⟩,⟨Z2047,Z5711,Z2047,Z2047⟩,⟨Z2830,(R Z7005 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u80 Z592 80),(R Z4026 u8 8),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1509,(R (R Z4987 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u43 Z2222 43),(R Z6046 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3018 43),(R Z7157 u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (R Z4429 u26 26) u90 90),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1647 u64 64),Z5280,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6724 u70 70),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3246,(R Z7479 u116 116),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3560,Z7657,(R Z162 u8 8)⟩,⟨(R Z1147 u70 70),(R Z4773 u8 8),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u109 Z1925 109),(R (R Z5611 u26 26) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z6871,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3795,(R Z7787 u116 116),(R u80 Z388 80)⟩,⟨Z1389,(R Z4870 u8 8),Z1389,Z1389⟩,⟨Z2078,Z5763,Z2078,Z2078⟩,⟨Z2856,(R Z7031 u70 70),Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4108,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u78 Z1553 78),Z5040,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u107 Z2239 107),Z6304,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3097 124),Z7261,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z972,(R (R Z4452 u26 26) u90 90),Z972,Z972⟩,⟨Z1673,(R (R Z5346 u26 26) u90 90),Z1673,Z1673⟩,⟨(R u49 Z2492 49),Z6746,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u124 Z3297 124),(R Z7511 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z7560 u64 64) u116 116),(R u65 Z24 65)⟩,⟨Z1002,Z4566,Z1002,Z1002⟩,⟨Z1778,Z5403,Z1778,Z1778⟩,⟨Z2522,Z6800,Z2522,Z2522⟩⟩,⟨⟨Z190,Z3618,(R Z7680 u116 116),Z190⟩,⟨(R u23 Z1168 23),(R Z4798 u8 8),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1969,(R (R Z5634 u26 26) u90 90),Z1969,Z1969⟩,⟨Z2773,(R Z6934 u70 70),Z2773,Z2773⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3854,(R Z7816 u64 64),(R (R Z484 u14 14) u26 26)⟩,⟨Z1421,(R Z4899 u8 8),Z1421,Z1421⟩,⟨Z2098,Z5830,Z2098,Z2098⟩,⟨(R Z2892 u116 116),Z7099,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R u80 Z755 80),Z4248,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1584,(R Z5221 u22 22),Z1584,Z1584⟩,⟨(R u45 Z2300 45),Z6482,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3151 109),Z7427,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,Z7602,(R u1 Z41 1)⟩,⟨Z1032,Z4648,Z1032,Z1032⟩,⟨Z1840,(R (R (R Z5442 u22 22) u26 26) u90 90),Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6826,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z3684,Z7741,(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1246,(R (R (R Z4837 u8 8) u26 26) u90 90),Z1246,Z1246⟩,⟨Z2022,Z5665,Z2022,Z2022⟩,⟨(R u23 Z2796 23),(R Z6979 u70 70),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u107 Z554 107),Z3886,(R Z7839 u64 64),(R u107 Z554 107)⟩,⟨Z1471,Z4951,Z1471,Z1471⟩,⟨Z2201,Z5982,Z2201,Z2201⟩,⟨(R u124 Z2973 124),Z7138,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u80 Z820 80),(R (R (R Z4319 u22 22) u26 26) u90 90),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R Z1619 u87 87),Z5258,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2327 109),(R Z6650 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3210 u110 110),Z7462,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,Z7640,(R u65 Z117 65)⟩,⟨(R Z1094 u87 87),(R Z4742 u8 8),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1881,(R (R Z5598 u26 26) u90 90),Z1881,Z1881⟩,⟨(R Z2653 u60 60),Z6852,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z341,Z3758,(R Z7771 u116 116),Z341⟩,⟨(R Z1304 u90 90),(R Z4857 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2051,Z5724,Z2051,Z2051⟩,⟨(R Z2837 u87 87),(R Z7010 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4044 u8 8),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1516,Z5002,Z1516,Z1516⟩,⟨(R u107 Z2226 107),(R (R Z6098 u64 64) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7161,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z922,(R (R Z4434 u26 26) u90 90),Z922,Z922⟩,⟨(R (R Z1651 u16 16) u64 64),Z5296,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2435,(R (R Z6730 u64 64) u70 70),Z2435,Z2435⟩,⟨Z3255,Z7484,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z172,Z3579,(R Z7662 u116 116),Z172⟩,⟨(R u23 Z1152 23),(R Z4777 u8 8),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1939,(R (R Z5616 u26 26) u90 90),Z1939,Z1939⟩,⟨Z2731,(R Z6875 u116 116),Z2731,Z2731⟩⟩,⟨⟨Z398,Z3810,Z7792,Z398⟩,⟨Z1394,(R Z4875 u8 8),Z1394,Z1394⟩,⟨Z2082,Z5770,Z2082,Z2082⟩,⟨(R Z2865 u64 64),Z7047,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4196 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1560,Z5049,Z1560,Z1560⟩,⟨(R u43 Z2243 43),Z6354,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z7398,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4456 u26 26) u90 90),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5351 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2503 49),Z6780,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u124 Z3302 124),Z7531,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3353,Z7568,(R u65 Z28 65)⟩,⟨Z1006,Z4576,Z1006,Z1006⟩,⟨Z1782,Z5411,Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z6806,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3635,(R Z7686 u64 64),Z194⟩,⟨Z1201,(R (R Z4809 u8 8) u22 22),Z1201,Z1201⟩,⟨Z1981,(R (R Z5639 u26 26) u90 90),Z1981,Z1981⟩,⟨Z2778,(R Z6942 u70 70),Z2778,Z2778⟩⟩,⟨⟨(R u78 Z503 78),Z3873,(R Z7822 u64 64),(R u78 Z503 78)⟩,⟨(R u124 Z1446 124),(R (R Z4924 u26 26) u90 90),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5841,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z7111,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z776,Z4272,Z776,Z776⟩,⟨Z1588,(R (R Z5238 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u45 Z2309 45),Z6574,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3179 u64 64),Z7432,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R Z7611 u64 64),(R u1 Z45 1)⟩,⟨(R Z1039 u116 116),Z4692,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1851,(R Z5484 u22 22),Z1851,Z1851⟩,⟨(R u113 Z2612 113),Z6833,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3707,Z7748,(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1252 u87 87),(R Z4842 u8 8),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2029,Z5671,Z2029,Z2029⟩,⟨Z2804,(R Z6995 u70 70),Z2804,Z2804⟩⟩,⟨⟨Z559,(R (R (R Z3997 u8 8) u26 26) u90 90),(R (R Z7845 u64 64) u116 116),Z559⟩,⟨Z1490,(R (R Z4979 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2205,Z6005,Z2205,Z2205⟩,⟨(R u124 Z2984 124),(R Z7144 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4355 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1623 u87 87),Z5266,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u45 Z2332 45),(R (R Z6686 u64 64) u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),Z7468,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R Z7647 u116 116),(R u65 Z127 65)⟩,⟨Z1128,(R Z4746 u8 8),Z1128,Z1128⟩,⟨(R Z1887 u116 116),(R (R Z5602 u26 26) u90 90),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u49 Z2687 49),Z6857,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3762,(R Z7777 u116 116),(R Z349 u87 87)⟩,⟨Z1362,(R Z4861 u8 8),Z1362,Z1362⟩,⟨Z2057,Z5738,Z2057,Z2057⟩,⟨Z2841,(R Z7018 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4070 u26 26) u90 90),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1523,Z5014,Z1523,Z1523⟩,⟨(R u107 Z2230 107),Z6138,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3044 107),(R (R Z7166 u64 64) u116 116),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z932,(R (R Z4440 u26 26) u90 90),Z932,Z932⟩,⟨Z1658,Z5305,Z1658,Z1658⟩,⟨(R (R Z2458 u16 16) u64 64),Z6738,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3262,(R Z7496 u116 116),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z176,Z3589,Z7667,Z176⟩,⟨(R u23 Z1156 23),(R Z4783 u8 8),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1953,(R (R Z5620 u26 26) u90 90),Z1953,Z1953⟩,⟨Z2748,(R Z6882 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z408 1),Z3817,Z7797,(R u1 Z408 1)⟩,⟨Z1399,(R Z4881 u8 8),Z1399,Z1399⟩,⟨Z2086,Z5777,Z2086,Z2086⟩,⟨Z2870,Z7075,Z2870,Z2870⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z4204 u26 26) u90 90),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1572,Z5196,Z1572,Z1572⟩,⟨(R u43 Z2249 43),Z6392,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3108 45),Z7403,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z990,(R (R Z4468 u26 26) u90 90),Z990,Z990⟩,⟨Z1748,Z5372,Z1748,Z1748⟩,⟨(R u113 Z2508 113),Z6785,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u124 Z3308 124),(R Z7538 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37046 ok37046)
