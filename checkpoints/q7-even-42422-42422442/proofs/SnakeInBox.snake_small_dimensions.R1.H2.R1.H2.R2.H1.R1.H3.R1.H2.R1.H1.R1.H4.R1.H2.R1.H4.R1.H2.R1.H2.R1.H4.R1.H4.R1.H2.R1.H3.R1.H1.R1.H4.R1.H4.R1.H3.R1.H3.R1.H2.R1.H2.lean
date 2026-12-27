import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s36450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1062957271447273532) (lf 57349)) (node (lf 11879637157) (lf 900806791724777488) (lf 11879637157) (lf 11879637157)) (node (lf 128106595131529) (lf 1098994316951322636) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 8707745985290935238668) (lf 16712016103) (lf 16712016103))) (node (node (lf 9740205143286557491204) (lf 3228009) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16040419495) (lf 7600923333064909127704) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573325) (lf 116009885728810) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792662171696) (lf 792723705108496420) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7748434236364146507923) (lf 123158389325840) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 7600959378354602573878) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385241) (lf 129757339058284) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 6494019616045590200356) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 1008911876090257472) (lf 1302683) (lf 1302683)) (node (lf 1441187618913452080) (lf 9372026963314640552008) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1892581) (lf 720654015100207116) (lf 1892581) (lf 1892581)) (node (lf 1144050660901912768) (lf 1098971775351881770) (lf 1144050660901912768) (lf 1144050660901912768)))) (node (node (node (lf 1597587) (lf 3547567) (lf 8707908142365311565886) (lf 1597587)) (node (lf 15637881009) (lf 900825483422728208) (lf 15637881009) (lf 15637881009)) (node (lf 15772262603) (lf 1062965520469164052) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 747675607495917582) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624254603) (lf 3506545) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446929) (lf 8855364980474223640600) (lf 62126769446929) (lf 62126769446929)) (node (lf 942163) (lf 950363986791481392) (lf 942163) (lf 942163)) (node (lf 16175177905) (lf 828755800662409258) (lf 16175177905) (lf 16175177905))) (node (node (lf 14295408773) (lf 927848735823216664) (lf 14295408773) (lf 14295408773)) (node (lf 2039993) (lf 8855446061760190873654) (lf 2039993) (lf 2039993)) (node (lf 16711884953) (lf 639585917903945736) (lf 16711884953) (lf 16711884953)) (node (lf 16712114361) (lf 114360215633956) (lf 16712114361) (lf 16712114361))) (node (node (lf 10551960982613777399830) (lf 1117002671837872200) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 9150593980134220103758) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 1062937482385784844) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 7231952435987167510576) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 10000375941) (lf 10000375941)) (node (lf 2885984269) (lf 1080976068271767568) (lf 2885984269) (lf 2885984269)) (node (lf 114912724082829) (lf 129757338665068) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 8781695092272004923406) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43431850270731) (lf 3219847) (lf 43431850270731) (lf 43431850270731)) (node (lf 16443138213) (lf 8855256897381701435422) (lf 16443138213) (lf 16443138213)) (node (lf 1098997070630109332) (lf 122607895019576) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16846315699) (lf 1098975076840013872) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532353863706) (lf 7822347334334842257472) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1728667) (lf 936838891573641224) (lf 1728667) (lf 1728667)) (node (lf 16779215084) (lf 792724797909237798) (lf 16779215084) (lf 16779215084))) (node (node (lf 106113677910169) (lf 1144027568137027662) (lf 106113677910169) (lf 106113677910169)) (node (lf 7822338331541218279556) (lf 1004399483054063624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 6567806579146423091212) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 8707746005082144538672) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865974057386020) (lf 1144050653250650128) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 12322920488879339946054) (lf 1062972118612672548) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114734831) (lf 8781415872393642328084) (lf 17114734831) (lf 17114734831))) (node (node (lf 9346855575561) (lf 107212584452112) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 8265096195010743402526) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777863) (lf 129749620613180) (lf 1777863) (lf 1777863)) (node (lf 2023543) (lf 882809991307231294) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929301) (lf 1008906378532012067) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114341567) (lf 7822338331533634011208) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 828737102253850632) (lf 1843297) (lf 1843297)) (node (lf 2089201) (lf 936845490925207594) (lf 2089201) (lf 2089201))) (node (node (lf 1351813) (lf 1144050653250650147) (lf 1351813) (lf 1351813)) (node (lf 57729259987013) (lf 950350790235832332) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 8560081960708442816524) (lf 16577847527) (lf 16577847527)) (node (lf 3309861) (lf 114361557811256) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 129756331606076) (lf 1106053)) (node (lf 12416589991) (lf 1008893184392282128) (lf 12416589991) (lf 12416589991)) (node (lf 8560262142083443769540) (lf 116008006680590) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145161) (lf 9003074034455920082956) (lf 16175145161) (lf 16175145161))) (node (node (lf 10268778629) (lf 3195245) (lf 10268778629) (lf 10268778629)) (node (lf 16040386703) (lf 9150449835259330035736) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353743) (lf 950367284923760682) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194349) (lf 114360216453156) (lf 16175194349) (lf 16175194349))) (node (node (lf 1243006692703223812) (lf 136350381572112) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1405189058262908952) (lf 9150485880549023481910) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8120901705) (lf 1062977069569114216) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 936842191987621924) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671579275) (lf 1080969471201927232) (lf 10671579275) (lf 10671579275)) (node (lf 12953526449) (lf 8265096220299510841420) (lf 12953526449) (lf 12953526449)) (node (lf 1876131) (lf 936826797213990924) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 936856486041649194) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1062963874422947908) (lf 1409359877)) (node (lf 1044931881714614408) (lf 1008911876090232848) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8634004080183119200394) (lf 122606956314666) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 6567833601843698991118) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3195253) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 8855392002071987912728) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 122609506582576) (lf 1990867) (lf 1990867)) (node (lf 132506789224625) (lf 1044928582776586282) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910035) (lf 1080947480969109528) (lf 1677910035) (lf 1677910035)) (node (lf 16711622809) (lf 9372062982216054931510) (lf 16711622809) (lf 16711622809)) (node (lf 761883) (lf 792721504474628104) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 1098968476816998436) (lf 1040507) (lf 1040507))) (node (node (lf 88521357615247) (lf 954875284275494988) (lf 88521357615247) (lf 88521357615247)) (node (lf 55531042086981) (lf 9150593983432754987092) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852630117) (lf 738667308729532428) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 855780690384879664) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221666949) (lf 3457359) (lf 13221666949) (lf 13221666949)) (node (lf 7315218445) (lf 1080977167783411728) (lf 7315218445) (lf 7315218445)) (node (lf 130306155323589) (lf 950356289404665892) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 1062937482922655764) (lf 1957999) (lf 1957999))) (node (node (lf 43432789794823) (lf 3408255) (lf 43432789794823) (lf 43432789794823)) (node (lf 16443187349) (lf 7527136360068471586846) (lf 16443187349) (lf 16443187349)) (node (lf 974937) (lf 1044951124375568440) (lf 974937) (lf 974937)) (node (lf 66528306045013) (lf 101165807665208) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 1008913529518686238) (lf 12282159239) (lf 12282159239)) (node (lf 4362592287) (lf 9371873836529263165504) (lf 4362592287) (lf 4362592287)) (node (lf 1126021966727823514) (lf 6494019600652427411464) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 14093884496544365527102) (lf 855775192826740774) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 15101075617) (lf 1117009268907638868) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 1004407179635572744) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 7231889365801174908940) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424537) (lf 8707908134668730171440) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 11208417415) (lf 11208417415)) (node (lf 11879669927) (lf 7822131139562495524888) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644899552838074382) (lf 950356289538883622) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 9002803822876323872788) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224988445433233416) (lf 107214597963792) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105015642841255) (lf 9150593953745941037086) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 116012436930622) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 1071961175657136190) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394313) (lf 1080971125167358006) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325151) (lf 8265069196502723313736) (lf 17114325151) (lf 17114325151)) (node (lf 193520556818524) (lf 114358336585736) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114800321) (lf 801734196187250730) (lf 17114800321) (lf 17114800321))) (node (node (lf 1324114369164140578) (lf 819738698689216528) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 48933166948361) (lf 1004399483322499084) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 936846588423585804) (lf 1908841) (lf 1908841)) (node (lf 3227943) (lf 1098979471933276216) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1099005860212703292) (lf 1597573)) (node (lf 15637733513) (lf 864791188308672528) (lf 15637733513) (lf 15637733513)) (node (lf 8560262142083443769480) (lf 950350790772703252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 87970460172302) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071953479747289230) (lf 8265042148516679974936) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8855446076609906966728) (lf 1062965521945559082) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192074417) (lf 765703206855852070) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268876947) (lf 139648916504592) (lf 10268876947) (lf 10268876947)) (node (lf 16711622839) (lf 9371864823832450269238) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 6272523563778688778248) (lf 14564368585) (lf 14564368585)) (node (lf 13872496543863466164312) (lf 792723698397610020) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805747853) (lf 1144021520621748288) (lf 10805747853) (lf 10805747853)) (node (lf 1597507) (lf 8855446073854818779212) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 666609714691473420) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1098992669697146922) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 927851479636181008) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 14161281084) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662989) (lf 855761998687207438) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5167521805) (lf 3252619) (lf 5167521805) (lf 5167521805)) (node (lf 11289920813158002606098) (lf 9150593950447406153752) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995510293) (lf 1098994319367241776) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913395) (lf 828759099197292592) (lf 7986913395) (lf 7986913395))) (node (node (lf 2080563219) (lf 1116999920173121560) (lf 2080563219) (lf 2080563219)) (node (lf 4094058523) (lf 8265042170506912530496) (lf 4094058523) (lf 4094058523)) (node (lf 1007691) (lf 882793497022201864) (lf 1007691) (lf 1007691)) (node (lf 2056435) (lf 1062963872275464228) (lf 2056435) (lf 2056435))) (node (node (lf 8191075032088930599054) (lf 1144026463994478627) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115943859833552900) (lf 9372062998708729348180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 8560027917512914272268) (lf 7852564517) (lf 7852564517)) (node (lf 3293455) (lf 1062946276330930224) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 2617319431) (lf 2617319431)) (node (lf 4094042125) (lf 1080980466318344208) (lf 4094042125) (lf 4094042125)) (node (lf 1062963875027697860) (lf 90166329311268) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438291535) (lf 6494001592850987663380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671480971) (lf 3539327) (lf 10671480971) (lf 10671480971)) (node (lf 134152768077972) (lf 7822320294045380313118) (lf 134152768077972) (lf 134152768077972)) (node (lf 778311) (lf 122608297689148) (lf 778311) (lf 778311)) (node (lf 16712114419) (lf 1098979474886524984) (lf 16712114419) (lf 16712114419))) (node (node (lf 31337759301653) (lf 1144021518340046878) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823350956063) (lf 9371900858127027437632) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 8707628889501600137224) (lf 794719) (lf 794719)) (node (lf 17114816751) (lf 1062940778772791334) (lf 17114816751) (lf 17114816751))) (node (node (lf 352291) (lf 1144030866671910996) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 122609506254856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 8781415867995595816972) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 1044932977064640562) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13745036271623) (lf 3514795) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819243175) (lf 7527091320773662916632) (lf 12819243175) (lf 12819243175)) (node (lf 113813078204559) (lf 1044951123167608870) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 882786895388966932) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 107215269134352) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826967) (lf 1062972120357503038) (lf 1826967) (lf 1826967)) (node (lf 16712130803) (lf 129756332032108) (lf 16712130803) (lf 16712130803))) (node (node (lf 7969822190145161576596) (lf 900825489529700416) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35738356260913) (lf 8265096218100487585864) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101206689) (lf 1098953083654209544) (lf 15101206689) (lf 15101206689)) (node (lf 2040033) (lf 8707691958588081111082) (lf 2040033) (lf 2040033))) (node (node (lf 1368199) (lf 927825091356721168) (lf 1368199) (lf 1368199)) (node (lf 12101532535098123534344) (lf 122604942229516) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 108807751488355205487820872) (lf 882782497342455820) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375405) (lf 882809985133166652) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 936856487383826494) (lf 1597575)) (node (lf 12416491657) (lf 1008906378532012048) (lf 12416491657) (lf 12416491657)) (node (lf 7181279307) (lf 1004407180440879124) (lf 7181279307) (lf 7181279307)) (node (lf 16846266603) (lf 1062937482520002574) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3408241) (lf 2885804043) (lf 2885804043)) (node (lf 1450033) (lf 7822338305145354944536) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670280) (lf 950360688256548912) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175177961) (lf 114360350670886) (lf 16175177961) (lf 16175177961))) (node (node (lf 1253525) (lf 878301993096364056) (lf 1253525) (lf 1253525)) (node (lf 136901614297241) (lf 8265096208204882935862) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950553) (lf 936825697433911304) (lf 16711950553) (lf 16711950553)) (node (lf 13872496542763149099064) (lf 828752495416639524) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10335977612) (lf 1008916274136809539) (lf 10335977612) (lf 10335977612)) (node (lf 1614019) (lf 9372062994310682837068) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 792721504743063564) (lf 1990851) (lf 1990851)) (node (lf 3449251) (lf 801737494722134064) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 9463472261) (lf 9463472261)) (node (lf 4094042155) (lf 1117002666804314128) (lf 4094042155) (lf 4094042155)) (node (lf 12249124504285601153036) (lf 14966980768) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177963) (lf 1062927584633257998) (lf 16175177963) (lf 16175177963))) (node (node (lf 13758472325) (lf 3449251) (lf 13758472325) (lf 13758472325)) (node (lf 1089971177395601554) (lf 9372062965723380514840) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632852) (lf 1044951123972915250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 114361021759536) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10268893331) (lf 878301993499017246) (lf 10268893331) (lf 10268893331)) (node (lf 8254906419) (lf 7822338327135587500096) (lf 8254906419) (lf 8254906419)) (node (lf 2056415) (lf 6272631650169745866760) (lf 2056415) (lf 2056415)) (node (lf 2056437) (lf 6494019617145101828134) (lf 2056437) (lf 2056437))) (node (node (lf 8191210140077751713934) (lf 954876383787122766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 9372063014101892137072) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 6494001588452941152268) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 8560145030894435418160) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 7315365925) (lf 1117015860944044048) (lf 7315365925) (lf 7315365925)) (node (lf 1062963875027648652) (lf 950367284521107492) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13503584177088541540430) (lf 6494019607249497178132) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 113810124955783) (lf 123158389325859) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638441930803) (lf 9371846796239801221150) (lf 34638441930803) (lf 34638441930803)) (node (lf 974871) (lf 127557509644348) (lf 974871) (lf 974871)) (node (lf 2040053) (lf 127554087092284) (lf 2040053) (lf 2040053))) (node (node (lf 10330573028832560988180) (lf 900827140072210486) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 69823216672799) (lf 9150666030031676768320) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 8707655911099364409352) (lf 1843423) (lf 1843423)) (node (lf 17114718399) (lf 6789194546121779052586) (lf 17114718399) (lf 17114718399))) (node (node (lf 1400995) (lf 1144037463741677664) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 950337596096102412) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 792710504258076684) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 8707718984583891894322) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852209157) (lf 3309923) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040583345) (lf 9150404799263056248856) (lf 16040583345) (lf 16040583345)) (node (lf 8781650092566125297806) (lf 950356289807319082) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946225) (lf 1071938082557100052) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 113254932701200) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 8265006136212335362102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002143725928598) (lf 1098994320709419076) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783987) (lf 1071986464424575084) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 927848738507571264) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568176) (lf 8855446071655795523656) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 1044949471886901256) (lf 876647) (lf 876647)) (node (lf 1843393) (lf 114360618287146) (lf 1843393) (lf 1843393))) (node (node (lf 15503515783) (lf 1116976278524854288) (lf 15503515783) (lf 15503515783)) (node (lf 119311039013061) (lf 116012436520972) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196226605860044872) (lf 1071933684510588940) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178801) (lf 1071961172301299772) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 1071964470836232252) (lf 155655)) (node (lf 12416508069) (lf 918821190502694928) (lf 12416508069) (lf 12416508069)) (node (lf 128107668971721) (lf 122606285078542) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257865) (lf 1044949472155336716) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268778631) (lf 3309929) (lf 10268778631) (lf 10268778631)) (node (lf 12819193999) (lf 7822284261949826400280) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595533) (lf 122606955495466) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792662138928) (lf 828752502127525924) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1220629) (lf 131952334995472) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 7822320307239519846454) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510288969) (lf 130856045379694) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968363702) (lf 6789167521225479897124) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269907) (lf 1008913531800387648) (lf 1269907) (lf 1269907)) (node (lf 12953575609) (lf 9372062992111659581512) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 6051171644292049518604) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 7231979454286396899370) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 8781695118660283990078) (lf 7158066364012550996100)) (node (lf 15637815433) (lf 918839882200645648) (lf 15637815433) (lf 15637815433)) (node (lf 13758980235) (lf 116009483894820) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 765690006005432334) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403045515) (lf 3539313) (lf 10403045515) (lf 10403045515)) (node (lf 1369155863667154960) (lf 9150512885654113337368) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 679955) (lf 1004407182319927344) (lf 679955) (lf 679955)) (node (lf 132507057660081) (lf 93469226270762) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1745045) (lf 954870333587488792) (lf 1745045) (lf 1745045)) (node (lf 16711622809) (lf 9371954895824997842998) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187708924056) (lf 666607515668217864) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9187586568371679461560) (lf 1044925280483246116) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960982613777399822) (lf 1144024267454660680) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 42336097181701) (lf 9372026966613175435342) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852597349) (lf 6272631652368769122316) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 936849889374437424) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3359055) (lf 11074117765) (lf 11074117765)) (node (lf 7315218469) (lf 1117004865827602448) (lf 7315218469) (lf 7315218469)) (node (lf 130305886871749) (lf 950350791846445092) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177933) (lf 765699907515662356) (lf 16175177933) (lf 16175177933))) (node (node (lf 17043571204103) (lf 3416479) (lf 17043571204103) (lf 17043571204103)) (node (lf 16443138197) (lf 9150404802561591132190) (lf 16443138197) (lf 16443138197)) (node (lf 1098995421161226388) (lf 1004407182856798264) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 97867272781874) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 918841536971112478) (lf 12282159251) (lf 12282159251)) (node (lf 532541) (lf 8265069192104676802624) (lf 532541) (lf 532541)) (node (lf 2056395) (lf 8707601867903835865096) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 936845490656772134) (lf 2089087) (lf 2089087))) (node (node (lf 123705863954585) (lf 1008922875703066708) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412634141899923931268) (lf 950360685572194312) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 6789167508031340363788) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 1044949474571255856) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134610055) (lf 3490139) (lf 10134610055) (lf 10134610055)) (node (lf 11068532859376584917004) (lf 6715326495137909162008) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 12322848423038629232654) (lf 1071972720797663268) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194319) (lf 792714902304587796) (lf 16175194319) (lf 16175194319))) (node (node (lf 26939175854093) (lf 86865915133968) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 8855392005370522796062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 129757338239036) (lf 2023641) (lf 2023641)) (node (lf 8121147507) (lf 114361961283646) (lf 8121147507) (lf 8121147507))) (node (node (lf 88520954912905) (lf 1008906378532118582) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819292319) (lf 9150503904843137646664) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457348696) (lf 936849886690082824) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089185) (lf 8560081977201117233194) (lf 2089185) (lf 2089185))) (node (node (lf 1876133) (lf 1144050653250650179) (lf 1876133) (lf 1876133)) (node (lf 40136939708425) (lf 950352989259120652) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 8707655913298387664908) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 1044936275599523896) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 130855843250236) (lf 1138821)) (node (lf 11879637129) (lf 1080950779503951888) (lf 11879637129) (lf 11879637129)) (node (lf 7969930299079227113608) (lf 122605076447246) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712016073) (lf 738678309348737038) (lf 16712016073) (lf 16712016073))) (node (node (lf 110511187370117) (lf 3244397) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040583311) (lf 9371810764144247308312) (lf 16040583311) (lf 16040583311)) (node (lf 123709085556937) (lf 116012436766762) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107217) (lf 1044925284241702948) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10182981044251920580612) (lf 136347495456784) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 9371846809433940754486) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 1099005866588143720) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295481) (lf 8560054952304818077732) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10805797013) (lf 1080971125838446656) (lf 10805797013) (lf 10805797013)) (node (lf 12953526433) (lf 8855392030659290234956) (lf 12953526433) (lf 12953526433)) (node (lf 1925351) (lf 8707502790911056789516) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 8707746001783609655338) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 9003074065242245660740) (lf 2483101701)) (node (lf 1044936279761125512) (lf 1080969471201902608) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1679437) (lf 116010289201200) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 792711603769704462) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 3228021) (lf 13624500363) (lf 13624500363)) (node (lf 3691405331) (lf 9150539907251877609496) (lf 3691405331) (lf 3691405331)) (node (lf 1728659) (lf 1044951123838697520) (lf 1728659) (lf 1728659)) (node (lf 16174948529) (lf 1062942981286101034) (lf 16174948529) (lf 16174948529))) (node (node (lf 2080579607) (lf 1080953530968047640) (lf 2080579607) (lf 2080579607)) (node (lf 4228358195) (lf 7527172407557188288576) (lf 4228358195) (lf 4228358195)) (node (lf 680011) (lf 801728703729385480) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 8707718976887310499876) (lf 1007731) (lf 1007731))) (node (node (lf 105014166282395) (lf 1008918479804039244) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412128261) (lf 9371954912317672259668) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693637) (lf 7010501415318493364236) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 882802288551755824) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221798021) (lf 3490127) (lf 13221798021) (lf 13221798021)) (node (lf 4094042149) (lf 1117005965339246608) (lf 4094042149) (lf 4094042149)) (node (lf 114912724033677) (lf 1004399484933111844) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 6272631656766815633428) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9961376916589078724614) (lf 3441023) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16443023509) (lf 8855301933377975222302) (lf 16443023509) (lf 16443023509)) (node (lf 729111) (lf 1062965522885083192) (lf 729111) (lf 729111)) (node (lf 1675405039932162148) (lf 855785095008075832) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 6715326495144419672198) (lf 1080953531370700830) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523358271) (lf 8265096213702441074752) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 765686707470549000) (lf 6510321749) (lf 6510321749)) (node (lf 14093884494345342271550) (lf 882796790993616934) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1008911880453079192) (lf 1144030862041055267) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302198343) (lf 114358336774152) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 936842190377009164) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 9003074054247129382960) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 12819243179) (lf 8855148807692109463576) (lf 12819243179) (lf 12819243179)) (node (lf 131405666967755) (lf 116009617293350) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 828743699323617300) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1225005488064806924) (lf 105557411520528) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 105015642841239) (lf 9371954882630858309662) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 122609506697278) (lf 1728663) (lf 1728663)) (node (lf 8523800691) (lf 114362363936836) (lf 8523800691) (lf 8523800691))) (node (node (lf 119309428072601) (lf 1116999922186387510) (lf 119309428072601) (lf 119309428072601)) (node (lf 1144019871287656606) (lf 8855365006862502707272) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 193520556818520) (lf 1044909887320457224) (lf 193520556818520) (lf 193520556818520)) (node (lf 17114734817) (lf 8707664936990316838954) (lf 17114734817) (lf 17114734817))) (node (node (lf 1324114368157466630) (lf 864774695634010128) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729259970569) (lf 950357387305697292) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 828739301277106188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 7231979461982978293816) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1071986461069115452) (lf 1138823)) (node (lf 12416589989) (lf 900819985864507408) (lf 12416589989) (lf 12416589989)) (node (lf 8560262142083443753096) (lf 950352989795991572) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 855771899660582926) (lf 7449960491) (lf 7449960491))) (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 1071961176731369614) (lf 8855337958876459368472) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1008921229322191048) (lf 1071972721200316458) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16175194321) (lf 792724804620124198) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220755) (lf 139646432993296) (lf 1220755) (lf 1220755)) (node (lf 12953526455) (lf 8855364996966898057270) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 6493884492663606050824) (lf 16711885013) (lf 16711885013)) (node (lf 13872496543863466164280) (lf 936845490522554404) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 87971266199692) (lf 918844288233209928) (lf 87971266199692) (lf 87971266199692)) (node (lf 565315) (lf 9150593979034708475980) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 936830095748923404) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8707908131370195288106) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 2483200005) (lf 2483200005)) (node (lf 352267) (lf 954873077803057168) (lf 352267) (lf 352267)) (node (lf 12249124504285601153092) (lf 14966587452) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194661) (lf 882783596854083598) (lf 7584194661) (lf 7584194661))) (node (node (lf 5167489029) (lf 3375481) (lf 5167489029) (lf 5167489029)) (node (lf 12282388627) (lf 9371954879332323426328) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 950360688390766642) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255348851) (lf 96767761154096) (lf 8255348851) (lf 8255348851))) (node (node (lf 2080563207) (lf 1144003925751349272) (lf 2080563207) (lf 2080563207)) (node (lf 8254890035) (lf 8855337980866691924032) (lf 8254890035) (lf 8254890035)) (node (lf 614427) (lf 114359947821064) (lf 614427) (lf 614427)) (node (lf 2056427) (lf 8707908128071660404772) (lf 2056427) (lf 2056427))) (node (node (lf 8191210140627843104918) (lf 1144026466477916236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 9150666047623862812768) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 1071953475719888944) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3473749) (lf 4764803079) (lf 4764803079)) (node (lf 7315365937) (lf 1117009263874179088) (lf 7315365937) (lf 7315365937)) (node (lf 936861435992506508) (lf 122606552842276) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503584177088541573222) (lf 6789149498030877360148) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 113810124955787) (lf 10939293712) (lf 113810124955787) (lf 113810124955787)) (node (lf 134152365310100) (lf 8265042151815214858270) (lf 134152365310100) (lf 134152365310100)) (node (lf 778263) (lf 116011630624828) (lf 778263) (lf 778263)) (node (lf 2007283) (lf 104464342564924) (lf 2007283) (lf 2007283))) (node (node (lf 31337759285257) (lf 864791194952532022) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228309023) (lf 8855446067257749012544) (lf 4228309023) (lf 4228309023)) (node (lf 778319) (lf 792708305234821128) (lf 778319) (lf 778319)) (node (lf 17114816703) (lf 1071947978161750054) (lf 17114816703) (lf 17114816703))) (node (node (lf 417827) (lf 1080987066810892384) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 1044951121154342920) (lf 13893181639) (lf 13893181639)) (node (lf 7449927751) (lf 9002776796880513089548) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 1062947375842558002) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133315338247) (lf 3539297) (lf 40133315338247) (lf 40133315338247)) (node (lf 11879637135) (lf 7822239225953552613400) (lf 11879637135) (lf 11879637135)) (node (lf 131405532717199) (lf 1062965521677123622) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 114359141892116) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1543675923) (lf 109955995164688) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023623) (lf 116012436979780) (lf 2023623) (lf 2023623)) (node (lf 17114800375) (lf 130855843659886) (lf 17114800375) (lf 17114800375))) (node (node (lf 7969822186296669536392) (lf 900827140743299136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356228145) (lf 8855392028460266979400) (lf 35738356228145) (lf 35738356228145)) (node (lf 1013431976446263456) (lf 936853185225015304) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2040001) (lf 8781478934883053535274) (lf 2040001) (lf 2040001))) (node (node (lf 1892519) (lf 954846689523597328) (lf 1892519) (lf 1892519)) (node (lf 12101532535098123517960) (lf 950363984375562252) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282196226605860044900) (lf 114358605021196) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391789) (lf 114361960480828) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 8707746012778725933118) (lf 1204363)) (node (lf 15637880997) (lf 1080963973643681808) (lf 15637880997) (lf 15637880997)) (node (lf 7181295691) (lf 950367283447365652) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 6272631653468280750094) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 4362477585) (lf 8855355973274968883224) (lf 4362477585) (lf 4362477585)) (node (lf 1080987069898653896) (lf 1004403883784994864) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 1062940782262845478) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14295441557) (lf 878307490654584856) (lf 14295441557) (lf 14295441557)) (node (lf 1581241) (lf 8855392018564662329398) (lf 1581241) (lf 1581241)) (node (lf 15101272217) (lf 8707493781512778776584) (lf 15101272217) (lf 15101272217)) (node (lf 16712130805) (lf 8707691955289546227748) (lf 16712130805) (lf 16712130805))) (node (node (lf 10738630796) (lf 1008916280780783688) (lf 10738630796) (lf 10738630796)) (node (lf 1630403) (lf 8265096221399022469198) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 87970325954572) (lf 1597603) (lf 1597603)) (node (lf 3514795) (lf 8707664940288851722288) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 3288686605) (lf 1144024264971190288) (lf 3288686605) (lf 3288686605)) (node (lf 12249124504285601103884) (lf 129753110380627) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 132507057873101) (lf 1071934784022216718) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112159649513604) (lf 3506553) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416606373) (lf 7084369466302363254814) (lf 12416606373) (lf 12416606373)) (node (lf 134704470204565) (lf 1062965522482430002) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 1044931881311469616) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671562903) (lf 864780749256523806) (lf 10671562903) (lf 10671562903)) (node (lf 3422904347) (lf 8855355995265201438784) (lf 3422904347) (lf 3422904347)) (node (lf 1826971) (lf 6493992579054663139336) (lf 1826971) (lf 1826971)) (node (lf 2056429) (lf 765703200144965670) (lf 2056429) (lf 2056429))) (node (node (lf 10805829785) (lf 1008919579315667022) (lf 10805829785) (lf 10805829785)) (node (lf 125908377247941) (lf 950350789967396872) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 6789149493632830849036) (lf 15638241445) (lf 15638241445)) (node (lf 3358995) (lf 8707718983484380266544) (lf 3358995) (lf 3358995)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 7315169293) (lf 1144037459110920208) (lf 7315169293) (lf 7315169293)) (node (lf 1695823) (lf 116012436717604) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182222) (lf 765693304540315668) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 13892706439) (lf 139651063988259) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796967) (lf 7822338308443889827870) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038938879508502) (lf 127558314950716) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16443547861) (lf 129753110380604) (lf 16443547861) (lf 16443547861))) (node (node (lf 84628054252196339615170568) (lf 918841538581725238) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12953575607) (lf 9372026958916594040896) (lf 12953575607) (lf 12953575607)) (node (lf 1827023) (lf 801715504489578504) (lf 1827023) (lf 1827023)) (node (lf 140204578889919) (lf 792726996932493354) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 122606285062156) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 7010555458514021908492) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 1062963873214988338) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040468623) (lf 9371765728147973521432) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125265038) (lf 1004399485335765034) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 1062963871201722388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 116559171977232) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 8855301946572114755638) (lf 1515577) (lf 1515577)) (node (lf 6510288981) (lf 127557510496360) (lf 6510288981) (lf 6510288981)) (node (lf 16577880247) (lf 6272640672762163413028) (lf 16577880247) (lf 16577880247))) (node (node (lf 253979) (lf 954870336271843392) (lf 253979) (lf 253979)) (node (lf 1441187619047702584) (lf 9150593976835685220424) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 1062963870396416008) (lf 942183) (lf 942183)) (node (lf 16712081633) (lf 1044928579018129450) (lf 16712081633) (lf 16712081633))) (node (node (lf 12282290311) (lf 1143997876691730448) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035269) (lf 1044951121422778380) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196226605860028488) (lf 1098955282677465100) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3244337) (lf 1098982770468175932) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155659) (lf 3424567) (lf 1098986069003108412) (lf 155659)) (node (lf 11208532105) (lf 927828389891653648) (lf 11208532105) (lf 11208532105)) (node (lf 119311039013001) (lf 950349690858405902) (lf 119311039013001) (lf 119311039013001)) (node (lf 16712016101) (lf 1062963870664851468) (lf 16712016101) (lf 16712016101))) (node (node (lf 110511187370119) (lf 3342697) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040419471) (lf 8265006119719660945432) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 950363986388828202) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657386792527921200) (lf 90170691387428) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 46730922074131) (lf 131948912074768) (lf 46730922074131) (lf 46730922074131)) (node (lf 1405158271937331224) (lf 8265042165009354391606) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8120967257) (lf 130856850686062) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 765702100633337892) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 1080969471201902627) (lf 1269899) (lf 1269899)) (node (lf 12953575601) (lf 7822347340931912024140) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 6272532573176966791180) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 8560145027595900534826) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8781713133058793504830) (lf 1089541)) (node (lf 828759099600830600) (lf 927847081589604368) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15772278987) (lf 122606553661476) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 936842190511226894) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3359091) (lf 11476787339) (lf 11476787339)) (node (lf 1581233) (lf 9371873814539030609944) (lf 1581233) (lf 1581233)) (node (lf 1745107) (lf 950367285326413872) (lf 1745107) (lf 1745107)) (node (lf 16175145169) (lf 882798996190953514) (lf 16175145169) (lf 16175145169))) (node (node (lf 14295408773) (lf 1008895936929988632) (lf 14295408773) (lf 14295408773)) (node (lf 12953526425) (lf 9150666024534118629430) (lf 12953526425) (lf 12953526425)) (node (lf 761931) (lf 936830095480487944) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 1062939679261163556) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777367054) (lf 1144024269602144328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 55531042054213) (lf 9372062995410194464846) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258181) (lf 6493992581253686394892) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 8707691961886615994416) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3408207) (lf 13221601413) (lf 13221601413)) (node (lf 4093992973) (lf 1144026463994478608) (lf 4093992973) (lf 4093992973)) (node (lf 112713566560397) (lf 950352990869733412) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 792721505279934484) (lf 15906676941) (lf 15906676941))) (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416491669) (lf 9371765731446508404766) (lf 12416491669) (lf 12416491669)) (node (lf 729171) (lf 950367285863284792) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 1062947379332612146) (lf 2007157) (lf 2007157))) (node (node (lf 10671546503) (lf 927848736225869854) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 8855365002464456196160) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 747672308961034248) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 801731997163995174) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12953329817) (lf 1008922877850550356) (lf 12953329817) (lf 12953329817)) (node (lf 8412670170696942895236) (lf 116007604027400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 765688906493804556) (lf 16443547813) (lf 16443547813)) (node (lf 3277079) (lf 1062963873080770608) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973654683660) (lf 7084261376612771282968) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 12322920488879339945998) (lf 1098994318561935396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 140203773485263) (lf 936845489448812564) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 26939175854089) (lf 107212987154448) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104703966975552176150) (lf 9150539910550412492830) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777815) (lf 130856044576828) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 1044939577892864062) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715631349909) (lf 1008913531129298998) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114325175) (lf 9371864833728054919240) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 855758700152324104) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089153) (lf 8707655929791062081578) (lf 2089153) (lf 2089153))) (node (node (lf 1368103) (lf 1144050657881211000) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1004396184787566604) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 9002803818478277361676) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 1062950674377441336) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1062977062656868412) (lf 1204357)) (node (lf 15637815463) (lf 1116979577059786768) (lf 15637815463) (lf 15637815463)) (node (lf 8560226109437932765320) (lf 1062965520066510862) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 792721504877281294) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13490004101) (lf 3162479) (lf 13490004101) (lf 13490004101)) (node (lf 855780697633505422) (lf 7600959361861928157208) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 132505178579145) (lf 122609506533418) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 1062939682751217700) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1243039678052057092) (lf 136352529055760) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1515703) (lf 7822338321638029361206) (lf 1515703) (lf 1515703)) (node (lf 8120901657) (lf 1071986467847127148) (lf 8120901657) (lf 8120901657)) (node (lf 66528306077753) (lf 8707628904894762926116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805797005) (lf 1116999922857476160) (lf 10805797005) (lf 10805797005)) (node (lf 12953460897) (lf 9150539935839179931724) (lf 12953460897) (lf 12953460897)) (node (lf 1990887) (lf 6272559594774731063308) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 1044949474168602666) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 1062977069367787624) (lf 4630585349)) (node (lf 1044936280432230536) (lf 1116998268757737488) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 59928551710789) (lf 122607358967856) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 936845489046159374) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717969971) (lf 9371900836136794882072) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 1062965522348212272) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 1098971778305130538) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1677910023) (lf 1080947480969371672) (lf 1677910023) (lf 1677910023)) (node (lf 4228358187) (lf 7600959383852160712768) (lf 4228358187) (lf 4228358187)) (node (lf 1007699) (lf 87970057519112) (lf 1007699) (lf 1007699)) (node (lf 1007723) (lf 936856485638996004) (lf 1007723) (lf 1007723))) (node (node (lf 105014166282391) (lf 1080976073842098252) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681079912863791333380) (lf 9150666041026793046100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 7231862344203410636812) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 114361020940336) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3539279) (lf 1105927) (lf 1105927)) (node (lf 3288637453) (lf 1144027563506122768) (lf 3288637453) (lf 3288637453)) (node (lf 130306155323533) (lf 90165524004900) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826572574799) (lf 738671706776043540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 101167016476820) (lf 9371810767442782191646) (lf 101167016476820) (lf 101167016476820)) (node (lf 680007) (lf 1098994319904112696) (lf 680007) (lf 680007)) (node (lf 1675403390463279188) (lf 882806692772347960) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1253401) (lf 1080971123556745246) (lf 1253401) (lf 1253401)) (node (lf 35738356211743) (lf 8855392024062220468288) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321741) (lf 7010528434717234380808) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 114360349851686) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 303139) (lf 1144030864524427348) (lf 303139) (lf 303139)) (node (lf 6912860231) (lf 116012436488200) (lf 6912860231) (lf 6912860231)) (node (lf 7449944167) (lf 8560054939110678544396) (lf 7449944167) (lf 7449944167)) (node (lf 3522841) (lf 882803388063383602) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3473761) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879669903) (lf 9150296712871999160344) (lf 11879669903) (lf 11879669903)) (node (lf 114912858267791) (lf 122606687060006) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718439) (lf 936849887495389204) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225005488064806920) (lf 105564055535632) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 135802505322675) (lf 9150666011339979096094) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 1044957721847988286) (lf 1827015) (lf 1827015)) (node (lf 8523800631) (lf 1062957274937262148) (lf 8523800631) (lf 8523800631))) (node (node (lf 6789122479188201341064) (lf 1144014369366392867) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1581121) (lf 9150512912042392404040) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 1062924286098374664) (lf 15101272273) (lf 15101272273)) (node (lf 17114734785) (lf 828755793951522858) (lf 17114734785) (lf 17114734785))) (node (node (lf 10847144912192639614982) (lf 900803493189845008) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532535098123534404) (lf 950360685840629772) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642341) (lf 8707691942095406694412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 936856486981173304) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1099008059235991612) (lf 1204359)) (node (lf 11879620745) (lf 918834384642424848) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 950356288330924052) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 114359947870222) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731336846) (lf 9150485864056349065240) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1080978823360118984) (lf 1098994318964588586) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194289) (lf 91270203015206) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295408787) (lf 139651063988240) (lf 14295408787) (lf 14295408787)) (node (lf 12416639129) (lf 9150512902146787754038) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 630578718649188360) (lf 14564368537) (lf 14564368537)) (node (lf 13872496543863466033208) (lf 8707655926492527198244) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10738679956) (lf 954873085252239432) (lf 10738679956) (lf 10738679956)) (node (lf 581699) (lf 9371954907919625748556) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 738678309214519308) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 8781713122063677227050) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 128654337392778) (lf 1008916274136809488) (lf 128654337392778) (lf 128654337392778)) (node (lf 12249052438445024641036) (lf 122608298491966) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584194637) (lf 114358739238926) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887797105876965343236) (lf 3408249) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308953267) (lf 9150666008041444212760) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 116010422599730) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 855780696961564720) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691241495) (lf 1144021517937393688) (lf 3691241495) (lf 3691241495)) (node (lf 4228276267) (lf 9150485886046581620800) (lf 4228276267) (lf 4228276267)) (node (lf 1007643) (lf 1062937482117349384) (lf 1007643) (lf 1007643)) (node (lf 17114816755) (lf 8781713118765142343716) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140627843104910) (lf 1144026463994478659) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 9372026976508780085344) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 8781388846397831544844) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 1098975073886765104) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 2617368583) (lf 2617368583)) (node (lf 7315267597) (lf 1144030862041055248) (lf 7315267597) (lf 7315267597)) (node (lf 1062963875027697804) (lf 950363985986175012) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503521126143666995278) (lf 747678906030800916) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892706443) (lf 107214597963811) (lf 13892706443) (lf 13892706443)) (node (lf 134152767963284) (lf 8855337962174994251806) (lf 134152767963284) (lf 134152767963284)) (node (lf 974919) (lf 14161674300) (lf 974919) (lf 974919)) (node (lf 16712114405) (lf 107762877497404) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428896601853558792) (lf 878307492667850806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523341879) (lf 9150593972437638709312) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 7231916385199915925512) (lf 1040479) (lf 1040479)) (node (lf 17114783983) (lf 1098969576328626214) (lf 17114783983) (lf 17114783983))) (node (node (lf 1351843) (lf 1080987068958376032) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 1062965519663857672) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 6567833600744187363340) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 7231979458684443410482) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271621) (lf 3162467) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040468647) (lf 8264961083723387158552) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125297862) (lf 1071972720931880998) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1044916484390223892) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 109964249595920) (lf 3422724115) (lf 3422724115)) (node (lf 9076626847213796245654) (lf 7600923349557583544374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630359) (lf 1044951125180874820) (lf 1630359) (lf 1630359)) (node (lf 16712130791) (lf 1062977066146562152) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969822190145161576584) (lf 918839888039215168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738222010417) (lf 9150539933640156676168) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 8707718961494147710984) (lf 843877) (lf 843877)) (node (lf 1974497) (lf 855777391849996330) (lf 1974497) (lf 1974497))) (node (node (lf 12282290311) (lf 1008889885857349648) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614661) (lf 1004407179904008204) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040712) (lf 1044912086343712780) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440941) (lf 1044939574134423612) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 1044949475510779966) (lf 1335435)) (node (lf 15637717129) (lf 1116992771199516688) (lf 15637717129) (lf 15637717129)) (node (lf 5302214667) (lf 116012436586516) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 738668408241160206) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 7583834161) (lf 9371864807339775852568) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 116010288382000) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 792727003643379754) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10268876933) (lf 900827138058944536) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 9150539923744552026166) (lf 12953526425) (lf 12953526425)) (node (lf 16711885001) (lf 720654014831771656) (lf 16711885001) (lf 16711885001)) (node (lf 16712114409) (lf 855774093315112996) (lf 16712114409) (lf 16712114409))) (node (node (lf 1302559) (lf 1080973872671359048) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 9150539936938691559502) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 855771899526365196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 828759092486406192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 11074084997) (lf 11074084997)) (node (lf 7315267627) (lf 954875276826345488) (lf 7315267627) (lf 7315267627)) (node (lf 114912724082885) (lf 129756533358700) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 936856484162600974) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 12416606357) (lf 7379517371482252951582) (lf 12416606357) (lf 12416606357)) (node (lf 1098997070630109380) (lf 1098994319501459506) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443662515) (lf 1062946279820984368) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 878307491057238046) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751533025017882) (lf 9150503900445091135552) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 1728715) (lf 738665109706276872) (lf 1728715) (lf 1728715)) (node (lf 16846332141) (lf 936842192121839654) (lf 16846332141) (lf 16846332141))) (node (node (lf 12953329823) (lf 1117005970372755534) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 950352988990685192) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 747674507984289804) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 8781505959779352690736) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 7315365901) (lf 1117024657037197328) (lf 7315365901) (lf 7315365901)) (node (lf 61028197556295) (lf 122609506484260) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 936842190913880084) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892837519) (lf 89620398407696) (lf 13892837519) (lf 13892837519)) (node (lf 34638441930791) (lf 8855355976573503766558) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777875) (lf 129749620514876) (lf 1777875) (lf 1777875)) (node (lf 2007269) (lf 130852622024764) (lf 2007269) (lf 2007269))) (node (node (lf 10330573028832560988168) (lf 927848737836482614) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115691372703) (lf 9372062987713613070400) (lf 106115691372703) (lf 106115691372703)) (node (lf 2089183) (lf 7010564463514253410312) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 7010555475006696325162) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 1144046257687216240) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 950349690724188172) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 7231916387398939181068) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 855785088431390776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819194023) (lf 7379562404179991855128) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 950357389318963242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 747687708834709540) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 116561319460880) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 9150449851752004452406) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 127558315802728) (lf 5973385289) (lf 5973385289)) (node (lf 17114783975) (lf 747687702123823140) (lf 17114783975) (lf 17114783975))) (node (node (lf 221203) (lf 1008911876090232867) (lf 221203) (lf 221203)) (node (lf 1441187619047702576) (lf 9371954905720602493000) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942187) (lf 1071971069651173384) (lf 942187) (lf 942187)) (node (lf 16712081601) (lf 1062942977796046890) (lf 16712081601) (lf 16712081601))) (node (node (lf 15503646887) (lf 819741997224149008) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 1062965519932293132) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 8707718963693170966540) (lf 16175145191) (lf 16175145191)) (node (lf 3162419) (lf 114362363183164) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 127557308317756) (lf 77978150488493595035746308)) (node (lf 15637733541) (lf 954849988058529808) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035209) (lf 950352989393338382) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 8707908114877520871436) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004103) (lf 3457387) (lf 13490004103) (lf 13490004103)) (node (lf 12819161231) (lf 8855301930079440338968) (lf 12819161231) (lf 12819161231)) (node (lf 132505178595529) (lf 1004407181917274154) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107241) (lf 855774099891798052) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46730922074117) (lf 131954482479120) (lf 46730922074117) (lf 46730922074117)) (node (lf 1405189058732695606) (lf 8855337975369133785142) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6510288921) (lf 134154580263028) (lf 6510288921) (lf 6510288921)) (node (lf 66528440393833) (lf 7010528450110397169700) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10671579283) (lf 1080969474624847936) (lf 10671579283) (lf 10671579283)) (node (lf 12953575585) (lf 9371873843126332932172) (lf 12953575585) (lf 12953575585)) (node (lf 1876163) (lf 639588116927201292) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 8707718980185845383210) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3227973) (lf 1044949475913433156) (lf 872488965)) (node (lf 1044936280432230564) (lf 954868679756480528) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893197963) (lf 116009886548010) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 8707628892800135020558) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3178869) (lf 13624270987) (lf 13624270987)) (node (lf 1974449) (lf 8265096191712208519192) (lf 1974449) (lf 1974449)) (node (lf 1728707) (lf 116012436815920) (lf 1728707) (lf 1728707)) (node (lf 16175145137) (lf 114360619106346) (lf 16175145137) (lf 16175145137))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 136902151184537) (lf 9372026953419035902006) (lf 136902151184537) (lf 136902151184537)) (node (lf 1007709) (lf 765699906710355976) (lf 1007709) (lf 1007709)) (node (lf 8523833459) (lf 1071946878650122276) (lf 8523833459) (lf 8523833459))) (node (node (lf 86441664369572064459407374) (lf 954875282128011340) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734143692805) (lf 8855446078252865290324) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258149) (lf 6789140486433576091660) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 9002839867066505691184) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3440975) (lf 11074183301) (lf 11074183301)) (node (lf 7315365931) (lf 954876376337989648) (lf 7315365931) (lf 7315365931)) (node (lf 130305886871693) (lf 1004396186398179364) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080994218402152652) (lf 87970862825492) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43432789794827) (lf 3383707) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443187365) (lf 7379562407478526738462) (lf 16443187365) (lf 16443187365)) (node (lf 729159) (lf 116012436881464) (lf 729159) (lf 729159)) (node (lf 66528306159701) (lf 1071954578587369522) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282224791) (lf 954870333990141982) (lf 12282224791) (lf 12282224791)) (node (lf 4362592311) (lf 9150512907644345892928) (lf 4362592311) (lf 4362592311)) (node (lf 2056347) (lf 936839991085285384) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902398014) (lf 828753594928267302) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15100813465) (lf 1080980471888609364) (lf 15100813465) (lf 15100813465)) (node (lf 8412670172895966150788) (lf 122604673794056) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 7010528436916257636364) (lf 15369543845) (lf 15369543845)) (node (lf 3375385) (lf 1098992670099800112) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865974057336844) (lf 7379409281792660979736) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 12322920488879339913230) (lf 950352991003951142) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17114718443) (lf 8707655917696434176020) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175837705) (lf 100060054863888) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 8855446048566051340318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 134154579509308) (lf 1728711) (lf 1728711)) (node (lf 8121147495) (lf 1062953976402378814) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349897) (lf 1080963977066709046) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200551833759) (lf 7822347338732888768584) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457348696) (lf 882780298319200264) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114800369) (lf 9002803834970951778346) (lf 17114800369) (lf 17114800369))) (node (node (lf 1324087979878400006) (lf 711652306021711888) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 57730333745221) (lf 950356287794053132) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 801717703512834060) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211559) (lf 1071957873766400056) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1071984262045827132) (lf 1335429)) (node (lf 15637880999) (lf 1144001175226662928) (lf 15637880999) (lf 15637880999)) (node (lf 8560262138234951729288) (lf 1062972117136277518) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 828750301896310798) (lf 1925227) (lf 1925227))) (node (node (lf 13490135177) (lf 3211631) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731369638) (lf 7822320290746845429784) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132506252353737) (lf 1044951123436044330) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194345) (lf 1071946882005975076) (lf 16175194345) (lf 16175194345))) (node (node (lf 1243039678253408260) (lf 139646432731152) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12416639129) (lf 8855355989767643299894) (lf 12416639129) (lf 12416639129)) (node (lf 15101272277) (lf 720652915320127496) (lf 15101272277) (lf 15101272277)) (node (lf 66527500640313) (lf 8781415881189735350308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10403094669) (lf 1144019869408149568) (lf 10403094669) (lf 10403094669)) (node (lf 869299194036617376) (lf 9371900864724097204300) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892547) (lf 6493920523659648335884) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 1062963872678117418) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 1071984268622545000) (lf 2483134469)) (node (lf 1044936280432214152) (lf 1144019866924613648) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 59929625468997) (lf 122607895838776) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584194667) (lf 828740400788733966) (lf 7584194667) (lf 7584194667))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 7717937171) (lf 8855446045267516456984) (lf 7717937171) (lf 7717937171)) (node (lf 64327672045637) (lf 1062972119417978928) (lf 64327672045637) (lf 64327672045637)) (node (lf 1990771) (lf 801737501433020464) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 1080971123154092056) (lf 3691192343) (lf 3691192343)) (node (lf 4094058539) (lf 7822320312737077985344) (lf 4094058539) (lf 4094058539)) (node (lf 679963) (lf 855771899257929736) (lf 679963) (lf 679963)) (node (lf 2089211) (lf 1044949473765949476) (lf 2089211) (lf 2089211))) (node (node (lf 105014031999119) (lf 1117004870861127756) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 9372026969911710318676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 936838891842076684) (lf 7852564549) (lf 7852564549)) (node (lf 3244303) (lf 1044931877553012784) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1006706695) (lf 3375445) (lf 1006706695) (lf 1006706695)) (node (lf 7315267621) (lf 1008922871206674448) (lf 7315267621) (lf 7315267621)) (node (lf 130305886822541) (lf 116009483075620) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 8781388850795878055956) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9961593097067773902854) (lf 3506559) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 134152768077988) (lf 7600959365160463040542) (lf 134152768077988) (lf 134152768077988)) (node (lf 679959) (lf 116011227922492) (lf 679959) (lf 679959)) (node (lf 1675405039932047444) (lf 1062950677867495480) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 13745439023113) (lf 1116999920575774750) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 9150539929242110165056) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241820749) (lf 936842190108573704) (lf 6241820749) (lf 6241820749)) (node (lf 17114816759) (lf 1044926379994873894) (lf 17114816759) (lf 17114816759))) (node (node (lf 319523) (lf 1144030862041055299) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 114358336872456) (lf 5302181895) (lf 5302181895)) (node (lf 7047274567) (lf 8707628891700623392780) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 114361155158066) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 16040468651) (lf 7379517368183718068248) (lf 16040468651) (lf 16040468651)) (node (lf 131405666967695) (lf 1004407181648838694) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 855765297222090772) (lf 16040911055) (lf 16040911055))) (node (node (lf 1225005488064790536) (lf 105557613084688) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 7010591510958326464662) (lf 9372026940224896368670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023647) (lf 1062965523287736382) (lf 2023647) (lf 2023647)) (node (lf 7986798647) (lf 127557308776552) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969714099905612644488) (lf 1144021519950659638) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356260921) (lf 9371873840927309676616) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101272225) (lf 1071931485487333384) (lf 15101272225) (lf 15101272225)) (node (lf 2040049) (lf 936849888971784234) (lf 2040049) (lf 2040049))) (node (node (lf 1499303) (lf 918817891967762448) (lf 1499303) (lf 1499303)) (node (lf 12101460469257547055112) (lf 116007872462860) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 66528037642313) (lf 855760899175579660) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 1044949475108126776) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1099009158747635772) (lf 1335431)) (node (lf 15637815461) (lf 954863182198259728) (lf 15637815461) (lf 15637815461)) (node (lf 5302231115) (lf 116008409333780) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1044923084010487822) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885787659) (lf 3375473) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176328683662) (lf 9371846792941266337816) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1080987069898670284) (lf 950357389721616432) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507191877809) (lf 855775199403425830) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268876933) (lf 878288798956634136) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 9371873831031705026614) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 7231754255613330292744) (lf 15101272265) (lf 15101272265)) (node (lf 13872496543862660726840) (lf 801730897652367396) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10738679948) (lf 1008916274136809507) (lf 10738679948) (lf 10738679948)) (node (lf 614467) (lf 9372026965513663807564) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 765699906978791436) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 9003074050948594499626) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 4630814725) (lf 4630814725)) (node (lf 3288686629) (lf 1080973869248479248) (lf 3288686629) (lf 3288686629)) (node (lf 12249124496039062568972) (lf 14161674400) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13429734148749317144652) (lf 1044913185855340558) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13758472331) (lf 3424633) (lf 13758472331) (lf 13758472331)) (node (lf 16308920467) (lf 9372026936926361485336) (lf 16308920467) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 116012436832306) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896947) (lf 882802294725836848) (lf 7986896947) (lf 7986896947))) (node (node (lf 84022336846697872777953286) (lf 819744752982736926) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228276251) (lf 9371846814931498893376) (lf 4228276251) (lf 4228276251)) (node (lf 104576584825608356753915930) (lf 1098966279136378888) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816747) (lf 9003074047650059616292) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843072142) (lf 1144026468625399884) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 9372063005305799114848) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 6272640659568023879692) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 936853187909369904) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 4093943821) (lf 1080987063388209168) (lf 4093943821) (lf 4093943821)) (node (lf 1062962225558880396) (lf 1004407181514620964) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13503584177088541573198) (lf 936839991890591764) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10671480967) (lf 107215269134371) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 9150485867354883948574) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 14966980668) (lf 581655) (lf 581655)) (node (lf 16712114389) (lf 13959954492) (lf 16712114389) (lf 16712114389))) (node (node (lf 10330573011789929414664) (lf 900819991971561526) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8523341855) (lf 9371954901322555981888) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 936845488643506184) (lf 778271) (lf 778271)) (node (lf 17114783935) (lf 6567833617236861780010) (lf 17114783935) (lf 17114783935))) (node (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 1098994316682887176) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 6789194529629104635916) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 8560145031993947045938) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133315338245) (lf 3195235) (lf 40133315338245) (lf 40133315338245)) (node (lf 12819243151) (lf 8855256894083166552088) (lf 12819243151) (lf 12819243151)) (node (lf 8191291231262545068174) (lf 1098994318696153126) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946281) (lf 1062930883168141332) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82814444134824463330082835) (lf 112163272884240) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023575) (lf 1062965523690389572) (lf 2023575) (lf 2023575)) (node (lf 16712130743) (lf 1071984265401319528) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822190145161560200) (lf 918841539252813888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11806208975238779568176) (lf 9371900862525073948744) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 936856483759947784) (lf 942181) (lf 942181)) (node (lf 1974465) (lf 882798990016872490) (lf 1974465) (lf 1974465))) (node (node (lf 15503646887) (lf 1080947480969019408) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035271) (lf 950367282910494732) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 1062926485121630220) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506477) (lf 1062953972912341052) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 1071971073275052094) (lf 1597579)) (node (lf 12416589961) (lf 1144014369366392848) (lf 12416589961) (lf 12416589961)) (node (lf 13893214411) (lf 1044951121959649300) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 8707601871202370748430) (lf 16846282987) (lf 16846282987))) (node (node (lf 11476770955) (lf 3482023) (lf 11476770955) (lf 11476770955)) (node (lf 7583703057) (lf 8265069170114444247064) (lf 7583703057) (lf 7583703057)) (node (lf 680003) (lf 122607358148656) (lf 680003) (lf 680003)) (node (lf 16175177937) (lf 801734202898137130) (lf 16175177937) (lf 16175177937))) (node (node (lf 1220741) (lf 918841536568459288) (lf 1220741) (lf 1220741)) (node (lf 1515673) (lf 9371900852629469298742) (lf 1515673) (lf 1515673)) (node (lf 14564270233) (lf 6272532570977943535624) (lf 14564270233) (lf 14564270233)) (node (lf 16712114393) (lf 882795691481989156) (lf 16712114393) (lf 16712114393))) (node (node (lf 10551960965571011592206) (lf 1080973874818842696) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 9371900865823608832078) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 114359947853836) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 7010591507102250238000) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 4093992997) (lf 1008918473160097808) (lf 4093992997) (lf 4093992997)) (node (lf 130306155323595) (lf 129753110380639) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177957) (lf 1044949472289554446) (lf 16175177957) (lf 16175177957))) (node (node (lf 17043571204107) (lf 3187075) (lf 17043571204107) (lf 17043571204107)) (node (lf 12013838485) (lf 8264961087021922041886) (lf 12013838485) (lf 12013838485)) (node (lf 972894631594852500) (lf 116010825252920) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846348531) (lf 1071953479075741744) (lf 16846348531) (lf 16846348531))) (node (node (lf 12282175639) (lf 900809546275553310) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751533024952346) (lf 9371864829330008408128) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 2056403) (lf 7231862342004387381256) (lf 2056403) (lf 2056403)) (node (lf 2007277) (lf 6567833615037838524454) (lf 2007277) (lf 2007277))) (node (node (lf 15100813471) (lf 1144027563506122787) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 950356287525617672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 6494019602851450667020) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 936856486444302384) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 11068316686594471133196) (lf 1144046255204073488) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 61028197556239) (lf 1062965521542905892) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175194343) (lf 8707628896098669903892) (lf 16175194343) (lf 16175194343))) (node (node (lf 927828394254614662) (lf 83567380201488) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339772698647) (lf 9371864810638310735902) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827033) (lf 129756532932668) (lf 1827033) (lf 1827033)) (node (lf 2007253) (lf 134151156957244) (lf 2007253) (lf 2007253))) (node (node (lf 10330573028832560971784) (lf 954870335600754742) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575583) (lf 7600977402648716738632) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 936846588155150344) (lf 1826975) (lf 1826975)) (node (lf 2089209) (lf 7231916403891613597738) (lf 2089209) (lf 2089209))) (node (node (lf 1315106069256880132) (lf 1144046259834699888) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1646665) (lf 1004392886252634124) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 936845488911941644) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 882806686598266936) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11476983951) (lf 7527136356769936703512) (lf 11476983951) (lf 11476983951)) (node (lf 114912858317001) (lf 950360687853895722) (lf 114912858317001) (lf 114912858317001)) (node (lf 1657386792662171752) (lf 765702107344224292) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12013756563) (lf 123151745310736) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023607) (lf 9371810780636921724982) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901717) (lf 129756533751916) (lf 8120901717) (lf 8120901717)) (node (lf 17114783927) (lf 9002758795676143108132) (lf 17114783927) (lf 17114783927))) (node (node (lf 221195) (lf 1008911880586788928) (lf 221195) (lf 221195)) (node (lf 1441187619047669808) (lf 9150666034429723279432) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 1098992667415445512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16711950529) (lf 1071950177185005610) (lf 16711950529) (lf 16711950529))) (node (node (lf 127005875298439) (lf 864777994168942608) (lf 127005875298439) (lf 127005875298439)) (node (lf 119310502109321) (lf 1062972117002059788) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835915977) (lf 936856484028383244) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195187) (lf 1044942872669356092) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p36450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231c85f50ff822a008a859d0b30341439640a881d118e21c43e7886f034214a42b350c9869e432486a50afa15e2312455c8b11155437687287ce8e6b12a439a86c28faf1f5c86e837ca1fb129426050fb876612f2765c13521893ad676583751d6943e625284bca1ef21c443750f582361302879c6170d0e357a878c12b218943be3248682a1db132c2b350eb8cce19b42ce50e98a4205c2873c1750136016c86350e38aaa438a872c8c710cd42fe2aa90be86bb157c1ae81470365438e2b38867118e42fe3e788c5217d42ee29090baa1c341041bd90df90de4376438881ca1b704f401150d990ce435e46388c4a1ab1554376834f0e8d434e0818194a1a304640ca50cf82360652866c5550dda0d643a350cb8e8e432646288c7102a0dea863c1170222008a862c557069205ec0d050c3893a13ec25c90c18bf6410285fc1a109b21d1a85ec13b02e142ee09f81708dab1b4436a859ca17321c43eb50b78e2a42d64378871117542ce1bd90b18f9e42be4638814a15b04fc37f82f2a1570d3417f8ecaa113156484450a98a2212fa852c3b3097d35fe181850d02b935ce03f87e58fca22fc3cf47cb917621c43e54d5f8b6a191a5e7c1d92149077e5e78d73179a357c1958d68839b07340ef4bcf9ad22f3c6bf8d4e979f06ac6a0826b179e355a853c0410045429604f823483d30b742ea81e8a14702a42a4509f80c613e284ec7c111221f7a84dc6f721331474305872283d307340f44d7f835608fc6a0482b90ca20aa6bec7850fb535de22385489ac70f542084d47888a1522699c5d10bed2f360ed81ab1a8235a412b823f04b22f32692c3d700452f461c984b3075d2f3e1258d68910322c444047a991821ea23c1c783000d1e1e3c38006835706ac6ab81d51ad2094411c8253179b34646a78d7b1797027c84d48af873a1522456c67b0be521ee312854890eb22a4460887e85c30b8415143c78732113c1e347ff872616bc25983b08ffb110c2a447cd917e1ff23cec15d0f3a1f323c9c54308a91b36366810d0f2622ba3f4c399078d1e661c983b10f2f1b343c7c8290f1722444564785917e1f92357c78b0fd1104e2bf879710f50f9e30c861b0a910b863f288bf0ff107fe2ce802303fe1674011870105bf052417b41ab840235a41708d73035635fc19582de85c335a41358d4f035635fc160832f1abd0b7e1608d5e8357351c84c81ab042e35e20d5c2131ac6174438685a30826349435785f707be427c36788a70f0a1f941098d630e1a168c2098d250ba21abc2fb83df213e1b3c456878f105217cc17082df05ba1ffc6af86c503561acc1f38d768d670e6402585c707850f9e2098d2507be427c2d18bcf17960e4c01a83e707c20ec426d88590f32211c46586b30c6a35ea359c88d10ea19d42e885a3039e2f3c2e086470c1e185c30e857f1afa353c35990870e8e196c20b84628357104c692842b035635dc1c98035076106ae1098d6305ba35cc20981d5179a2f441cc804b0b8e0f1426085130a1e14548518d7b0886427436085491a660e140d581caa14719d433b8d7d070a42863ac8780a13f12b42598d770f130e6402585c707891abe1098d630e1a168c16e8d730ffe357c2098d2503aa21fc3c488a90d9e1b2c25684b30d5e35dc1cc804b0b8e0f1c6b4909d1af6091c1358d4ea13b35a416b844f1a32091415c8d4f0036426e30e8234a133351c0e784131a4a084c6b182171af2168c38685d1213612b42598d770732012c2e383c507be17dc84c887ca137085c1098d471af217446b1870d039e42642d188a70d9d1f0e0e781e88f271e4c3e150998f0a1f940f450978c3a191a3ffc2131ac60b6c0e786b50826349407a82b10ffe1e243f382171af217440f44413842e0afc1658d791abe35fc2d18412a12b23043ff44138d6a074c1098d630402085c6a38d7905b61c3436588a70f0a1f943fe841300060ac2849c42308a9424628f8410a11f41940cc508d8a221302413c7ab1162209a845c627015608d2844c50f0ae5421e0e8805503d542163d99083918e1f3a840c5b90c1941fe26d87d31172216283ec0510ba207aa83dc22d044a16ec306507989be13740c280ab0a9141de372871720eb0dfc45b88b9103120ee44f883aa0e71564240841f08ed41c60c081b0a0b7156c82d4efb839e07340e88efa97e72fcc5fa84f8a0df41ac33946bf89f2152435f859d0e6e1c0a0c4c1890045104e2e881ec881b104c270840ca0db0e6422585c702460f1a3abc7570f0141ae310861f0a9141a621285490c3e11f2833c51f02e541960c181850045214628f81748bf721a42fcc8c310a115d62fd85750bf1418e20b8434a0c3109c23e484b8aba13e43a785488f371e6c42544d389b2134c3a3505f8ab60f4c20f847f08ed41762ac848520b70f4c23d505987a615642428476a0af107c22850558f9e231c3e350538aae05ec39481a302ef1d1c3eb8871119d05b60bb84e502d941460a081870371413e2db860ca09b18f4322859ca097023c20750498a1a0c0438a5047869a40f2822c4f709c6023c08c9043863e05ca820c55109f6152c2b3503f830206ca81ec135034140ee2a68434a07335f46bd86791aad40de2a885070ad540d62a690338aa2158e28385629b5b027405085489a2f36b4017802b1a2d36b66d680271a7d40c62d585b31e69) (ReplayFast.packedGroup 6 0x182c460c8c1081d467603783eea3370acc08051998b860f0a8cbc41f08e94656394835302ed464e20b8462a32314cc231518f828204028c6c4c30d660b528c5c333102546263c8857ea30f2f340d582cea30b16e41e150e583de0bda16fc1f505bd430e8728710918f20f446390c3073e1b14261517783de08b28abc0c70f061ef288bc623046941b60ae910320d9439e85a856aa1cb13541f650c38bde1c62836c86b0ad541a6841905390ce15aa463c839107a17bc1f684d50e2d230e20b8460918313cc39148bf83de0bba45cc43f0a9122de2dc83be9163078c0f087e8915300a4082807f0f0e1e82452c03b007e12fa44fc06109f122560a180229123154c8bb488d8aa24392437c55110dd1e662d78798911305ec8ab48878a96430a442c505222d21e60e290e690ef156c8344871808641b2432c35720a5068e2ab81a283cf073c0f3456b8aa215aa158c1d3056107ae0e781ea875b0e4c1d643af87260eba1d8c3930761118e2a984628973127425c44b5893a12d22b4c5510ad11d1e2aa8746834f155c0d3419f8aae067a0d2c55703491d262aa87488e8b15543a2474d8aaa1d32234c55308d1119e2a9846688c3154c23044658aa6119241ac871106920be438882e8f6f21c43db47a391621e8a42cc8c110b11e1e460878690c723044544825918220923dfc8c10f7d1f7646087dc90c323044444615913e185241fc89f107d1ed644f87b489b722e426d483d917222da418c8c3106120ce461883c8fe7230c3f946b9918e1ae2409c8c7106503de46380f6901b231c406479590261e5242fc813112921764098884905b204c41647c590ca1f123d8c8650f611e9643287a4826f224409b480b9122202a3e0c8910f810f4645f83d08f0722fc3c1485b917e22323d6c8bf0f591ae645286b88c2b221c30a457f90f215fa42cc8770afd14de4308536906b218c29b483390ba14da418c85f0a6d136e42c84da905f216c26d43d1905e0f423e2c83307a11eee41883d08f2b20d41e841378f8a04da07bc7bb01ed001e3ca80068f1b1e3400351838dca44b6394817b225946062e881ed839e07b22b2c5510ac945fe09a81a18aae068287dc51121f544d60c081bb027606ca3a5c5550e9541263749048a08f155c82350bb838e44d2854c3192175426e25290a88fff00d43ff4317862e426a838c55f20e141862ad9060877f0e641df43c587320f12361c4a90d85040625581008ae715642b944c3894a130a25fc4a5097d10a61ce842887830e641e043c387320f0a23bc55b08ed08d60ec823488f3156c23c44758ab611d223dc55b08f511f62ad847c8ebb15743ae4d418356350215cc1db057106de2af81b6a07f157c81f41b18abe06c20d9c55f036506d62af81b4a2e3145c8b8435d837a0d7239ac6f90e692f2e0ec8bcaa117076484550518abe41428bec18122f7051c1b181b98abe06e2260c513094a048c260517987aa13e28bbc19f0a66118a2b1c5070aa2057488285628f3b141c820879d10e51b6e09782e6876f129436d83b6a27312940919138a2eb156c1e984f8a2e712cc65851718ab2122c2b9484190e221022b3c5510acd45be2408450a2770c3c89d516d8aae04ac0d0516ba15e0dfa3e7c4cb0f9d45a640a837ca2cf1ccc398859ca2cb151c3a04839917220e28b0d10502a918fe31f91608f931f2445c881906f5458e324828ea2c318e42ce51338aaa1ca4899515f8e2e22cc462c8c70aaa23143a3515d8e5215541aa86ed0e8d438e871915b899613240bb51598dfe157432483650eb9455e282872906ae438a8aac6e90e2d40f628a903ca2a702bc21c44b7893a12da8a4d149070144c62ab91308f9f155c1bf88151032231c45c87cf116e068426c8716a2a30f2c1f851458a2645128a7c1d5059d45361d083ec8f23001c4328790a213155c884503d8dbe43d242ac12b02b1210e2ab83592079208643888548f7320843dc415f918e210a0aac15f099605528a5c48d08b145260ac9147a20620628a2c4a5098143ee25290faa14b1294852489d90e6207c1c044bd913e22721dbc3b70979423625286df2119130636b84c0a28720541bf50f5894a43d282dc48720b542ce2ab90b2a15b0c3c8565141869204ac1bd90b1218944b61ab81778aaa05da178c50d05e143fe8968714a19715548654125824a43fa89fc41f0a9144f620a85488f9702e40cc42f182b21f2c38a42ef85de13dc178510da21a1c420bbc177034144ee08d813f0a2a05c289cc6df098144de20f849aa26b146c885c13f061e442a899c6e50696432a898c1a121620dfa897d0af06f944b62fc88b4a2571294846480f9186203a894c039017520064638800a1cf06042af813b0a3640fc8388383032e439c0ca512785920652892d0d71165215e463885709b5448e37c86fd0b39448686f837ea19b14d4866511f894a046c28a84c0903f208440f50d38f8e434c0ac511d919a212644f8848a23701ec0ae5119863a05b288bc5510dd21ca41aa874721b2159a88ac509222717bc38b510f8ab206fc887435d83020d72888cdad0045443e0a38363207d443626a83f0a21704640b850ed89ae055a2b2c5030ac921be40a881d118e21c43e7886f21da0682884c563025621cc0d087d990421f62402c8b91009441e0ac910590d6440e45c87c8a2031bd4378859ca17f)) (q (ReplayFast.packedGroup 6 0x36a2989c24926254c8e6fb8f2504823df27edcfdb048a095c7864fdb9b9e08fc6d94de99f9e37a412e8fdaa6430924804531f83c61b74167531d93ae17bc4cd531b889a125a98cd319066a0cac7bd53199fea0cbc7c253178f7221ca98acd97047e3652989c25b1e0949869308716a6230224987c08300454c360de9290a61714142b353098a4a159a983c4e506be40fa982c54d0acd034e06c80d300454aae13f8228a20b141c03d856b220a46da8d8d1b10be94a4e09a86e90a0a0d6495590e7a526159a852c50521ce444a706c51121f6429436281031c190b960e781d305c94c0e25e8680a5774aec434530187ae102a97fc50d02b14bf62988460a4db105c326843924da1d12706c6e91c194bee3048410a5f307cc2f34427884e008a97bc51121494bd630d8428a5e717a438b52f18b161832977c041008a12fa948c181032d21ee32f82908aff08d4845887a831305040db81b5028a062220cc52b082e106442b857f00a61f128d2d2910be9418e1d0854b20c620cc8d252ed8e524a9a975c54308a14ba627284f5081d4b9e947917ea06743748195205837a4b928c7c54b09f648120c3c187231d05060a0903ea5cb06040ca52e38bea01fc970c7a511054b7e2378496a5bb105c2324ac3825e2b0a8d1c14523454b6e41e8716a5b303740da50ff874243fc25a52d78b26191a94bd297034d4b5611a82850e6e1d72967d2cf25ae4b547ad82571b7d4b5e11b824d0496371296ac23f04823762967d2cf1e2236941228f00a59f4b3c6d182511e094b4e11b824f04963df2968c23f04863ec2967c23b047236a2966c0f902954b2e7da8de5048a3d9a951d2a302b14b1628292c4a59301243f452c78a4e159a962c4ff0a1a2a9a2eec54f09710fde20183f709f1176e2ee85db09f14af695e8476a5874b0495f85050a1a142454852c189f6140427e8a90a57f2aac2838ba8a57b0a2c23a52bb906610e295cc6ed254f4a9c2b352b78dca1ba450f5107a20e40d295ac12f02b14ace1d084b6a5631b943748a7aa55f1b943748b22a55b143441e91030e2e13640ac4ac382562b0a955c5290a4e05da706c12f05e13606892915c9a3b360468e80e71c190ee617782bf044904861dc812121354aa63219056a54f231443352a58c861142951d10310d64102950c00b012145de1529176a53f20b4003529d814a008a94dc41f01ba11f294cc2a524e14a5e8f38466a52b1b1441e9048a527210c433529190ba001a947d0dd20814a3627b81b8a4ef0b4416a82b303c249dc011528ba0824a261a9817b10ce420c8bf528782f60d5c39490e2a50b1b9438a528383de089a940c087011a008a93fc1e3044d181e30186070b3949f63ca8006a4f7185c2ce5279801649de05b908ea42f031490b8464a4eb03a40cf80af02f20662939c0c5033d49c6435910310ce2004097815902ba040c03782d1045a0aa40f282e4a40705ec901466b905a1f8a332c66b0cca1672937c5bf0785465609a9194a4db21044675255907a20e426d871707e2049c17d9254a4d7136438852698dda136c4655267873e115a911d223033d49961a290e4917b1f6445e526389e20402930c8bb24bf43dc2b3525d863e05b292dc83d0e2949668ff8198a4af13cc208525580de05d2929c3d308e94946041813d02dd493e2988438a49b43dc2b4524b808a0f02924c4f702e1491e2a28454a48b0114921c5c30789490606281a2a47f0f2c461523d8a9613ec1d091a6a4770f142df8454a47306e491bc0d101ae008a91ad165032946ae05e8483083e46aa919d065032922461e58890a0af120c82b523183e201b2917c46701ca1a0a916c4e109ea05ca915c6050b3948a605e80e521de11f2913c521065205ca849c643091a02dc8495225909221b2911c4d708c5484608c9210a4430d4c0bd917ea43f10c4342521d8bd21c4290dc4e90a914866326846708ca135c90bc533033d48561e98496a427185c3235211864605b2907c05f044d48361b381b2a417190c24684512413150c3a05207873e10d2902d1070acd480e1ab916ca40335dc0cb51ff808a0f0a8fec461223a1d128dfc09b0175121e24391bea3f7123c8fcc5170ae547de0c0814706c606ca8e6c3cb018a473441c83f0a1db20e41f743f387e60fc425990eca3eb048c0cc51cb8a161b14261839f07e6472c1f751f38a86115a8f8c1f70e02179a8f7c6ff06ce1d728f6c1e1017547ae05e81b8a32b05ec8ca51e980b60242448c0c51121479e42487d4a3cb459c2a451e3889a02ea8f0c4d90e29477e05e80e8a3bb0c3487251db86c643928ecc6fb056a1b0a8ebc5310e89475629a8746a19b36b405d4843a106435c8668842a3a7143c89c51d18dca1d128cdc03b0121050e0a1919aa39f02dc8dc51cd8fa6211c44851cb89ae1c340ae51c98a26451436b810321f2055c1cf84d707dd471e01c80bb002602428e2c62b0d01470e39491c18dca1d1a239d06b08e610a28aac30122a946fe1e98476a37b144489c51bb8e5e1e028dcc42308a546de097830102b946d61e58462a36717cc8d8c85910fd44362f7910ca35f171c16a4895829222528d6c7e90b7e170c3a051ab8cc611e22fdc5fb0969436686c8566a35344743a451a7896e17e48d2c8690acd20d641a88ce8f37118433f879b1141468e0a08022a3431394838519f8a3a) (q (ReplayFast.packedGroup 6 0x129c1cd86f71b0304fc27c4cf1864e43a2676d28f034133ae4bb83a112f532be4db89a507422742651c30325fd12ee25d83c48c031804915461f8bb2187c2ce4c878a4e14d48844c6f8a1a36048aa4c6183de4d52625c3c508a12f265e493a1078e2f2c623cc4b18c2320c1258c4698c308e49c84c4b993e312c11f8c7a97b7002400980ba878f4eb41e3824b04b232ba1e3cc4b04a63182179c0450b7e0f1a174cbc905d24e841798c9f189608fc12c8c7b179632ba179cbc905d24e841798c530472094c6238bcb18c10bce5e482e92742092c11b93ad1796320a174c5590abe2f6c9d18c6f17b633ac5e482e905e64dec6688c870472328a179c4ef0ab213c42af84df05ee08149a642e998de0bcc9c082c117b633ac9a981e103c6075460c8bc90a7614e4277855d0abe137c1b58ced05d2050c8ec938d0046026c148865d17fe4e2c391465d8cbe19742ce4c6f97b633ac9a981e10a7615742af809f18de0dac676814326f131be675935317962f249c98c6e99db1564278855f09be072c041817299d74ddc5ed42f389de13c46758ced05e64dec6689395190d33b6277855d09e2157c1b581ef05e933ae5e484ef0aba13c42af8c6f19d60bd41b54bf599a24e9c5fa4bdb979230b46198bdb0472094c6148bcb188133ae5e4855d0abe31bc661c1ef06d531be27784f105e64dec6518cf119a1315e6168c3304a631025edcc2d186609445ed4bff8aba4da25e4cbc904d60a941538bff18ae4dd416a9377275d315e5ff82a7054a15742ac82170f0213bc26f93750e452ffe1528bc904d64e9410993ae97932ffc6758cc30412084c110821f18de315c676936b179133ae15382fb09be4e0c5ff937509de15642ae87810e46156c2ac860b093233aa9c1cbff27054e561228bf4a6370d4c50f4c2f8ab6156498d4bff868a13bc27882a5185d2f7e9ca8bf117be09645ff4c259866310412c8c24a76b1cfc16a53b38c52167283ec1cf20f94ec627684f124614eae07a80290d6a1b329b5c1cf0056169c83e930f9afa073260cc36d0aba15642af8c1906d64c3c18781cb26d54de60ec82350b2a008a9b5d30f26f214ec29c936b032a449c162874117964eaa9c8c23718a54dae987936b0a7614e435091270e814dae2af855d06da30641b5930f06224da62ac8780a61f0db49879369054e4e449b58c35042e4ebe6198c29047e30929c8c36d0ab213c42af84df26ee072c0b9821505aa4dd639f936aa6d34c3c27884ef0abe15741b68c1906d607bc17a855909be4dd49bb81cb02e64da4148938b27224a0c9c9c2c127254c3e2af855d06da30641b584f109de07bc17a82b303b64de404f826b046a4dd42ca937906da1564278855f09be4ddc0e5817300724c3a9d6cce3193e093c629539189de15742ac84df0d124e42660c19105a930d6277855d0ab2137c350939098330db427784f118323344617d37b1982439260ccc19275a30bc61a53ad98320db46608c3498330db42ac855f274630629cecca319e3094c11c8cf099830c349bd4c1986da13bc2ac84f10abe137c66081cb26ee05340b98c1926f6427610582f69833330427784f10416088c17b8ced042a306462b82d5059a00cc35e82b90b4e03c40e6909d02113306660939ca7574eac6125399a73207329d5cc2d046e30a29d4c89d208133c66788bcb190d4e9e1288ca2a74b15642af93a3863e072a9d0d3a117d22fc41258bdea7434e84625825118a54e861268257193d4e7e0bd916ca0c7142483153918f021cfc3915379a6f24e429cad39504b6095c671539d9946330c1ba8cd0a6f30db49bc539b8f7e1e829ccc7a50fc14e5e2c58646a72b314c12e8c60a72714e43a053918a76065a9c7c28d0bca19ca9c6c55d0ab2157c4c88983127a4dcc4bd5369a6d24de29c5c6870d1e4daa9c4c05f00b60a429c2c55d0abe26441ab893c98070314601537b8aba157c9bd938506aa4e1e1a98acca70b4dec2ae855f15760d5c57f535589de13c49aa5383871a30d28cac6ed23294e0626f82bf058243f29bfcd7d26c533066608c9f06de326a617c36f185d462e198918aa6fb1ad4365537b869615742af834706922b129bcc53b03324dde2ac855f0232072a9bacc33185a0dd461753738a964a1a9b8c05126b94dbe16e87c2a6db01440f6536b8a7215742ac87810db21d029b4c55b0abe4d3a660c37106e633029b3c67b26cb17342fa536380aa4d729b0c05503cd4d7e02a81ea8d0f17642ad855d0c2e1a1c339535d8baa07aa9adc09b01bd4a0e1869282a6b301549abc5d103d54d5618582f6a6a714ec0cc5351859606629a7c09b26854d2e2b4856b0a4a4d2a9a6c17303954d2e2638462a69307ac9a3c5f5268b21743f7534380b6037a413c031075a209c05a406b80d6019423b53418eee4cc299fc07f105a1e9a99ec1c503354cee062906903454ce64d489a700451b5e28986d721f14cde1dd8450880310042dc803f0789230628e88c0a3f7071c8fd50dd8a0615aa395c4c709ae159c86e81a089a31334268872b266b05ec40953339bb23c4412d8fb0a6631874997c5c10c8d4cb677c8ebf0cfa3bda995c11b097d1a363468646a6071414981856aa65312f44365303a60621b2993d3271e4209046f95327848a08fc6d753259ef2372c12b8f08a6470b5407e82b8a6274c8c9898dc50486) (ReplayFast.packedGroup 6 0x1cb620792150819134628f813f061e023c0b94339a23e2d3218acafb0a0a1534a1b40f78a2a046c87a88a501930c540b940b3a7d22d4c5658a8728862bec81a886702be420c434854d11122d6c39786ff273e0d143ae86490ce22d1420b80b3277e2d348de8b3281671cbc37f9083273e0d143ae8671168a105c0bd8833025614142a685510e320ce426886c50d921d04315928f086602cc25980f7019113462fc854d0bba12d40828107075203260af9083025615342a8898513121cbc37f817b273e067c1a2875d0c9219c45a28417018e0324461871909a2001c1e6872d0825510e9f48a8715962d4c9449034a88346f4179840ca233071408c9118a59316fc964509da13a0e3a2fdc3a10bf6159aa1fc6710eba150ca1ec47908fa0f4c24d543580f6472aa14c2a5077307bc1dc518da1fa14448c652998bd24a62a13c6b309854fa689493e8a2ef075416651298856071408c90d1063a4cf40c2912886270c4c8bb53e9a84e29ac573854d085650a42868567286a2b043b28aef0dca219c86b87290e8a19243a38345129a252c8de93e8a8774cc43a085470e662f3c0cc53e986160a940f7828f052a0bbc05282b3011a225401182f7010e036c271849707ae4fa2046c08d03c20892a1ac8850eca2bbaa13d427286a2abc2a68aaf0a0a29dca1bd2890acd50d6a1a9427a852509c0958765285a1d942a6903510ce420c4449436a87304ac081815324e950de185812b13ba277c0bd939f033e0d1405e8a5f018a2e8c15281ef05de0a5414682b50c4619bc2ce860703c64a0aa14d42914d62b9c56a9437158244145055437a8521d9457786e514d61434573854d15aa159c43390d70e521d143248747068a21cc3dc82a503de0a5405e8a0b00f602c40745429a852509ca1ad435164246543b28bb4a86b153481a8867210622243b29221164d509e3b29426a8531d94a149426a867048c36f918ca85304ac3b29429285a04ac28687650616153481a886710d6420c0af9103111227744ef817b273e067c1a280bd054a07bc1778295051a0ad43118a5f00f622440ab8ba3020619bca18c59d0dba078c16a542fa1064e7aa16d183176950ae1ab92eca853460c5c05427955e2adc2a68888903712f440d5425825644b2a11c70d06fd508676985711fe51f3e0bd83490f9e5042a0fca97154a02c44205419a106435ca0c541d86864502a0dc0e1033d50460bd83492261493ea088eda9133225c44c90d710661d1c293924e918b1b941a8837f2262205429a88c4a8330d44a0bd1c10a6a45b2318c6310c5a2162a0ac34b22d64f22a09ceb30ae23eb2a08c5712011503e1a4812b273e41546bf540da106435c0d185352381417628683030e2d210631a905920ba1054324843910824ffa736cfed096639b2a05c17b06920d0c9e35409816218d421d8685108321044505407882e0f2c9eb54058cc20d9414a53db9e2a46dc7b24f379f2e405411f8f369fb304649ed4e279c72387c11f8e269ed73dac7c38fd9065e3fda7b5d4051efa0cac7b55405866a0cb47e954039ee21c347cb54018736129c27c53ff8c6a1a029fed2e927f722c411750f5a65614548cc90f4a7f34f245d553f79bca12cc6c753f5827204029f9c4dd09d605c2924c4e324914fc609e806ca4630f5c91853ef83b6075c17a53ed8a8e065a7fdcfab1f6a12cc7314e6f9cde3fc42598ffaa7d70f5c03652d186924b429f4c411081616e43f452ef82324cac28a90f50b860f0c977819aa7cf061408c831f225344a40b653e58306076c15c859920c91c6624e854f10611c4e38984c90e314f8e372864d0e96447496e53e186ca1bfc09f831521c94f7e16a82cd0d7a0ae29eec0d520c124de49b8939004505be09e808502dd4f6e047925ca14f065408990a7032d4f660918194a7af1b94394864d23f94f561a1829d06f14f4e28b84850ae54f462708572a79f0a6c1a18378a79b155486b88570a5a4702959c54f256503e60a280f900454b561a3834b143d4b461a3834b15894afe05292d4a227140c8894c6186b631828dbc23725a1455696292be8d7314348aa44a38a1a46da07bc4a301ed128625086b88f2b0e543ca43d1872a0f423ddc3950f751f161ca87c4a77315749dc44bb8b8612ea906c1472419469e27d854b234d4f2e28784be876f14441db53c98e520d2c8e053818c9a4bf43a44811867a204440790b911924e029e3c7d70345109e23d847907b6109a9e2c181037606529e1c565278321b425e8684a77f0f2c23044738a92029c23950bd837642f29dec399024612fa9ddc41723694ee6253839b0a421bcc27c4eb59d6a0dbc1b88eb0a76f3a9c76b82471de14ebe7c78fc5047240229d6c9d9232a25929d3c5070a0227129d2c0af03354e8e08c90a8a2df0e641ce916ea72b143c87c539387324caa9c8c1230dbe48d248fc9350e52247a9c6c11903354e2e37292ec923f24c4493891f126a14142a686e506ae4a9a9c1c5470329390632680c51c814c7698e89d4a64f152c9535325a64e4c929c0c17b26f70d5c9bbc74709b206829bac1dd262609647ed536b8a3e0e641cd860920954da62ae84a70736360637f8d80a4830d5c92052a587320e7495253538a4a1192995c51526554d36397855d25770e7425381810a914a3e2a6841725764102915c399073a190c22b51098a42)))) (q (q (ReplayFast.packedGroup 6 0x1ab23c6c78d0f8204223cdc6e905fe1c521bcc79b02f63e7ca4a8a8506860de453a86fb85fe04d485943798f363e7c542949506f20d0c0ce836503963b4a1bccf9f0f362a1455993c911a2207c46790b911962014464880f0e521b940bd9495033a0d0c19f82310df629d41b582ff026a0b9c1bc81a703ca0a64492c0bd05191bee3cd8f9f150a2acc9e488c902f6203c394949506860cfc118833d0552234440f88cf21721b944928927218a44cc432837d024e0bec05e8299053a2abc0f7931f05ea0a4437d865c9303105c38c497da0fa01446b9479b8f3622f6181941c8f3704ac7cf879b06022be40bd8a2923062d5c39783650dfe1d743248671168603140cf91e725b91e6e7cf898112fa04ac286842b0f36460c9cf8b570fa61f543978761107a440c4028849016605640ae810329322be437488bd0d720b9c17186c50bd617b402881eb05520ab43a087e705a6078c42c860f0c8d526639783650dfe52643ae87170c9219c426a88c316851e6e7cf898312fe0d14a4b83530ec21cbc57c80b30dfe1d7432486711686105ca4c879b0c561d04a4dc6dd0da643aaa4cc72f0dfe1d7433887610166260c4bf842b0bd217bc59881ef061a0bdc17784e509ea0ad487586dd0e8216fc24b8408a82f1e443f652dba106435ca0b48358e5220d49e4489b830a15223cdc67f0f36226c26a92daa92f0d241ab8b56a92b0d2454254938a8e0662a48c54109f1523e2c785990e065002a46c5870b1e1832894c5db0c193e7e8948f9ea91711f434984768a6314c421a548982364cac0e2832502da023c01f90f49f3f1de47cf5487853e5022a42d0d70e954fee1fe83fb27f508be1e083bf0d6600fc2dc822e8a6f136c29b4f9f86363e7aa41c6e50e520d5c8af54818c6a1a12a3fc04128893e7e1528f9f0eca2acca3f919514e951fe1ab8729238205ec464880f0dca0d6c43280bd03de0bbc14682a904620d0282ac7151166420c86b91d522d93e7e3b2812b23063e7c1808b2306b60db49078a5b1f3e0c0459190550cea10ac0f7863501620a7ca3f8de31f623f1424d808d288a3eec1968f64a8ff07bc177873f28fe0afca1d85c124260a3aa3fd28305aa16d40c886470c3a4b3a7cfd05502560db4907838723063e7aa37c1e105a93e7e52d829f1f3e02c414f946f1f3a375c1968bcb1eb141563b2838f068a0d6c9f4812b164641549cf8103286e1f4a7b9cf7304723f9a69bc1531a6d4c8e99182cea8fb01140cc5259898644aca259258a0ab4154591547b898644ac0cd944b23fd16262c485970c8d4636091918ca8f3061411a5477831e1522a3ac635053e02c46f152d78b0a4b5a21dc61d046910de21b8525087551ce86b91c0a8e30d5c1a98b22917b412445e9220a8df18d414f8ecf071a3e92892d125222946161fd9184a8db0c6ca35c2a5071d51a641587e10399519e1eb8087081d51960f88228a8c70314231531b86ae4c6aa30caad07422a5aa2fd45f1d9d463e374918ea8bf39240a98d34a8bb07c4116545b82861bfc44a802303f60bdaa2cc0392889515e2e180450fd15156095927285db0bb417584f8a8a70b1ca135451853e2862a27c4df0a9151361608f6a8e6f1574845809f0a921cdc11a544b8b7a16fc261544989fe14245b8544787ae104282ac301026a488482a92fea88b027c05d5443868a4e7aa13d12b284d50de18086e9107a201482482e30d8a50ce15482d0a8070f6c23e53e98dca5092957cb23255e44b29dfc0a505294e2e06d80228baf12742ee84b510ae03d41d580590bae04243df87baa3db47b411752ed83de0a3a947c6df231948569018b0aa41f1ddc05951eda41e02420a1c1830285441e2a69286a07705ec0d04713a8063e4a2e7c3572385158e1ad838e8673027c8f640b381660ce420cc1bb07e70604868433981660ce45a98a8708322ccc1f98afb220a28aa1f9ca2b16660c34215807b07e650cc5a643f38a0a15342b3886b220620e42fd83a107e60fbc38684d70ac51066059833916a61414543871315f60c0420c8103220d106609783010dd20f7c282854d0aa226144c481810ace219c434886b220e20cc41e85630d7241242d186c522562d3424e86c70966215c2e78419033202bc81d471381660ce40c087130226047c0a38b530a9a262c4c39215247133a66458ce9065a3352389c0b306721c4c8de8b4c8e2702cc0a3833916a614142a68a87030210ac0cc80af0ace28ac43987b9242a06e405e809b01d20c3438986c523da0b52389c06f16a614142b3886b107a21a42fc8887096a0e7c0a987150e261b8437285e916b6103439792df0eb94856282834506ce4e2c5ad518f8dca2c9a19cc33913a627540de9205023e4c341af80f886730ce4902918f020614140918aa90602441e0979106a31f0d740918b1a8673481408f83390eca040c282854d0ace219c86b9215060204bc8c75215a2ba2ada19cc5050a9a0d740de896712d21d949868b270dca03e41a292ec81f3060481f81b5013603e218ac96712d2008a059d3e916a62b2c0598315242a4a3c362833927d22d4c0598acb062a485494786c50a0a1534599856710d620e421583a1247a040c18782d50d66126ca1d8ffd1fda05ec7c4870d065a1cac1f6528f8a0a1534599813f085617ec07b8b4ca42b4fa45a98acb01660c54444c11909a1) (ReplayFast.packedGroup 6 0x1b9c4bf86e70a622c1407b854f0742430c2f7884f8ec22c82373c0f727c20de2298c0f706f210ac444884f0a620bec1bc834111120bfc047811920ce049c916896312c2147c07b8743085a43143e887d30faa17e441e87b5097a40f43b08b19164213fc45282a1073e219420780c50bd21c4434186850dce1b8c3168631111d229627f854f096921961cf840f0bd21824590921f01d514c644480f706f210ac427853090a7046418f943305c5213e362808f02320c7c397876120ce1d04168813925ae0ae241fc761174d14c621685310681175e09a86e90aae13fc2a78715116622d484188010bf2175c0d24531853614c241dd4991023476416a87410b8243aa298c531099650422eec72f293114c61a492f281ef0d041bc8f9f0856067495794970a622df407b836b16460bfc09a9411053240f457c83a1063e08bc7f540f7a55e0de4215813f01ee4abc2988b7d085a0d041bc842b1756153c1d085dd0d8a046418782d50d662044386829b06863ffc10b8faa90230d0c7ef45dd8a12430c25a85e90bde213c429830f176a420c41d90c509ae0fbc03788108a634abc1a08379107e14c4362911f28921774a0482ff0e1a229458c45dda32a2c12298c83f0dca3e7ca4b92af085a0d041bc814d085614c4a0482fb10ca049c8964531a89246542ee8531163122961d086e5279244b446584d7294d20fe2158379255e04fca0482fb10ca20fc36283411f3e525c0bd872902324532432c11b114920fe1a0940905f61b947cf9497255e10b41bc814d0856512408c85dd0a624fe44e289c310ca232c05e80c5107a2e6c38881ef0bd217bc5d382a70cc608b41138291007a020ca22908e8a631b942a783a1096a213c42985312106435ca06883b01c21d1c1f7853509ae06822eed4490dca265c4cc8b7127922194896854f1192030c05f81310bf212d42ee83ab0f1914c6427885321ae20fc2988746a83f4cac87a811b28f94abe216834106f222249579409164604d414d9410a81310b441a8340a80b05ec876c72921d94abe17d82ff011e4abc08c93fd824e419a979d41109b241d2444c88906f13fbe09a88c496af1c048bc4af9a07a2eaa4bfd03d163120460f782a704590d061bc83411f3e20445ab919511122be2408cf9f06f20ba408c898312fe0d04215872f0ec22044362808f063e419c16a84eb027a0784866908e90233e7c1bc834111122be4374903d1696153c27f851f0856023c91087d10fa617e441e84b50e220e7c2f4872c8baf0b9c17180c50bad0d067cf842d06f22cc481e8b4b06820e842a78761280a02ca1a0cf9f02f62cc41bc903d16960e842a78119085a14245ab94970dca1ca48e088c91196233c40788330bf220e485c84b50d8a0c7c16894a9055220441238340914b145487a88a502e510b61bc8f9f085628a42168fef2812286408c8a4f09fe023c18f9067026a0bfc374922128221f4c14c883d25e64ff2a04c379111210b27f7d03d06f122de2df83be885b10b451a8f9f14520de4215903d149e0e849f08a1905fe0c7c3b08a57093617bc7f788b71fd9430e28490c2885b0de452d8119085a46542688a18885b10b41bc903d149e153c08c8a5b146a0e8427f835102f61ca49e49195119228642fc830f096a1b148a6c2d1055243b61a18810a15f4f24420d0af27a910b67cf8a28819304fc06443799f3e0de48a68763085910be36e86d30b3910b68e99487108210b41a48775085e1b949e4886511a2031440f90ed054252c2876d183099e2a4c5548aa10a9e52ca217caad156e153c150842f281520d614d9414885f02f4062941e885b14248e994871082155c0bd877521da50249e491831192232c46684cf09ae17e441c84bd29462aa415085ef0d0a0fb4216842f1069528e284854f074212d438683eca8130f7c5569461156e153c15085ef281143b628487cf156e2aa437293c9230650541d088651196135c07290ec8f9f0a842f787cea90f2104a4387631515521e42094a31502105c06291d31506153c3ba8a870c9a1194a438844a94721048e98a83093a153ca5194b314f952de14f8684a9671b942ab817b06ae1ca443291c1017a232482c84151061528e42091d31506153c3ba94a3150d45367cf837929661d8c420914d296e27ea3d5c6af0f5552de4f8841723a627cc24e854f0aae05ec41a54b5853a4ffa8a6c8410eea27dc8a6876313f545360bd85570dca1ca49e488c9119620e489688650996135c05e91d313e61c6420a905913da17bc8a654b39f3e0de442089eaa9630d0c1be54af868644ca92dc6e5279244b446584cb24b5430e25a88530bf220ec45a90c2a0eb41d438a54ad8c4e10a2a55c2a1070152a621984370a6605dc0d184d701c20fbaa53c83907d9529640f949f85360df2287c50f21f934961cd8d24a2a7454c0cc5495861a0b7a420c8bd108142ce2df85b5081121063b191d30256527ca52918321662d442a7817b108252545a4484196a2153c0bd8840a94b04ac8c190b316a22cdc2a794a387425012a50c7611455223e447865aa93f04ac3ba918316b5527640c837ea9331bfc1b2875ca0ab0c0c28686e506a24152a4ac417018a067c3e89487906602c4842c63508712106058829f108202f40cf908501d550162f79486a63f07bc1539404890f2cdc2438b48a167460c5174b438c12)) (q (ReplayFast.packedGroup 6 0x151c399933f033149f63a08dbb071a18f40bc818529da067a029c7650d8a014c1dd903710ce21ac8418839220649f409190fb286a480c9108b0aa4fb014c81b886721060e2ca218765206e219c841927d283748849018b1ea4fb14143b286c5077640dc433908310d6440c43684bd28360a7c1c687650776150c2a3849d0e621ccc39285390a7e40dc43987b910ce435c09585570e76499c1688199057202bc05b80f101d603bc11a80bd018a02fc03d828d052649f432485e523a241bc82f8b0aa8371b14095874107160e34315829f0d0a1c340ae8c9919363e8c21f844d0a92375c0bc941a8777141498d942f20a5014e362805300af048c26183bb21fa1394271830b05a2076c02b838705ed015e1cc805703ee459a02bc39903ee51ca029c35b00a6015c2a38733206e21ac88188730f720a7ca788199015e02dc0758235017a0a94a7554f1861604ac282810302ae01bc1c683b8a9df1ccc2a385430e76499c0cc80af016e03aca76c235017a53ae0f7828ca4cf040c0c89267234d53a6279806c80af014c81b886d097a0c2c3628741071a18ac14f86850d021c343248fa31f3a031c2268f59048a375a029c12b0eca3dcc02b85470e660d6c820886b2206219c841814306161b14095842b00a6040c168819903b64cfe05c80b7046a0a948c18925922a008c0bd81fb124a067a029c6c9093a04ac282855710aa055c8d38709005a215c1f18053267e0eb202bc38700ad3dce8c18a549b771d0431e864523b2050c18582d10332076c05c80b703fe31842538d7680af0c2c3b285050ad6219c841838d00ae480c52a40578d8a1d0431e85050ad621b425e886b2206219c84182d70256015c32480c705260f4605e817b033d031e3a0863d03b208d400f80a528e607f414a4057893a18ac841812b0856155ca7486810cfe05e40c2818d0bde17ac383870d033e08d442b885502ba015c7b9810700fe1e7c3d0878507a21ea43e1845b018e02d433985e51b7553a6315867f0e1a215408184b3033211341798feca9cf209443f54e3a106155c42b94e3033d53963869480a9c70314061865b0f8a224aa70c0c5242d51d699881e1288a51d2a40c29f29013e86458829f1f414a6618d9298a9bf225417b54dd86da483c54d41438226050a93ec86b220620f443388010a0a441437486b90602128c42b85eb05ca01c403a839524f9536e185918ca21b01ec8865217a42e135c23352718bd249c2a6cc41f08fe494aa6bc6ff03de0a5495f828ea9ab01ec07654d3818a04ac2829223033e2e5c841930910ce0f2c8208b81175e1b7c87d53098faa420c42488672612118a911c54d0ace219c841815f2445454e0819152a447105c0629222a5ef0ecc97b819108a553465879293172d533ea158a7aa78717bc9e154c1a9822322a66c02303f64fc25d3c31f174d4446275813d2221532e0f286490521532637084d909aa1ba40d08af3068a1d74324867111862bd28d7c73b08a211541cf8045096e0f1408191ae9dc70d9477154c78cda51caa62d1831691530e8c18b50a983203c19f54bf8b7e1fa2a5ec0b3167552ee1218ea2a4a3145492884bf077a008aa5cc02b0b5a0732877c3a1135529d6877875c89770bfc1818a748093012425d54b3a06a03da591c343164552c6437837c9f3f138423b48bb91663e7c45d54a990be1fbaa53c4bf233243f2a4bc873103e4f52a43c3cb21ba219c0af88c2a8fb497c40e515f8dca457aa3dcaad247a2a72a39d1d928b741343a054339166149ca39541f8a0a205440e8f9fa1ae43dc7cf54198fba0732a06c27b293150269948682a7f318243c053d186de0dcc75953c7824a44aa979c0bd20bd4abe75a8ed2a4771b7c3a0521f8c864e42903c1230dbe51ec9c851e184ee1d728bfc84d0fb2067a8a6c0bd08ed451e20b9206a283046499e509f8a46019c84f5131a4422bc287fc30d1169430e02d8022a08f00ac0e64f9fa58e4702736d23b08a52e9e044811d02d92e6e225924a96f30d3409a913096e30d0c1bd4b23853a0df257cc1032559270e0bd92409333451c1c0499785420314a05497f86ca516a4b1cdad08511f5e3eb81a092c343aca4c48b583de1bfc1b282f6911f14141a886e502565064643886590ce10b40bb485387664caa427c4e70a9120fe1819140900f12049e891968f9f0a8406293c68dcf12042b945318dd204d4171880721ee42e429845d78f3622cc45d908321ee14c6823842d8a52159a1bcc4cb23c10d06338949881ef03dc1bc81c7023210ac0ca93e7033503de1bc834101ee175c362911f0dce10b417f93e1163110b61bc85d70d8a447c29886e716e203dc21683410f9e20fa401c62b0e811b9e1bc834101ee14c42eb86e705f60bfc40183a10e1a1b14215811905aa1d84359849b204e3ff410b83751f7d200e9f08b048dcf175c2a783790d8a14c407b842d0682200c1a4884f0dd204d443283a10dce214a444c119063e0b42432d4110ec20a845bc484f960a1f3c42748038bae0de429880f70d8a10ac08c830f0ec20b5424d86b31cd91b9e09a834d1006201c4008833217220548bf81a506fe14cc07184348baf14c407b842d06820de40a6842b0dce1ba417f834d0bae219428490750e2a0a84459883f210645fc0bc941e90cb40f45b845d7869a0bfc37484ff0a9e43fc2eb46e786f2) (q (ReplayFast.packedGroup 6 0x2dc05c80eb10aa03140118af5095644fa444c3491645215657d8a1115ee0a7c820887310da1ee425e80ef01d602f40628af5083e0f6c82f92290bde2bc22ebc1f127e114c600385050ac2067442a892505fe0d342eb85310d8a0aa444481ca924b21540038561033a072c282903d0ec20d244928a1f163e41040bd88672676420c58b91ab034524964929373142d24961a4941f123f0d0ca4f48c78106419a42ac855000e15840ce81cb026a40f43b0928b29852156003819d0ac2072c81e8af70ec2152c9438afe8f770f248ce922c8f2b023c83347098b9e18b646785d3a1ee15aa203c60908110ee62ad913e800f1ddc1dc8007038a1d9455b929314ee1584a6e921b26e62aa21dcc56106da001c907876502560ee4a689183231e141452f8b27220a0c045c08e0d175e4104435883d20921ae43629298877304ac8c183b887a3107c23f92f6877701ec83643b98eca15841b68007241e2e5c52f921b175e05eca698ba302564104433908310d6440c43987b9083e0c2c4ee89df0a0a1c141ad83bb0dc20a9416f83b924ee1b7499f43bb86b6534c5d1830b13ba277c09585050aae1274820886710d6420c42b9103033e0f2405e847d03de0a94334866f05de0ee415a9430844b031490c40c78a0a17bc2b5886b15f2231a029c44d088e11d2003c765038a141402980070ad6219c8419221018e4ac4538854d299d031e02983d1028607143b28053000e14142b5886721ae1eec2a583bb250e14142b5886721ae1eec2a588690bf212d406387050ac2247c54e893328c205ec9118aa506b60c2c15281ef05de023415a8224877707143b280070a0a15ac43390d70f76152c1529287038a1d9400380530a0a15ac43390d70f760d6c0a1830b018e1c142b0891f153a05ec9118aa512662a74282856b10da12f40f785d305de51ec15a8a97011a089606a81ef051a0a54a3a86230c0e4a0a063c0c70a9a27ba003c0530636015c152800680af1b7c8c640078eca015c81b886721060894029941b0a960c6c2039287206e219c841941b0a9621a42fc8505096a0e4c4438105020e21ac41c883d221a412424e812b220621b425e88730f72155c588896d07520eec0bd873f033e488c06180bf000e52042f5879509b61b8c385841302ba18b40728fa4880f40dc43390832836152c94384068ba71b1408184b305aa53947d04407a06e219c841941b093a21b425e85d30636101a2e9d03710da12f4435910310ce420c09585050aae21540ab870d0e1201ec42b817b033e039434186850ba61844a7144078d8a040c25982d51f420c04386948116210f4636f94da87770a7c0588fa6844b0a943b28057206e219c43591030a0a420c1dd8925107a0d6c43684bd10e61ee4185812b0e0a07bc73482ef0da61b7416081db250608942f4806f0e2249d437080bd05ee0a3414a84f50c461764339859d209e0e74203847687770e34029903706b604ac435910310da12f428285610775035606a938a87771b1418581ef07720b54a1d828f051a0a7c32492df0d061c347d140578256014c3b283d129660eec02b886687a3460c52243bb861604ac02987650a0a15ac433886b210650bc41e9103068a326c15281ef07760bbc9478f731b761b9438885e925060b041e84dbb8a960ad40ed81ef122a29140bd85fb033e28ec05e8295051a188c3039283058250ea64dc2a50256014c36285050ad6219c841942f068a21ac881830b07760b541e8d43b03de0f4414643bb825614141dcc10302ae01bc1dc40c7a50e27ea02bd31b285d014e3b281c50a0a014c02b856b10ce420c86b92210b9e29ea02bc0530eca0eec15281c50eca14142b5886721ae015c36f87bb0a961b1443485f9096a0e7c44381030dba21cc3dc886b107a420c39f8c61033202bc14f80ef00de0d6c362830b0e0a4cfc18984d92439015e282856b10da12f443987b910ce435c0e280570f760a941ad80c7053e53bc3a08dbb0c5618f40c28681046a192497647bb8b9e2ab2063c5050ad621b425e88730f720d6c0c8830b03de0bbc15f92830bd20d6c14f92cf0d0653bc32480c6877707144fd92870a96486c4f940538eca141402983bb206e219c4359083107a20e4824910d24fa50d418d9215237a0a9481b886710d620f42828839221a21b425e88730f72440c43485f92106506c24e854b110e12d4083839f19360a7c3dd838b1f4f03bc0a98fa6a86b040c0918887283549f63b2805324fa0eea3ddc39f210604ac2158557015e06640bc8c61033e18ac06280c301c21a140ae85eb0bda1c2c1d68857104a1eea64dc1030e721cfc6308199015e0a7c07781531932326ca1a527d854a14143b2812b206e219c841886b220649f4492835b0dba0c2c43987b90e0a4cfaa1acfa3285311042a4533f83de0bbc1609283044a01bc93a80bd052a0a342ec86230ce6417c306527da06e21b425e88730f7221ac8818867210614144928e6986160d6c0f782a5053e3ed47d38e6902a650e407780bd04ba0a543248680924b0d6c185812b0206055c037942887770eec09589251ee6486e36f8056924b04ac282854b2082219c4349083285e17e41a284b509720e7c081927d0e721cfc4928c618a8a063422b49258286066405c80b723060a941858915122224940118c612116486c16f527d82860c2c16881db24fa) (ReplayFast.packedGroup 6 0x8e47c44811800e14142988085162e0464243854d0ace219c841886b107a057c81e872f05d21584057818d235620443b094bd1122532445287170e220bec36282d505a21d0402192d7219a12ac15c48a58a3e17a4047872c912314142a6856710d220cc2999084902315342b3886721061eec43488330e5e0ba42b087612262126c52647bba4422bda243d03d0e5e25dc4ba8b392082219c84189bf2932526c1878810884f48844aa4085800e14c428287050ac22c5c08c903d231e15342b3886721ae412c8a68925093a46b40a1813f061e42b439285432926109c1ef906700720214011809b0f76121c3c047bb8aae105c99a4487a50e121a21ac8a51fda1c348134427815e40f48c7854d235a0c3c282856710ce435c492886b107221a441987050ac2224492585fb0742418c362843505aa14cc0218781084e124c34787bb29151a3e02191be884f1c142b087810742153428285fb0ace219c86b914d209621ac41c88690bf2420c7f694a30e1a135c813819f298a1a3c05e8426a15b40f48c7854d235a0c3c09f85050ace219c86b914d209621a44198119215a455c83380850116423a8abc9250a9a14143829157112142b681e918f0a9a46b4282856710ce435c43488330232134485651ad8a0a159c4339083250e415a8d5c045235942b649285050e0a224492590aca31f2cfc9b98b38a2af17ec85686c5116e1d028a6c5cf132142b62a685610bf60e8436287410f0218ac350869f086e3efc1288ffca0af488457f504389ba13ac8214af38a3e4ba40b94a4d874210d4679913c937f4884579497f884602b23c6d4730da625fa298c78d0a6206840038561033a072c487c30f0dfe04fc9f7872f06ca52643338671121e42b43368545031a0ad44bf839926d2114c28f849892ff167436e9472921f0c3c37f813f27de04642ae8199016e02e44bf88af894e22ba406c12b060650423c6c7610343001c382856103421e0219ec2a1278506862988b1703420c3c08c91ab231e053428286430f1a2954820817b0692219c4349083101a17e486281a3026604c448786c50e820b4439282a90679243e2a5890f122612e425a839f006a415c084915714991e363218531162e06841878119028646ac8c78505229a4104433880d06921e34362874105a21c94154817b067b0d0c19e478d8a0a14c40d091ab162e463c0a18643229a410443485f90692219c841854b029a12e425a8393073e00d482b817b218a4cec0d18133026226fc05f878ca29b27444e6817b06924cec5cf841f0906115405b80b900460f6c14d914d281546ae0d0919d8a0a15ac43390d72791463e81e8b16a31b17bc33f517799aa08fc645514b88ae116420f8498a21b40547c0823d1f69412e2e7898e9b77190c8a54a758c86123422849258b9e2d42448c5cf166d0686282856b209614c458b8119000e1414433886910d621b484190d70bf220f441c84bd0b9e224488681a111e223b48368a2f0a9606643978924834317bc0bd850522ee1bfc3978dbb09b213540d0819f07e20d140728a74a2ef19d4382913f8ac21e02886c531162e1414003811910d217e443390d70b9e224481e93e12219249649294c7293144365ad8b510c8645da448c86721ae173c43684bd10e61ee48258531162e0c3c08c8007015e02dc05c88910bde443447888ed12fe28ba886c30f027e04640a1829f01d603bc34180bd00de1924916817309c64fbc2ee89912999224643390d70b9e21ac41e88690bf2057c841903d227e05ec187813f0232050c88683df061e14145ad898f13222d4432180230a9607ec44886c50e82150c39991af046a120c3558693051e2d241a2933a9123141425a839f01060a9c82b822d169217a49358890a2ef06646308547073e1d0436284b4a27f528451750b783b645da825c505209615aa836d03d144d412e2988b17061e04fc08c8143000e219c86b85cf20da42dc0cc8185231a44fc0038531162e219c86b85cf20da046409f830f0332151c0a190b702f621a42fc8505144240f459794990ce2152c825933b16594636187813f0dfe4fbc2ae81190286463428f8d252922066285bc119216e263c4c8801324f141b6187813f0232050c05b80b9216e1bfc9f7918d0a3e419c9b4906ca31b25cc4bf50b7a16e2cdc89fc08b20cd443637f876127de262c4bf50b7966e263c4c8906720db0214011504b8a8e0d1437f875d12e625c4336892528e53e9e20f84789f431b1485b856a9ee70bfc2828135069a22349ea45318a6239a62828e0da51215aa6ddc7110d8a326e3a0862b296d2e8e28f904a962f001c2b0819d0395254e82093aa90ab04ac6514531833a158400381cb0a6240f442a895314360d2450b817b15f32c8c2a5886e92a714c44a94af58f8220a2552c873103e27761a4891e896b152c25a49538a0a40f414d89530ad621cc40f888892db12ac25482b8909f107c427847c92a72c6c1a1817b0692152ca584933903e2c8a42ac007142214c40ce8561039640f457b90410a964a1c57f872f10da12f443485f902f62bec4a989550232141414f8855033224943a0862b0c8a18f434093c322461924578875d29b20d1499d8af4924b1b1425a839f0e7e318242ac007142214c457d829f033a15840e5903d15ee152c9438aff0e5e410443987b912a6255417480af031a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4236ac0db06b11b46433908302f6272c4f181c510da12f443987b910d217e40cf8e5120ae26444c7813f0dee0c6458a8b1f16b629c45a886d1038a263c4c885210da92c7e20f84830cc611e405e926503452c5682f94d905120a2c17b46d58e461b5439887330c011b562f48c9a8da3148420f855b0ac21b1436887390e7e12d436a9267073e05cc8a58c6100de02bc8ef884e93c7272c0e288672106067c042922115fa278c53cc6710bb9278e0428e5116b9272e4339083033e2c7c0428561033a072c03c92210ed20d8453c8671071a535a487c34919d5067e487875f13960714487819f13c62c548208b1714e22e7a58bc17b0e52456c2b54b15939607140cf89e310ce21cc40f891f1ca22d224f1c35706922d220cfc9cb038a243c0cf904113c5067e062890f13960714433908309a20d140bd922113860d240cf8aff024e1bdc18c90e493c724941ab834909822d42216c1a50346132c21649cf82be420ca7049cb921e1d7c03c49758ad215ac29289ce921f278c04289cb121e410458b490f93c602144ba856110ce420c9108b150ec2243a4e5c9750e5e278c67581c5010a0d4c1a48afd0dfe526432489cb244a29324bac9e316ee02144f181c5165205ec5a38ba50e52438c4ba854b10ce2c5e5ce90dd162d2dde04281c516522ddc6434ceb89a2321e433892496530d5c5944b77a106270c2688b2986922d724f1c561033a278a58fc561033a05344f1c1cb0eca01e24f0c087246112d627d84b4937f1414a2444fd89fa4aca0b7c51f02dd202628492548f2b42dc93b472b86ae05ec06292410e564c22314c503018a26fa1e8c4210c5101e60ce856103961dcc03c41059ca2030e4339036817f0ecc36b40798ac20f4403c8867208245542b5407987a206742b081cb06da0214841807916ee4bcc58f4079a10615849618c870ad621ac8818e51163e488455c89e113c62ec405f80c3025601ec1dd807902ae04143c38809060d0f460428d891652219c86e8ceb07a22ddc3ec88d1206e2ae45518ab506ae0314326879499d740dc54a4b7796ee33aa594d083033a15840e5808524362ca2728c17b21ae420c394937a9b1306742b08777039533ae5d292031545321e5c1920315292c7e0bd81a3033e0d5c58f4b29a44229e49018b2896ef03140bd9241033e2c7e0958ab88dab19bc33486d528b52c5e4298b6c924b0314492856b0a52149426381a323ce518a4e7c4cb139d29c608d9144949b410486e8b4f10a62cd250ac5290ad1273e062917f08c9272e0629353018a24942b4834510ce1d74841815f0c92485a4dfc3cb261125d61a890be924b15a4268886688b31a9434c8458917719bc23e48b786a2205440e888d21ae43dc96384d2914b0f649ee489184aa36a2432c1f3045920ee1ce839908ad20466c480e71c591e563a4874b0a6a136426a92968a631d2c26a938086b3107ca0141778a0e04ac1ac86ed21ce321c2948176820f4934467407980f2041c0ab44d182be420c0628487834a068c26b9190874704ac0d24133a1be15aa098c5051175042e643812b0a0a1b9496d8864810b042c04280070a6215840ce81cb023204cc2688133207a04640988e69142e41044339083112104c61a4817b074615340984435863e1e521d1c51f207a04641d1904110ce420c24390c482674f8428281330a9a159c4339083218a136426b886b107221a42fc8e69207a10d450b8a130ec2528c8528a1a886b04cc282854d154a159a213c873074f207c48f4133a7c20d2481e83a30a9604cc7348a1487471d84408413382f604c6437891e821702142988427162e0464268830f207a053428283a70a9a159c433886910d621cc84185f91072207c883810b0692431426b813129462dc2098c91f1475042e282854d0ace21ac41c886721060b5c2b08a5516ee272c4e7817b0692431439581a3026604c405f81ef086a0e8c3c887830fda1ef40f3810b1cae394c72a849b0d560dd4728443587de0fb403785e90bde08b41538bae874f0b5c1a4919d148a26d44d88b8f16ca05ec2a5904110de33b43958867026604c484181a303de02fc21a83a70f221e0c3f687bd03ce04241a18e54886b4104435883910d217e428284b507de0fb40729422884f021429880070a0a109c08c903d086a15342b38867210620ec448d0c5063e023c9fe488f8bc21c0a41dc3490a0a40f421a854d0ace39a443390d7107621ac41c88690bf204640ce836b0e0a158444783a10bf61b144489493249605ec18f872b29463faa448c7410f0222dc34f9018911f4f24585483ba7922c7a21ac4350a9639a49438b10884f0d242828e69084e15342b3886721ae50bc9e48a7a90232c347b98b8a890f0c7c047812702e510d65869293171d109e588888f14e102160038531010a2c5c08c903d090e109c37f813f061e4fbc3b084d10ac214142a6856710d217e4382849b10220e644bd948d12e633ac21a48118e5e20ec397949b29311eee28f9368884f14140038531010a2c5c08c84870a9a159c435883d10d217e4433815f210640f439784270f7620440cc8179030a060ca64876111222294362831f216e0c7c04782d520ce078486d48a58a0a158425a8711073e2292448c561297a14142a6856710ce420c3dd913109360e842fd90a50d8a0bec3a082d50c5622dca1d93c31ffa) (ReplayFast.packedGroup 6 0x294c8878a170eea294417f86e9222a22cc86b93c90ec62952682c329213133f61b491349397146c2b94933827623f608c832321d123ee58f8866916f293c4378a530e521bc43b78a510ad223ec433486f8a0a43649e44711902a22dc43790d709924752378ca4f07e704c451e854d142e0fcc4f985070d07159c47e886687e7285c1f981bb23590fce0988a3d0a9a4a1c1f98a0682633e8452a813114a21c44513829d0de2294c34189f3111b0c0ca0a46839f4229543788a530dca04c45288711144e0a744e58933038e146c8b88573146612042f78a470c9a223434149cb868a0d4490c49338e223e8409886f114aa29445138a53149e0d2ca0f8b22911b521444b46f18e22289c37889f3111a285c17e8fa114aa0d3c098884114a123f686b915c911b1bc43b889f3026229443888a271f422954527850711fa281c1a8812b111a2c8a47ec7111f4229540988a51144e1ca41a58b23102a23ee86b921b0e9122861b190b4908321048ae46f18db20c8c2908fa114aa04c45288711144e1bc43a087250e661cc41a588a10e461b843a3893311a1228647e88fb0c011bc63b88521026229443888a27053a3e8452a88fd11f618ac39d88a1209a12a437887230d8617a415489cb0376281c1a8940493973e8452a813114a21c4451389cb140e0d4467e819702f243b267ec8fd11f602e467e853b0306063c88890e899fb111c2268cfc9397157c0c092009143293c29086f50e4617a42ff8a330a06174e34285d311411c464e58711026229447d08a5520aa1de452781c511fa23ec3728119240a06540cd8a070a8e06140c180b90b9e1d0401188cb119a18ac0b7883d097a28cc88982fb231a05b4324864d00b60d645234cf186be44d2388d055038a4e3436290550ef2293c0e2813114a23e8452a88fd11f602e4682853b0a8e06040c1818f20ca4444503816f06ae28cc3888cf114a5341682a81c521a11c4628286e50bde3624a19871099fb0ee42a48a4719fa1a1c3268d04a0ab27cc8e08fa114aa0d541ab9054a3833e8452a922914a6143439491df23821f1c46790b92406281c1ae9205142e040c0acc12f06020562914cfa114aa1dfc527921d8a0e15ac43391dfa1ae39448ae9055940e0d7450b49cb8ee6294a0d0c2fd219104c60988fa10eee1dbc3ba8a53149e068450381bb23be27ca098c6431f42295409887410e4a151c3bb876f144e294c1a5834305e243444f942f18dca0c0c86541318d8a272c0ca81030eea293c7d08a550ede1ddc5298a270dca43444f9830320aa2c541788a070262049c1a2903e93971dd45278fa114aa23f447d81810ede1ddc5038a53144e415492d89f305f6272a90dc64d06c642d45234b17962e39444335219a26a281a7d0cfa10eca289a7d0cfa1242b1d7c5294fa1a42a281c7d08a17242f051c87f4fa1a42a281c1b4913513e61d8c527850d1f421984528856b10d620f4324872f0f361b143a0862b053a4c0a90ad2150ec6293a90ac5050ad639a44338a1721064f8487889f29f431cbca4c8a170ec61d7c5278a531f4239a45034fa191f623f43b28a270e5e526450b8763149e1d7c52986e905fe14141b4875d0df21bf48268fa10e81483e946875ca3cf13ac255853d0372114422a8045246d477e3b08a55144e475e18194aea35f0c0c89951ada32a281a320c6410b393ad69578eb527a23b228c8d44b098643f4227851123fd463e25384a90a7a14fc9d9517f8b5e45fa2dcc5b9078945fe2598bd10f1f1e3c367515b8d6a03d436651579db608fc755514d84923a8a898c2591d7944769bf81cca23711f424a4fdb846a0a426d1d3131fb609741238da2a20f441c01980371ce1441e72680351e3d439e2d880330399407e2d381cc8f9b0b6c3e64ee9a03e15c477450e385fa4ad286dc50b223542fe1af92d8a16b051c06e90ad830206e2852c44b033542161b19134a0ff03d40845069a032418e396849aa0bf0f542075057803e004405d400f803a003c05d504b8b8647fa80cc51d0a32126a7f5c037104a18d41d64425884a11f27b9c64d163d395e28292609ca702c46d9c9751b4b4c5c07547cd8f0a1f349b6857b0561362628285ef0aca42d43884c9b82f604d41a981a681f3064407c4c87809e009c070807e9873169483e83ad104a1f9a5d2c5b32831285674282371d45224650a8890973f132c26b83f0973b4efc11a4b7783024f625a8c62504692d2661b8c390a912d1e2af92ba965314142b54b1f82be435c29a4b158a1a0c0c38a4af7a656145408d81c525de0c748a08195077a05c4526c547030644420dac1810369285650a8a4d049609346fb4a4d942a378c12b9332942b096412d824f1bb1224650a88911b4a0974999489184a6224250acf151b66094479249cf8dda0b9a4bac54d0ad1133644b88a102be43dc2b4856b0a4a131c230445d899a1174418474d8dfe1d7229ac46708ca13548eb452f8a6a1d1c46588cf09b642e429781a68a6b14d4296907f034d14ce4e78867142a25d2234c1a50346135c26c85330a6a11a488e874c885b219c21649e387d60eb24e5c08521a204645d3816d010641924c7c34902f61414368d06922d9067e0bd8349034501e6042819f0da201e44c781c521ba41044e5919514e22bdc597813f0dee0c6458a49cb966e214c5a8498f838a2932368c9e30ebe)) (q (ReplayFast.packedGroup 6 0x29de8cd80910072064a513c125228923ee47d904090a31ee440f837f01da0bec03788509437152c43749698abe47dca4749679932325c16d8c6890f306ec09d80dd20e11d5e39891d88c4302440ef43bb8902114a1bbc60b236d0c5689b847c828b36942b4408b817e022c3b18b21028a2b0481e8ced1635051605f8cfd011702fc3b18145017e1bcc592808b15f62c8418a8ac1030229dc50d83030a1a1be437e872f0dc213dc271896712d244e458d904110d620f438a86c50e821d5c82681b9161e0a6c05e8e52862b022c57d8a771436051405f86f3164a0c0c14d834906860ddc85890f0817f2c9c05f8879158102fe0a284f712ce25a40c080bf164206fc8388195023e044c91b40bf964e0514370808b15f60c5459283bb06961ca43a388cf21ee410486e8b1b017e2c1a1ddcb0f0a9a15a443390d7161e286c0c081450dc213dc3948747068a06e405e91d51ca50c56593808b233a2bea0a2c08b15f6286c14d808b15f64724592920114ee0c0c3108b210a0a367c5608181242a219c434886b10e6057c2fc9103103e1ee41bf834523ea2c6c2a583bb160e46ac397875d0c92051405e80eb01da02bc03781990206328c95684b709ae17a41cf8467081a11bc58941458e5e2c6c0458afb23922c949008a77060618845908d9f158206042af81b920a2139409384eb09ea051497f879d020601bc0cc8a271b5a02e418a51ab81162bec8e48b25240229dc1819415164d289e397875d0a9236b48d58a2708150eee1dd94d5024e47aa8fad21510e61ee49008a771b3e2b040c091f5237a02bc583921980f603ba90ac6211642410486e8b1b237a2c1a900cd9f08322b028efc1bb126547262608b1b23be21cc40f91c8a3bf18848208b20a393286c0458afb0ebe47228eaca1b01160a6c57d51c9964e47061a5891e9b3f18845908879164e1d7c5928ced1636022c57d898f207a29da676c08b14362bec57bcaa5208121e6310808b0e8621e43c048c5840e0a4243cc621164213049b98b1a8c43022c57d86210db22c943b18b2706964f24468881f123e286a425c12b06062312310c763164e15840458afb0c42151c0c0874115821dc459293c901ee233c58790b9240629dc0e389cb089a4e32310c763164e022c57d834b0c4229dc42581bf14362b040bd812b05360d0c3eb484ba3a62c6c3108a770a02022c57d896712d2065c0ca87710082044c59293c90606233c86b90b924062b0491b9071024e434a310c1c721a110a631084288fa7440ca4e477f8ace5294439408b9436022c3bc8b20811721e4593884b068a1dfc560808b14ee04ac0bd920323061f4c8418b251072440c4339035161e2bdc58380bf19da2c6a57bc50700f641048e48b1a90f30d84425c77f158251b40e48b21010a1dcc592477f86be06f44b389691095022e4b3896915ee2c3c0458b210efe21e4560408ba3822c6c57b8b0f01162c1c1d085610936286c0e28eeb249602c46cf408b8232259c4b481c5063a022a8e0d48915ef259c4b491c115ee47545904af790a6156457b51d5a382046c9e28ac110a62c1c4b389690a0615ac4338e51164e157457b51c1963633c45608779164241044338e510eca2c9a3bfcb210efe03dc59251b78a3a10428d6c1db03ae0bba4f1c5a513c546360dd90708be707ac9a285f28e971b943a54d4f9f120fac6a7516187d63cb268bc02d1a2d454e74e8eb3047e3a0288ac08501ed213e2ad884ea2230da406e875d0a86151c23e84f50371023e0478850a1db4ee44c850e9a2c2159a851d08b0c3a428c11a4171838a05c2864c2ff2191436680a90170cee4042219c4330cee0fb284ec29b120d411e59d8acb1f7b03dc5ac4fb980ca0a3a7d0c9ff01ee288a6c0c11924b929566cc80e11a51294e2ae87511b5a289c2a44a519f723ef433b8fba949f15746c0493b830224f449d9064949b028c0c080de948f16c48234a3d82724442513d06b08d610a250bca1725a646dc7ad4a179e223c9411e8f0482e304fc18e910b2232138c84e408b8a3e05b40b8819b032a022c2788a4c940f046488c8215059927ce00682b8916f0f2c0629296916700a42d183eb09660ebca7385f68263057c86b88c309aa1d12053c131149e029c3bc8a2681f3047c1af80f88263029c51381310eca2952425c181032a4c341f9c11f01f104c609883f28de30d7c0de838e826304c409f80a7144e0c2c0e28119223249241ad909c826327cc053921d144d029e45b88b3014e1bc452a40a7a42a029c39788b7142e3e844598a4f0a0a159c434886b106620f48818e690f36281c36283690eba19c45238131030244d451e874113e6105c315915321c5029e39788b7142e3e844598a4f09c613dc27484f30de6294c282856710d620f43cd86c51cd2281c1b48755026206043a0884b241e029c30d80dd085122de45b8a5121d21d8452a48b7a1b2219c87688b714a943b687691150692485c50350eda1da294c18193e113e54456a4b90d8a1db43a43af8a54a1d3436443388b786963e844598e51116e281a86ccfa1116615a45274fa19166293c2a68fa0a16b51f41be50558992497a459c8b3140e15840988a3d01ee1dc45294fa1826228f2519c4811f4d22ce7d088b314653e863b88a530eea29440df917127a628f4523876314aa4f2432688cd1b1312f4a5a48b38ee2) (q (ReplayFast.packedGroup 6 0x48bc8a84d0f81c6343a695cd271a560cbc6964413839e175420951578c9a23ea8a9c5ef22bd142e097850a8f8f0d3c09790db279a1f1a40dc81b0d01142e03d850b05fa1f4e3e9815ca2870a841a78531228545361809414a27f104420683b51a49449e1e5864d25fa4742892c549088243323abc6d30ead1d2e3728303224a1d2a85ec1471169145608d911f0a2a06ec0c09127217944de72891688a63435c0af864d0a6144ae1a88468a1eb04ec8c644698c9a14d40628468a1d309ec13c81b4834b04ac06283510a6a0692872cd7d20f942de36486c7236142c61af81b4a0b7051c37b91da8c5304d426d442d818a18a4268842ca0a3085c16749e3805a278a0a5c0190042052ca004f3f823242da79ccf391e820cbc79f49f38dbe4234261942724de27cc1694ead80de503a754c10321c53a7ea0b935c9b3f015484380cb0f621fb2346c6170d192e5622591848b532e542d4862b173d34c62a4872f20dd2a760a98d308b53367c2d482470c562a7476a8e9f1dad3a960a9802901013a7e021844b017621c404e81948a1f0f048cc850f294e126c24984e10d2e11f2590c5cd0bea2c8443e4d47808a351c8664e9183a2026402787829ca70b6c3e14d9f8b5208f41238b950c562e7c7598215042e08046968ed91d2a34ce2e883eb005a16ac61c907d0c6a4d1a676c03522fd17c644185f08f1720a43c586ca97a300d45e845a9972a39fc2d48d27042a367a2d4cd331d422e5473f8ced07be16a475682cb0582390c7518e9f0052054c12980f51d3a0804748805120a134ce5ca8e7f0426367a2d4cb951cfe16a474882011b3d16a62d48b951cfe33b41ef80511ca6390c014815301021e9c42e8ea304a63a7410b8ea90e1a34ca3e6c0f50f99394e2d48b951cfe33b41ef82bf1d463a7c12982db1d3a085c754870d0ba22c948c04ced972a39fc3158ced1ca63a92453c785114d394e3598ea708962a72676cd9f172a39fc10b8ea904023a442e88ced1a4e01441098ea1005a0fac7298ead05960b047218e9f02a603d4828c0810f9a1e7a729c3eb0b421c3445985f71c8621fc15f886326fa3a7a676cced1b3f3a741298ea299db2e5410a8e7e95eb1ffc01a84b315e930ce98781ea9853174402a9348908b0ff442280908be7174402a85f2974b20b43d38080953b2a746cd8d97048e36825cfce7f1d1a091c7424a478b620fac52387df0fc61e2c42e86cb0af617da5ccd157172b0964a5d4b878d3a357a5b2cba510fd2d5e2e885f2960f2c6c5838a15042a349c1228d2c960f2c1c58d4b278ba24db258dcb1b1cfe095c7514b1b848a09047424b0f8bee4b840404b07815e2c1c5878ead0596066a587cb07015e2c3c75082c503352c3e50a8b1b160e22c475282171d5216941f580af0e1a066c15f82011d3e2c9c7484b07953a2c6c45882450e7e3b541228a15042e4e945878edf1db20afc16282010b5e0fac7618b071d2a2c9e16d85d126da2c969a285f696431e1483e4b1b96261cfc54e4b138246509a588cef507d63bb2587c2c5042e2c1c587870d1d5a091476f4b0f9d52091476c4b079d4209147644a9d953a3aac1228eda953b09748a64a15942a2a7456f825115f708ec7514adf9b3608e46cb4a9d942a3a746cc82451d65285654e8adf22a608e450a4af595ea043a56fca9d1d3a39fc1258ea29583191c3998dac953b2a7402180bb136a309c6148a44953b010c05d89b5153a08e46168c2b14892a766188c33148b1cec6d649b590aa26d475582391db526d6129823d1d45215674e8ebd048e3aca2e1c4b3006a456a2abc5c315be291414d84cf10aa203454e44cf936a2e544d98b97148a0a6c2e18adf0aae2b040628b8727a62d942f7834902f60d0c406891f0fae2a7440c84cf09ae136428d88089583291414d85c328162b7a4dac9b30e0a0db489f49b3948a0a6c2e18adf0eea2e54282834902f6502c48f933b017a20745c390f70cc6437482d8b649363020c6c04855810a071c5ca471580f60c0c2f7837f103220e48818b9f21b5170e20c8a9d148a14341b68715037e2e542e1856a8e2b47dc5888419153a29140c0850d06060d1c0ca810321c6440c40c93ce8b8721ac88185c30206048c42a8b8e8b8726cc588886b220620e441e886721062cfc18189b10e2a2e3c2e18b6500f6436c8e58378936721cc40f8b3f068e247a4d8c9b3167d1c56382871490ab2cfc286870510aa438c56f8b110e2b0c3438a45c3824621ac41e886721062cfc895909b0d8a170c8248b1516221b8426a89b1136743c456f49b18a221294433815f136e26cc2af8181028e0d8c5ab917503722e1c05e8463082a479238acb3f17321c545608b108e2b2e6459f904110d6440c43485f90a960c0c28289b7136226cc4da81430e2a040c08f8ca321d24ab425b8129025a17a41cf802d07d6278c5b288230f060d8c049802305be138ca33471590e6207c435883d17322cfc18187150dc2051c8ed4715828e050c0c087150d8a0b54522819915f60d1448f4afb808626dc4d99238958341044359103107a12b452281810a0a1e6c09791050d72128c87186c516ca17a4037810305aa0664a1b88b103c20d1405d92e9013606e24e5c6f721c9211687a83c08fa3071c4e545358fb223443ea8849018a193429a44d391921f4439484d32189121e42287d1090d) (ReplayFast.packedGroup 6 0x69e9a6893c80b3001c4c5808f131a2644394864d23a2233c87b80591652260a02cc98b000e023c4c689910c9a1ca48e888cb1072233442484bd026225cc46790b90622135c02c817b06ae03140d34059800e023c4c689910c9a1ca48e888cb1072233442484bd026225cc0088019127a24ec0df8b4723ee45c44aa805912ed0c46461846712ee03148b881bf127904c628485ef0796457a02cc3550dca235c1cc8391280e4f8c05e81b10e7204ec9ca891b00b225ea082c08f000e1d843ba898d13221b9439483990b2a007c4c18505046a04c44b983cb020a14942a591fd12f6192499582a712364414a128955127a0d8c97641318a0a1b943948399073a4dac53a891b12ee40d42a6888510ce4a9c4aa8131068a07bc32482a7051d041639492a70aca0d141aa886712aa435c15381ef22c61d1205fc3990736145c2478406811f1d7c3b98769011e02fc48d8507020a001c3b886eb0732004400c86d70db225ec2a590410e56219c49e90d722ba2554188865b0a3a02444b9807b1382461a3b4c0bf0ee21dcc4c146eb8ee626420dac17b28a904160da8105059b1d9448a41b5820a02fc3754105817e23c43be8105059a23941af81bd036a02f400389070c9a23ec368c4c1014d0b363b88900820b0b343b8810512010c9e0bd85070da10b3604788e083834dd46d1408f83820c9c0108599011e0b5c15c8595003e163c00c87690efa19cc418813b01be446408c82cd140e165400f82051fb520c60e081c511f913160bd82d7232a25e2243c90713aa33ac4a641c1811e1dc405f80070732260c47881c1127a04ec87687290dda0d54995897b09f64c9a083c10722b907064c1835319d5023e2908771017e001c253839b003e0064047898311e2255409f8a4f2212196c8769385127a037c3948c03090e01e44bb408f8ee2023c1ad8345000e0044010801f0032259446a88e8811f1df40038771098a2594474832700221654010801f0b1e006404589b9126e1da40e0813b12de19cc047864d09323bca262c327027e272a243c54d082e154c0bd80c5090e488c2628830937333ac1ab876912dd25160088021003e00644748ceb126d2356675835f126d1bae3af8990817f1dc437580bf124e251446a8b770ebe4eb24a2c6eb017e477c3b8892691ab001c3758949017e245c3bd894d0032007c00880210ab2442449b834706da16542c7876312a219cc1b5864d1dd11bae00386eb0732235436b89472082219c86b876f129a24943af8950924b0d2c4dd48d58692001c46a895d128a4ee409390c52106219c492904107324cac053495d86922c5a4a2c17b069215841cc86d716ee25e246ac0bf0dd6245c1a48b170ebe24d2375c75f017e001c1cc86d723be24d4491834b2082219c86b89bb0ede24ba05fc95d069626e400383990dae02fc4a387711292410443390d713761dbc4a640bf92ba02fc468887322ba0e6436b8771274e15ac3b889ce817f207c4ae834b017e25143758749923e23d2375c00720b60d2c39483990dae1dc49d3856b10ce435c3a386eb0e92193c32889bb22ba21ac41c83cb0e0a0e4446a8b710c960fbc2d291b296e301ec474494592ba02fc1cc86d7000e1dc49d38553128a266c24e83cb137a273e82d896493831dbc24c49bd825e49a48ae40bf903e0e6436b8771274e0d2c28e865b017e259417e8b70817f0d2c003875f0ede18b48ae89bb017d25764dc875f12a225743b889d9208221cc40f89bd123e24524dec34720b625ba4dcc0070ebe0d2487890830fb2219c46884c10ee226e44dd89d9208227424ddc7290c9a1d224dcd0f12106219c2608771274e15ac3b789d492f327644e892e712dd25761cc86d713a125161cc86d7138924ce0bd92e692430e641ce84508a330d0c87040078a322704003875f1379001e28c89c1139e24cc4908007117a25e228cc933124214644a2812b12ba460c4de495d8ee226e228cc9b90a321dc44de4519926624840038979137226ec4ae82fd025e146428681bf0302434a4ddd10f137114664dc800712f2435c72889450e520d2c9e4915d0e8e26f44ae86e10a3219624dcc00712f226ec8a889c122ea26e42a5886f137a4a1c4a2904110ce435c8ae895d20b70c4482d5175800e25e48a889c106961ca4499892107321b5c4de916986860bc28a8d34d0ebe26f44dd894512662484003898f12f1273e9a689449267273c4ae8933128a45448ca89c0939f273c85d89ba926745444e789bb0a3615640e1813b280224cc4ae86f712d124ce8a889cf1376070c28d813b0ab20b5c499948ea2a3273c3b189ba939f001c4bc8399265626e44e789c10aba4d343978945115e05e41a492e727c225724e7c399265626e42a58419139d2dde60c9108800f001c3bc89ba800f45444ae8773137a1d944e09293110a25142a589b9000e2dda8a8d15112421dcc4de835d128a04ac8c18765138145463bc89bb207a1d944dc89c10a960d744e7d28712891f165cc8b9e8cb71bdc32cc55f028e5002003c007037a251232bc53f0a7213e2325c50322a118c66d285668af3195c2bc86588c2b1bdc37f87808bd7168c1f58bd08677184c32d4059a386232c41e84ff093a201446688c90e521554097830120921ae44e782e309b61b2436385eb00b207ac3f387ed10b218c43e2841b0c96185419d8718a2bf)))) (q (q (ReplayFast.packedGroup 6 0x435c49289e526d225ac0948155a69a253a094c347126503b6047800700b2031c076893123f61d8c48689db13ca068c895894e81db01640478775121a001c4ed82a10ec627941a581a50a62253c40a81bf06fe47dc17e896a818f01640478007025203b40aa81a7018e275c4d08503272624c42b588672106435c8788925129e4d344f240c782aa4e4c02c812901da05540638224824f252407b89aa818f14142b5808f034e219c435908321ae20f49e480c7123a24d415e812709b2444c17d82ff116a246215ed0c5269a245a063c30321e2031c1768940834f267c4ed89d50a124e4c497919d0ad6277c433908321e24d344a6415581da04a415e849100b2069c4df808f291a001c2a9839902aa267c4ea89c7135a0f2c24e90410a9648f41d085fb10ce21ac81387070e1a20e442b8fed07de053c18f892e82ab03b409482bd092201640d389bf011e523400387810e5e0cf432483ed133605549a6894087db0e642f7902707da101c98283a110d620f4a4c83f112bd101e0088021003e006499c9041293221ac4ad883d07e31ba417f9112867b023c24889bf291a001c1cc833d0bde409c81787590eaa40741a4834707da0fc44a1895b0cb24f8429143f1a60a489491f43eda1de271219ec99b132a264c8208d8910d90af609480ed011e1e04003805901da04a40d389bf057a4d344e28947069205ec99d80a6857b016409480ed034e001c15e899b067a05544a0433da082219c86b93c905db4d344d242bd81da04a404782250a960bb415e4311a69a277a176d34d0f010af602c812901da069c0038225137e159c439881f07320e7424c84510c560af41a48b23090d0af64a6833d11c90896076808f0252523498e8781269a15743978949115e001c00c8901149a12640628e3e834f023c00389d713b62724820886710e6435c40f8925034e2792108d04110d620e443488330a96140c1e58417074210cca4341a7a69a22244a74131893239b2076c12900b21d8c07681a7026206fc0478007134227941e589250c9a232c46691031092119c05e907123ee24340d1812712d624c417e90da8263069c0df808f000e47dc0d1821106964f2432688cb119a20e442484bd044a2384098891c844b1934181874b12b2450c47a4211934a24544b7893505420d1c38a41a3837e068a0d3c08f133e276c4ef86e50a12001c1e581bf23ee241c04582ff0f8e24bc0d1c51b034503b63b1812900b2023c00380ed129a276c4ef93c9119e42e44e1890681db1d8c02c808f000e03b44d089e5129e0f2c492864d119a212423380c5121903b63b18059000e03b44a089512792193446588cd1072212425e813111c903b602c85950252163c3b18673011e523400381a70a1217bc108830301da520c48a42118bde001c00f801901be084449a8e4111c108462f781c71dee385c32680c51229069e4d293c9119a233c42490b9044a23d2076d0f10faa1ed4095817b069201ec06288b7281e4734076867b13b504a63ba8128834704ec4b4412980b2023c00381291342266c0aa8941269a26941a593c911a2207c3a441558a0a0d240bd933b11e904a60948155000e10ac02c808f0926140c982886702be4eec86b81a3017a24340d3934d13ca45748be896a835b051c85641a38a064c1443390d72792068c3b089148347140c982886721ae4f240af923f0c9221ac41c841708560f2c1cc94630ec225441538b470e761ab42f4864b07da01ec657932b126905560948059011e05544d7919d0ec226ca0aac059254a48ac3218761183205543b092a50b2a007c11a80190d261aac39c8b4701be0a4c661829082ab165400f823500b2023c1cc801100321d042a386930d561a940aa8191024604640488523034634ac2d48b1083471664253802107360ae415e82ed1d6905562ca801f046a023c1cc8599004206542618155057207bc00f8019051e0a441b180de82ab0b4c168831f061a080c29181cb051e06b4a47412d8246130a094c211011e275c0038059120204a40aa881521ae4f240964155800e240404789d702aa0c444a4834902f6068c9e787d905fe23444b293c927c22762188c9d707e20d2c842896505fe4f3a0aac0bd018a43d44a4412993ae23641c8892700f6055440a88190252435c88180bd2792128c4ec931f12c905564eb892706064f3c1a5812d8ec22762094c07b060614241e588151032057c41e88392206118c1f790db02aa1074096812906f21ffc01a929e8423023c4eb8007079601641cc842b1202124c108831100f60fac493840701ca0a9c7df4407800e105c04789d70732007c00c84631c7a212406f88cd27920fc667e89d88623001c04789d70856124c48080110032188420b83cb07e2518c188894887e314241cc884710720fbc1d0932b13890c4609d84170796118c05e918c8423240420b850907960c4420383f1106e057c86b923f08c6518c9e48649017a25244ec82a706d2077c1088294880f2404037807b124e03dc4a481bb1b010c464808399204e0e844e2831100f64cac49343118732409c1d089c5002200646bc932b0121069e4eb894f13420d2421641058a224ef202cc8f1020a01643b18105130601640038399062225ec995891b206e219c84181a68623260c820886721060c4448d81a7836a069a188d3e119fa255449e80c51935) (q (ReplayFast.packedGroup 6 0x13164ba90dd16c112fe355849a897712942a444718ab6139c2388548892341dc2ab448fa296126a243c1ed0d5e222a234c7810e3a1d0222ed3f71bb910ce1f58d7a875f0fac1d7441b86a21c42203c02d18710fc62d98fea82b314340ac43ef8b5e170a1f6c0830bad007600f801c863b0c7479f43cd80de345a1c8c5af17a10cf605594ac866745bc0034331825e50da188c30d0f2907fe8d681fe85db06349f3422fa7f608ba00ec01d24f10b960919452859b4ca4820413385421f5c1be84cb02650af61508b7906fe14a4926881c844b054c04041b38abe152427581b2836b13ac2a441afa65a06bc33c867b1de906be75e86771d75068e22a8499076a115a0b8c671222104ee1b4867101ba44443a7920e81db211c4659126818f43e416584be817f1474207408f8116277c86a898a80b3219c86e4007811e01640638007129e068c4eb80ed017e24c2076c76513ca40dc43390d722ba0d744b54007811e031c09d89db000e03b44f2835708d22432063c007035e031c0b880591652219c72881b50eca24d20dacb2910ce394484181b5059906be0d180c702e2249c095805923061d944ec41a38ef201620b8c0c700b2001c0d1835b02e1068e3b280210b320ae40e283992656067418e8779140e0e3c1a284c5128a2592063c13b018d05567bc8f6104963c2209dc77700b1031e02c8779018e055409d891682ab031c4a68059011e07147ec8941291a12642f78eee8277001c0638949129a03b44a887290c9a47444678105a1ee40da076c76500b1031e9a6805906360d74047855f018e523c0de80ed035e51aa076c1bd2161031e02c81bd260d02fe6788059820a02fc07680c700b2001c09d815503460674062819f0fb223449e482bd044a1eec4ec42bd818a067c3ec88d127920e641cd8517057a071c172892f281e01bc173c57108150b96062819f0fb223449e482a1101a1d8c49a42bda2e203dc3b184ce8347055409d80bf01da031c02c81a30a2e0af48fb894d05421d8c4a894150606442c48b42bd8346055405f80ed00b206fc0e3894d122e0a84181941505c9068e0aa813b020a02fc076805913aa252415091f70376249c18194150579055609d810501da031c02c81551202443c472415587320e6c07b89010a2e23dc8b8848b038e102c75688e08277041405f80ed00b2001c09d8155120223a48ca876312290556062819f0fb223449e4899713aa1d8c4ef413b820a02fc07680c700b2023c0088021003e00640d1808b126e259428b813b11d224641508303282a05520d1c105017e03b40638059011e0bfc0d1894d13aa060428b81bf027624bc286812f21a6435c9e482e68347023c02c80c701da02fc08281a3068e0bfc00391430252206488182ed057a145c0df813b168e4d3449a93830a1a3aa2176c94905cb1d8c4a841a3920e23940d1881521ae4f249a68914857b4d344ec41a3868e2c8a094c2a106fd041605f80ed018e016404780070022008400f80190a0a068c082851f027615ac4338873103e04a415e894d126e23940d2c2a105fe0dfa094d0830692488426888e8820b14142b5886721060414878922112310416282856b10e6207c8ce83df020a04a41818155068e0dfc15081a482ab0044010801f00320c42082c3df10ce435c9e48155020a0bb20aac86721ae4f241c880110042007c00c815505ca0c4649b934d12dd0b96181854b093a21ac8818867100214142a986e9068e04bc25190e310ae438417282e3079e462c20e88a885db251c9a689d0857b0044010801f00320d141a39135126d068e05f80ed018e016400382bd0a3e4da4282856b233a21cc4ef89150542068c4878950857b03b402c8007233a0af40aa890f11c10af6076850500b215ac4339083233a0c0c87880bf057a0b9e188894c857b03b428280590ad621cc40f82e7057a2392173c0ed0a0a01642b58873103e4d3448a82bd8542069e1a18380825346740aa40bf818e4dac003805901da02fc09488e1233a243c0aa4129800e016406380ed034e02fc09481470606141433a83df0aa60e641c8839d0ec229d45a3919d0e4a236c4d984170a9a4c14433886910d6057c41e910306c642b405e846508c6135c26a83cd079e11746518d7f0e2e2c540be817f0052168c8d2412980b203b445e80bf00b203b48ce876112a102fe07680590252031c05f892706061d84a5789d8844b0164493890101da0c0c003801f003225240e580df018a0c3470741a781da031c02c8007034e4dac112413b8abe04ec89a8369291d089605f8965124e12ec2a98399073a29d44d58417025e0d1c37480f712924d345a389d90e4a4f2489988c9119620148de82e3138a0cc438c41a781da031c02c80070022008400f80190a0a04a40d389190ad64674433896f210643c49a68936834f19d41ef81a5868e0bfc37485050aa60e442b5919d10ce21ac4399083100220f4881881f24421e6c38b837b0b46055409784a321c60b9417382e300521744199833122b642dc24e854b0836204a0aac917269a24d2094d36b018d03b6047805901da275c063810513924104439881f025227941a5891f121904a6047805901da275c00380c7025224c408289c92082219c84190f102a904a608289c90a3e04a49b589da8347060409d9135037606c41a280bd10a104a64eb904110ce) (ReplayFast.packedGroup 6 0x29c2628b8f057a2b6c67e8a990ed62e243af8761171a2e2c1818b290ef70a8444e476b933e131615e8adb06961ca43bd8b850ed62c344b48b89233a2e3426281bb1532141c2b588670ede14c45c544c58e521dac2628b0c8ef71ca415e8adb0ed62284586476b857a2b6c86481a1171a477c54c44c5857a47dc56d42bd8ed62e2415e8b8f06a213145c5834302f604cc05344c58ef62c343b58b89057a2e3c3b78b8d12de021454c910b0a3e394443384c48ef71dac5c482bd171e210c4339293171a05dc54c90dd16c20ca482286d921310af63b58b89057a2a644c78992857b029c15e93e116191dae4be8b8b0ed61dec5c6476b92fa2e2c4c0876b171d25f63b88b8d132e25f454c49978ee22e344c08b8f132e42ec586499f8ec62e3a4cbc0a7057b1d8c5c482bd13271d7c5c642bd869a0bfc15e8761171526069f48a99014e42ec586829b05fe3fba4bec0a712f30a84406496f931e1dd45c44969814e443c56d829b12d125ae3b88b8c92d31dc45c6884b21762a624afd0d505fa45aa498c52b23f924be6c88e770492396a0d8c147036105560aa8931047e24ba498c9311e41256e02885d125c525366a9823f1a91251617093589287138427185e69277363c68981531bad24de7d58ddd048a3d7a499c65d051d24c60aa82391e2524be7bc82371f592496492892f047e092c74e492f9d0208e473f49259d0a3a8c11b8eb2923b0e6c1ce8475000d245e50b8917123a08e41298f0c923b3c541238f00922f285c969825927b5243e48789171bae094c6f6491784ba09447d2490f9f3a37ac12a8fe4920f51c455f835515d523ee01b88f58b6644721e0c2e10781197633180070cb9154e2a9898091d34b2c4748dfb04763e02474c2510472374a46dc8db193e2fa41228c7a91b7236c641825117c9236e11d823917e1062691b818891b316a475548d796a2152246ac29901ca2042466c6710931231e6d290369187225c34048b7827a231a192c325262205b2198d1030662040c0ac447388e606e245ac14706c648e2457c1ab1c2a039475c48ad842a112445647e580fa1f949b845658aca1e82456c789042e1042454c241048a313a453c581272d222e013897c9113144c1e248518a2613e2424d155258a13ec2808ab0908f150c99b48399aca352c19a8d5a906f4c647e848318e520d2c1bd90cb20aa2072409ccff0cf2340a3e3c055282d1eee16d808a8f2b094463547698c3a357a3aac25519bd1d3e0ec84a9094e18742e0859c8e97202c3f547158b9a168c38688ac878317543e14225844a1c543a742259902089463c875518261d3c1e08c45094a0bcc644874b05760b1c63e83ef19291d2e39f8c81044a31e463f83750e9e12941798c890e96304c27584dd192a1da425985af15061eec0b9474b98260f04622822518f2129427584dd063631fc3a582c1192a1da43ca8c89096616bc3dd81730eee2aa414f80a68f771d3c1e08c4503aa196c10e8205180e323c633870d26b2229c36747958e9e32041128c79094a0bcc3aa476998fe1d3c29f84a50ed2322417987408ed33254640822518f21d541e08c450e9e054c5de8c8b029a113410e91c7191e0f7c3868cec8e9731f4640874b184d1d561298c908e9f089463c8c8104a22f8a3a5c32b070e32120bac4eb09ba05cc0c8817489b302bc38c42258e962ef41e08c450e9e0b2c60980290402084c10b8c6718fe323c02885d109b232241f582250f3e1e140f682db058231f226cc051078231141658c13005212943c483df0582089426c8c7c8e9f1d2c1e08c45094a139c26e8c950e9e0804109821718ce31fc64785a30e1a1d544588789082211242258c81192209745f14755991e17445de80510782311464483eb0bee21f43c281ed05b60afc63e474f878231143a7821318fd1d3e3a58bbd182600a41e08c45094a054c100821718ce323c02885d10b461c344598c890f120f7c587474b8782085462246eb8b4e17442fa464b84f206e22d8c5d90dd50f061e08c7f0e9e08246338221191e1d2c5de864b0b6200ac87281cc8e971d3c1e0821f18fd101e1f584068c97325439f864a8e93439480f464b8c96320238cc54103310f0664083c10e911bae25484a70b6a49ea1e0cc810782319c13884a909561bac0f782b88dd71bac6424711809e039403f43c18e22129438c87e10f4a0f042d985ad0b62169c6448c91192a323c179840117c62ef401780510e9601fc03e83df02a6012460943c18e220f0413b874f8e9232021e0cc8107821d261258c7887831c641e08c89006e301c88e8c9304f21c421e0c3c10e911d2e07080e7180e09dc63c43c18fc621746458045094a2e542258c8f28ae0f042e88c9507be1c342fb47198e3212942d985ad19123244179874997c6095c6404719839a00cc0178c1317c61c560c88c268e23320464284e905f613ac0f282f7095212ac15c86eb865631f232dc039094e12ac04d90c28cb3192c62f82471889192e12c823f1921188660b8153178917ee5dd81531821175e60a8153177d170e26e944e8acb1ea405a45578baa4d8ca54865489b31f343cf44d189a24d8a26bc0f50f0d13463f687b10199133e26784d109ae094c11e8dc489af373c11c8df689a3133c12a823b04a23df2267c4cf09a236fc1238dd889a309741248f5a899f378c7b282451f61))) (q (ReplayFast.packedGroup 6 0x54c6944acd959a2d72869c58325e13e867d08a2ca1971ca4a604affa1964e1c57f50cb86ae432a284c35714c906262849152828305040c450cb86aa2aea36dc6e90db51bee1a686faa18b0d8c04550c38b52517a5cbcb971ca22b7285bd0d706c61d1c37091dca16347dc04550af869642ba84ec36323b92cfe1a58b3ea10304ac3eb5077a21e2c2259fd12f27912b3656680f7167d29fe53f8a64a0eb06fc8d08572a0ab12cc597474b8e960c12813c6b5236507f60fe9026a08b113424d502f9c46090470e4fdb9fb634521d7c02d075d409e1b58292a03b190c8664fef8272489a7f6c1830a913fae8038d6907d63ff27edcd4b048234f27decdbd1bea34542038df09f4f3dec1208f229ecb08ec6f94f1583020daa4d7c39b073a26ba786c01325413c06a3c8196849b313c64e824d17dd3bde04d91e29c2b38540cd4ef39b2237c42598dfa9dd306f40cd4ee589d605ca454c22511522fba75dcf231bea09047bd4ead9e3a3dd41208dee9d572c6c6cd4ea9816e431c9194e15833206040e54c7998f23eb2642ce151a592ce66428b38962f184458b4e7f89ee53a2720ce39047a388a170c2e126e10ece1d990809c7f01ec6964e3d98223aca70bcf79264237ca70acd9b01c2384244fc05d113d383e3a18b16991f014464745138a2614743c44dd388ae210a6e7c49906b2126a6e2cd4b1ada092468a46218c4232fa23ec599073a25a423e4dbf9eda3f941218f1880d7107c0354da583221f126d1cf2704863dfa6bccd792019367e69e8d6d0486352a68bcd17201136267ba8f1d04863fda6bfc19116c135f671c8d8704b638726bdc25b1bdd343e6878f509af33c8c1218f7a9abf38741218e2290a312944284d2ba0123c8412d8df29a3b33546338ed69a2f3de41218f209a1f3bf41218f3a96732ce46ec4c2783aa309a681c47f0c1933fe0e58b6082cb05940e54cc3a34641c2657d1a30371258e4b18c669947039c6f94c7998f235a2608cc111c21326e44a82f48f5702543d54c95a13a262a649c4e918cd324617288b0991f009c03f4c8b89b22fba644cf551e9612cc72a4c85990a34540718d20990b03940738d869903018c06f4c7f99ce334c2598c169823039469641fb83f6304263ece85049e3b6a63dc5cd0baa3d3a23ec39b08f9304e1f58c1298f3039471a4c67831a1522622c15320fd1eae01380e10f55306660c935c987300dc88e40018ba217d443e887f0f0a20940f58001075930a6a7393668f574d8c3d580b4984f171432e4565804e02542b28c8698331f9c43086368bd7439c33585ea8d171a2c9094c13805a169438892e126cd03ce07981089823050c0114655a6e252a432a43f187e21f9a603c0452889300e33b936497d346f44584be5842e10325f1c0a508752f462df91fe977b0b749b04bbb85ba46025cacd7d29712e3e01c8198971b060409d4b8b81662eca1d3c3a711a128fe07b8a3e8faf0d240bd87d695133ef459d489d82f6227253fca7f01ee2a225c4ca01141a17bc5054b85902a2c8a5bbcb7706ae0d245ad4b7795960d2c5774b578b422d5a5b8c8bf01152d963a08b51122d2d862d48eda935337ac78c82411ed9202676d89a91d090af67938df904823dfa076c6e50c9a03b41e582bc81db1b942aa85ef01da0f2c40444738abe11ca5a1c6e905fe1c5a59ccd5301c238aa58bc5d503d652a43294b118e1a3eba56dc00b15b5124617f8490961f0a6c14e8a5e961b1ba417f90748827104c3f74aeb8cba07cc148493383e624ca56dc4231cd92afe303848b250244fa54cc5b3039929563168450949f40742b88ee48cab175432a43af8b4a0eba51ec283257d0076009801c942f01145ca452f8aaa14ba503c03316c927462788a3c939f02646cf49cd8b4e30a2269c35709a5272e68e8a5501ca343a4e2cd250821270e0fb82ee938302f48c941718dfe05c24dfc46d09f126ee15089aa83eb0e6c1ce847c829305240fa82f4937319c4550495f869e257a4d9d2dd244a15a24d7c477000d26b61418ff693570d4489b49a984b6366a4d3c4250929268682d808a91870d2c59141a185fa0682298c64d0a62230a4cfc481232d26668808722932f03747d3499385fa2664871498f868e42d24c0c5bf081906de1b481b70282001c0c441b786d205c406e84f7036d25f6397875c92df0da43ae496b86d20a524b4c671000e43aa498d3e1011522761a681350fad1f2617e87c921c522661a7850a8fab226434040e98faa1ed40744843a87a125a320c3870c811dae7288ae08923141424844cb9ca2219c2b584cb099244b2379c9d1139a008a320c38d1f51051614f81448c5b18ec320447d88fa001a296c48d16851316379875c83870e2c75941a1869e141c1bd876b034103e607c84c48217141c31690d481f3042c56d81bd02162b6c0c089a9134e481407c81968217042c0e2810b10862c342968b8f03862e249d18b8d0a0a394482948438a5a46545c7410b8a5a2e3c1ab81c317122a64085877317191dae293947c8a5b1d94262cb3906861312248c56b21be04a215ec52d1261070e4b581c30eea2e2a0e1c0a70ec62e3c0e18a990ef22ce44b482a1229a2c320e1c763171e1de459c82bd12d22b6c58681c3069e1dc43ba8b8d17160bfc05382a10ed64f4c5b085090bde12423b5cb8b014e0bfc8a18b84898b) (q (ReplayFast.packedGroup 6 0xd2c468881f123e2392008c14b08fa07d40298011129e24f44a3895114362522008c14b03ea0044010801f0032049c4ec89910de62bdc48a41278296049c4bd93731305049e0fa80070732049c954889912ba2404189c3431375049e23e812715ba4a1a0a5c47d03ea014c003855b073200442cc8021003e163c2c3801926f2165495483130666248423f860d073607140a5439b8032008400f801126f20a944da438d922e0e343e2431387360c4a1cec30b05710e6e003839d0032008400f801126f216541cd844d257a156c253883b28d90c4e23e81f50032008400f801126f216541cc80072552014c2ad839d0b32163c2c383bb08a611fc30691410297024429183130e06052a2cac0110b2a007c2c380bb123a1ddc323491d854a133a48cc70d148d226602989db13aa46744ef447d968e07d402980110042007c00c937908fa02ec2cd9291037a1e0439d84cf0d561a5448e459b830206fc0cb447d968e11f439d833288fb001c0c090bf0732001c95480530f0207d63b28763269a1cbc3b080530b3632540fa889908fa503405e8919129e24f44a389390a0a152c1a1898e92333254a05891883eb166c4c1894903ea502a44cc7610eca325400c8021003e00449bc934d0e5e001c2ad84a7073a15241cc8923127a251c44c834318ce062c7fd89278e7e133a491c7610eca325400c8021003e00449bc872f12322264003855b094e0e742a480530732319c0c58085099e272439f83431ff5226650a8e9d10aa3acc1228d99089a226248ccc950032008400f801126f2014c4c6898b0a0a021470685a912aa4564981412780a6049c4eb41f5817a11f2029c76f00a5023e04784b3153a3b32047cd371da1014e00385950736161c047864703ea113402989af04f61dcc64a8899800e156c1ce84a71d7220ee39d8c6683eb16542c3808f0c8e0eec1ce839908a6001c23f875f0b2a161c32384c10ee63254884883b113207d405388e1122a152c280834b11e30d0c85a41f583ea248c49a854b258223c20fad3a703ea277c4e3854b11e30d2c1a1877e91330d0c44c41f58c56001c253839b0ad6219c439886d21061ee425e86810c9207d494d873b017a0ee4a6a8179128226941a5916c9077001c4bd89831322152c943893d020e22844aa408f8ee2023c41d917f203200448aa83990042007c00c849b0c161cb410a9379099d023e2608773192a442400380af20ae0ccc490847f0ebe023c1a188f0811f001c82b892108fe0ccc0578c95011e23c6478891b130625cc8979036811f004400c800720ae248423f80910666008400f9379015e32542ad8399073a129c5b081cb0322319c3928739011e354c7fd80a7132a01ec491408f9132325400383990736228494d82791232023c0538915069639ba48cc399124624641a38e6e811f4e9c2b5886710e6435c40f87b9011e52ac90c82fd12b122660088019012232540038927120227644cd88991c7e25948bcc8a1039542fe0de90bea213001c2ad91090b3200848bc517f935e2474142827b099d45560e0915511210eee0038399073a0eea64acc95053e0a74478517d838e1b9a8bcc2b90646046436c82d08cc7198c48e51758a8a122c229516f8ef640da0d2c347034945ae825819a9a63119420a8d30a2c701040db40599ca201628afc30d028e0d8c91c81ef03c2456e01d822a8c0b0c84302927ea19713d417a505386ae432c8e14b1f8a0e2c7c82950a5a11242949e55131902a20740af90f726953aae129823d1ef63e043868f6c9d4315c425f4e1f848e386a6c5cd8b1b06097470f4d8b84b2095c6c54d959b2a096412b8da09b2b365412e8e8c9b1b08e46c684b31b91349e12882451cb212cc7af43899d42390c0a98d2683870e241c581c31d033a0412591309d033a041298e8c918f0a7c4634c7d848a3d720e1cc7d03852c6e58d93151d554556137826d03e9452e8a58ab4a2a728344fe8885141d45468d681fb29bd048609090cea29f021ca234adb89322b6a896c6e910d64a5489646f58a3a1bd256ec54d0a9603e251fc0b315b905be51f8a088243046c090816ea29b048c0cd416f82de419225cc5010971452e0598a9aa28709547d65137a812159a23ec58708f91b2606d9136807700f401d82d487530ea436484b4823b0474a37513787b60fb2899c1db229d05061af81408deb1bd48bc4e578bde395a4ccc6d906421cc439993230c02078c4cc512fa62e48620e1c389038544b6435883d060249c435c456581c21592422c03f10891b6e18086da9fdb12ac7f64c038b42300a895d35505d12f462278bd0a24f129c8f34ac1816e2b024d9c54d136522b645688b0a227037400392368a4f0d4429349938a0e264a888c8a11449254e341808a88370d4420d44a3a5fe254c25150b7828e42da885c65d0d5942760a386e1213943e608f90f88a530c0c857452786fa106e40a841b2106435c294852726ed44162598eb6a1f302e40c9470786ce44d21bdc34705fe0dea318c54d016218c20a7c14f0e0e136a0d6c3670359206e40d8380988b00a462246eba68a1baa425c29d10952bfe9688afea1df051c84e433f8e520cfa876c0bb219a026c2759070a1d74e3c14950e58cde4be253bc18121ca006453b50e5830229dc7868009002e016c66150e3a7c2284286fd10f142126f62aa89bca1b7) (ReplayFast.packedGroup 6 0x2abc2aa87730c52022c55a8141252629aa314c77306ba0e9c53545558ee62abc2b0836d229505064958140874f01641d38a8726e62aba1d3c9f7156a173c1a883a680b31d0c20d8aa900b2474c28540598e86106c2aa8a6b0246423402c8a928aab15843a1835d0a5f13043c0441b8042106a25bc773083712dc285841b16b6106456592870a9615347288b4d1676219c42990dd166512de20d8b5b130e15843b887d10a362bb40e380f716b2067469386e515122d348be848b09fe2d1459980c507962ddc29781352176022a20dc41b038e1dc44a5819d2176022c1b5919517720c7c855441b86861e044a5850b033a2ddc53884b708360df414d84fda6e6029a25bca71175e13ec2a5877f14bd0eae59d80b316b1056e851829681ef142c3b88aaf0a1628ac4818a5f14ba15543728ae72792232c0ad851b1a4e2bb405380f7093a13fc52091710dce42ec51b8a4901160f2c314415b9456297c9e488cb107a1b944fb905d162a168c5158a5f2792233c85c89f721e2282c0fa8103060614344658805220623242fc834b23a6029c5a98a410a9e13f425b83ab221e022c36d812f12b6056a5a9ca2b14be4f2446790b913ee43c450581f502264a440208903016e1baa573c50b037e071c50593e913ed2abe3bc850a93a70fcc902450b93a62e44285836d0ee62e2a4e9c50b155e274c0e291192282020c4c84aaf8a16274c5578141830206f487c8140955f2abc2858ae702561dcc3b2942d1765295e5ce828e8dd7444c4c6450b96a6142c3758ae7195e2abc9f08a57003e2ed2657cb530dd62b9c0958cae8dd7142c30a90ee8a17022c5a983431a6e2abc17e83471a562b9c52b829b0a164f3c40a90d722ba2ed41b48fdd1f52088410f820904263fd46b28f491e3a1bac83e4d3795da34ae045813516a632be52b87d785360d0c3eb4aed88322bb24c8c0b913212bb65768acb004307140104aed929633f4505894b207a2b8c3b18ae7208221cc40f891f068e24c20d3c29b034d252e4a5841915dd254e08b81112225252e1b68743195e252c3c0841915ce04645388ae30a9613ec85489529297252c08c81f492971f44657894b1a4e2b8c08c938d2176434404587712706457457688cb05fe13fc41e92850d8a1d0422682ec9a4f447c995811b0242066c852904a995f32bc439881f0e8606ec505836d16ee247a688c601198725dc3914caf8e860db40e381bb15ce1e048208a7115c526ae1a189aa9937089464d8239046e313a64dcc9d047e31225b2cb65013e245a64ac1f515fd31767a48d651fe23fd46998ff698b7103424691bb22492d1e1298e06962339641228d8e873b060c1ce406b80d62b863398fb921d501ae03580d505192afe020818f1aee433254ec7bf20fd29566cc82531b41291e5238dd504723702523c251048a3d5a513ca2704a208e46884a3f9bc209147b14a279a2609146a44a1b97522ec42658ae493cb2eb45dc937315d9277e7f2870d2019276e1238f5c93af276c4eb8fc893b708e41298f9288bb23a422e8ffb1de608ec72d84b31eed11766938d8d08b9004600889db048e44345888f9c93b73d9c7ac870d1ec527668108f85048e3fd24ebc2471ec527560598bac93a34024790824f1f5927260bd9052938f054c9cc8080936f3a0476d8e85049e3aca4d7c6230b39269637b889505ed001e003915e8243001c090499b800e454206ac00701a92666003945a81a7001c0694141800e05024cac007133126460038ea883f7001c0fd498f800e326a4c6c0071985262e0038cae9307001c52a497b800e2afa316c0070c5925de0039100864b001c19248b5800e22d24b9c007247118fe003863e885f001c2174965800e468a4b0c007144d256600393c692ab001c4e84951800e25823c6c0070f19253e003949a9293001c92843f3800e0fca4a3c007214d225600388948c3f001c30f4601800e18024a0c00723c90c4600383108c0f001c303493d800e48ca332c0070cc924e60039166926b001c8634125800e0492491c007224507fe00381fe9243001c847491d800e419235fc0070d7d246e003904c8b3b001c2ce4023800e008a48ac06504591c4e11c871280233f240088fa4921b2434799823f1f25243612c82471e1516562ca8d2a9203401c12e8e028b2b165412c825d1b5d23de11c8d3891cb08f479d48e19f923ebc12e8de09133091c7af483b95c203dc5d4480984de2242290c5210e451dee27484ef1aed1bce65291731829198e00391a3207d166678782571ba1165679882571c09163e6ca8808806700cc087458798b631742a444a7947e2bb2251c4e309e6103c224841089133d8c6e682511ef511f63bd856a87771a8c0e0439b8b8615ca1ccc1d903aa4b3a074c0c501d25152199c1bf0b36458c0fac1bf25c9052e00381d92539049e12b8f0a80a704bc18084a28043001c8688119063a06140c1832480330bbc0454007800e0e6436f812c80231c347e54007800e004400c84890cc5006600c80110ac2052c0fa8053000e00844f28991122a277c07b82a1136e203424087d11269008600c80110ac2052c02980070042263437280f7284a25dc48d84810fa1008600c8011004215840298007121a173c07b88cf11ee42e424090f10fa22382010c019003f394440a89dc8033052c23e81f500a6253c49e89512792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x396c12b8e4a9b4f24dc11d82511eed291e1958a4698fb369c63e4d3b9a7636da6dac937047237225c8cdcd172237d269dcdb9047236f2654c28b1b4e376a47bcead1b8e08fc6d5459997ce092c5ee43859ef23d947d642bd870a0af207dc0ff01f60b421c2c599048a08fc6da4383929a092c1c1430b86360c2a1c1c8f71a750c2e39f91331952229c18583830b82010c49c8387070a06542a0853b2199023e0478e471c8608e47224db19cca08e472e438587061cfc6549133114e170496b859d070a2f2c0c78db1185e323466b4db187061cfc6549133114e170449c818f25ae167430d921300860e143bc8bcb0a92186c8df8843191a33521c1cbcb07050e161c2830b854a32a439f838f1b7e0c2c2e08043242636c26dfc73f03224d0416a4ca997961a24152873f19520e1c18580431b6132a61528a14991b36cc1f38ca9047232326d9c2250472329a6d8d1bf052536be091923b0dbe464470a4da784a208e46e3438d871a0e0e39f830b854a0c2c1c692cf1936311c1c182d49b2b0f9c3238d8f8e7635da185c2a5259e0e3464d8c4706160e0e39d8abe86170e2c15292cf071a285422680b906160e0c3bb819505a6060c1ce81db27ca16342c9876500d5363604d80b72879362e05b8022909f213ca1e4d89892e345a611cc3d18460964618431d863a2ed26c2c40b044610226c1c75703fd2e3e5c78dea9afb3cac6fe82571fed2eee7f282491bd52e961f589e3005a2e923a5c2dd0e962eea6bcc2451b3935ce0cd93ed05961d021edc3db01b611da6afc1971aab061421d4d439d4e3b5c11f8e889a7f011c021819a9a7316b474a8edd223a384269bcf2f04b240b2695ce891de2096476b4a7789d6139c2558a769a4f1384272806c9a3f3a0c76782591d912bde57b8d889a07389c6af82591a05345e68b8d1f048e09647844d1f9f1e08fc7984d119a72091c6a14d039c3e389a675c5a91de9330e70282451f1d32be8178bbe977308fc6114bb593222ed2093cebb024e09145dc4c5f9e06370c12b8f6c98973e54809823f1e692f061f981f4977f36146c1823f1b0d2ee611f8db0976b24740cb490d921a35e21ddc3bb259d2ece6e18dd7047237aa5c8c2391bc12e3e6e1823f1b4d049e0938dcc9717362c6be4b538036003405d4b15870e066a57bcaf7048e08fc7954af79e0e09647c3437f807201040b64053825e0dfc586881510322074400883d220643dc17187170b46014a573c2fd2241104e0ca947f032d07b620981ec86f7160c1bd43a7a2660e9a297d1d30a5d26968d689a4959344cc66149338b2224ca119c02d0465274e4e9930c91ab075c46a480583b2201208ec31f02392ade0218ef6956b2f448de82f2955f24742a4497b8a2e25ea554c541224d07ee0eb81fa8bb7176c6b14aa583de432a550c0d713192a6e00e898e929b253469d4a93844a2a4c11c824719592a4e64e823d19bd24ce2c68581054e24ca496c92d1aa92a2614d895e950f34841238d1e94ef01b40114a6b979e422c2c18c4a949336fc5248f0304b23dc2524c23f048e3c6a520c9db189227de62f8253189d276e4ed824b04b232b24edccdf049e327232cc659044a337c1218c4e9383422c6334427884e06aa335c66b0721256e4ad8fc49373466c5c78090935f047c0898022929726bc4dc894b1a7526e612782531a7926be6ac8d43049635b24adc2591e25252e12c8d52925b092c69f492b84963cb2494c113023e052a481ce0504a6377a46ac09b00ca008a464c0511ae64dc2432c5fd10c920ee5e08bbf0a91204626e8ee4900b17644d746f78a0a1c349e093048a431bdc290442988d610a2268c05509a11dfe2ec8d030ce5177e2ec85df051d064e0c090f50376035c06881928db72b2431a8aca8c530da42aa4585907603e22aac1810abe422c26ac54909d613a451e90ac832724d40c944b58202008a213c8d5102203846ef44218842109c7dd82391f0d109e12989da88433fdc7ba823d1f510e9e26e84a91a210dee2c5842112810d8e2f3859c85173ea46f7823b1ee908ce2d283eb12b50506349829080e7430425a405980b22adc3b1850b00b22adc0398a6b0eca2a1c07e875f13ee2ad414d85050ad621cc40f838106f60bec85e808a81fb016455b876506862a1a039c059156e24ac3978073150e1d7c55a80fd0b02161436e89990ec62a6c285854d0a0a159c55289f681fb27dc02c8ab701fa1d8c28540fd81fa192402c8ab70a6626e207ec059156e01cc543872f0ec6142c4fb80fd24762bdc55440fd80b22adc03987630a1627dc543872f125603f449186470eba0d146758aa129b22a4c55290dc81fb01cc5438059156e1d7c55a850b13ee0a6c042861d0c7a186c5838a9b1b6602f4062943d154101ce02c8765156d01660398a6b232a3944045886700b20e9c82087710a1501de08f80b91c2901ce0a08a870e520d2c0398a9b00ee15344ba810710ce022c0af90d7028e1d1c26a88a106c62a844e090ac80ef142c887808b0e86142c07b8141150e0d2c8ae88d1103e4f3c17f8771156901ce3a18141150e24ac4968929084e142c07b81bf03ea166c8b883f3008202dc5498a7706860a6c4c6828304ee3d6c6a9823300e601dc8898287051603c407e8f391d3e3eca213c56102821d0c213852f1551109e4fb8141150e0d2c21390408283) (ReplayFast.packedGroup 6 0x179a056c0ad14ed0e461c882c109b10e462d883910e3110065e1870d17ad0e462d88401044a1d5465d832f07211d5612383908803010c0ea8269013e09b410a8a768723085c10984a500061e2427484eb197e334c65a8cd9042a08048218bc50c420bd463583eb05b629ba16fc393006a0ebc74888228293139c274877c80070e443aa8003094a100416385c709520b2c3ca82c10c12085c3c5880513aa052416f8cac8293094c0a447558722000c02584a511620754165875487230e4410d800300960e4425288b103aa0b143aa479589ce129426e8003115a1e2c301874e8723000c2528391095222c40ea853f0c0626623c5c4a5044a2a4c17988f687230e4415f80030096129445881d50eab150425584dd03320074225914f0045196e08c82d08baf09f4267439187220a6400184a51162196c2eb814904a62fbc2258cd48cb7000c168810309d20e4414c804b094a22c41cf81d50956139c27584dd05e6112447b82250e9e180c208914f040a008c17a87550f16424c32d82db196a09445f5478b997e09445f647558f2a2f8232dc08b053a0a7c0538a110ef2469ca28414980060a6402584a51162171c0ea84a9095613a426e8ccb19762a4c2eb8bfd0896027c0118149229e1824103880518e6204c3dd4391800614fc25284e709ba0e4445687408723000c1c883df094a32c464c8c97195a1ad417988f7044a1d3c2e5860319561c342d185f710ea1b2a1c8c53f10050b7e001862b094a22c42eb8be70896329a001c003057e0b2c16284e709ba0b7c82883908b630b2c26cc53f0e81102e2eb8bef17fa094c5f342df89d2137400182c50596102c39184e70812103c26c88f7044a0afc02382df0956078ca338205029624dc2eb85b10e9d175e2eb87551939175e128825d1959102e26c88f7044a000c16582df0a7e139c26e821d081620a43a044d989ce13742eb800305be064419c8a148007139c26e80030582136432d840f0f8e1c643c58217044a0cbc64b47c78cb61374273840f09b2085c64e465b80061f1c10a85c505be075427384e909ba087410284090d16179c3a7822511ee196c14847c789b2085464e8cad152609743c58be689b3000c16084d9118a089449d81d50cb6074411c821d040a305c6698cd9196a30246358035072603d404c87c726b124ee4628225053223da462c5410f1606622d8c68b0bcd136626c82df09ce1374207840b0b621e2c645882904a62ff2414c69b266116c626e84e70816103c26c829903aa24ec5f78a930b622adc46247118a820652001c71100061c643c58225196208e4673471189ce13742ebc21707230854207400387be1c443798c15194a0e4401a882310521e143e08c15021e043400180f5192e0aec64c85d7043a0814655935718d11c4638c878b044a1c4411c8cd28e231c641ef8a3f182e0e4401a882d0f4e33543c5804305be0f7c54991bf0b821a2c6048711052208145e24a3f8e321e2c49dc23904491e2e16f83388efb179c8c742df8a821e2c0cc878b0efa122c24681d50a7e12a425584e90086113449d821d0b76086c10382171526027c402802314ee0a0c16f875d0e820b04234920513aa28fc1298cbb065633ba51fc8111932259c2eb8ca114c60d5c53d49d59022337c64e862119ca19e402c493b8efa113402181d50956139c26e840f042a2a4c04f946700451e2e165853f0e820afc16282cb0efa075425484e709ba11343c5840f0c0e414430e882791ee08923c5c4e905960b1484c877d089a0afc023842b07be0754255821d040a021c10a8023012623dc1128929126e209c6528cb11932325c65585af00621ad4386878b0759209e1288cd319ce30242d780e3104d24de27484eb05ea30045fb8bed17ce2fac5f08bfb17b216bc16d870d0be60a7c50e48f791ee2fbc11c8be691ef091411d8c9c8efb139c26e840b043a10223b6cbb918611cae5c7824518bd161611f8bdc861736e4783825711ed089e15285852682089a0abc84906162b742b3886b2206055c5368ab913f21cac55141579586055a185cab115d22e4c5d08a5902f602c407442278636161430e87770c8e0c2c78093a10c62062c0e287790e76089c11a45998b320932113c00b014a02ac83c854909ce16d411391ed0502210c8594631a92606642a090a28b0b1cfc152830b259e170446d85850eee191c318876d048a08ec64e83e703163aca3b6c777054a0c2c2c292cf0b82191c46d876d17ce0f9c0c58d988edb0c2c15292cf0b0a17043bb86310c8e236c11c8bef07ce062c6cd46318eee0a941858585259e170432388db044a0f9c0c58d97054a0c2c96785850eee170432388db044a0f9c0c58e9d04a23a8a244c489048a08ec7d745858616066c1c5830b054a23a49678b131162117407c819b014e02c40e48ee9267a2ecc2c2829f0c621df46e0893715ca2ea481a876d10ce2ec48419202926f1c3434c8b908c6307242858ae30eca02143b98a1a8b0b0a9418592cf162622c422e819b014e03e405888e917660724774836d0c5624dc2d786310eca1dcc2c289d50dee286a318c19b014e02c46ec8bb303923ba499e88e9259e19d43be88491b8224ec10e8205147e34ec38685f30c622ea26e0caa714d202145554dbf977e095c70d4db99d5a091447b47cd8f9a1ef46224db79b6e09041228e4c9b6f)) (q (ReplayFast.packedGroup 6 0x1ca494389ff0a0647dc1a292b9142121be05e915722f228922e7ca2314521414982886721ae28bc47685cf238627fc1a285029097369c6da482985820afc401481382862012408c9ff222a28b2402c1811169200ea4987408fa30f9c6bb89628f8f367c6888259047e35423ddc6ab0d4216523cdc1cb16351e6608c81988f2f3fa47ef8af51cd51e5671b8e21150e34cc71947538ea60a5a3c5c44b180d1df63558f208eab368c625472b9afa1cac12e82591b551cae6bd8f1c8e33369416a47118e5626a217ccc5505f22bfa384c7090e22092412e8f6c8e23370c1238bba8e133dc46f682451fc91bf61f5887f110620943d289e30162323a37cc5a50b46168481546f7a01a101c800462184de07022fdc02b223916c67d58d531f5e101c7a04599880204ac09789fc849b1664126825104ae312227ec6230c2e245a24fcbc10b35100627e89eb080227ec3b08059053a1d7c4fc876313ea1cbc46e849f13ce39a44f494990c924c0c3158527929e1d0224fc4fd13d610044fd876100b20a743af89f90ec627d428288dd030215ac435883d0a4e1b143cd89e90dfe127a293c13b06d21cbc2ae87410c564c0c324897d241e13a437c86fd01a215244cc92f48a07060494883f3032913f6200876513f5100627e840113f113f627e877313d51006281850508021c244f3450389fa27ac3bc89f489fb10044f384fd13ea1dd402c829d135513f61a1836d0802279c3a18561250e13f40e587810a9a152c4f7921f014d13f6293829d09b31dbc02c440189b227d4200877913d5136646e84d913d60d7c4e944d989b2029c2a584fb10de1a0c4fc905b13d1136626c84c113f113661a18729219227a489c84e321dd127e46e8369129e25f2200c74313ea1dd407b840113d21dc44fc82ff215d1006200910f13e9118629780a68803060446e88a122f6035c4f880bd01a2455c7b980a710ce258459489f8872f016c01143958a820d3e44f891c82eb421450640c382ea0e54489834f0186242c26084fc81870e5448980c3069e05d4734808511ce44ec27e439581860d3c0ba88d30ebe242c734808511ce0464868830f271a05b41bf839181062472061c0c311de237c1a7817506bb0d2419340c381861d9448940c391be0d3c72880c302e90d3e1a7872f072223e4471817503020e541cb840111be141c2b5886702be118c23080bd0c920da4907434f86ba23bc1c888f91226127c485834b0e520d3c3b78904893f100446f835d11de0c0ca57891288031064471435d91c60d7467888de86bb05d4283835d11ce127c1ca8765137a244a1c8c8e3171a238c489839110f2237a1c8c1750a0e127c1ca88a1137a239a0bac8ff02ea1dc4485434f872a0e5c32691a908c105d60ba88ef11fe0e541cb839111ce0bfc20089130eea0d3c48284d911be1f4439493d7031223e424288f289b31004489839111ce127c1ca850d137910063b188fe872323fc1c8876312250e4647f83912176237a1c8c8ff02ea23bc3ba89051096443c47141758ef223fa056c2a5042a100410981750802136410b804303aa064428180ad048e0894134809f04da29da056c40109b2064410b80ad0722084c25280030f1233dc6658d0917aa30841f58153151d140e1c88213094a000c3c48cd3178a188466c83eb151d136605685b10e2110062a081990b6202b635084dd0802140c05681910f2a15ca056c4e909d6084c2818201057e0bd4023821503aa14fc26c8225015a09dc13d87550eba1df2281c5fb0a061c641098795198d17ee109821510220e4425280030f1215045478199042e1e5467d81ab07d633ca281c2150e321e5460e81530355100620082130a06085c6644503842632fc10a8bc3094a000c3c48cc507220fac1a18b2e8803100410a8391094a000c3c485030dee1e2c0a98c1b07d60ebc597882304020bf43c28b270bf51e2e109821510220e4425280030f121504547819907d61e5467946f78802085410985410e7e0b440cc87951799140e10a8503042e2f4a281c213042a1004408862b07220a6425280030f12085c67a873f094a13a426e8723183e342c0a98af515562a9c37b805888030854315839104260a6425280030f1213a427582cb042e080415f82f50a061e2c2008cf518e22f4c6858cb9005a0b6c35a879916321bdc045440189d213ac10982f507221294001878908021c3465e8cf918ee0fac16d8b028f1733145e18cb3199a332435a85af0f2e0eba281c391094a13a426e82130596085c39184eb04020afc17a82150c560a640018789175a2d3c5ba8ba9163a04642818aab05fa174c66283eb17850e461c887bb0f161e562e080030a7a139c2268ab70d461a3488d478b8f161cfc1c8478b8722084c3c584a909560b4415c86a1042613a410084eb05ee08543c5853d09ce09dc23b806d06221e523ddc78b0e311e5625280030f1212546798c1d0966341a3c5c391008e1e2c0c884e9042e08042e0800303aa12a427387950d1a179c31f84e7017646fc8308495186d1e562268c368f170e441008047042a075426c80ad04f607541c88215008e080426c80ad04ee13a41c8820109d6075402384d9044a084c15f82f50a7e1d743aa82a50efb150425584eb12e62bfa3aac4e709d213ac26e8ccf048a2fca056c5410a7a02b226cc201042e139c274874f04de) (q (ReplayFast.packedGroup 6 0x23c34c8689271208b2047c5930b1a07c4152838f06b60d841a2862b0ce61dcc9c48291045a02f42f482cd0a1614c40478ba9163231bc5d5453188022a7c559829f0a610b3615282b7011e100402c829f059a1a1215bc849014e286c15b88c7011631bc5d742b794e6383453441f98386089c16082bf03f20c440e18227057e01ac18d81f905660ad402185c1002606541c3863d03fd07e6113863d00d6070c2e081f9057e089c0ca8387054a1d9439d82b70c7625b46ca463b844e111c2e182bf032a071405b844d089e0c6c27681f30c761a1c204822d064e26e231dc1f314ad18b60a98af4856f02dc02181db123612a415b83b917962b8401141f983860afc113806b032a0e1c05b80430b82076c15286990d1218ec0fc877f09de13b497c862d056e2f2c52b88d5052507e631d84e9095612a41b1802303f218b23bfc1c3057e089c0358195070e111c0ed8bcb18ce1b04499862c8de7089463f82390de501ae0e182bf00d635540cc474d888611243fe84bb000639b2035c811044e18f40e187770eca1dcc15f85c1054a066c1c5819901fe00740ed81e11242360c15c858d064e01ac0f8822d0efe0a3a145c74d051520460e182bf16291e760258513228a1e24043860b13891d3663e8ca883870a940e186dd0e8b1cfc44846dd83861cfc368838d054a0f1c2b1ca41079d0e7607f839d0ac60ae2368c2a503861cfc4db41c3871a070c39d86d11796070a368cbc903860a9412690a28ca3027c8dc41c383861942333cb651121194615289171122027c52083c721162f3c5a8859326460d6c633838e8b0329442c0867d0cf2408a2c0c5812041193e2ad89be869f16941a7463f83962e7a1b1c4e709520d8a2fcc059054210022f7d01b07d635d2290c20505190c6618c85208b9f10ac20345818cf640922a9c643044d146e25980a68a0312641dc849a8943182c9fc4461804e01f217ac13f0c2a0bd21bfc29906fe245c1e38891079f027c84583a996a2319a1bfc9db13ed0d3e1f585d10dfa17da19bc29121420a3217cc4eb05f10c9e02d805f051a445c14a430b861a0ae2180cf81048237ea0b6c31f02d9071e1858eac83133e0c6a683eb1f0905b679f816c82fb08fc6674177853e0a7403b416d8232071c28d8559033606549f9924902da0dfc1a7412183aa076448b411b9da63b9c12c8e86818727444ad825304963cc203bc0c3014e130406180a711da28b403b88d3219e046c090818503062522068c7410c7e1e02061c0d1018621d2092c8d31459030e3ba8771018503b606a94030045034603b86d110de01de06880a700ee03b2068c0c30eea28a45168a2f024a288c068854d110a2842092c0c30eea28b40be8177024a1b7c091812d08963852092c55f030212ec3218847094a06042af88ed024a25020bbc0c30eea150c6d741258b1a23b432185fd054e442a076ca2d02ee47dc0be40c391da030c5118125031203b446e80a70243447c08d932b024245aa0c4c0c314460494516817f031205dc2304125945a234c40881bf02fd030e51680c311a601dc23040c3945a030c07688dd20d9030e5158a2f080205fc8b88a210bde030c4ff8c6f21bd03b65158a2d145e04940768780822f26445da8117033503b646980ec824b288c0c48a2d145e1b9451490850a9a1414a1589fe81a328b4068877514521414511854d210a27fc51786e528550346516817d0eea44445148a230a9a47dc98588691066219c86b815f00ee029c0a38a29082e153451788ed23860d1485680bd01ae03448da81251442385484d80af228d06262b0910f0ee23e82076c51b0dce45c451280ed144105fe515817f145e062450886e908020c04097872f145236bc053854b1cae28841938e15015e41043ce886910d601bc419883d22061ae482481590bd21b1425987410c565104226843714450c9e514872f1b5e029c2008301025e143408192a2831305fc51781890eae1cbc47683270dba2542193c72f11da26642c08950831305fc517872f031206041b385dd028e11cc856828525be33a20c4c17f145e1cbc2ae840111da27fc0e58189068a1d3433683410cce43fc4a7878d09d6125c3a0932f2146350a0c4c327145105fe38287430f0105f620089ff01874fa45174077945e21bc51686e5080201dca1289fe80ef10042808a2f037e28a42a580770d06284203bc86f145a06fc514904110d217e420085010a96219c86b807714460ea40af8a2f0dca23b447580c3028e050c39491c30e8a0d148569179100a02f45128025232619443278553079e05f40bf833723121b1c2504077945223b443c8a11028601dc402417791ba231450888ed02ee27fc0c09291032a01040c48013154106260bb89ff03024a4451688ed0312251c05b85ce831305dc4ff9291015e23b42818345145a10041808a2f0dda1dd45158729031228848b893d31446289431a854f24d905de5168401060213fc517819d02ee28a47d0877522e228ac51085ef290523764628a2d09fe284425688ed11a626c420c938d13223e8456e887891a706ec0e389ff010a28a2462c86f0ee221d651484fb0a9621d243cc683145d21d65178a29250e1a0c4ff9085142121be3b88875039606043b78a2b0ebe28a42a581cb080214045178683142221bc8bd48758ee228a42a584010a021d7c51488ed145e) (ReplayFast.packedGroup 6 0x183c6178abf017646fc25d90ed09ce0894393809320c2210c17981d1193612542b0816d0ee21d8c39f85970f7a08fc6328c5918c6310c60285af072601542ea93630fce1fb442c87b10d620d0c566904714fe1934a1280ce8f7b313c6698c0919ca23ec6354597841a082c20742f78c5a18f430d86170c3a18e430c8597031a2d4c61785c307ce12ec17987270f7a0bdc2b8884285ef326c27384e909d606441cb827704e6103c11082f727bd1ef67508c9a8e4f139c30b8ab70006269a1cdc18f03220e6a385c30d27690e2611c83888dab391486d8eb08c5b18f4113861b0c320ba468e86190c7a089c31682e90daa010c2a090cc8dab18741f380ad191918b636a863d0c72186430d8583044e1874174862d1b2a161c11f82248dab18f430c861b044e18741748cd508f3319c6a1447188f211d423884e1031a15ca316c18d1a8518562768fed1a4914de0e589248a373904715439f8d8a14dc7d7839f008618547bd823d201a18b48df8191025a38dc73a80e50a3518b622690068c2b010ca228191085618b473a4537840214dc0c88f4f0daa404430a8e3700a200b473a84b3021e1ef43c2936303ce403c16e82791fe91b5616582c11cea1f347e84615808609dc8df842b032209b473a815315ea404416088368a6f054c0c88e7487170e2c16644b1854e199a22fc1d5179110e61e789b6886f0a9c448442992721d0220bc7fd297d0e5e01c809b072d06d62af8181036906e62208428836b06d40dc43e189c6495a1d0ce711caa39d46998e7686eb393c730823f1cf10d967f08fa304723dba182ce17198609741238dca85af45846a041af8b72123a074cbcf1011018621b8439082e2d041d08b2c80bb0b344088bcb01d209ac02e8219136d017601c809f28b2204416680e904d62f3c30791171796076449e805f009a10ac4db821d035e017476d8e951db23b742d08c1880bb00e404f8811032a2f3c5e582cd01d209ac4db9117043a06bc307859303b224f402f804d002a211c030805d05ae0b6c78a82b91c1e3b1a02ed4590072027c0ec8811127a017c0ca8bcb059a03a41358061179e26dc88b821d035e183c0bc805b009a10ac02e86ad0896079c3f387eb0fde2184405885d10be0c1475b8ebd0b5618da182c825039e0dd41298307060a30ec61f8eed1c92386477a8ef90e1614341c985a5006a05442e885f50aae194c42c83b107c2117c39384b10a6d018674d82531d250176a2c8039013e0764408893d032a2f2c16680e904d626dc0439117043a06bc29d86d500c2017402c808b06ca21bc24c86150f022144535486f832a2f2c29d854125ca076401c893d059a4294535856d113e1b841a18acb284a2d6a423ceb104a63b3a074c039013e51640ca8bcf0c1e076449e9117179605e402d805f009a4b94057806f064e085410f82a70446211c22580e88e9700dc80f40e98236347c437836f10ea382c7478e8b1d1a39f433b85570e962b2c0748a2a90eb09647768e9b1c3223ec77c486f9db63a148838d38908f2f2c69548119796027c0c78811042a51645a88c23184a50a469548119796315c4db82cb1796063c26b809f2412235a26bc4d718550c76041831c8eff3ed412a8dfa8ef3094468d474d84a6097468947139816094c60746d197aa094c5e246879a12094c66c468599ee094c669467b8d4a1262313cf61048e3eb21cec253048e39621c7c39d071d14c611c8d50894f397c11c8e668913122412982471ec11226803867d1f590f6e7d8900d0cf6404a008c011073a3aac38989de871f44341c78fca873b443412982391f2d0e3e1238f6686c33d841228dde86b712245c842cd86b60a941b08c2b185a0b341ed809f046a1894313947686b70a9416683db0da22f2c02183611c8a027c0ec8777246a065418d82c1222e24741c78eb104fa0d6c7578ebf009a3a4c9ae82db0fce022c3df81af188a08746944361859a0a941ed8531179626dc02184a7013e0764972893d032a08d45a891170b26446418d839d28da07c4168836106b608b438e87790eee48ec328829f0802517c12986791db9194642480590a16022c4f2912d165118ee77a8eed1a6a101c74d4531859a063c25383db013e076415289af211610ec5a889b709ae0b142a4838f05064ec226bcc3d04a630c2253c3db059a0a942538bcb136d129e1ed82cd054a0c6c5e5821d0072027c1b6838f046a164c30786250c4606bc10284d704a63bd46208ef9187a3a6c0e782831c3225149ac80550aae03043f38ef1288a112ca148eed073a063c1c98ec5094e392226bc09f071e08d4102821d1796188c0d780390c1e0db476d8ed91d923b7474a85a1039e0a0c70885f3128a4d6402a855701821c343f38ed71dbe511422582cb05823b547238ec30726129e01a84d687b70b3415289b5044e113476b82a5136a089c166844d07b608e475343db854a26d41668227089a3ae2166c2a5059a0c9619283db04a2091474e43db95f63aca192cadf1b310b361528d5f038507e6054800b0a921d3400184990ca1070e0e18edb1d7a09446d041c38386097452a41c39d6609546cd40ff90922b742b38867094e2e5c88a89e4811f22c48b8878880d71de40e182bf03f203fc0ed806b013a0634192831b054a0e3c0c082270086008c6aa82c1232211342278447015e0d6c0f883db0572)))) (q (q (ReplayFast.packedGroup 6 0x39c6fb80e51c7200bc76d93710fce1efc412868f00fa064421590011cee1bdc3ff821b202a3f941608c451fa5001676d8095022235b41078fb1005e19240028077019a081c05a8f511bee0b8401386750b462324927814d07be072c33d849b12d611b494d40cd80ee0f6ca5040b5805e081c0668f50800b083c7d8829d041e3ec40028fe506e63fdc76d924f012a04446b6802f016a1a941038f5126e201443f687a5019a37dc230814d05fa43140e540cd800a3f9476d81111ada285c0c890011cee00b40a985a2816b083c7d880051fca0dcc7fb81111ada403411682871c72304c80085d70896015c1174005822235b4107802f0c92086c101900d07b63d44119937120021f9c3f687a90f7e1e9435881e51bee10ac1628027191e02d473b83df000a1e24256810c812b3b6c01081111ada083c7d8802f037a0e2c7f28095019a04dc0738df7013601f434786a9200210ac02c86a50906403406f804d174904de066809507163f94010836d022235b41078fb108020b840a98f511cee09fc0c884ce819b02540e4838b1fca0e1c01081111ada083c7d8802f03aa192466f8ce30cea0f6c14f85bb0802054c73b80470596062c0c884cf0226048c15f8207014a24a40d782ef2116349403183fb0806467c30186be812b083c7d881c9070e0e2c7f2802106da04446b6802f0c9238e4072840102a639dc1658191202a37dc04a82a307b6081c14a4095812a04446b6820f1f62039402787fb0ff222043d187ad0e2a321c066900d07be116c33d4111841e3ec401786490222087480683db0b9a052c71c82051ea24d7c3f7885d1db60e2c1c38fe5026e1c54118944d2029052e1078649005e044410e83db201a0db401e8fb1029637dc26782191fca0b340e28283040a47a47fb8f5107be0ff41e0900101621694000414b807a075404d868f029653649a1835f037a198a0a5d1e9038a0c72088c02f03aa083c0a584cf02a20e5c01e826523d204e4324821d07b6061c04d805b19be338c347891d02222ed489293c502d24d0c327828f09061d6c20d4265841e1924017821d07b640340c38f5102a2052c26783df07fa40042d2800108561a3a0c3c205005d0546107814b005e532c1028f50829708c4017820f1f62192410e900d07b6173410c82051fca3d4409b8e390296405438a887d0f0a4dbc4d6414b805e00f4118821d201a08647f282051ea204dc71c80a500b6052c2e682cb05823f4c0c38e5305b64d0c3f7828308b6217c7fb88bf0af20dcc1ab8aba826f173401781dd19ba33849ac80550fce1fac3f78785212a217442f87f90e2a40541658e7705823f4c16d80f5056215dc2be86b70be64d9c2ab86530e1e0f2c4e4813710ae20bc3f888cf04ca4f2407182a2826f054409b420f805e083c10a8d6c841f3b6c017820f04d23d4410b900d069e40043c5804b0b8e37dc26883c30b9d1346107834f20021e2c6fb82691ea210ac13684d08b9f09b444580e11c710d3e017820f042e40341348f510b9e00bc10782a5042e40341f585a5042609a47a885d503aa192419c8df7069e1bf438289df0bea493c80a86751d42125c3c085c504da09ac1e98425124650fa107c02f0426085410b82011fca35b48068f5118f601449b887ed0fde1e9442e820f0e9640042d283eb0bee3a944ef864d1ced1d2e017804b0b8e1fa41e18ea5024639da107c02f042a35b41008f51042e084c21586f7089637dc107827709a31eac71c420fa6e21fac4058fe5005e3fdc7b582dd05820afc80a8e7713be082e0a98308805f338c66f802f122e22441e78eda806709fc48b402f9e4a00cc6b6802b201200bc139826d1ea207049b887e70fba1c2c03ec44b008a46fa019c03304464032019c02f043e3f948048f2504ee082c7fb826d1ea207040f4809b007202ec3f3844b0fba1d2c800402fa01238e40198fb109a235b40728f250056013c0178917041e053403e87a10fba1e2c385ca992001083e71c80331f6213446b680e51e4a00ac017891708021e2c80085b30d523f94107870a8d53054c73b81911db5083e0198fb11c7213446b6802f122e1e2c8008c13041e4032268d009005e00e401984d100be245c04f812119be338c48e857e89a300bc01989171c723c947a8878b11f64002019d009006635b40178e391e4a088c806820b0b4e3d443548bdb108a1342354ce391ea200bc792844b09a330e4800403380de00bc6b68e3920123c940158033041a285c7a888f5200100ce7928e39005e35b476d81911cee4024015804f201a169c26882091fca054c0e689c70fbe0f7c1f587c1200200cc2568b9a89a33c9480685a71ada00ac3858e38805f38e47928df711220704804877f0fca35b4354804f01c200bc04a82691ea213449b1845b0fda1e9403f83df092a10ac3d547e59122088c3bfc1c1112209a4792900d0b4e37dc017870ba23a3d42358d00d0466400422581e48c9b0b2c80a45a380a21f920f2c06f201a07942e8823320fa08b480087ef0d6621741ef82c70bea168c80a43c387be0fac1e1900087830b741e046398efe4052316d03d014d186617b86468b2f311c64d8abe8b2713a41b141fd854e197c3b081fd05210bde2c986190c7a0bdc2a0853b0306063c86680430e160ae439f82d285ef0bdc0ca80410c32186c2e1862d0c7a089c30b861d0c72) (ReplayFast.packedGroup 6 0x2bb41a9808a80db2efc65782451b7d01a6066806d00d204340be879a821b05a4066873b1792060445c932480d301b408680cd0e761cfc322863d088e01a422681b31a8505f608c817c836706440e5817d863e4ed2034c78117920da40c08d9503660644034414b8eda0892036c0cd0e76052c036406989d613a42a08c9b00d209ec325414b83ea166c2268447073501b60be80cd0e761cfc322863d021a2f24036844d088e052c6ca877b0b86326c2b9819100d30b54034822104120d8a0a5c0cd00da111c226873b1792150423c406d8ec6075c0be81690296033439d873f0c7a2f240f7830d22660b54167878d00da07de211889a80db1c0496781f704ee0bac4d783dd00da088c8f841f7852e525406f417d82961d8c066873f0c7a043433985910bca17842ec817d259e09e40fb842303ae0c348ee915b112907de0be876302d2033439d873f179215240eb830d05aa062c58d417d8ec604340a580cd0c7a19cc2f085e50b1a1cec5e484471fda07dc2758c9b044a09e48ee8aff057205f417c41f797920334223873b1fda1d8c086863d0ce6163439f8abf02a30b5418582d28297052c20f80cd0e761cfc5e481511fda07dc839827b0b2e01a405c80d483ef2f2420f873b09c2139c63386e682a3120420f8763259e09ec13c847709ea13cc8ee81d68297120420f80cd0e7611c499240cd8382245c0a5841f03ee1d8c24080cd02a207fc519899f04ee13d42798af70322477464a41ff922e09ec13c847715ee13d427991dd15fd07de086814b03fe107c3c0872f0cb207045e481f68297052c0ffc6d903fd080e36c832120b64c8a0ffc1c106421c620a5c10d02961e0439787c50cb207045e48d170882319a0a5c14b0f8907de63387c4821b190c08641e58a3a17fc6b141d795fe0dac0e341af82da0ca43c041878dae4e543c0416b816e02e43754169844a22a4122858482cf0f648724151890206fc8748996829715642b88d17264a1cec223818d0fa205268bb8586826f06144bf406983b60b4a00bc3d1002e1e340a4894307ba13e403485e68223248c4be40d981b219941ac410d854e245a075c3d10b3903a607587b30f6a435c43680e38e8e13242b540cd8902107c40386e704f63e7a065c1d703ee10ba064c5930a9102ce02a8b16812b1574649875c804336f41248f3a800b493c000c0950ee602541668387037a0e2c7f28001004210041528005122e133c0c880431cee054c6b68205051a46fc04d91e9201211fc9a140058002025416681bd070e3fdc1c58fe5054a3ec400290130c460a141408e391ea2015416e93610fda1ec41bf80c90166032c04982348193296450c816f05de0acc15a81e103c60afc00e81fe816700148098095050a38e416683871fee0db41c58fe505023d4416e93610fd6202c0428306812b3b6c0008005202602cc04a807713fe19840dd817f0ebe28b204ac0950242001480980c90ea2149a064c0951f620a740598001019203dc5048a5b037610043b791af14b1032604a8fb1053a02cc00080052026033420080c915d9033604a8fb1024200148098cdf19c605340e5818120d6038c0668b0e81c700148098cdf19c605340e5818120d602547d8829d0242068407189a10f01038e0029013019b197c21784b10e82078c49c40b3800a404c0ce81cb01663fdc3ac80951f6205dc20d8005202603263499008816706740e580951f620004002901306a602cc066837306a23f94330816502ce05ac0648a1e819b01dc3b38124816702cc14e83511262297a04ac001000a404c13c8ff7012a06740e58353069202ce8718076812b0014809827b1c7209bc7be809904ea3d4402a8001139e032c2e887af201a1abc1108094805f1a4c96f4027a48e0fec6304001a012009c7d880cd1c7203946b68005202603a410e900d249e1a4c017829f053608147a893590fde2174000849b16760f7c0598574800303a40138fb1019a38e40728d6d005e00148099009249e1a4c1028f51053e087480680e31bee10ac22590010b4a17cc000870507be23343c040e9804e0014809891709fa03a2066c00520260a140029013249e402434992df08de02f401780271f62337c67184cf053e0a6c2858b450a662b2c576818100b250a458f875116b502565de8fe4805f009c7d8800520260a7c0178285099e3b6c8048005202611bc04d8021037a4d0c349838b1ada01643548fe4805f009c7d88cdf19c638e407280e31ada3b6c6fb838706fe0f3c2904027804e0014809802f1ada0854310402f804e37dc002901301c209ec71c4027805e3d44002901304de3df476d80951ada01440868fe50222085c021900d019a17448df8e390322421c73b87ed0052054c3d2808107be0fac0134111812a35b4086802f1ea23f9400290131e4a08ac015827904f63fdc71c82dd26c240243f38a170fba1c2a086c221012a35b41098f25005600bc7a887492019033604a8d6d005e3d4421586f70896402205ac16d00b1025600290130d2a40240378edb015e00bc7a88299000a404c13d857101de38e411187b50f720854806886d11463c9434089cd21ba142a017c00504ea404a002c0052011009e3599000800b00bc0138f51040e40340888d6d041e3ec400280e51c72039c6fb868f00fa10ac80089e30b4a0fac6144027822235b41078fb1000a)) (q (ReplayFast.packedGroup 6 0x1f3c15841a5804e2cc40c0801f16fa15743978a3508321d843af8a910a162dec181850d05420b3c5828347034a1ba40978b0d102a20643e986c5100220f4881833100ea1d0417186b902b20aa415682ab0bda040c36682d3033212b4109878903c62f2c3798d94859f007c90b8b7c803f28d401382cf05b22dec59891df003e2b4a16cc027059e2cc49e488d1103e10644ee8ad2859f009c3948b3106962a44167916916f50b3e54882cf15a60b6482d8b0485b3009c598872915110b3e0138b3102561f5a15ac29b053a28da158c2b116d20ad43b88b6c856b009c1588b6902da2a34596830314621dd45b582a10ec650545b742b1804e0b3c5b38a31056a2db459682b1151a0c0c2b081230dbe38548c887410e5e20d45b742cf94624104439881f004e0ad45b68b2d05622a34166c303034d0ac61588419159d0ade87a895327890ad601384c116ce2cb48208873103e28c43af91c116dd0ace0a188b48563009c0ce8561165a0ba41588b6f250e4dcc2a68b6716be129409186df0a5e40f4321801d22ca15fc1a18cfe8563009c59683490ac21d7c3b08b6d0a0a021424c8e0d1dc62c02152c4eb148209b44f042a39b5a027c0018658852b04ac819927285273b048828e44851f359c2188d14851b00e401e8890851722445e78916850f06044c54263923a12d2130c1531d66064473140ff9cc63fec07a82c11f3101fe48b84cf1aa6013c05e807f1c7a06447318ffb1d4a0b1c7ce406f81fe01bc0024227860a1aac267420f80a22e920e4c745124e009c36f81e1058e0ba42e283990e7e1ce4205908b0a92115c22a83c507f60ff411681f11239071601381d503b201a20b0c161033106f67048de504a618e20d9c2dd05b23d1206dc28d051e036c33941578e7a1522013c2cd0392009a000c497000101e61288255000901ae448891714820f1c21c4027854a0a1c0ea8027044e18f418d82cd038a06f40d9806b0e761cfc3b2877305a2048c03c80a7041e16640ab8a5b1412465450c41578a964104433908322a6055c81d420f93861e3203cc31b004e01ac39f82d102461dcc3b281b3059a06f42a9822706da083c28589e500f22b8c577854b110a2dc2107c773050e0c6c16681c5004e01ac39f82d1024621240c581910eca1cec0d981bd044e18f4315829f0516083c2b5886910da1fcc25e86810c920a2c13088db104e291c45c838484c3077431582310876422c5ce826304c20294102832b1c52038441d428b97ea0a2c65090a2850f009c39f838b00d60b3a119c233000a396c11e8e6285033db411e8f9c84cb09942988d5884cb091c1298d4884670e74253422f8e9a35620abd31b22a505160f088b102462482000c00101ff03fc8a18df281ff09744814001800201be7e282511c09009e11987730eca0a94090838b059a06cc0e281bd04ca009c29f85390e4a151c39987390e622d441e781990cce004c487822f02060afc09188bf1092078c966893903e62e74324861f111e19bc2f1822d0cae01bc4dc840507fe473c56e856702ae37a4433808505b2435c8e88ac4804f099416681bd038a1ddc0d9838b054a04843b2877304660db43a0923b0da60514448840b121e0a5c16582c103c214ec054891d117e08d488b804d064e07c42c5822d052a41ec381806307be009c1fb80ff207237a40fd8d931ce6097473d41fb988a4e6c75241458e8248ec13282cd037a07143bb81b307160a943b28773046602bc5e7809f031a064431186dd03f60a040f88327052a08b405e85e9056e152c8208867210619440a2840122a64c6c1d14281813e422c02182c126f2498c7f64265854a245c1328741058248ec16684cf032206340218a93037a07143bb81b3071604843b2877304660db41408293051a081c0f885e5085e19a483584f10202008c05b80ff092e12246804281922e0b0445f923b1092133c0578a93017a026c34783b901be4d0c032822d051e17a42ef8649056e41bc2a5904110da12f432891370cfe08f41298c8284cb0a9448b81e3099e0b340de81b30716048439989390bbe07cc1168a57051a19bc9a742338eee142c13282330ee60a943b28bb7059a07140de8ab114b22ba414f8357273e14d45d0855b036608bc65083ce845f06cc1178287050108ce152838b0de209940d984210eca1dcc119426584ca0a8c152838b03661bc43b281e308420754483820f03de1d5c160828f0e82187c00842a384ca0a941c582cd03661bc415182b3056208ba159c38b054a1bc40d982650eee142c15982b5050e0ac60d9838b05610ad61408de3053e28241ab876514b50ace1c582a50de206cc132825d05020ac63b28829041d0a8e152838b0de206cc166908b04ca1c143bb850b179e07ec2c586230c4a02544838741045e1604827939d0006270214bd3510e810a1e12e82511f750a066f78ddb04a637f2132cbc9054a0b3448b8563112108ce5db835715d108be117800483f7010c04f81fb133644ac27483ce845f19046688ccf04aa0f3c6f742239bea0954470420f917e241a0ffc1d505960b0454d41b3870e0b32066c38d019905a606682a5259d0336066832100d103365e481b302d2033439d80690ee21b6416a811903fe22e40c0879a83ff4c940d9c0690db20334322863d1792111c39d832105aa0e9ca3b417da00e3e3411f8f2e821b) (q (ReplayFast.packedGroup 6 0x420c433875f20822dfc5b9808502464534074c6df232248ea069c7610077034c00f803b018a1dd45c040d385a600ec0628b8101a601844d1876f1706021441f8129152d034e01d8a3b00c200ec56c8419152e034c5c1830301d221cc40f81a681d300ec0698b291705034e01d80c50ede2e02062c0d30216018414e815900c203a40628347083204d42488a9515ce40da09ac061080228e417e85070dd2014a074c061018a0d1c07480d3140204d400f84910ebe2b5a09ac76301a503160308343018a04d400f8061142603a455e80d319fa29bc283847d06061d7c5844135818a03a455e89570666034a074c0c501d2284c07481351cd228e40acc75f01a504d608580d281d3034c074810b8ec6007a074c061026a0d34248810b01a61d7c074903d25162dd209ac10b01a6031453789570ec6007c3af8b0902670214094d0d11b022e9c1c8410b80c20a8406980c50ebe042c584817b05fa2de2085c97900c1034e01d8a3b007601840698ad9018a2c2c09a87d681c70bdc99740d38076018414e80c51616034c00f816d03ea1dc454b810317060bf4097850d05a64522069c061068601840c0803b053a031458580d3032a040c4c98419152d034e01d80c5161601840dd8a3b152e0bf48b740c5818a00ec0718ad91476034c82d8b8281a7034c00f8505007603140718ad900c215ac20c8873152e207c16640e380c2034c00f80c500760d240bd8a3b068604ca069c0c50076018406982a11475034e069803b018a05b454b8061101a1dc45c140d3807603148878ad8818b01843b1801f01a60314071875f06ba2b5a071c0c50ec6034c00f80610a0a0c0c0718a01068611f2071c061117a03163b180d301c64f84533872f13da03141a082b081c7007c071884d10e615ac2b484c70a4a118c53c82b081d31d7c54a40e381a61f649f08061033e299a069c1ad017a1c1c0c0855d003e19d40b882b10932034c4f6903710ce057c1698cd50bba19243368d3081a70184150867502e212640d683670e5e50340698fb6816b09ec14280b481a70184150867502e212640d686ff0bba28f413d80b59ec20cb47d6403b8076007c3b88061016a038c51c831301a5038e07181a500c1038e03093c911a2207c46790b9119620f41a586e5016a19d401d801f0ee2038c181905d21e204a45c440e38076007c0b680610802277453340b580c2038c01d801f0e861dd405a80f705362232071c03b003e1dc43ba8b7e81a700ec00f877101a62b5a01dc06100760b3c030803b0ac20aac07180e90e52056408591f71611056607480610ac20aac5bf815915ad03a6013876f0076141c07187430a5e2dcc9b9854b15aa1a0c858403b80c21584155803b01d2136454a40e9807601842b082ab0e86106c074876f02b103a620c80610ac20aac3b78ad68077132c03085610556038c0748419127e2b5c90888fd21a24e3419185470db200ec4aa40e9804e132c33a80610ac2038c3a18a670e520d2c297818125222a3c20085f9015e4b042a5868301d229bc05e81b081c70ab43b78061056a038a16cc1670931038e07182d386860182071c06105a606fc00f872906960df440a881d21ae43dc07142d385a60b640b684cb003d0b6603082d302da007c1a582d915a213ec2a588f085b3130415642d3804e0ab43b881ca855b018415682ab0eea0ad41a18b3e855b009c3a18061055a1dd40df8b7f02ee0b62156c061055a2dfc14e82d305b326ac56b42d380c20ab45bf801f03762a54167d037056721cc40f88c2855b018400f834b02b22b5c0dd8a39152a247c082c1051039056603083430696007c0bd89ab250e134c2a6880f16c60cfc095c643023f08f400240b58eea02d2069c77100c205b454a82a10e52257c83b4061804e04ac4b88061165e145453e82ad166e034c00f903710ce435c09186df1c2a130c8ae804510262bc2030c02701a6007c0308b35055a2cdc27d854b0d062bc482d812a80c3009c069801f208221ac881812b030225c403088870d8a106453e815915e2050c18688b5023e51ba030c027020604ac0c0806116561f2c069801f09f6152c1568b3712e21a0c1598af080c3009c256812b02064f140698e15015e06040ca801f208221a441984fb0a960ab459b855f12e210ac3418af1114245ec87781430926018488984e90c56010c1e78d16855b009c156812b12e206040ca9163032d0ab601382ad0ebe2cd2156c0270ec204ac06982ad09320ac4397801f037629f481b886702be06042af8971059e2bc41b381ad0bba02f432489b308ca2cac20a854909522aa4336891a859f009c069801f025606ec53e903710d6440c41e81810abe41240ac86c502061d0470a8bd10fa2464482a8cf2855b2e34095c027158e034c00f812b09962cda095c02714422b1c069801f0e5e1d7c59a85051c1a2bc4a4c83410c9214cc15840d3804e034c563816d14fa04ac3b88b350ec6460c59b40d38ee2009c3ba8b33144225c42cd8bc1068a07d402080af037e2cd40898763166e1b941568b2b01a641d4838898d092a13d4830829f0c6a19243ea40d3817a034c9f182b0855b009c4b8816a8557467400f41a588324f24468881f0696475c48f89ec803f007c5be81a50ebe2dea0d2c027166228d41a18027034a2b4c598801f16fa1cbc0bd83490df62c143b083410a16) (ReplayFast.packedGroup 6 0x1d5c397949912d2253c322874080a70234062805301ee01dc3b780730a16031c14e89ab20b62822063c07700a61ca403980f714324354468881f011a03143b788c30a1501ce0298077011a031426080a70ede13ec2a590410d0621cc40f80731186022a039c08d018a014c394807706961304053904110ce435c3a386e10ede031c8778072818f031426080a705664102046c08d00a601dc394834b2386233c87b834305e2031c200408d80a601dc394834b011a45a4200408d81ee014c03b903d014e10640b78a090696470c468881f0686230c4d589c9025601ce02980f70a164dcc505405380a61dbc52f807701ee296c26080a7208221cc40f8133141e2c8c82d92d480a703dc0bd8133141e244403980a700a6048c36f814306660414096405380e6029c0bd840100ee031418180f714b6141c0998a0f03024b5450f92b700a60a641b581230dbe0ccc261919116ca05c4a13407382f6100403b80c5060603dc52d807325aa1462039c17b080201dc07b8a5b060604cc507891100e6007c1868143030207bc45a8343011a053e14c93a880e701dc820886b107a0c0c2838073213a1c5a039c077208221ac0a19103107a0c0c2838181122217a4039815d06f21b140034073893a141c2a883eb07ca01cc0a791a682f704cc5078911056d04ce07b8a5b12220684200817b026603120bdc0f7034210040bd80770692296c538876f014e2be452f41a1833a296c0a681cb00ee43c48418867208205d60ba80a681ef01dc2b0877502da03dc20081a1069243c48418b84834301dc0d085610eea03dc0b684010ee214a406241a182da100403b8911141e127c3b881f5068a0314081850d221e287c1a187c882eb1b7c9c8914d025a113c9034105808a2012074c2c7058a200a062c0e914c21d8c06240e9818a05b4200877507160c5408280e9143a0bf442040e9818a443c062877507160c5414e80e8820b03144848315068a0d4424f8a0c81d326ac50640c7a08218b2062c909018a297418a876114c229641a180c7143a06848ae8401119e0adc85c8ecb1419031e0628a5d062a1d8453087290696296406380a726e6410450690b710cd031e52c8315018a29743b08a610686031c521854d10620bec02b40c794b20c540628a5d01d21d8453082990c8606c403580c709c625748778a0c81d3031452e831501d20d2c1c840e994b20c540ba840101d204141be417581d205d450e8909062a0adc44e8a0c82eb05d40628a5d062a26ac1c8c76114c103a61a18314818b19d41708391018a1cbc2008315143a0bf414e8a590686264c9d48103014e03a419940c5862a0a741c884010cea0b8452c8343210228340c085dd06ce06b43978649050a09ec0628fa9193a3d6c52183b9066a03345258f99058213348e28740872329641c88873103e0c545918315068a44d41a48a0c8723437482080a7003e25d44298a42871b0a1413d92ce8263129429e8541000639b40cb857102610e2e2b080f70ebe29720d7c5170811009e01381ae82cb009c0b241fd804e07f20c3c027030d01a6013806883af009c0eb4387804e14da1c1c02709410496013812485eb009c17a437f804e18fa0bbc02702ed0cde013833681a3009c0684373804e1e6a03bc02700ed05fe013817e86e3009c67f436d804e411a1b5c0270a5d0d7e01386da86bb009c62d4359804e32521abc02707550d4e0138afe869f009c284434d804e2b321a3c02714fd0cfe0138f148667009c70a4331804e2dda196c02708d10cae0138bfe8653009c61a4327804e261a191c02713090c7601389888397009c0e5431b804e2cf218ac02714590c4e0138b4485f3009c54042ef804e2a0a175c02716950ba60138a8485c7009c54542e1804e1e0216dc02715950b4e0138a64859f009c1b542cd804e2d7215ac02715f90ac60138b58855b009c5aa42ab804e2d32150c02716b508de4a683831a7a08dc6a54227944e0fac42541b18c860a9c0d88547013a491c448848d0b8e012c91d83c4813b06c404e844b008a0a9c2a3818d136a445c356852d247616e20f9c18d136906c632181b0837f009c0cf82e90ff906c601381b1037e12340b8819f05d210f42a487890b8e1aac3528693044e075449c8739207a2d440f98f0d045a250c16290fc837f05c43c98297036305c421b41a78a3a22220b8c1a70b8e07540b881b10bfa24e20d8c2a7034e171c0ea8171089e112c356865f1271069e0b8844f054e245c0d2c09f16a105c62278445089601142e1817109ce12ac252819f0cb2076404f84b10046491404392fa833f1294001878882e311142a48159804e0ba209dc3bb264904d635d86c105a1042e0138aff06d61082069c73f0d5903169ff932912e900ee1a3803a816b0c5423d406192d2078c991403b85fe3f7200fc0d3021600ec0628ad5003e33f402c401f80761d8c03080c5026a2dfc28680b501160bfc3748347003e0ad402940b5818a01840858ad50076060490681ad037e007c05a80bd146e04ec1589131123d02d601d86ff018a01840858ad5030248340df836712fa192400f870700b206b405e855d027640dc158849910ce02d40af83710e5e119466a913c826b1d7c01d410b80761d8c06280d30076042c3af8b7e8217034c062801f010a042c02c899d0251042e030801f018a034c01d872f21e2))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac2208c5d0c6618bc0d68cdb1ad63d3c8078fe31ffe014463d937105ba0e4c01687e70fd607b4412880b075a0ec403d83090d8e33ac86c873918cd06b633b8d6f1ea634cc8014179820208a4006829f035a05e411641b7a0d217140a141ad8086003414f91bf00fa10ac2d841798086327464f800d1c7a15c40c691250a8605e4648884320d2294c17041798856112c2d8411f8e5e106a053c0a71f6619f4807410182021aac08f869f00d5047e3ba816f0202047c0bc844b091a007c0c7cd2d1db20fac76a411f82de040435581790896123400f811f018f354c0638fae823f0404349816f02f2112c246801f011e0234220842b0d3e19d408f818f178a2f1c6a581a1813e0ea20c7c0050c224dc43f3886102f605fc66d8cd9079d05fe2d0863682f73dec1f58f76823f040434f811e82f305bc02181010d3e001434986ab0cea0ce40bc83df02ea05ec4728f4082f705ec7d78fb30b422c820bdc23d001a03948df8e2282f3007c3598493011a023c22d86110caa05d66a9823d1a9505be080869f0d5600140ba801f02ee0034355869f000a088c1f5817901ce05bc6f841799f5605be0d8816e82eb001411185a10cea0f7c00681750ba217d443e878520fa05de6a982551a2905d66a28f4101ce36f20b8c1bb0a3e519c06f416f9122058645882e5045904569d0854882030a9c039800d18f20574022809b02c22ad40ea85c70d5a05bc35988b10a2210444e284f507ae060c08a810112b21af432e416f836201ca0b0c2a7045105766b48ca31f59053e75181911cb5051e2b782e682870b843978740827f25944aa81ca827b139c25282f3081104e639d90cc826706440c6844d0d3e15c439682f30e7e4962096c6990ed104ae73a8fff09664042063c3eb1f55031669f812102f2150429d85450a8e06140c08183123a445c11a80ed0b163604062821b018e04ac0cd8a17005e003486681b10f3a22bc1d982831d723ad414f80f705560c4c16d850b0a960a52063c0c70257063c0e140c7830a031410d8d3f024224740f8804d222e031c36a8e931d6e39146948ebf26ba00b43f387bf20fe043c75782c1052504967a08fb326ba1f9c3df907f021e3e641608ffa818f031410d8d81018e007c30480f728be094c09240f780b20a7c00640c7830a08d42c180c5043634fc6c0853b0242162c2a28183222e03b40c085470a82031c07b945f0e8600340bb829b00b20d3c16982f90eea10b417440f7824234fc2a0853b0a8a151c0c08183030a445c07682350b06162c6c080c50436031c3a183df0336094c00690cd02ee304422882830d4a12641989420818f0f7c0cd80c704a603da092cec91c8e054c69640f7801a433414f829b1822114414186a50c1a131415040c7a8be003414f829b00b21d8417140c59a7e048448e81f1045a0b1c8b240a78cf219dc7d7408f9ade400c1f5900e811b35147a583eb1e9d02160f984ce80ef3eac44c8fc080e710347f5801e80a717f42ce402fa112023a00ece1301c2367200ac3eb003d0036029872f00ee0314046802f0802003420c903d014e13fc00a81250ec205bc04290411406282c435801d171220f400f8b43042227f41a08a04803b00bc2008119018e10d200ac02f080204640ca819b05da003607b8077038a00bc20080530e5e157408c801d002a0c7c0398105001a060c9fa892109560ee42bf87d1025a0332082c02303c24f7a039c05300ee0714039401580ee014c0e28073002a00bc2008119207a03dc0dd8077024a031c04680c5010610d418f904327be1e241a1810505fe27f40428a18820b014c3b0808d005e100408c80f708561cbc3cb873f1fc2318428040f780ee00bc20081c50251031e01784010272046409f80c7063e4f7a063c053005e100439781d503c200ee09e891d12aa05840cb402f81ee014c063808d0ec200ec0178b8d092d00be04680530ec200ec082802f025601dc062814d02fe0c0c397855d02663f840f08213219a0e12099c077018a053404680530ec20d0c0bf412d85821d02095c003044a25b424d8cb7065e3352017c03b018e0604029808d0e5e0d9c0a381ad23de11cc142802f19d1041601d80c700ee03140a6808d00a61d840bf8b8d06d2125c08283431fe50416029855d0e5e031c0c080f706d202343b0803b171a125c6748077018a05340bf83431ef20cd47e781db0a06125c6c487d1264903de01d80c70302014c397855d171a0da419e84d48077014c04687610076142c08280f7019904160a68077018a0234029876102fe0d0c063818106061cbc2ae908b0aaa12ec1a290e1014d03de029808d0ec200ec28580f7029a01dc062817f0686031c0c083030e5e041439f812b037e04b40c882c5014e37ac7b6823b275104ae046873f018e06040a680530e5e1574199844f1aee130c63f80a6820b1d04002923b058e029c0a782808077053403b80c5011a014c3b0817f053a0d0c06381810e5e157401d8105193a07dc2a4857f019a0b1c1628741088e0cca082c0c700a61cbc1098629019900ee0a68077018a0234029876102fe0d0c181829d0702207487b81c5018e0da4039803b206e286207bc07700a60714063818121f206da063c077018a053404680530ec205fc18181cb018e50745048343053a4ea40ba40c7a83a282a046c76300a501de3af805280e7) (ReplayFast.packedGroup 6 0x1c42df802907be01a422483fb114e16243239097297e4b2445881271272186c4548fdb0012002c01280e50a9203fc6d4800d01c201b4742827303523bf406f907d00a212143f681cb0f4a053404040ffa12e1a2c07f8d910052425c0938fdb0c8e186c345812504e636f483e87e70fba1cfc8738300824b00344218571190903fe15e81270b9a3f6c1ef80291b6e090407f873f1f0103fe12085a721ce1f6c3f1878510ba17dc3868f6d041241f479d40e597e2320c1208c52818f03846f940a78046349c89f4069814e031c0c2843b03060ed4014806904ea03340ea891d1a4a22b413d8d26818f1cec0388029037e10ac1ef80cd04da031c3fe8bc517de159460440c787be2f1c5f88565181501a603f80a7076a01c401480690e76031c07280cd03aa24740df40e583b2247466b8cd50ff9031e31e8013018e08d40b440c787ae1cec10088ad06ee138c69391e105c101a61da844300d200a2061c1bf11521ff2034c5170ab218f439d8771038a030c55781f7229e10ec10b80688187139c25486070821029e03f80710b7e425c458932480ff0a9c0144071889e16fc0148033854e1862014c07100522ad40198073005216d403f802900e23b5c66b8cd5013706346ca407f8d3200a2019c00d005201c403f809900663eac34f8071005202647d78f111aa6113417b86470b7a3ed404d80bb008217ac731409b805201c464e800b0271026622685b50d36186203fc02900e2113402185c10176056403f869b0c8e1c9c560407f805201c40ac844d008602ec2e0800d0066327434f8ac0805301c40068159024a00a471e83cf00fd00a604d807100d605640928029040e0394063801f1f5600147d785a11aa6010c061868f11aa0a24215848b03063ecc05389e306ba173441587050be101fe04d8f5b0a3602646a9804f001a38f40e880e500e201ac0ac81250052081c0c8823301fe01c404d8d53009e3d6c0728fab005a01ac0ac81250052081c0638faf00fe020416f812f01ea0aec7cc40ff9aa63eac01683931f5e1e7c3d08783104a03fc1d740e58136354c03580c3001a01c403e844b0f1638f428d86b3116232440c8804f07be0fe487e82c102ed026e038806b02b20494014820701860034019807d08961e2c28d80e50135049603580c3001a01c464e86d11526067c072803309ae302410d8191050a1a944ea402983b626d40ed807100d6010c0618191031a44940f98029024a112c0b041259f5e3d0400281751a663eaa014c00502ea07cc7a08051046600a403580c3024201c450b821b0b76057409a861f024907ce0028175046600a403580c3001a0484038823d01ca3cec28d807d0d1e3ddc019842b043616ec0ae81350c3e2bd47bf910d26e20b043f38a9d1ed1076e03880f100d505e69879370818701c40028fad047a335c66a80c301e23de20aec00502ea08cc0a98280825f09847ce40e782b2428a03ac73b214501c6006815d00ea05e434f844900e210ac0978b3901ce07245f188db064a23a439d88b90352072c0c5814d207a11740d08fab15ea398a0d0c29b053e0aaa073c5712826039c6cd4179801a01d459c84cf014a07240b7cb510e8101d60bc800d167201d4267827f02ba1a940b74179801a2ce403a84cf014a2d44448815d07320a5c6b981830ae2125c0f080d480eb003459c807517c64b3a03ac00d00e201d4097cc9d01ce2fba03ac00d02ba17040388b3900ea236c09786470e7e0f9c0d0829f01ce05e46cd87710ebe06a420d81ca834300346ec80b1160e2c4c0c588b108ba03e20bcc00d05360a7c0738d9b0ae20d5a0bbce631f3207ec7ce415f85360a7c158412f8d3e057203ac00d02ba1a7c99840719672354c68a8177047600145f18d4a806701cc0198071178a2f1c03a844d000a252c11e8d4b01e3027c2bf83cf018901d603a809b800a252c11e83391a9501d617b86471796170411b403380e600cc5e28bc702021a7c002894b047a010c6a5809f04fe38f40c68b51224900ce03980e502021a7c002824f047a01d404d868f0065026e246827f02f6007a03ace331c6e146c70e83eb0672123400f407181ca0a7c14d807302f2076c226844100e2146c71e871318120682038c09b00e60a6c14f817903b611042268327017201c419581430e723fb401188d528ca0b1c116407180e60a6c14f81db089a0014285832701ca01c400f849900f6063c06a805903223fba038c09b0aa20c8c18e832708fe147405f831328ce0f24692935b01e2067482d8aed01160164097807500e240dc283886702be119c23186110a56107442b87910dda1bbc449865283b741a41ab417980e615c471e818f003e122c34792ab142904260bc810103b6042413c826f042202dc22580ad008604e410981d50446151c39c872f16c208a42b881428213076c0808179015a010c09c8005042607cc0844229931631744d2835284471104021813902b2319c5b04211815a010c0ea8bdb123a08440ac91248423010ca2280ad02721ce45b085710322050ca1388b120d104e62268c2f027107ce0d6844b03e31acc45888712119042602181d50202336c6b58f4f201e3f8c02893711db21f9c3f68571031a06443df87a5224a39d475285430052054c08483df108603c46e78d8a83b705e40218213015a003413b827b156e46fc03e826d000a)) (q (ReplayFast.packedGroup 6 0x1b4012808100320024014800d02ba03840588221041238842038e3680db020400c8025004200bc6574025810201b400c800900420f34014826d04e60e3413b82bd038e00340598241004a3ddc05ed3710b664c3a059c0b11df60f3478f8f051dfa0e4c30980510baa101c9b88fa70fce1fac3f682210f7e209440587a50e220b7419a8f17016601ec05e885907620c24363873f1e5102f62d783a51e520b0c0878db681670eb475285af1c9a0b0c7944081805202046c38273003200846d48dbd00a202046c380091be216cc1e6838d1bf217546194081801237c40108da90b6601b403f8019079a00a4040801f07d637d42da820d1b7a44746fc826f012f03349094081805200640048df1004236a42d9806d079a0f7c040820d1b7a51a41d6842b21e644746fc4081803200246f880211b5216cc1e681cd00da00a400c800900420f3403f8df11b5200346fa80811bf616f406380bd0fb61f843c2882b20fa278c6de842b04ea191c30d8124810316cc0e687db0f0a41f46de8209123237aa036c0210b2a008400c802900da070400680e104da2e2a036c09700120084002808100fe006401480c301ca0f7c6d481c1000a0834137826d1b7a01b45c5805101660fc49b840e580fe030c004848e8187008407281c0812f00840e08029018600240108019000a070403f802904d20582040cdf104b63c7a018c009010200a2010c0090052008401880818d461a74039403180520a640ee80210c56025c13387f7104200640188dbd00a2073c0048df1005a0e4c2e08217042637d46f58fbd20fa0fac2e885a508561f9c3f687ef0c8e20943d2885d0c1e0ebc0408ea50bee21642a786c70971025e0188019005205a410b8009005205d404680090052003403d80b102ee3ffc04b8e3704ee20dc15f82c11cea2bd480841778012063c014821307be01cc1f585d120fa05747198fdf0fd61fbc7bb827b04ee202c42f808f1fe20b7419a85711f9a1264160845b200a0cec386834b060d05d6109800d016205d47a58e211e9e3d1c2d2827b04da09dc4f18f531e763d2441585cd110617dc19a870d1e8a0b047aa417580a205d404b8e371fc609ec13b900f26e21fb43d28ea5106e0afc73a417580a20034058907d080e1fb40ae8e331fbe1e947bb82771d4a3fc473882bf066a3f320b9ced51db2101c74a4169803200be070800c804300640188009005e00a4002802100e601fc0b4816182c209bc13681731bf2361c6fa8dbd0cee013c059417384da003404b80e11a6638820b4c0e5004105866f8815d801a03841368e32812f0034070826d1c6d00be10b8028804300a410b8009000a025c0188021003234cc01740979be209247bb4031840200a2017cf7b049237d200ccd1500323f6c0048d670052003405882170402084c6b58d451ac217440188d2104ee359416e87c30fce20940178838806300a400c8fdb042e35ac1008d450ba200246b385a51a2a00340588d4b012e07441c98031210e01543f388250f0e05746b78279107200240178d6682bb20940e880091ace0e4c3098859055e356c017c2bf0582348c3ff8d70803300645e38bc500e9006668a80090052001414782691a8a00bc6b5826f003206b46b787e70c2221840bf402f8052096c10b8d3c803309b49ac8d208013006401780091be615c46cd40098012006401780e58052030e006826d190a15c40724009801200141248019005e23642b88304803300bc0148009000a00640e08dc50402084c15380210e12030c16582c1125e1f347b482491bcd006601482a7005e00a40068009000a09a4135826f04da03940ae801901c2013c6fc8dbd016618cc33b8df5042e17ec6d440b38c2202cc2ab874308b60b8424c87050c162d5c6fa4019805e00a40048005171638ec7188213042e030c71780191c6d057601780290012001468a8d6f1aca096c69e8213042e030c6b08d6b00330b040d98677003103966b480c71c6900be0048029008a03941538445089600bc0b0816902ba05d405b8191031a170c066826f04d209ac1368a77036a025463381cb09e2009c0b9417582ba156468b809f04d209b453b8c6682d30694072802f01990586072844b1dad05760ec845f0cb2319a09ad1f9038a03fe07f8603127103fe2b78d63127100be072844b088a00a40ea82170b8e056401780ff23f215bc6b18939025f02b463340ff805e0394225804502b2171c0148201042e02b40ea82a7088a030c36c83e100520b8439c86d312d23fb46d6897d04ee029a017c029054e1e2401786df018500be3c480e5089603fc01741278ea21d4a07fc56f2271039601480e50426015c45840e5808a02ec05091bf288a00a400480050f8e2d8468b8191230a143c48683df0b420a9c2b88497108609d43388d0f05c2174483e87051649030e004802900e3012c2e38213042e1d04397873305c2069c564406d9bf2096c79340698e4208aa005d1d3024640f4199400980520024034872f001609ec13b875d09c644e2005c0690e5e00a403f875f0aba0034005800900e2321403683bd019a030c0e2891d0402349c89c406d8e5e157425285bf0d1a4b5c323949907ce062c4f9406980fe0dac004400b801201fc2df802903b21874135826f02220daa004c5bf00121e241e283bf001610ec06640259e7609046de400980fe) (q (ReplayFast.packedGroup 6 0x142a004c02100aa01b40408059006200a4004821700e6084c01b90c30ae20dc202ac0210596015201bc021003200dc01480430012085c03980b702b2084c05681d512ca0604045827701ba035c1f98bc10932098c1ae82c11181022e00c802102b20024014821700e600dc0568043040200940c09429016e07544c6917b024e15c4170893912862652040c06d00520024010821700e600c40128201042604640b68af3245a126405a841b04ee4f840868c5c80db00a401080190012085c03982010211015600c8021057e01b40c8805480db00c400280250052008400482170402084c6b38d6f1ac235146b58d711ab60e4c2d58c7b0c2219dc0e7870d204d01560108037085600a40048217040205ca01bc02100aa0b2c15f803680ab006401480090042085c0398025008646fc05d80a1108607545ed891d0ae2065201bc029004200640188043288a084c6bf82d08063006401480090042085c03985c10062113430c4025801200a400c8021042e01cc34b80250b821134909402580520024010821704f209ec1378201042600143ca80251ace35846a28d6b00aa4d643f3882510720b0415f8d711a461c343ff863516ad009601480190042002410b807304de2d840ac8037025e1ce40124037814206e2012c00900320084014821704de08040028b61042600dc036800900520064010821704260804002826f04f61e545b0804f04f2317401282a903220b42012c009005200640108217042608040028037004a208c41687850f4e41f40468f451d4a0afc72a4037806e3f8a012c02500db3ffc1cf9010804b00140128f4b200a3f3483e82dd0e1a0afc3f583a11016082a01bcfdf1a663d1a012cd33075e3d1415f8c88804300a4010827500520064010826f004a1a4401b806d044216dc6608b6080db00a400c802104de1a4401b8d1716c2033401b8659001e0634028c5d912721d0438e8a530ae20b8201bc5b5012d0096014801900421924004829900e61a5c13d800d045609e417d80250c56113445386170b1200ac339846b006e41642b0816d093e007c190805100f63594186835280a3016440d8346806f01cc83482e0805719c43b18496804b0024014802104de00143e3890d1a1e34cc78f82431eed00860148021005609b4012402b805209a4010402580320094010822b00562f2c0148019001201cc080826b013e07640178b51006e25f43a084e31cfe0b2483184410172025449e403785c21c843a0402f820200a4004807304d63174002800d03b215c40b6849f0ada00bc02c807b003e122c207841309e6151c3ae8330805f002431a8172805735146908d3d0012359c01b85b3223a35ba012c021001200a410680251ace34f46b78d45006e16cc13680b2804b00a4106822100420064004826b04da009404c802f1e4e400c71d90311fce3d4c7fc802b009e0b7498781e6805f0884106826d004a0264002826b046202bc14c8611005e3c7c6268c5104be387478c8efd1e3a0e4c01685ab0fea013c2ea937105ba3a143f387eb0fda07b40c887bf10161e9472681531d4a0f8c1f483090dc603cc26d402f841a09b40128099000a00bc74a8b9526e100be106826d004a026400285ad005600bc3de911d041a31b41e7402f805638cc05e8e20804b3b5c0c891071ffa3c847a6900b11ea38d2010c019004a00c403680210b6a1864226900a804300240369003004a00c4010801900e6023c226801f0c3201442de8375005e405a036c0250062008400c8009005201b40408073089a2d4c96b808b03de09c415c8838811701b401280190012008404080730062113430c85bd1ae24b5c6b380370b663514115808b01674474690408b80322d4c0048d67237e010469183ef0616356a040c0091ace00dc2d98029044208346b08d45223a073469087db04ee1e140f48d6480db0094036800900e616d40188019019a1862036c0250062008400c80090052113404c86190b7a01b47ff80811ce2064476a4081a00a040c87387db0f0a41f47a5820905a901b600c8021004a00a42268099006218642de802b00da040c040802f2022407c3ed878520fa3d5410493b481030064018844d0c32512c2de800d013200241ef807b07d64114095816d0ec607d41778aad14d226ec02c406d80320264004806d003e0fac73a8191031d01b600480190062014422680991c8e1cec2b8813320d2138c28f82e112de072a028c44d16a62f6c2c480990082008c8df80a11086145c20784e7027100be33590e6804b008400c8009005200143e38755048600ac7bb8025005e3dec0bd8c03140e053a017cd03000a16b43aa820d223a343a012c02b000a16b413981791a1d00867938021004a00a400c8d3d1a2e0834687805126ba1fb43d28221149200bc1ef8b9f005215c406684be805f3a946bf8e4c804b002478f8021000a16ac7828d3d005224341f585cd0cee2c8477e8c0310fa216c3be861303de09c4045865306aa2bda010c0091e3e34f400c80af00520a64315803104ce1fdc3f990f7102e00840398f23089a0fac2e68619003e16f41db8f291d0a064472688b309661c3459483810ae20baa010c0991e4100660408019004a0084036802f1c3901b6059806d004a020400c800900420f34014800d02ba0384134826b04de16cc7108e2f1c6238ec98781e88167) (ReplayFast.packedGroup 6 0x3fb404a826f04d209ac1368457036a00fc0cb819903960594024816307f608aa01fc45703b2061411a8055007e0ff4076849880ab0154170875d09e639fc21281a30045015638e8068809f1d040ec8017042a084c14b82c1059609b40c28183066648b413588bf07da0412019c26b0ab2005c019804f006202b403a803708aa1d046b980af01dd013e00b8571032e066c6af91650596163a019c559042a087c0198031802e165430e86311e02062c2a4803119a900ce00b87630b3615c40cb819b1abe459416180810e55005e00b81d9013e09bc5a880330172013c3c58441089a1aac134826b04da06d403e8fed00da008c2738a7700aa0fb42b8805c80fb1e2c2ac855d09da156c1958499065a2e8c02080be80db005c019804f013e1134136844116a209ac13486ab02de1e2c05c842b04de07646338aaf28ee2f3c2c580550ee205b43b1848b00ba413c73f949506b218ec5278d2f1d2e34cc77040559b9e021c9f58e7f25d21d74196404f802e2f2c00b8033013e05bc02780d701de01f2027c04f002e00cc153832b013e05bc13580b903b209b41438b5100aa01b403e844500fe45c48448a6a80ff027c0ec8b511fda008c0c68c6709760a94921407da1161142036c1cb1a550156153826b02da09bc0ec832b05c209b43ae84e909e60fb41e78116809f005c04f86d902dd01060e5805c8067005c04f8b5100661d04a2c800901760ce4022804100aa1a9c38e832b1a562f3c1e780e121a5010600b809f0176010419c8b5100665164355826b04da422c04a81b50ee21d8c2b8804f061a0d6408d404f82da1584004807d28be013c036836d069a18d4372831a80fb0d0c1a3404f8012517c027806d82360dbc68f404f869a50941af40339796005a013c55f0ab2157401381ca802f005c0278033019a085c10a80d7003e01f4086806d23a61e2203ec04f0066005c06680d7003e003410a81dd1a8201ec10082170ab2111c39d812f00f900ce027816d0ab2005c03f82f7170e00cc0498039238e02ec28b813d1489024e17b8b87002e024c5e887750179024e004817d081a024a03fc0170185013e00b807f009e030e68b8103021a0854061801f0d6601b2027c07f009e06440c6801705ee2e1c019873f0e761a848c882f3019e00e410f80bb065202840a490cc819f2e1c0be8009017a024e0ef801f07d6353c11f8f2c80671704019407f809e063400b80cd02b202b410b821501ae363c00f807f0199013e0068017009e03340ee8217042a080406b8d41003e01ec03e407f821a01b40d880f280db01b4004407d88564edc7778e99089e083c775404f802e003c5ed804f0176247405093b70e762d22027c0171a7e350a00bc04f002e1a8c2268619008206442e0814b0271013e00b86a3089a18642de85c116a64b5c0a84017802e112c0f880170896011405d80a101262f6c4228009001e247403e8a17054e19644868d030f8e013c3e28ea10ae20f7c1fa8d891b1a116c2ad88bb0ce209d46a3893905c208ac39c859f0e0a009c03f819d019e1ebc44086af115617dc9ab857b0d963cdc12c8efe802f005c08085710f89040600b80cd17b6003c5a98659054e12fc6c4855b07a604041708383203241a401c821f072e247486688770e7217245644101819a36241e9855b17b6003c5a986590e5e0d045c690cd0546010403f8ba30442041203fc37f03962e6200bc0ad042e08541008043002e157439790cd224a10ac0c68108802f005c3a08733054e45941098215042e07540f1893900fe0b84460897705b101fe0218215042e07542b8856d032a417c08982bf003e01fc0b590e90dd6229424a407f842a00241098217010201fc0c489d9048e17ba03fc213042e09e41678701154a47c200bc0430426080410a8217015a075415387390b8a0b040ac86d9219a4494170848b123a060400f808100fe09dc13c833f1cfe005a03fc00903120cbc03f409988961fa201bc217020208540048099002a007c12e8036821b3e348168247200d04262d4863a8207085c68b4101920240b207fc00901fe00541228d4e81ff401c70182451f1903ce03880ef8dbe1e22072c1d503b20332070c4dd09ce361206bc0b9016e075410b8099156a171c22280d707aa24e430a40d7813206c410a83e1040207541bb841109ca145c03882cb0582098c693827b04ee25f417040a7813206c42e3804b0402085c10a81d506ee104428b83330596044c038863d014e09ec13b811105c1029e053813704de035a063c58d018d035e0ec83e10822179c49c9078818f12a44a040c3842e2fa420640bd8c8e2e1c4c040af83aa22c42e380ff2475025e04b80af00f23eaa05ac8e100f22d1c6fa40b3845e1d343bc40af812e01e412e8fc0813308545f240958d56025204bcddd1c02094c6f84095892e09b4137943c802b37fc68c8e03081a0052047c627275d023616a821d042e1b52045cd271cfe1c8a040c345117e0d4a03fcfd51aba0fac7eb407387d601dc11c82531f1501b66a78247006d0156206801f1a6e00dc12c82d6806f10cc814403197f2095c2c3402f861e196a014c3eb06b500966bc818880433efc1f58fc28033075438e8601057e1b0a004c02100fe078c01080190052085c036808100b208040128031001a07740578299001208c412f87f721ee1edc81b80ef005e)))) (q (q (ReplayFast.packedGroup 6 0x15c41924043805600340098033002a4cc446d88270b82191c1f38a150e7e00c40c58b1308ba068407c80b11bbd00ce015801300de00ac00980330ae2070a019c0430056004c2678033014a2d443a080150db20b82021c02b0026133c01980a516a21d0414280150ec6000406e8a3d211613dc27984750936070c16581cb058e419a019c02b002a00340098427139615c401985bb0b8e06da019c02b002600540068427139615c400080430a8a210c3388032808700ac0068013084e00544e585710002156c20584cf00661cbc8458548806700ac0068013084e00544e58571093607541708033006241a2015c01300560ce450a8013001200ac19c868f002a038c0388a93008602ec05081d517b6247401885711086294c17090690b760142015c057088e113c226873f0e760564015842b03aa0054004800d002601cc0948077157e06ac6d8807d003e01ec07e829f1f8e2bd47df407d82b2015c39d802b089a004c223807300ee2afc0ea81290e7e0054a20821b00fa03dc75c407d80120e2404640778012004c6d94073801236cc633405782b200ac021800900262a4c02b8739010a4494038c08f04a64eba036c1d5085e0b1c065870103fd015e015801300120054006838f0e821cbc02b823904a64ebc4da836b089606440d08f8b096608ca02bc7410e621cbc399801300560e3c0ea801500ae007c30390fb00da4bac03b848b05c21c144608ced058a08ca036c72f0086075400a85c7013224e40f2813505c1015e3a0872f002a0f7c02b836b0f11015e3a087310e5e1ccc0158013001209940ea801525d601dc1f589d70c020b842b888548057027c5a8804303aa00540098bcb0e821b4c16585c505821b64015819500ae0b8439b84eb0006410c01f8263039601a606c849880af027c5a88bcb0e820b2c009802b032a05642b88056807f14f401f4057a11615fc01fc19f08a100ae0c680c4802f00fc00b402183aa181c20640158042015c021802b0176028400a801306722a4c0908bdb123a1a3c0ac85490e62078c57589388057015c030802100861dd40098015024202dc954802b02de2f3c845806905961b4c16082c70b1629d44c184eb0cf65174131402b80ae0084009801502420024132802b0e82171436982c7184e2194075406982b203c2030c1b10061015e009801500d500ae00981210e621ccc01589d70a86027453a8073003d01563428ca480a71a1c6554021802a004c00480b3004206c404b8dbb08b2007c1f580b4804300540098009016622440188097099e35cc3ba80e900de1a9405a83eb003e4ba40108053039642b413e822c80a704645794021899e09fc11640158026190c01081590d321a7c02992cf002a002c964863080a7004ca208bd10039008634c864300261a7c0298031002b002401082510029014e34f873b02b21a6432180090026010c19c901d0062089411c8021881a007c0108d56803b002400e840d003e002402980551256008202ac92d0011014e1f581de809f16fc2248646807f002400f86b32662089a01bc5c10c3a4cc40558689019100ce19682e10bfe24e2018c8b11922015a015c5bb00a5009e255873f01f63652012cc471936291200ecf2f04963f0a00bc5c12662191c869835a8027005c009801d264a0094066813b0936009c24b86c9038216241e9873f0e764b5c453803101a200ac9ee8935023a2482018c013003a033400b813b038216240c99325004a126c39f875f0c160c640eb4027802e004c00e9325004a033409d849703824b5c1b98b8d04060b82012c013002e00749928571002e004c58d801d804a085400b801d033206142a2819b2926004c10b803102da1cfc2b8856f21fa009c02580328063075400b801d033206040cd81cb054e004c0128215042e40f4109922d0062009c57984990d92078448e403191621e242249090804b005c00e8199030606140cd9493054e075400983050e8208542b882c10666085c1098201207a0bd40128789116e0412012caf3091d00761538013002e0b2c00e93ed004a0c1410a857100e2050c109919f091d009639d801d808e0b2c15380ad03aa004c00b874102b2046415f811302460b1410a85c120a2002410080310a922abc0c28181031600cc01b803f009e007c02a8763010200740308277004901860c2815b1cfe263c19f401d801a09e413d801d1a5d015624c80ed01aa19c404582e0809f0a9c8ba84a311824ba4361898f05c2278403091e0807f484c0768497092a15b4a334037889252fa019c21503aa004c00b8027297e1e2430a80a6806305642a2861b082e4cbc21f8027881a03fc00f4013a116009c39d8013004e09ac1538733002e4fb4398872f03b21cac018873905c2180410181cb06320d4a018c0170ae21652009c02716a2004c153826f04da005ca4993ed03b20b2c018803308aa051401b4033802e15c40388dd280631cec013c03f004e02b40734027802e00fc30e8f0104da00cc0ec826b036a072c01381630106022449040278066005c01f861d1e0209b413581b5039609a413782a703b2013c01380310c6202540b2818b0c8a08ac42780c70c0e19ea013d11f054e09b40ec84df09de14ec2ad832b004e4ec439181991a0a24d456d812c809f1cfc01f40498c3a3c040e581190c6100fe01980170e82013c5ef87bb0b2a) (q (ReplayFast.packedGroup 6 0xb04369800500060f3c094805c800713ac2a0803f0006098c0ca80830ae2072c03482e0800b0024009800b28b2027c0b7828d040a0b0416385c5059608745a8842b0242003433a8775013a0054026805b010601741e784e900aa00fc02985a50d260d8c30780050ba2173463a4005800a0e4c0078cbb184231cc6068d0d03d6074c07a80350aae1f9c0608786801f094c31b8c6912ce121a002c00518d63064672400782b2003c3b087750016004c00b87390032001c00e87390016004c48b806100120a340908419040a02440f1920b12721a3c43d401d821600bc00840078032004c0058017001e245c15f80070016004c48b876102161ce409081e3062224e434781fc800f005c39c80130012002c48b821d00321cc415f8547001e01841468121278a02449058b53000e0ae200cc017001e002c009891700c200245ed805f00b605049754017801e1d843ba800b0026245c004821d15260a340908741219a36b416582c10dbe1b4c00a80870106148c44f8011030244941bd80d300da223a008c1cb1369003e0058013122e2a4c004828d02420cac007872f0ec61d046d682cb0582004400ac263027e24f2008c917040a016c19b400f8016004c48b800904320b840058013001e26d42b8808e801f0b84004800b0026245c10e800d05360a7c0af82a10836016400886e5059650940fa82da8017005c00a861d046a02a4845800b0026003c1cc80090e7600740738159003213a43a7864302ce07e200ec24d02290066054820502b200da00bc0150c3a08d400780090026156439d90a3049a000c0b68f0c802b004c0078015001e004c9678009043200f441388db0732005c39d873f0d3e006407d8023010600740c08056803b004c028401987ce22e499740178e76003c009882711b607dc34f800f00264b3c2e08009040a209c46d868b265e0f9c0518290802b0e141b082510472372a005c009001e004c10e800a801f2f2c004800f01ca190c066803902b2086432280b7002a021c0138022802b002400780cd089a113c0098015040a056410e842b002e3eb47df8f611e863f0c2e880191c5a421c3f388250e761cfc55f8fc70ffe36c200cc00f001203340ac82190c8a190c0728027072d005e009800d0012003c0728643019a11342278447002a08140ac8219043a191414f8017001200e41cb91e9023e3fb200bc365053e005c11c8f891c4a3cf47c685a50be63a9c386818d02ae3e4200bc09b1dad00561128ca704723352007c009007202ec0098025001208140ac80e30b822f6c00a8219043a064401c800f123a0bdc8df8b53002e4334274868906c5005e398873d12720b4415c800703f900560098a148013004c00a8009002e006400f80210c3216d42df801d0ae2285400b8bcb003d008600f801700122f2c066401f8012004c03540198012004c00c87330e760a2a00cc01700120054009806b1796006406685b50c31006600b8009002a004c5e58c47019a326c866804502aa41a4822849720c60b8428f8b8d070d005e00980091122002e96793a1049a01d2004c02b002e006420f800908aa115c23f800b0f11002600b8019083e156c010802b002a170431e873f001218c403a82c5033e0e9c229848105c1002600b8019083e156c39d8fed0056075400680130012109c229804b01a9002600c873b002e004c0158827077206040048a270e7e18f43158021002a0034240847f009e0b8402b801f030e212c25b938d07d60fa414f818b296e174c22e88970ed62eaa00cc021002e10ac01580150012003400980190052272c2b881c905c2126438283df000600cc31e873b009e10fc07388db144e23a44258549005a16bc0c583ad08ba1e3a019c51d03aa1d04399873123e603a430385c7159100a6015801300521cec39c84cf014a05ba014c0190042005c0158015006618f439f804f0052065c0cc8571058a0b848cf84988067004c0e48740805306140c08c810a76150400c8021002e00ac00a80090026170431e804f00ea289c425802909320e0c02b81711fb100a60098771091615b48948029003d006601080170056075400a800d0026109c01d80190a8214ec2a29247030606040c28a4d00ea114c31e8c8100ca002c19287890066015c2b7897b0bb61d5c19f80da803300ac00b803b001a004c213802103aa00540cb8199052e0b2c02385c1037e04c40ac8113058a473c00c802305c2019c03180650ade051c894822c80771cec3c9401983aa005c1bd80130e8207dc2e082c5135e25dc00c891480430754397802b0026005c3b181c90e82170431e89230ebe1574006803b252206ec0c08333037e0afc09187350c52209c0fb88b9135e109c010909e80771cbc0158013002e1d8c0e487410aba012401580130ec6015c3cc802b002e004c3b18057271a00540e4911f029a002439787410c7a10ac0068033009e212c474818b08ba2bd40d08b10806715140ea801308a60c940258789031600ec21a40178056005400680130066170499886472426236c413861b07ce010c3af8763002e01c42139253014628540d481cb01be147c018930080e300cc0158013002a4cc446d88270b82191c1f380430ec6484c30d88430146125c0ea818303c203b202bc1cb0649010e019802b00260054998804300a20054018804305c2126c1c1906880a3) (ReplayFast.packedGroup 3 0x6bc3c98030800f00140058013000622446b982cb066615c403740058006002c00988911ae60024146812102c6020c49040038012004c005828d02420564001800516ca290448b871f0e36027c1ca857e800b0564001800b0ebe004c0908009043a1b643a081a5000a0c6415b810a800b004c005815900061b643a081a50012048400291c70a3a0c5c4ca400582b2000c00586d90e82002410c800b0026056400181210ee200140c08a9306f6087414680b712ca08143b785430e7218142148ac90dea138428991e925d622ec24c400580820042001c013001601ac003800b0012516404f816f00260a3409082cb0b8a))) (q (ReplayFast.packedGroup 2 0x72c45a80a5211622ec2e58219121e0f7ca4982bf0e5e087405a800d000200c433a876f012e1be42fa887f10c6004414d8079037a1c3436782cd055a0ad425781068023004438686cb0d6a37547cd825d1f3100460de8fb504ba3f2a007c009000a002c0098003099e001c3a08b511e1a22446b9821d0ae2) (q (ReplayFast.packedGroup 1 0x2c0098003099e001c3a08b511e1a422c22a83fd23e50006009800b0242000c26780070e822d4400d8009051a45944488d73000a3c3449c83d5001e) (ReplayFast.packedGroup 0 0xb0026000c448800503c60002002c009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36450 : (runProg 6 (evenMask 217) (s36450,get4 s36450 0) p36450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6279 := (m.poolC false [15, 53] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h16 h22 h29 h40 h64 h72 h78 h84 h87 h90 h93 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u126 (R u90 (R u78 Z1564 78) 90) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7778 u94 94),(R u1 Z3 1)⟩,⟨(R u84 Z1016 84),(R Z4775 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1879,Z6094,Z1879,Z1879⟩,⟨(R u84 Z2663 84),Z7018,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z165 u20 20),Z3795,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1187 87),Z5014,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2077,(R Z6414 u94 94),Z2077,Z2077⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7295 u16 16),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z455,(R Z4032 u72 72),Z455,Z455⟩,⟨Z1423,Z5673,Z1423,Z1423⟩,⟨(R u43 Z2246 43),(R Z6660 u40 40),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3045 107),Z7411,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4571,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5813,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6885 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3315 128),(R Z7603 u94 94),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7808,(R u65 Z32 65)⟩,⟨(R u84 Z1033 84),(R Z4859 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u109 Z1924 109),Z6218,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2719 113),(R Z7086 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1221,Z5038,Z1221,Z1221⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6462,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u128 Z2881 128),(R Z7322 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u78 Z503 78),Z4096,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z5698,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u107 Z2278 107),(R Z6739 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u128 Z3091 128),(R (R Z7455 u40 40) u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4612,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,Z5844,Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z6928 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,Z7645,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1101 22),(R Z4879 u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1973,(R Z6280 u16 16),Z1973,Z1973⟩,⟨Z2772,Z7164,Z2772,Z2772⟩⟩,⟨⟨Z304,Z3868,Z304,Z304⟩,⟨(R u90 Z1342 90),Z5254,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2204 u110 110),(R Z6536 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u113 Z2937 113),(R Z7341 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z551 107),Z4220,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1492 29),Z5768,(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2324 109),(R Z6787 u40 40),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R Z7503 u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z809,Z4672,Z809,Z809⟩,⟨Z1779,Z5984,Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z6960,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3417,Z7669,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1117 22),(R Z4902 u72 72),(R u22 Z1117 22),(R u22 Z1117 22)⟩,⟨(R Z2017 u40 40),Z6336,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u87 Z2822 87),Z7224,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z354,(R Z3976 u72 72),Z354,Z354⟩,⟨Z1369,Z5298,Z1369,Z1369⟩,⟨(R u107 Z2228 107),(R Z6587 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2999,(R Z7370 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z592,Z4493,Z592,Z592⟩,⟨(R u87 Z1607 87),Z5790,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2435,(R Z6839 u94 94),Z2435,Z2435⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7572 u40 40),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4725,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1840,Z6046,Z1840,Z1840⟩,⟨(R u113 Z2612 113),Z6977,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3495,(R (R Z7735 u40 40) u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R (R Z7783 u40 40) u94 94),(R u65 Z19 65)⟩,⟨(R u84 Z1020 84),(R Z4779 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1884,(R Z6134 u94 94),Z1884,Z1884⟩,⟨(R u84 Z2673 84),Z7032,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u84 Z181 84),Z3811,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u87 Z1193 87),Z5018,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨(R u128 Z2868 128),(R (R Z7301 u16 16) u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4038 u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1437 u20 20) u26 26),Z5677,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u43 Z2250 43),Z6674,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3056,(R Z7417 u40 40),Z3056,Z3056⟩⟩,⟨⟨(R u109 Z659 109),Z4575,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 Z1669 128),Z5823,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u113 Z2510 113),(R Z6895 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3320,(R Z7612 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z7819 u40 40),(R u1 Z37 1)⟩,⟨(R u84 Z1038 84),(R Z4863 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1939,(R Z6244 u16 16),Z1939,Z1939⟩,⟨Z2731,Z7107,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z237 65),Z3843,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,Z5043,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6472 u40 40),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2885,(R Z7327 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z516 43),Z4105,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u84 Z1459 84),Z5706,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u45 Z2301 45),(R Z6767 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7459 u94 94),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z752,Z4628,Z752,Z752⟩,⟨Z1748,Z5854,Z1748,Z1748⟩,⟨(R u49 Z2527 49),(R Z6937 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,(R Z7652 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3684,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1105 22),(R Z4885 u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1981,Z6302,Z1981,Z1981⟩,⟨Z2787,(R Z7184 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z318,Z3882,Z318,Z318⟩,⟨(R u90 Z1349 90),Z5269,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2213 43),Z6550,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2960,(R (R Z7353 u16 16) u94 94),Z2960,Z2960⟩⟩,⟨⟨(R u107 Z558 107),Z4236,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u29 Z1575 29),Z5773,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6806,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R Z3235 u64 64),(R Z7531 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z819 78),Z4684,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1784,Z6000,Z1784,Z1784⟩,⟨Z2574,Z6964,Z2574,Z2574⟩,⟨Z3434,Z7678,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1175 87),Z4931,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2022,Z6354,Z2022,Z2022⟩,⟨(R u87 Z2829 87),Z7236,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4004 u72 72),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1397,Z5304,Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R Z6606 u40 40),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),(R Z7374 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z609,Z4500,Z609,Z609⟩,⟨(R u87 Z1618 87),Z5797,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6850 u40 40) u94 94),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3297 128),(R Z7579 u94 94),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z4739 u72 72),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1852,Z6056,Z1852,Z1852⟩,⟨Z2628,(R Z6986 u40 40),Z2628,Z2628⟩,⟨Z3501,(R Z7739 u94 94),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7789 u94 94),(R u65 Z23 65)⟩,⟨(R u84 Z1025 84),(R Z4839 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1888,Z6178,Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R (R Z7059 u16 16) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3823,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1197 87),Z5024,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2096,Z6434,Z2096,Z2096⟩,⟨Z2873,(R Z7307 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z486 78),(R Z4046 u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1443 90),Z5686,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2270 107),Z6718,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3073 u64 64),(R Z7425 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u78 Z708 78),Z4588,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1678,Z5828,Z1678,Z1678⟩,⟨(R u113 Z2514 113),(R Z6908 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3325,(R Z7621 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R Z4869 u72 72),Z1042,Z1042⟩,⟨Z1962,(R (R Z6258 u16 16) u94 94),Z1962,Z1962⟩,⟨Z2746,(R Z7137 u94 94),Z2746,Z2746⟩⟩,⟨⟨(R u22 Z263 22),Z3854,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1278 u26 26),Z5048,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2173,Z6486,Z2173,Z2173⟩,⟨(R u49 Z2895 49),(R Z7333 u16 16),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u43 Z525 43),Z4112,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u29 Z1472 29),Z5756,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2309 45),(R Z6772 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7475 u40 40),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z772,Z4645,Z772,Z772⟩,⟨Z1756,Z5861,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z6941,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3388,(R Z7656 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1109 22),(R Z4890 u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z1990 u110 110),(R Z6315 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2804,Z7203,Z2804,Z2804⟩⟩,⟨⟨(R u87 Z340 87),Z3886,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5279,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2219 43),(R Z6572 u94 94),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u126 Z2973 126),(R Z7360 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z568,Z4252,Z568,Z568⟩,⟨Z1582,Z5778,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6814,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3239 128),(R Z7535 u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4692,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1807,(R Z6008 u40 40),Z1807,Z1807⟩,⟨(R u49 Z2579 49),Z6968,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,(R Z7700 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z146,Z3763,Z146,Z146⟩,⟨(R u87 Z1179 87),Z4994,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2035,Z6382,Z2035,Z2035⟩,⟨(R u87 Z2833 87),(R Z7258 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z406,(R Z4012 u72 72),Z406,Z406⟩,⟨Z1408,Z5663,Z1408,Z1408⟩,⟨(R u107 Z2237 107),Z6616,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3028 107),(R (R Z7384 u16 16) u40 40),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z614,Z4554,Z614,Z614⟩,⟨Z1627,Z5802,Z1627,Z1627⟩,⟨(R u128 Z2481 128),(R Z6854 u94 94),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7593,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z4744 u72 72),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R Z1862 u40 40),(R Z6068 u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2649,(R Z7002 u94 94),Z2649,Z2649⟩,⟨Z3527,(R Z7769 u94 94),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R Z7797 u40 40),(R u65 Z27 65)⟩,⟨(R u84 Z1029 84),(R Z4844 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u45 Z1898 45),Z6204,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2712 113),(R Z7064 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3827,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1201,Z5030,Z1201,Z1201⟩,⟨(R Z2100 u72 72),Z6454,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u128 Z2877 128),(R (R Z7314 u16 16) u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4076,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1449,Z5693,Z1449,Z1449⟩,⟨(R u107 Z2274 107),(R Z6725 u40 40),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3078 u64 64),(R Z7444 u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z722 78) u94 94) u110 110),Z4603,(R (R (R u78 Z722 78) u94 94) u110 110),(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5836,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6920 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3333,(R Z7634 u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1097 22),(R Z4873 u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R Z1967 u40 40),(R (R Z6272 u16 16) u40 40),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u126 Z2762 126),(R Z7141 u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u78 Z291 78),Z3861,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1306 u93 93),Z5055,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2178,Z6514,Z2178,Z2178⟩,⟨Z2916,(R (R Z7337 u16 16) u40 40),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z542 107),Z4208,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1479 29),Z5762,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2320 109),Z6780,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u126 Z3185 126) 128),Z7489,(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨Z776,Z4652,Z776,Z776⟩,⟨Z1772,Z5870,Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z6947,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3399,Z7662,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1113 22),(R Z4895 u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z1995 u110 110),Z6322,(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2812 u23 23),Z7215,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z344,Z3954,Z344,Z344⟩,⟨Z1361,Z5284,Z1361,Z1361⟩,⟨(R u43 Z2224 43),(R Z6582 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R Z7365 u16 16) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z588 u16 16),Z4480,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1591,Z5783,Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6825,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u128 Z3246 128),Z7568,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4708,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z6030,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z6973 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3467,Z7708,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z156,Z3773,Z156,Z156⟩,⟨(R u87 Z1183 87),Z4999,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2046,Z6402,Z2046,Z2046⟩,⟨Z2844,(R Z7262 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),(R Z4023 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z5667,Z1412,Z1412⟩,⟨(R u107 Z2241 107),Z6646,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3037 107),(R Z7392 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,Z4564,Z618,Z618⟩,⟨(R Z1647 u64 64),Z5807,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2495 49),(R Z6869 u40 40),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 (R u126 Z3306 126) 128),(R (R Z7599 u40 40) u94 94),(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4748 u72 72),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1874,(R Z6078 u40 40),Z1874,Z1874⟩,⟨(R Z2653 u20 20),(R Z7006 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3545,(R Z7773 u94 94),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R Z7779 u94 94),(R u1 Z9 1)⟩,⟨(R u84 Z1017 84),(R Z4776 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1880,(R Z6108 u16 16),Z1880,Z1880⟩,⟨(R u84 Z2664 84),(R Z7022 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 Z175 84),Z3799,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u87 Z1188 87),Z5015,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2078,(R Z6416 u94 94),Z2078,Z2078⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7297 u16 16),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z459,(R Z4034 u72 72),Z459,Z459⟩,⟨Z1432,Z5674,Z1432,Z1432⟩,⟨(R u43 Z2247 43),(R Z6662 u40 40),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3047,Z7413,Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4572,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u128 Z1658 128),Z5815,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2507 113),Z6886,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z7605,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7809,(R u65 Z34 65)⟩,⟨(R u84 Z1034 84),(R Z4860 u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u109 Z1925 109),(R Z6234 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2720 113),(R Z7098 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3832,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1226 u20 20) u23 23),Z5039,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6464,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2882,(R (R Z7323 u16 16) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4100,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1455 90),Z5701,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2294,(R Z6755 u94 94),Z2294,Z2294⟩,⟨Z3102,(R Z7456 u94 94),Z3102,Z3102⟩⟩,⟨⟨(R Z748 u16 16),Z4618,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1744,Z5849,Z1744,Z1744⟩,⟨(R u49 Z2524 49),Z6933,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z7646 u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3680,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1102 22),(R Z4880 u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1975,Z6294,Z1975,Z1975⟩,⟨(R u126 Z2774 126),(R Z7175 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z305,Z3875,Z305,Z305⟩,⟨(R u90 Z1343 90),Z5255,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2206 u110 110),Z6540,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2942,(R (R Z7344 u16 16) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z554 107),Z4224,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 (R u22 Z1521 22) 29),Z5769,(R u29 (R u22 Z1521 22) 29),(R u29 (R u22 Z1521 22) 29)⟩,⟨(R u109 Z2325 109),Z6789,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R Z7506 u40 40),Z3211,Z3211⟩⟩,⟨⟨Z810,Z4674,Z810,Z810⟩,⟨Z1780,Z5990,Z1780,Z1780⟩,⟨(R u113 Z2556 113),Z6961,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3418,(R Z7673 u40 40),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3739,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1118 22),Z4925,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R Z2018 u40 40),Z6338,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u87 Z2823 87),(R Z7229 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z356,(R Z3983 u72 72),Z356,Z356⟩,⟨Z1383,Z5299,Z1383,Z1383⟩,⟨(R u107 Z2229 107),(R Z6588 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3002 43),(R (R Z7371 u16 16) u40 40),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z602,Z4495,Z602,Z602⟩,⟨(R u87 Z1615 87),Z5793,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6842 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7573,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4727,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1841,Z6050,Z1841,Z1841⟩,⟨(R u113 Z2613 113),Z6978,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3496,(R Z7736 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R (R Z7784 u40 40) u94 94),(R u65 Z20 65)⟩,⟨(R u84 Z1021 84),(R Z4780 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1885,(R Z6136 u94 94),Z1885,Z1885⟩,⟨(R u84 Z2674 84),(R Z7053 u16 16),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z182,Z3813,Z182,Z182⟩,⟨(R u87 Z1194 87),Z5020,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2086,(R Z6426 u40 40),Z2086,Z2086⟩,⟨Z2869,(R Z7302 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R Z483 u26 26),(R Z4039 u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1440 90),Z5679,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2251 43),Z6682,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3061,Z7418,Z3061,Z3061⟩⟩,⟨⟨(R u78 Z698 78),Z4576,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u128 Z1670 128),Z5824,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2511 113),Z6897,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3322,Z7614,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,Z7828,(R u1 Z38 1)⟩,⟨(R u84 Z1039 84),(R Z4864 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1943,(R Z6246 u16 16),Z1943,Z1943⟩,⟨Z2734,(R Z7109 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z3845,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1266 29),Z5044,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6474,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2886 128),(R Z7328 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u43 Z519 43),Z4106,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1467 29),Z5753,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u45 Z2306 45),(R Z6768 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7464,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z753,Z4632,Z753,Z753⟩,⟨Z1749,Z5856,Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z6938,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,(R Z7653 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3686,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1106 22),(R Z4886 u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1982,Z6304,Z1982,Z1982⟩,⟨Z2790,Z7189,Z2790,Z2790⟩⟩,⟨⟨(R Z321 u23 23),Z3883,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u90 Z1353 90),Z5273,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2214 43),Z6554,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7354 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z559,Z4238,Z559,Z559⟩,⟨(R u29 Z1576 29),Z5774,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2330 45),(R Z6809 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3236 u64 64),(R Z7532 u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z828 u72 72),Z4689,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u43 Z1789 43),(R Z6005 u40 40),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,(R Z6965 u40 40),Z2575,Z2575⟩,⟨Z3437,Z7683,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1176 87),Z4933,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2025,(R Z6366 u94 94),Z2025,Z2025⟩,⟨Z2830,(R Z7248 u94 94),Z2830,Z2830⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4009 u72 72),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1398,Z5306,Z1398,Z1398⟩,⟨(R u107 Z2234 107),(R Z6608 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3011 43),(R (R Z7377 u16 16) u40 40),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z610,Z4504,Z610,Z610⟩,⟨(R Z1621 u93 93),Z5798,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6851 u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3298 128),Z7584,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z4741 u72 72),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1853,Z6058,Z1853,Z1853⟩,⟨Z2633,(R Z6992 u94 94),Z2633,Z2633⟩,⟨Z3503,Z7741,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7791 u94 94),(R u65 Z24 65)⟩,⟨(R u84 Z1026 84),(R Z4840 u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1889,Z6182,Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R Z7060 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z194,Z3824,Z194,Z194⟩,⟨(R u87 Z1198 87),Z5025,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2097 u72 72),Z6438,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u128 Z2874 128),(R Z7308 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4047 u72 72),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u84 Z1444 84),Z5689,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2271 107),Z6719,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3074 u64 64),(R Z7428 u40 40),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z4592,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5829,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6911 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3326,Z7623,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 (R u22 Z1050 22) 29),(R Z4870 u72 72),(R u29 (R u22 Z1050 22) 29),(R u29 (R u22 Z1050 22) 29)⟩,⟨(R Z1964 u40 40),(R (R Z6260 u16 16) u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u22 Z2747 22),(R Z7138 u94 94),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u22 Z266 22),Z3858,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨(R u90 Z1283 90),Z5050,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2175,Z6494,Z2175,Z2175⟩,⟨(R u49 Z2898 49),(R (R Z7334 u16 16) u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z530 43),Z4118,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u29 Z1473 29),Z5757,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2310 45),(R (R Z6773 u16 16) u40 40),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7479,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z773,Z4646,Z773,Z773⟩,⟨Z1768,Z5863,Z1768,Z1768⟩,⟨(R u49 Z2532 49),Z6942,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3392,(R Z7657 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1110 22),(R Z4891 u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z1991 u110 110),(R Z6316 u94 94),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R Z2809 u23 23),Z7205,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z341,(R Z3895 u72 72),Z341,Z341⟩,⟨(R (R u90 Z1358 90) u94 94),Z5280,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2221 43),(R Z6574 u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7362 u16 16) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z579,Z4474,Z579,Z579⟩,⟨(R u29 Z1584 29),Z5779,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6820 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 Z3241 128),(R Z7536 u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4694,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),Z6010,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2587 49),Z6969,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3463,(R Z7701 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z148,Z3764,Z148,Z148⟩,⟨(R u87 Z1180 87),Z4996,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2038,Z6386,Z2038,Z2038⟩,⟨Z2834,(R (R Z7259 u40 40) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z408 1),(R Z4015 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1409,Z5664,Z1409,Z1409⟩,⟨(R u107 Z2238 107),(R Z6630 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3031 107),(R (R Z7385 u16 16) u40 40),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z615,Z4556,Z615,Z615⟩,⟨Z1630,Z5803,Z1630,Z1630⟩,⟨(R Z2483 u110 110),(R Z6857 u40 40),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨(R u128 (R u126 Z3303 126) 128),Z7594,(R u128 (R u126 Z3303 126) 128),(R u128 (R u126 Z3303 126) 128)⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z4745 u72 72),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R Z1863 u40 40),Z6070,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2650 u20 20),(R (R Z7003 u40 40) u94 94),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3528,(R (R Z7770 u40 40) u94 94),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z7799,(R u65 Z28 65)⟩,⟨(R u84 Z1030 84),(R Z4845 u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u45 Z1904 45),Z6206,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2713 113),Z7069,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1215 22),Z5032,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R Z2101 u72 72),Z6456,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2878,(R Z7316 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z498 78),Z4084,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5694,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2275 107),Z6727,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3079 128),Z7449,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),Z4604,(R (R (R u78 Z723 78) u94 94) u110 110),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5838,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3337,Z7639,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1098 22),(R Z4875 u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R Z1969 u40 40),(R Z6277 u16 16),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2763,(R Z7142 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3863,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u90 Z1335 90),Z5248,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2201,Z6518,Z2201,Z2201⟩,⟨(R u113 Z2924 113),(R Z7338 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4214,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u29 Z1483 29),Z5764,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z6781,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u126 Z3186 126) 128),(R Z7492 u94 94),(R u128 (R u126 Z3186 126) 128),(R u128 (R u126 Z3186 126) 128)⟩⟩,⟨⟨(R u78 Z804 78),Z4656,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1774,Z5974,Z1774,Z1774⟩,⟨(R u113 Z2552 113),Z6949,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3401,Z7663,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1114 22),(R Z4897 u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1996,(R Z6326 u40 40),Z1996,Z1996⟩,⟨(R Z2813 u23 23),(R Z7218 u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),Z3970,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1362,Z5286,Z1362,Z1362⟩,⟨(R u43 Z2225 43),(R Z6584 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2989 126),(R (R Z7366 u16 16) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z589,Z4484,Z589,Z589⟩,⟨(R u87 Z1603 87),Z5785,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6830 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3250,(R Z7569 u94 94),Z3250,Z3250⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4712,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R Z6040 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z6974,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3488,(R Z7719 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3774,Z159,Z159⟩,⟨(R u87 Z1184 87),Z5001,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2047,Z6404,Z2047,Z2047⟩,⟨Z2847,(R Z7279 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z437 65),(R Z4026 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,Z5668,Z1413,Z1413⟩,⟨(R u43 Z2243 43),(R Z6654 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3041 107),Z7398,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4568,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5808,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),(R Z6870 u40 40),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3307 128),(R Z7600 u94 94),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4750 u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1875,Z6082,Z1875,Z1875⟩,⟨(R Z2654 u20 20),(R Z7007 u94 94),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3547,(R Z7774 u94 94),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R Z7780 u94 94),(R u1 Z12 1)⟩,⟨(R u84 Z1018 84),(R Z4777 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1881,Z6110,Z1881,Z1881⟩,⟨(R u84 Z2669 84),(R Z7023 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z176,Z3800,Z176,Z176⟩,⟨(R u87 Z1190 87),Z5016,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,Z6418,Z2080,Z2080⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7298 u16 16) u94 94),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z463,(R Z4035 u72 72),Z463,Z463⟩,⟨(R (R Z1434 u20 20) u26 26),Z5675,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2248 43),(R Z6664 u40 40),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3052,(R Z7414 u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4573,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u128 Z1660 128),Z5817,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u113 Z2508 113),Z6888,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,Z7607,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7812,Z35⟩,⟨(R u84 Z1036 84),(R Z4861 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u109 Z1930 109),(R Z6236 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),(R Z7101 u40 40),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3833,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5041,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6466,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u128 Z2883 128),(R Z7325 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u90 Z505 90),Z4102,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u84 Z1456 84),Z5702,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2299 45),(R Z6758 u40 40),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,(R Z7457 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z749 u16 16),Z4620,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1745,Z5851,Z1745,Z1745⟩,⟨(R u49 Z2525 49),Z6934,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,Z7648,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3682,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1103 22),(R Z4882 u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1976,Z6298,Z1976,Z1976⟩,⟨(R u126 Z2777 126),(R Z7176 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z309,Z3880,Z309,Z309⟩,⟨(R u90 Z1347 90),Z5257,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2210 43),Z6542,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z7349 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z556 107),Z4228,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1572,Z5770,Z1572,Z1572⟩,⟨(R u109 Z2326 109),(R Z6797 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R Z7513 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z815 78),Z4676,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1781,(R Z5994 u94 94),Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z6962 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3427,(R Z7674 u40 40),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1120 22),Z4927,(R u22 Z1120 22),(R u22 Z1120 22)⟩,⟨(R Z2020 u40 40),Z6342,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2827,(R Z7232 u40 40),Z2827,Z2827⟩⟩,⟨⟨Z359,(R Z3984 u72 72),Z359,Z359⟩,⟨Z1384,Z5300,Z1384,Z1384⟩,⟨(R u107 Z2230 107),(R Z6590 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),(R Z7372 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z603,Z4496,Z603,Z603⟩,⟨(R u87 Z1616 87),Z5795,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6848 u94 94),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u128 (R u126 Z3294 126) 128),Z7574,(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨Z936,Z4728,Z936,Z936⟩,⟨Z1847,Z6052,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6980,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3498,(R Z7737 u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7787 u94 94),(R u65 Z21 65)⟩,⟨(R u84 Z1022 84),(R Z4781 u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1886,Z6154,Z1886,Z1886⟩,⟨Z2675,(R Z7056 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R u84 Z183 84),Z3818,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1195 87),Z5022,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2087,(R Z6428 u40 40),Z2087,Z2087⟩,⟨Z2870,(R Z7303 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4040 u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5681,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u43 Z2252 43),Z6690,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3067,Z7419,Z3067,Z3067⟩⟩,⟨⟨(R u78 Z699 78),Z4580,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u128 Z1671 128),Z5825,(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u113 Z2512 113),Z6904,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3323,(R Z7618 u40 40),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R Z7833 u40 40),(R u1 Z39 1)⟩,⟨(R u84 Z1040 84),(R Z4865 u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1949,(R Z6248 u16 16),Z1949,Z1949⟩,⟨Z2737,(R Z7112 u40 40),Z2737,Z2737⟩⟩,⟨⟨Z244,Z3847,Z244,Z244⟩,⟨(R u29 Z1267 29),Z5046,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2155,Z6478,Z2155,Z2155⟩,⟨Z2889,(R Z7330 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u43 Z521 43),Z4107,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u29 Z1468 29),Z5754,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2307 45),(R (R Z6770 u16 16) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7468 u40 40),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z756,Z4636,Z756,Z756⟩,⟨Z1754,Z5857,Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z6939,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,(R (R Z7654 u40 40) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3688,Z88,Z88⟩,⟨(R u22 Z1107 22),(R Z4888 u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1985,(R Z6313 u94 94),Z1985,Z1985⟩,⟨Z2795,(R Z7193 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R Z323 u23 23),Z3884,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5276,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2216 43),Z6562,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7355 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z565,Z4240,Z565,Z565⟩,⟨Z1578,Z5775,Z1578,Z1578⟩,⟨(R u45 Z2331 45),Z6810,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R (R Z7533 u40 40) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4690,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1801 43),(R Z6006 u40 40),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2576 49),Z6966,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3439,(R Z7698 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3761,Z139,Z139⟩,⟨(R u87 Z1177 87),Z4934,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2029,(R Z6368 u94 94),Z2029,Z2029⟩,⟨(R u87 Z2831 87),(R Z7251 u40 40),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4010 u72 72),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1399,Z5307,Z1399,Z1399⟩,⟨(R u107 Z2235 107),Z6612,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u43 Z3018 43),(R Z7379 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z612,Z4509,Z612,Z612⟩,⟨Z1625,Z5799,Z1625,Z1625⟩,⟨(R u128 Z2478 128),(R Z6852 u94 94),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 Z3299 128),(R Z7588 u94 94),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R Z960 u20 20),(R Z4742 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1858 u40 40),Z6062,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2639,Z6997,Z2639,Z2639⟩,⟨Z3505,(R Z7748 u40 40),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7792 u94 94),(R u65 Z25 65)⟩,⟨(R u84 Z1027 84),(R Z4841 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1890,Z6186,Z1890,Z1890⟩,⟨Z2705,(R (R Z7062 u16 16) u40 40),Z2705,Z2705⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1199 87),Z5026,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2098 u72 72),Z6442,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u128 Z2875 128),(R (R Z7311 u16 16) u94 94),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4048 u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u84 Z1447 84),Z5690,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2272 107),(R Z6722 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3075 u64 64),Z7430,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4600,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5831,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6917 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3327,Z7627,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z4871 u72 72),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R Z1965 u40 40),(R Z6264 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u22 Z2750 22),(R (R Z7139 u40 40) u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z269 u14 14),Z3859,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u90 Z1284 90),Z5051,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2176,(R Z6498 u94 94),Z2176,Z2176⟩,⟨(R u49 Z2902 49),(R Z7335 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4120,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 Z1477 29),Z5758,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2311 45),(R Z6775 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3143 109),Z7483,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z774,Z4647,Z774,Z774⟩,⟨Z1770,Z5865,Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z6943,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,(R Z7658 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1111 22),(R Z4893 u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z1993 u110 110),Z6318,(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R Z2810 u23 23),(R Z7206 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z342 87),Z3926,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5281,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2222 43),(R (R Z6578 u40 40) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 Z2983 126),(R (R Z7363 u16 16) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4476,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1585 29),Z5780,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6822,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 Z3242 128),(R Z7537 u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4696,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z6014,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z6971,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,Z7705,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z152,Z3765,Z152,Z152⟩,⟨(R u87 Z1181 87),Z4997,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2043,Z6390,Z2043,Z2043⟩,⟨Z2840,(R Z7260 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z414 1),(R Z4016 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,Z5665,Z1410,Z1410⟩,⟨(R u107 Z2239 107),Z6634,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3033 107),(R Z7388 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z616,Z4558,Z616,Z616⟩,⟨Z1636,Z5804,Z1636,Z1636⟩,⟨(R u49 Z2490 49),Z6859,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7597 u94 94),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u84 Z970 84),(R Z4746 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1864,Z6072,Z1864,Z1864⟩,⟨(R Z2651 u20 20),(R Z7004 u94 94),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3530,(R Z7771 u94 94),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7803 u40 40),(R u65 Z29 65)⟩,⟨(R u84 Z1031 84),(R Z4846 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z1905 45),(R Z6210 u40 40),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2714 113),(R Z7073 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1216 22),Z5035,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6458 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,(R Z7320 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u90 Z499 90),Z4088,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1451 90),Z5695,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2276 107),(R Z6732 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u128 Z3089 128),(R Z7453 u94 94),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z724,Z4606,Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5840,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6924 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3339,(R Z7643 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1099 22),(R Z4877 u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1970,(R Z6278 u16 16),Z1970,Z1970⟩,⟨(R u126 Z2768 126),(R Z7152 u40 40),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R u90 Z1336 90),Z5249,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2202 u110 110),Z6526,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u113 Z2928 113),(R Z7339 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4216,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 Z1489 29),Z5765,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u109 Z2322 109),(R Z6784 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3189 126),(R Z7495 u40 40),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u78 Z806 78),Z4664,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1775,Z5978,Z1775,Z1775⟩,⟨(R u113 Z2553 113),(R Z6950 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3412,Z7664,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1115 22),(R Z4898 u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2008,(R Z6328 u40 40),Z2008,Z2008⟩,⟨(R u87 Z2817 87),(R Z7221 u40 40),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z346 87),(R Z3974 u72 72),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1365,Z5288,Z1365,Z1365⟩,⟨(R u107 Z2226 107),(R Z6585 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7367 u16 16) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z590 u16 16),Z4488,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1604,Z5787,Z1604,Z1604⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6831,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3263,Z7570,Z3263,Z3263⟩⟩,⟨⟨Z883,Z4718,Z883,Z883⟩,⟨(R u107 Z1830 107),Z6042,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),Z6975,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3489,(R Z7733 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3793,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u87 Z1185 87),Z5012,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,Z6406,Z2048,Z2048⟩,⟨Z2853,(R Z7293 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),(R Z4028 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,Z5669,Z1419,Z1419⟩,⟨(R u43 Z2244 43),(R Z6656 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3042 107),(R Z7402 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4569,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5810,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2499 49),(R Z6871 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u128 Z3308 128),(R Z7601 u94 94),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4772 u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1876,Z6086,Z1876,Z1876⟩,⟨(R u84 Z2661 84),Z7012,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3553,(R (R Z7776 u40 40) u94 94),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R (R Z7782 u40 40) u94 94),(R u1 Z18 1)⟩,⟨(R u84 Z1019 84),(R Z4778 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1882,Z6118,Z1882,Z1882⟩,⟨(R u84 Z2670 84),Z7027,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3806,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1191 87),Z5017,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2081,Z6420,Z2081,Z2081⟩,⟨Z2867,(R Z7299 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z474,(R Z4036 u72 72),Z474,Z474⟩,⟨(R (R Z1435 u20 20) u26 26),Z5676,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2249 43),(R Z6666 u40 40),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3054,Z7415,Z3054,Z3054⟩⟩,⟨⟨(R u109 Z657 109),Z4574,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1661 128),Z5822,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2509 113),(R Z6892 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3319,Z7608,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R Z7818 u40 40),(R u1 Z36 1)⟩,⟨(R u84 Z1037 84),(R Z4862 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u109 Z1931 109),(R Z6242 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),Z7103,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3842,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 (R u84 Z1234 84) 87),Z5042,(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6470 u40 40),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2884 128),(R (R Z7326 u16 16) u40 40),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,⟨Z1458,Z5704,Z1458,Z1458⟩,⟨(R u45 Z2300 45),(R Z6766 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3117 45),(R Z7458 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z750,Z4626,Z750,Z750⟩,⟨Z1746,Z5853,Z1746,Z1746⟩,⟨(R u49 Z2526 49),Z6936,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,Z7650,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3683,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1104 22),(R Z4883 u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1979,Z6300,Z1979,Z1979⟩,⟨(R Z2783 u86 86),(R (R Z7179 u16 16) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,⟨(R u90 Z1348 90),Z5268,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2212 43),(R Z6546 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2949,(R Z7350 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z557 107),Z4232,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u29 Z1573 29),Z5771,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2327 109),(R Z6800 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3234 u64 64),(R Z7522 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z816 78),Z4680,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1782,(R Z5996 u94 94),Z1782,Z1782⟩,⟨(R u113 Z2558 113),Z6963,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3432,(R Z7676 u40 40),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1121 22),Z4928,(R u22 Z1121 22),(R u22 Z1121 22)⟩,⟨(R Z2021 u40 40),Z6350,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u87 Z2828 87),Z7234,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z365,(R Z4003 u72 72),Z365,Z365⟩,⟨Z1385,Z5303,Z1385,Z1385⟩,⟨(R u107 Z2232 107),(R Z6594 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3007 43),(R Z7373 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z608,Z4498,Z608,Z608⟩,⟨Z1617,Z5796,Z1617,Z1617⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6849 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3295 128),Z7576,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z4734 u72 72),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1851,Z6054,Z1851,Z1851⟩,⟨Z2626,(R Z6983 u94 94),Z2626,Z2626⟩,⟨Z3500,(R Z7738 u94 94),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7788 u94 94),(R u65 Z22 65)⟩,⟨(R u84 Z1024 84),(R Z4783 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1887,Z6156,Z1887,Z1887⟩,⟨Z2681,(R Z7058 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z187 84),Z3820,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u87 Z1196 87),Z5023,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2092,Z6430,Z2092,Z2092⟩,⟨(R u128 Z2871 128),(R Z7304 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4045 u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1442 90),Z5683,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2269 107),(R Z6715 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3072,Z7420,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z702 78),Z4586,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1672 u94 94),Z5827,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2513 113),Z6905,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3324,(R Z7619 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R Z7834 u40 40),(R u1 Z41 1)⟩,⟨(R u84 Z1041 84),(R Z4867 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1960,(R Z6256 u16 16),Z1960,Z1960⟩,⟨(R u22 Z2738 22),(R Z7128 u94 94),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨(R u29 Z1273 29),Z5047,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2172,Z6480,Z2172,Z2172⟩,⟨Z2893,(R Z7332 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z522 43),Z4108,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1471 29),Z5755,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2308 45),(R Z6771 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7474 u40 40),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z767,Z4640,Z767,Z767⟩,⟨Z1755,Z5859,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6940 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3385,(R Z7655 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1108 22),(R Z4889 u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1988,(R Z6314 u94 94),Z1988,Z1988⟩,⟨Z2801,Z7199,Z2801,Z2801⟩⟩,⟨⟨(R Z326 u23 23),Z3885,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5278,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2218 43),(R Z6570 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7358 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z567,Z4244,Z567,Z567⟩,⟨Z1579,Z5776,Z1579,Z1579⟩,⟨(R u45 Z2334 45),(R Z6812 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3238 128),(R Z7534 u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4691,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1802 43),(R Z6007 u40 40),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2578 49),Z6967,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,(R (R Z7699 u40 40) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R u87 Z1178 87),Z4993,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2032,Z6372,Z2032,Z2032⟩,⟨(R u87 Z2832 87),(R Z7257 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4011 u72 72),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1407,Z5309,Z1407,Z1407⟩,⟨(R u107 Z2236 107),Z6614,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3019 43),(R (R Z7383 u16 16) u40 40),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z613,Z4512,Z613,Z613⟩,⟨Z1626,Z5801,Z1626,Z1626⟩,⟨(R u128 Z2480 128),(R Z6853 u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7591 u40 40),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z4743 u72 72),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R Z1859 u40 40),(R Z6066 u94 94),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2645,(R Z7001 u94 94),Z2645,Z2645⟩,⟨Z3506,(R Z7754 u40 40),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7794 u94 94),(R u65 Z26 65)⟩,⟨(R u84 Z1028 84),(R Z4843 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u45 Z1892 45),(R Z6198 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),(R Z7063 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3826,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1200 87),Z5028,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2099 u72 72),Z6450,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2876,(R Z7312 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z496 78),Z4056,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u84 Z1448 84),Z5692,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u107 Z2273 107),Z6724,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3077 u64 64),(R Z7435 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u94 94) u110 110),Z4601,(R (R (R u78 Z721 78) u94 94) u110 110),(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5834,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6919 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,Z7628,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1096 22),(R Z4872 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1966 u40 40),(R (R Z6270 u16 16) u40 40),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R Z2755 u62 62),(R Z7140 u94 94),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u78 Z282 78),Z3860,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1290 90),Z5053,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2177,(R Z6510 u40 40),Z2177,Z2177⟩,⟨(R u49 Z2908 49),(R Z7336 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z533,Z4206,Z533,Z533⟩,⟨(R u29 Z1478 29),Z5760,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2312 45),(R Z6777 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3145 109),Z7484,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z775,Z4648,Z775,Z775⟩,⟨Z1771,Z5867,Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z6946,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3397,(R Z7661 u40 40),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1112 22),(R Z4894 u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R Z1994 u110 110),Z6320,(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R Z2811 u23 23),(R Z7209 u40 40),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),Z3934,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1360,Z5282,Z1360,Z1360⟩,⟨(R u43 Z2223 43),(R (R Z6580 u40 40) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2984 126),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4478,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1588 29),Z5782,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6823 u40 40),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 Z3244 128),Z7567,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4700,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),Z6022,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),Z6972,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3465,Z7707,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z154,Z3767,Z154,Z154⟩,⟨(R u87 Z1182 87),Z4998,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2044,Z6394,Z2044,Z2044⟩,⟨Z2841,(R Z7261 u94 94),Z2841,Z2841⟩⟩,⟨⟨Z429,(R Z4020 u72 72),Z429,Z429⟩,⟨Z1411,Z5666,Z1411,Z1411⟩,⟨(R u107 Z2240 107),Z6638,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3035 107),(R Z7389 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z617,Z4560,Z617,Z617⟩,⟨(R Z1646 u16 16),Z5806,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2492 49),(R Z6863 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 (R u126 Z3305 126) 128),(R Z7598 u94 94),(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨(R u84 Z971 84),(R Z4747 u72 72),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1869,Z6074,Z1869,Z1869⟩,⟨(R Z2652 u20 20),(R Z7005 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3533,(R Z7772 u94 94),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7805 u40 40),(R u65 Z30 65)⟩,⟨(R u84 Z1032 84),(R Z4848 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u109 Z1918 109),Z6214,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z7078,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1217 22),Z5037,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6460 u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u128 Z2880 128),(R Z7321 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4092,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5697,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u107 Z2277 107),Z6735,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3090 128),(R Z7454 u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4608,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,Z5842,Z1731,Z1731⟩,⟨Z2522,(R (R Z6926 u16 16) u40 40),Z2522,Z2522⟩,⟨Z3351,Z7644,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1100 22),(R Z4878 u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1972,(R Z6279 u16 16),Z1972,Z1972⟩,⟨(R u126 Z2771 126),(R Z7158 u40 40),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z302,Z3866,Z302,Z302⟩,⟨(R u90 Z1341 90),Z5253,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2203 u110 110),(R Z6534 u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u113 Z2930 113),(R Z7340 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4218,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u29 Z1490 29),Z5767,(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u109 Z2323 109),Z6786,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R u126 Z3195 126) 128),Z7501,(R u128 (R u126 Z3195 126) 128),(R u128 (R u126 Z3195 126) 128)⟩⟩,⟨⟨(R u78 Z807 78),Z4669,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1778,Z5982,Z1778,Z1778⟩,⟨(R u113 Z2554 113),Z6959,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3413,(R Z7667 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1116 22),(R Z4900 u72 72),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z2012,Z6334,Z2012,Z2012⟩,⟨(R u87 Z2820 87),Z7223,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z348 u72 72),(R Z3975 u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1368,Z5291,Z1368,Z1368⟩,⟨(R u107 Z2227 107),(R Z6586 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7368 u16 16) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z591 u16 16),Z4492,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1606 87),Z5789,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6833 u40 40),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7571,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4720,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1837,Z6044,Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z6976 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,(R Z7734 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1186 87),Z5013,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2076,Z6410,Z2076,Z2076⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7294 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4031 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1420,Z5671,Z1420,Z1420⟩,⟨(R u43 Z2245 43),(R Z6658 u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3044 107),Z7409,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4570,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5811,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6872 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3309 128),(R Z7602 u94 94),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z982,(R Z4774 u72 72),Z982,Z982⟩,⟨Z1878,Z6088,Z1878,Z1878⟩,⟨Z2662,(R Z7016 u40 40),Z2662,Z2662⟩,⟨Z3555,(R Z7777 u94 94),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36450 ok36450)
