import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s17657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927847081589604382) (lf 57349) (lf 57349)) (node (lf 7852154901) (lf 13959299092) (lf 7852154901) (lf 7852154901)) (lf 1585320401457315920) (lf 3473749)) (node (node (lf 43433863667727) (lf 1080958476085723180) (lf 43433863667727) (lf 43433863667727)) (node (lf 1573055) (lf 11945869362) (lf 1573055) (lf 1573055)) (lf 136904835899561) (lf 1080971124227833896)) (node (node (lf 8412490009117514285188) (lf 1117015860944044090) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906121) (lf 8707718976887310499876) (lf 128107668906121) (lf 128107668906121)) (lf 132507192074417) (lf 8855211853688846254096)) (node (node (lf 97318390292645) (lf 12349145096) (lf 97318390292645) (lf 97318390292645)) (node (lf 696403) (lf 1153049059767681072) (lf 696403) (lf 696403)) (lf 17248952545) (lf 83567984459800))) (node (node (node (lf 13221798021) (lf 1080987063388209182) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669479) (lf 17181376532) (lf 135802102669479) (lf 135802102669479)) (lf 1990891) (lf 3178857)) (node (node (lf 11879456911) (lf 1008911876090232878) (lf 11879456911) (lf 11879456911)) (node (lf 140750441922744) (lf 13959299132) (lf 140750441922744) (lf 140750441922744)) (lf 16040943787) (lf 105564055633984)) (node (node (lf 22542605918217) (lf 8265069192104676802624) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 855775192826740774) (lf 1695823) (lf 1695823)) (lf 1990771) (lf 8855337954478412857360)) (node (node (lf 61026049810447) (lf 6494001586253917896712) (lf 61026049810447) (lf 61026049810447)) (node (lf 974919) (lf 127555697705020) (lf 974919) (lf 974919)) (lf 3408153) (lf 1008889885857775640))) (node (node (node (lf 40134926016521) (lf 954855485616898088) (lf 40134926016521) (lf 40134926016521)) (node (lf 136902151184553) (lf 130852890460196) (lf 136902151184553) (lf 136902151184553)) (lf 16443613413) (lf 3473785)) (node (node (lf 12282159239) (lf 12214288438) (lf 12282159239) (lf 12282159239)) (node (lf 1026930679425286276) (lf 129756331606096) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1957999) (lf 1008922877850550356)) (node (node (lf 128104447402121) (lf 8265069196502723313736) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523155985) (lf 1071950177185005610) (lf 44535523155985) (lf 44535523155985)) (lf 16712130791) (lf 9150666003643397701648)) (node (node (lf 62125695672361) (lf 1062924286098374664) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510288969) (lf 140750239547452) (lf 6510288969) (lf 6510288969)) (lf 3162411) (lf 92364077334558))) (node (node (node (lf 6198790635083801870468) (lf 1080956277062467624) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094124077) (lf 11408998442) (lf 4094124077) (lf 4094124077)) (lf 15503777959) (lf 10939924496)) (node (node (lf 1288081174635470870) (lf 12885426234) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 99135754527527676485877828) (lf 8560081973902582349860) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856946225) (lf 819734300642754576)) (node (node (lf 90068884478223274941366282) (lf 136353267253326) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901283135817486237712) (lf 936849889374634032) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141303956185273) (lf 8855193843688383250456)) (node (node (lf 132504104607913) (lf 114358739402766) (lf 132504104607913) (lf 132504104607913)) (node (lf 778333) (lf 8707908142365311565886) (lf 778333) (lf 778333)) (lf 3375433) (lf 100059450884126)))) (node (node (node (node (lf 1335429) (lf 12885426206) (lf 1335429) (lf 1335429)) (node (lf 7852040213) (lf 101166075904020) (lf 7852040213) (lf 7852040213)) (lf 17181712592) (lf 3490135)) (node (node (lf 13825605775) (lf 116559775957036) (lf 13825605775) (lf 13825605775)) (node (lf 35738356260913) (lf 134152364916786) (lf 35738356260913) (lf 35738356260913)) (lf 136904835670185) (lf 105564055535662)) (node (node (lf 88858040197222780681601030) (lf 16643981370) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560262138234951729288) (lf 8560172045895129923620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 141303419347177) (lf 9664053264)) (node (node (lf 11879686309) (lf 114358336749576) (lf 11879686309) (lf 11879686309)) (node (lf 102762089264516544363790356) (lf 936849889508851762) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303956119745) (lf 1116976278525132824))) (node (node (node (lf 9597689991) (lf 16107044894) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925158) (lf 140750239547412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990819) (lf 3195245)) (node (node (lf 14027202705) (lf 13422362670) (lf 14027202705) (lf 14027202705)) (node (lf 1614019) (lf 16375513148) (lf 1614019) (lf 1614019)) (lf 62129722662989) (lf 12886237248)) (node (node (lf 57727112241161) (lf 8855392024062220468288) (lf 57727112241161) (lf 57727112241161)) (node (lf 100948774286038799349235726) (lf 1153049059096592422) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8121131093) (lf 1008885487811264528)) (node (node (lf 26941189365801) (lf 7231889363602151653384) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777863) (lf 936853188446388286) (lf 1777863) (lf 1777863)) (lf 3522841) (lf 9150512885654113337368))) (node (node (node (lf 110510650499207) (lf 864783492532666408) (lf 110510650499207) (lf 110510650499207)) (node (lf 1116998273120780456) (lf 97867675353126) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16443547813) (lf 3219847)) (node (node (lf 10330573011789929414664) (lf 1008906378532192310) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15503794375) (lf 17181802604) (lf 15503794375) (lf 15503794375)) (lf 110620845065368920025317422) (lf 15033720928)) (node (node (lf 101716168319113) (lf 8855446071655795523656) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750412305) (lf 7674728333653995716650) (lf 53331750412305) (lf 53331750412305)) (lf 1117028513516142774) (lf 864774695634059288)) (node (node (lf 35737416572945) (lf 8707745983091911983112) (lf 35737416572945) (lf 35737416572945)) (node (lf 5973286937) (lf 140750642249788) (lf 5973286937) (lf 5973286937)) (lf 3408183) (lf 11274616862))) (node (node (node (lf 7379454317793767399556) (lf 116559507521576) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35738356244527) (lf 17181261866) (lf 35738356244527) (lf 35738356244527)) (lf 66528037642313) (lf 10200834072)) (node (node (lf 319523) (lf 1117002666804314170) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 801730897652367396) (lf 128106595147973) (lf 128106595147973)) (lf 62129722695761) (lf 1008885487810887696)) (node (node (lf 15704875170) (lf 136353669906516) (lf 15704875170) (lf 15704875170)) (node (lf 132506252353743) (lf 1044931877553012784) (lf 132506252353743) (lf 132506252353743)) (lf 9187586568371679461560) (lf 9150359763266782461976)) (node (node (lf 1080969475564863656) (lf 17181032462) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12765696389844770111562) (lf 1153035866970128452) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3375437) (lf 927841584031383582)))) (node (node (node (node (lf 2483101701) (lf 123151745384478) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091763) (lf 855780690384781332) (lf 105015777091763) (lf 105015777091763)) (lf 1925349) (lf 3408225)) (node (node (lf 44531361898505) (lf 864791188308672558) (lf 44531361898505) (lf 44531361898505)) (node (lf 175926223028272) (lf 13960151120) (lf 175926223028272) (lf 175926223028272)) (lf 9150666052579047833768) (lf 864791194952532022)) (node (node (lf 127005875314855) (lf 8265042170506912530496) (lf 127005875314855) (lf 127005875314855)) (node (lf 7181279307) (lf 1153035864822644772) (lf 7181279307) (lf 7181279307)) (lf 141303419347121) (lf 9664151568)) (node (node (lf 26941189349415) (lf 6125057697579801018376) (lf 26941189349415) (lf 26941189349415)) (node (lf 134154915848388) (lf 1062947375842558002) (lf 134154915848388) (lf 134154915848388)) (lf 3293443) (lf 7822284261949826400280))) (node (node (node (lf 10134610055) (lf 900812289283047464) (lf 10134610055) (lf 10134610055)) (node (lf 9076653868811560468630) (lf 97867541135396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047258149) (lf 3457393)) (node (node (lf 1677893637) (lf 13825065006) (lf 1677893637) (lf 1677893637)) (node (lf 55531042086981) (lf 127556100358206) (lf 55531042086981) (lf 55531042086981)) (lf 13429734148749316948012) (lf 1080973874818842696)) (node (node (lf 57727649128457) (lf 123158187999296) (lf 57727649128457) (lf 57727649128457)) (node (lf 114363102445710) (lf 801734196187250730) (lf 114363102445710) (lf 114363102445710)) (lf 16712114389) (lf 8265069165716397735952)) (node (node (lf 35737416622121) (lf 792708305234821128) (lf 35737416622121) (lf 35737416622121)) (node (lf 1630359) (lf 1044949475108126800) (lf 1630359) (lf 1630359)) (lf 3490079) (lf 116558433779736))) (node (node (node (lf 84122371432581) (lf 9150449844055423057960) (lf 84122371432581) (lf 84122371432581)) (node (lf 1116998273120665752) (lf 114360350015526) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 7047274535) (lf 107212047630352)) (node (node (lf 119309428007049) (lf 116560447045686) (lf 119309428007049) (lf 119309428007049)) (node (lf 1646665) (lf 8560036937906308562980) (lf 1646665) (lf 1646665)) (lf 131957436268774) (lf 684626311284719632)) (node (node (lf 128105521225897) (lf 1080980466318344268) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535388905489) (lf 8560226092389193351210) (lf 44535388905489) (lf 44535388905489)) (lf 1693419988264583256) (lf 954846689523646488)) (node (node (lf 91882494582086001678942224) (lf 8707908112678497615880) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711885013) (lf 140751447654460) (lf 16711885013) (lf 16711885013)) (lf 3440961) (lf 11543085086))) (node (node (node (lf 1417349) (lf 94561892679724) (lf 1417349) (lf 1417349)) (node (lf 35738356146207) (lf 104465416306736) (lf 35738356146207) (lf 35738356146207)) (lf 108807456308923179341512744) (lf 107214597963806)) (node (node (lf 1400995) (lf 136347495530554) (lf 1400995) (lf 1400995)) (node (lf 119311039013061) (lf 1062950678135930916) (lf 119311039013061) (lf 119311039013061)) (lf 13577312605488510795824) (lf 7084306408210998558736)) (node (node (lf 59926672416811) (lf 2097235) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085524113) (lf 7674701315354766327856) (lf 123709085524113) (lf 123709085524113)) (lf 17181868268) (lf 1080947480969199640)) (node (node (lf 12215279778) (lf 882783596854083598) (lf 12215279778) (lf 12215279778)) (node (lf 794719) (lf 8781695128555888640080) (lf 794719) (lf 794719)) (lf 3359055) (lf 12214255646)))) (node (node (node (node (lf 11074084997) (lf 13825064990) (lf 11074084997) (lf 11074084997)) (node (lf 105015777091751) (lf 12348522516) (lf 105015777091751) (lf 105015777091751)) (lf 1925351) (lf 3514795)) (node (node (lf 1225023082331250702) (lf 123151745237038) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 141300197744817) (lf 16376070260) (lf 141300197744817) (lf 141300197744817)) (lf 7315742763) (lf 12214362166)) (node (node (lf 8486322021408760414342) (lf 1008911876090331200) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100344827939109294114947140) (lf 1153051257985663012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419117745) (lf 8855301925681393827856)) (node (node (lf 61026184060943) (lf 7231862342004387381256) (lf 61026184060943) (lf 61026184060943)) (node (lf 778329) (lf 1153049059901898802) (lf 778329) (lf 778329)) (lf 3440913) (lf 8855337958876459368472))) (node (node (node (lf 7305658333200028598407) (lf 1080956277062221864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101717107875993) (lf 107763145932836) (lf 101717107875993) (lf 101717107875993)) (lf 6778560549) (lf 3375481)) (node (node (lf 3691192343) (lf 16107044910) (lf 3691192343) (lf 3691192343)) (node (lf 125908377215173) (lf 114362363281476) (lf 125908377215173) (lf 125908377215173)) (lf 132507057823917) (lf 136352529055820)) (node (node (lf 101716705222823) (lf 927851479636213832) (lf 101716705222823) (lf 101716705222823)) (node (lf 1712209) (lf 882798990016872490) (lf 1712209) (lf 1712209)) (lf 8121147507) (lf 116557896908816)) (node (node (lf 62126769446959) (lf 855758700152324104) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510288981) (lf 140753059119208) (lf 6510288981) (lf 6510288981)) (lf 3326245) (lf 131951596797976))) (node (node (node (lf 92919001391241) (lf 8265042157312772997160) (lf 92919001391241) (lf 92919001391241)) (node (lf 33539064487979) (lf 17181229094) (lf 33539064487979) (lf 33539064487979)) (lf 15638257863) (lf 107212048007184)) (node (node (lf 972878684850667656) (lf 131953610063926) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 57729796874309) (lf 8560054952304818077732) (lf 57729796874309) (lf 57729796874309)) (lf 131407344877774) (lf 8855121781696298680336)) (node (node (lf 8560081976655523119240) (lf 16107044940) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192777) (lf 1153049059365027882) (lf 62128917192777) (lf 62128917192777)) (lf 141303956300009) (lf 756688303369289752)) (node (node (lf 106114751766673) (lf 97866064740366) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272217) (lf 1071986461069115452) (lf 15101272217) (lf 15101272217)) (lf 3547567) (lf 5100650526))) (node (node (node (lf 17043571204103) (lf 11543199788) (lf 17043571204103) (lf 17043571204103)) (node (lf 34638307647519) (lf 129754184122416) (lf 34638307647519) (lf 34638307647519)) (lf 136904835915977) (lf 1597470)) (node (node (lf 95119098552453) (lf 1008922871206674490) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595131529) (lf 936838887815741476) (lf 128106595131529) (lf 128106595131529)) (lf 132507192107217) (lf 8855193839290336739344)) (node (node (lf 33538393350181) (lf 90169080578056) (lf 33538393350181) (lf 33538393350181)) (node (lf 1008921229322158224) (lf 8707800048277673082928) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17181868268) (lf 8264961083723387158552)) (node (node (lf 4094058517) (lf 11945787412) (lf 4094058517) (lf 4094058517)) (node (lf 12986944728738600517712) (lf 8781713156148537688168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539279) (lf 116553870163998))))) (node (node (node (node (node (lf 90119) (lf 954868679756480542) (lf 90119) (lf 90119)) (node (lf 4093943829) (lf 15570108436) (lf 4093943829) (lf 4093943829)) (lf 140752589619408) (lf 3539285)) (node (node (lf 113809185431687) (lf 11543347244) (lf 113809185431687) (lf 113809185431687)) (node (lf 12886466742) (lf 104465550524466) (lf 12886466742) (lf 12886466742)) (lf 136905372803273) (lf 13087604776)) (node (node (lf 1026913085091496068) (lf 15033172026) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769540) (lf 9002866882067200196644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 141303419363537) (lf 94567664025616)) (node (node (lf 11879686315) (lf 9127297032) (lf 11879686315) (lf 11879686315)) (node (lf 1744981) (lf 8781713125362212110384) (lf 1744981) (lf 1744981)) (lf 17248952513) (lf 954846689523875864))) (node (node (node (lf 1006706695) (lf 1117015860944044062) (lf 1006706695) (lf 1006706695)) (node (lf 105015642742935) (lf 127550328635412) (lf 105015642742935) (lf 105015642742935)) (lf 1925315) (lf 3211625)) (node (node (lf 14026940559) (lf 1080969471201902638) (lf 14026940559) (lf 14026940559)) (node (lf 140750441922736) (lf 15570108476) (lf 140750441922736) (lf 140750441922736)) (lf 130857723322538) (lf 107215269232704)) (node (node (lf 57727112241189) (lf 8855365002464456196160) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806735) (lf 882796790993616934) (lf 61028331806735) (lf 61028331806735)) (lf 16577896691) (lf 9150485859658302554128)) (node (node (lf 61027123585063) (lf 747672308961034248) (lf 61027123585063) (lf 61027123585063)) (node (lf 581655) (lf 130854232637500) (lf 581655) (lf 581655)) (lf 3424537) (lf 1080947480969445400))) (node (node (node (lf 40134926082057) (lf 1008898681950650408) (lf 40134926082057) (lf 40134926082057)) (node (lf 136902151184537) (lf 134151425392676) (lf 136902151184537) (lf 136902151184537)) (lf 15906676933) (lf 3506553)) (node (node (lf 1253401) (lf 8855301946572114755638) (lf 1253401) (lf 1253401)) (node (lf 1026937276495052932) (lf 17181573200) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 62129856700463) (lf 14228676692)) (node (node (lf 101716705222821) (lf 8855365006862502707272) (lf 101716705222821) (lf 101716705222821)) (node (lf 53331750412361) (lf 1098971775351881770) (lf 53331750412361) (lf 53331750412361)) (lf 16712130743) (lf 131951059927056)) (node (node (lf 35737416605713) (lf 1071931485487333384) (lf 35737416605713) (lf 35737416605713)) (node (lf 8120967257) (lf 936856480001851452) (lf 8120967257) (lf 8120967257)) (lf 3326251) (lf 954855485616750622))) (node (node (node (lf 7379382255801213173892) (lf 11274911784) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362575917) (lf 104465013653546) (lf 4362575917) (lf 4362575917)) (lf 9076870068535266164902) (lf 13087408144)) (node (node (lf 1288081174635470862) (lf 109956263641146) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 99135164195684672269221896) (lf 8707655926492527198244) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 62129856913489) (lf 864770297587548176)) (node (node (lf 11544125602) (lf 9150593983432754987092) (lf 11544125602) (lf 11544125602)) (node (lf 123709085573321) (lf 1044936280431722544) (lf 123709085573321) (lf 123709085573321)) (lf 136904835801273) (lf 92369177608216)) (node (node (lf 132503030800529) (lf 127552879132686) (lf 132503030800529) (lf 132503030800529)) (node (lf 761931) (lf 1153049060707205182) (lf 761931) (lf 761931)) (lf 3408201) (lf 864791188308672542)))) (node (node (node (node (lf 1597573) (lf 1080973869248479262) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 855774093314916372) (lf 1499191) (lf 1499191)) (lf 140752589619408) (lf 3391835)) (node (node (lf 13825597574) (lf 123156845821996) (lf 13825597574) (lf 13825597574)) (node (lf 1441187619047702576) (lf 17181327410) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9150666052579048063176) (lf 107215269134382)) (node (node (lf 88859811084653856798556166) (lf 900825483691229248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769480) (lf 8707745998485074772004) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057856721) (lf 7379517363785671557136)) (node (node (lf 15906250925) (lf 127552476479496) (lf 15906250925) (lf 15906250925)) (node (lf 102762974726248130400632852) (lf 1062950679075455026) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419248833) (lf 10201022488))) (node (node (node (lf 10134560903) (lf 16643981342) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 91270471270436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8929278100447367282850) (lf 3162479)) (node (node (lf 936845489248256136) (lf 113254932774958) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1630403) (lf 2097212) (lf 1630403) (lf 1630403)) (lf 62129722466349) (lf 13087801408)) (node (node (lf 26940786647049) (lf 116561118134336) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465358) (lf 792726996932493354) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16712114419) (lf 1080943082922934288)) (node (node (lf 35737416622125) (lf 7674611221371986198536) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023641) (lf 1044939579503476798) (lf 2023641) (lf 2023641)) (lf 3359007) (lf 113259898847256))) (node (node (node (lf 92919001325703) (lf 7822284270745919422504) (lf 92919001325703) (lf 92919001325703)) (node (lf 1116998273120780440) (lf 12349390886) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15369543845) (lf 3416479)) (node (node (lf 1261056275853262856) (lf 1080963973643862070) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 13490512007) (lf 17181818990) (lf 13490512007) (lf 13490512007)) (lf 13503521126143666798638) (lf 15033983072)) (node (node (lf 128105521160357) (lf 131954818023496) (lf 128105521160357) (lf 128105521160357)) (node (lf 62127843434513) (lf 8560172049193664806954) (lf 62127843434513) (lf 62127843434513)) (lf 2039929) (lf 900803493189894168)) (node (node (lf 62126769446953) (lf 1153029265873731592) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120901657) (lf 1044949469739221052) (lf 8120901657) (lf 8120901657)) (lf 3506487) (lf 819749693805658142))) (node (node (node (lf 1187973) (lf 123156577386536) (lf 1187973) (lf 1187973)) (node (lf 35738356244511) (lf 97868346441776) (lf 35738356244511) (lf 35738356244511)) (lf 66528037642281) (lf 10201096216)) (node (node (lf 352291) (lf 13422362682) (lf 352291) (lf 352291)) (node (lf 110514274869385) (lf 7010564478907416199204) (lf 110514274869385) (lf 110514274869385)) (lf 62129722695729) (lf 1116971880478392336)) (node (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (node (lf 123709085573265) (lf 1062946276330930224) (lf 123709085573265) (lf 123709085573265)) (lf 9445854497302006923448) (lf 94568200896536)) (node (node (lf 1080969475564863632) (lf 8560027918612425900046) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510321749) (lf 8707908145663846449220) (lf 6510321749) (lf 6510321749)) (lf 3391821) (lf 954863182198259742)))) (node (node (node (node (lf 4630585349) (lf 131948912148510) (lf 4630585349) (lf 4630585349)) (node (lf 101717107957927) (lf 101167015542804) (lf 101717107957927) (lf 101717107957927)) (lf 1990885) (lf 3440993)) (node (node (lf 44533509398543) (lf 105557411708974) (lf 44533509398543) (lf 44533509398543)) (node (lf 175926223011888) (lf 15570763880) (lf 175926223011888) (lf 175926223011888)) (lf 9150666052578913616040) (lf 878307492667850806)) (node (node (lf 819747502366670982) (lf 8855337980866691924032) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5167996939) (lf 8707908128071660404772) (lf 5167996939) (lf 5167996939)) (lf 132507057660081) (lf 864770298393133072)) (node (node (lf 61026184060971) (lf 6272631650169745866760) (lf 61026184060971) (lf 61026184060971)) (node (lf 14497259716) (lf 140749434224690) (lf 14497259716) (lf 14497259716)) (lf 3514795) (lf 8855301930079440338968))) (node (node (node (lf 11208351879) (lf 92364077383720) (lf 11208351879) (lf 11208351879)) (node (lf 106115288719529) (lf 12349374500) (lf 106115288719529) (lf 106115288719529)) (lf 7852630117) (lf 3482023)) (node (node (lf 5704458261) (lf 1080980466318344238) (lf 5704458261) (lf 5704458261)) (node (lf 46734412128261) (lf 129755123646526) (lf 46734412128261) (lf 46734412128261)) (lf 16175177963) (lf 13423370312)) (node (node (lf 97318121824421) (lf 9150666030031676768320) (lf 97318121824421) (lf 97318121824421)) (node (lf 130855844044942) (lf 8707664936990316838954) (lf 130855844044942) (lf 130855844044942)) (lf 16443547861) (lf 8855364976076177129488)) (node (node (lf 26941189333009) (lf 8560081958509419560968) (lf 26941189333009) (lf 26941189333009)) (node (lf 2023575) (lf 1062963873617641552) (lf 2023575) (lf 2023575)) (lf 3522847) (lf 8855446045267516456984))) (node (node (node (lf 92918464454789) (lf 105564391079976) (lf 92918464454789) (lf 92918464454789)) (node (lf 34638710399027) (lf 127554489745446) (lf 34638710399027) (lf 34638710399027)) (lf 7449927719) (lf 107212047761424)) (node (node (lf 101165338640520) (lf 8855446061760190873654) (lf 101165338640520) (lf 101165338640520)) (node (lf 57729259987013) (lf 765702100633337892) (lf 57729259987013) (lf 57729259987013)) (lf 1080995317913796814) (lf 7379382255796850196496)) (node (node (lf 128105521160329) (lf 14227767372) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192781) (lf 8707800044979138199594) (lf 62128917192781) (lf 62128917192781)) (lf 13872496543863466164312) (lf 1008889885857398808)) (node (node (lf 106114751766697) (lf 1153049057083326472) (lf 106114751766697) (lf 106114751766697)) (node (lf 14564368537) (lf 1062977062656868412) (lf 14564368537) (lf 14564368537)) (lf 3473729) (lf 3892690974))) (node (node (node (lf 11543904388) (lf 11543101484) (lf 11543904388) (lf 11543904388)) (node (lf 34638576148527) (lf 107763951239216) (lf 34638576148527) (lf 34638576148527)) (lf 136905372803303) (lf 107215269134366)) (node (node (lf 1466531) (lf 622650) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 1098979475154960420) (lf 128107132035269) (lf 128107132035269)) (lf 13577312605488242360368) (lf 7379454313390888255504)) (node (node (lf 33538124898341) (lf 78074452492296) (lf 33538124898341) (lf 33538124898341)) (node (lf 132505178546321) (lf 8707718983484380266544) (lf 132505178546321) (lf 132505178546321)) (lf 2097396) (lf 10200924184)) (node (node (lf 133053122240674) (lf 11006148628) (lf 133053122240674) (lf 133053122240674)) (node (lf 778319) (lf 9003056057440805912656) (lf 778319) (lf 778319)) (lf 3440975) (lf 105557411708958)))) (node (node (node (node (lf 13221568645) (lf 1008922871206674462) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091735) (lf 114361557975060) (lf 105015777091735) (lf 105015777091735)) (lf 1990887) (lf 3539297)) (node (node (lf 10035389090457605750792) (lf 475182) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 141300197695665) (lf 2097336) (lf 141300197695665) (lf 141300197695665)) (lf 7449960491) (lf 13087719478)) (node (node (lf 1035927981061849222) (lf 1080969471202000960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249052440094493458500) (lf 792724797909237798) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 9445818464107210014896) (lf 105562780467216)) (node (node (lf 34637770743847) (lf 8560027915313891016712) (lf 34637770743847) (lf 34637770743847)) (node (lf 729159) (lf 104465953177660) (lf 729159) (lf 729159)) (lf 3457297) (lf 9150485864056349065240))) (node (node (node (lf 1122313) (lf 11274666024) (lf 1122313) (lf 1122313)) (node (lf 136901614297257) (lf 114360215797796) (lf 136901614297257) (lf 136901614297257)) (lf 15906709733) (lf 3408249)) (node (node (lf 3691241495) (lf 864791188308705334) (lf 3691241495) (lf 3691241495)) (node (lf 117111478853765) (lf 127556503011396) (lf 117111478853765) (lf 117111478853765)) (lf 16175177901) (lf 1597516)) (node (node (lf 128104984289447) (lf 1008916274136842312) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535523156041) (lf 936842186350624810) (lf 44535523156041) (lf 44535523156041)) (lf 8121147495) (lf 8855446040869469945872)) (node (node (lf 62125695688721) (lf 882780298319200264) (lf 62125695688721) (lf 62125695688721)) (node (lf 5973385289) (lf 140753461772398) (lf 5973385289) (lf 5973385289)) (lf 3162407) (lf 136349643374616))) (node (node (node (lf 110511187435657) (lf 8855337967672552390696) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638576115755) (lf 96768432144426) (lf 34638576115755) (lf 34638576115755)) (lf 15638257831) (lf 1008913528579162128)) (node (node (lf 972878684850667656) (lf 136351656640566) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 44535120437257) (lf 1153014974101405732) (lf 44535120437257) (lf 44535120437257)) (lf 1974385) (lf 9150269686876188377104)) (node (node (lf 8560118009301034123400) (lf 16643981388) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 53331750363153) (lf 8781713122063677227050) (lf 53331750363153) (lf 53331750363153)) (lf 136905775456441) (lf 7084306412609045069848)) (node (node (lf 132504104607917) (lf 9529950222) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885001) (lf 8560172060188781084734) (lf 16711885001) (lf 16711885001)) (lf 3195205) (lf 116553870065694))) (node (node (node (lf 25840603766799) (lf 105564659515436) (lf 25840603766799) (lf 25840603766799)) (node (lf 12886466742) (lf 134152230699056) (lf 12886466742) (lf 12886466742)) (lf 136904835915945) (lf 92369915854888)) (node (node (lf 125905692598437) (lf 1080980466318344250) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668971721) (lf 1044925280483246116) (lf 128107668971721) (lf 128107668971721)) (lf 132507192107185) (lf 9150341744470226436112)) (node (node (lf 59926672416805) (lf 91268592222216) (lf 59926672416805) (lf 59926672416805)) (node (lf 1080978823360086160) (lf 8781587024572645507120) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17249018097) (lf 9150404799263056248856)) (node (node (lf 7852236851) (lf 1507348) (lf 7852236851) (lf 7852236851)) (node (lf 12986944728738600517712) (lf 1153052362060709992) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244369) (lf 123151745237022))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008911876090232862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7852236837) (lf 16375513108) (lf 7852236837) (lf 7852236837)) (lf 15101264080) (lf 3359063)) (node (node (lf 9664848006) (lf 113261241024556) (lf 9664848006) (lf 9664848006)) (node (lf 1564854) (lf 127555295051826) (lf 1564854) (lf 1564854)) (lf 136905372803241) (lf 11544059948)) (node (node (lf 1026915284114751620) (lf 1117024657037197370) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7969930299079227113608) (lf 1153025969217847332) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 141303419363505) (lf 864770297587679248)) (node (node (lf 11611234469) (lf 104462731952136) (lf 11611234469) (lf 11611234469)) (node (lf 64327135043605) (lf 1153051258790969392) (lf 64327135043605) (lf 64327135043605)) (lf 17248821441) (lf 1008889885857628184))) (node (node (node (lf 2617319431) (lf 15033171998) (lf 2617319431) (lf 2617319431)) (node (lf 135802505322663) (lf 17180360724) (lf 135802505322663) (lf 135802505322663)) (lf 1925283) (lf 3342697)) (node (node (lf 11879456905) (lf 12885426222) (lf 11879456905) (lf 11879456905)) (node (lf 140750441873584) (lf 15838576700) (lf 140750441873584) (lf 140750441873584)) (lf 1941613) (lf 1008913531800387648)) (node (node (lf 26940786663433) (lf 9150512907644345892928) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197523471) (lf 936839987327369254) (lf 61028197523471) (lf 61028197523471)) (lf 16443662515) (lf 109960827043856)) (node (node (lf 61026049777679) (lf 8560036922513145774088) (lf 61026049777679) (lf 61026049777679)) (node (lf 974871) (lf 134152767569980) (lf 974871) (lf 974871)) (lf 3473689) (lf 1116976278525280280))) (node (node (node (lf 84122371432583) (lf 1080956277062320168) (lf 84122371432583) (lf 84122371432583)) (node (lf 136901614182553) (lf 17181212708) (lf 136901614182553) (lf 136901614182553)) (lf 15906676901) (lf 3539321)) (node (node (lf 1261021641035644936) (lf 105565330604086) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 5302198343) (lf 134155988795496) (lf 5302198343) (lf 5302198343)) (lf 13503521126143666995278) (lf 1080987068958376032)) (node (node (lf 97318121808009) (lf 113263120072776) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843434569) (lf 140748897353770) (lf 62127843434569) (lf 62127843434569)) (lf 16577880247) (lf 136349106503696)) (node (node (lf 62126769446957) (lf 140746615652360) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510288921) (lf 1044942872669356092) (lf 6510288921) (lf 6510288921)) (lf 3178801) (lf 1080956277062172702))) (node (node (node (lf 7379454313395251101828) (lf 113260972589096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1564735) (lf 114360618450986) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 900803493189935128)) (node (node (lf 10551960982613777367054) (lf 954873077803057210) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485861384) (lf 1153018272636338212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 62129856913457) (lf 900799095143383056)) (node (node (lf 128654404575394) (lf 123159530176596) (lf 128654404575394) (lf 128654404575394)) (node (lf 132505178595529) (lf 1062950678941237296) (lf 132505178595529) (lf 132505178595529)) (lf 9445854497302812360888) (lf 7379472332187444281368)) (node (node (lf 132504104607889) (lf 129751902421006) (lf 132504104607889) (lf 132504104607889)) (node (lf 778315) (lf 1153052359242137662) (lf 778315) (lf 778315)) (lf 3424585) (lf 900819985864507422)))) (node (node (node (node (lf 1597575) (lf 1117002666804314142) (lf 1597575) (lf 1597575)) (node (lf 34638307680295) (lf 1044925280483049492) (lf 34638307680295) (lf 34638307680295)) (lf 106994141370981130044981282) (lf 3318163)) (node (node (lf 1187857) (lf 136350985551916) (lf 1187857) (lf 1187857)) (node (lf 175926223028284) (lf 1507388) (lf 175926223028284) (lf 175926223028284)) (lf 9150666052579048063144) (lf 131954482479150)) (node (node (lf 88859811120682653817520134) (lf 7600959383852160712768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560262142083443753096) (lf 8560226089090658467876) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057856689) (lf 100065222246416)) (node (node (lf 15906218149) (lf 134149546344456) (lf 15906218149) (lf 15906218149)) (node (lf 102762974708232082422267924) (lf 1098979476094484530) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1157561459784024256) (lf 864774696439644184))) (node (node (node (lf 11208302727) (lf 94569274638376) (lf 11208302727) (lf 11208302727)) (node (lf 9076626847213796245654) (lf 93469494558756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315726437) (lf 3211631)) (node (node (lf 1677893651) (lf 123151745384494) (lf 1677893651) (lf 1677893651)) (node (lf 1613893) (lf 107764890763326) (lf 1613893) (lf 1613893)) (lf 13429734148749317144620) (lf 109964249628744)) (node (node (lf 57727649128485) (lf 8855446067257749012544) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 7010555475006696325162) (lf 131405666967695) (lf 131405666967695)) (lf 16443662549) (lf 1116971880478769168)) (node (node (lf 26941189365777) (lf 8560054936911655288840) (lf 26941189365777) (lf 26941189365777)) (node (lf 1777815) (lf 1044942878038360132) (lf 1777815) (lf 1777815)) (lf 3440927) (lf 8265096191712208519192))) (node (node (node (lf 110511187370119) (lf 8265006128515753967656) (lf 110511187370119) (lf 110511187370119)) (node (lf 1116994424628641944) (lf 11140562982) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 7449944167) (lf 3383707)) (node (node (lf 1261056275853246472) (lf 12214435894) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 15503843527) (lf 6494001601647080685604) (lf 15503843527) (lf 15503843527)) (lf 13503516619794991923246) (lf 16107724912)) (node (node (lf 128104447385737) (lf 1008919572671742028) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 8707746001783609655338) (lf 53331750395977) (lf 53331750395977)) (lf 13872496543863466164312) (lf 83567984230424)) (node (node (lf 62125695639569) (lf 8707800026287440527368) (lf 62125695639569) (lf 62125695639569)) (node (lf 15101272277) (lf 1062963868517138492) (lf 15101272277) (lf 15101272277)) (lf 3350935) (lf 900814488306286622))) (node (node (node (lf 11611021445) (lf 131952670539816) (lf 11611021445) (lf 11611021445)) (node (lf 35738356211759) (lf 12349472816) (lf 35738356211759) (lf 35738356211759)) (lf 62129453998121) (lf 13087473688)) (node (node (lf 1351843) (lf 123151745384506) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 101166076100644) (lf 128107132035271) (lf 128107132035271)) (lf 62129722499121) (lf 9663922192)) (node (node (lf 26941055131685) (lf 136354475212896) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595473) (lf 1098975073886765104) (lf 132505178595473) (lf 132505178595473)) (lf 9445854496202495295672) (lf 900803493190025240)) (node (node (lf 1080969475564830864) (lf 765690006005432334) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 6510321741) (lf 1153049061109858372) (lf 6510321741) (lf 6510321741)) (lf 3457357) (lf 1008906378532012062)))) (node (node (node (node (lf 4630814725) (lf 136347495530526) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957911) (lf 855781789896425492) (lf 101717107957911) (lf 101717107957911)) (lf 1876163) (lf 3473761)) (node (node (lf 44533509398537) (lf 109955995090990) (lf 44533509398537) (lf 44533509398537)) (node (lf 106115691389105) (lf 15839199340) (lf 106115691389105) (lf 106115691389105)) (lf 1925227) (lf 1008913531129298998)) (node (node (lf 1035927981128999074) (lf 109964048269376) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928551710789) (lf 8781695104366632828964) (lf 59928551710789) (lf 59928551710789)) (lf 141303419314385) (lf 7600923328666862616592)) (node (node (lf 26941189316623) (lf 6493992579054663139336) (lf 26941189316623) (lf 26941189316623)) (node (lf 16376332501) (lf 8707718984583891894322) (lf 16376332501) (lf 16376332501)) (lf 3547567) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 954855485616799784) (lf 11208417415) (lf 11208417415)) (node (lf 106115288719513) (lf 11006345252) (lf 106115288719513) (lf 106115288719513)) (lf 7315693637) (lf 3506545)) (node (node (lf 1237015) (lf 14227767342) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 130854635290686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726061) (lf 116561319460940)) (node (node (lf 101716168335525) (lf 131954281152576) (lf 101716168335525) (lf 101716168335525)) (node (lf 1071971074416623758) (lf 101166478753834) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1117027414004498644) (lf 113259361976336)) (node (node (lf 62125695688745) (lf 101164197052424) (lf 62125695688745) (lf 62125695688745)) (node (lf 135254427353238) (lf 140751448506448) (lf 135254427353238) (lf 135254427353238)) (lf 3178789) (lf 9150593950447406153752))) (node (node (node (lf 110511187370117) (lf 900812289551695912) (lf 110511187370117) (lf 110511187370117)) (node (lf 34638710399019) (lf 129753513033766) (lf 34638710399019) (lf 34638710399019)) (lf 16040927463) (lf 878301992559493136)) (node (node (lf 118757524684936) (lf 9150593966940080570422) (lf 118757524684936) (lf 118757524684936)) (node (lf 40136939708425) (lf 7231889378995314442276) (lf 40136939708425) (lf 40136939708425)) (lf 131957436268750) (lf 684626313297985552)) (node (node (lf 6789194545579406164104) (lf 1080987063388209228) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750395921) (lf 1153035865225297962) (lf 53331750395921) (lf 53331750395921)) (lf 1693419988264484952) (lf 1116976278524903448)) (node (node (lf 97318390276241) (lf 90169483231246) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272265) (lf 1071984262045827132) (lf 15101272265) (lf 15101272265)) (lf 3506497) (lf 105557411610654))) (node (node (node (lf 1171471) (lf 100067101294636) (lf 1171471) (lf 1171471)) (node (lf 34638576148511) (lf 114361021104176) (lf 34638576148511) (lf 34638576148511)) (lf 132506789404873) (lf 13086851102)) (node (node (lf 3020234789) (lf 954876376337989690) (lf 3020234789) (lf 3020234789)) (node (lf 114912455598217) (lf 140749837729828) (lf 114912455598217) (lf 114912455598217)) (lf 13577312604388730732592) (lf 756683907336044560)) (node (node (lf 59926403964965) (lf 639585917903945736) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353681) (lf 8781505959779352690736) (lf 132506252353681) (lf 132506252353681)) (lf 2097388) (lf 7379517368183718068248)) (node (node (lf 16241811618) (lf 11140382740) (lf 16241811618) (lf 16241811618)) (node (lf 778271) (lf 1153049061915164752) (lf 778271) (lf 778271)) (lf 3457359) (lf 109955995090974)))) (node (node (node (node (lf 1351813) (lf 1080980466318344222) (lf 1351813) (lf 1351813)) (node (lf 135802505339063) (lf 129754720993300) (lf 135802505339063) (lf 135802505339063)) (lf 1892547) (lf 3195235)) (node (node (lf 1225023082331250696) (lf 927847081589604398) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 106115624272048) (lf 12751192124) (lf 106115624272048) (lf 106115624272048)) (lf 16040960235) (lf 1335354)) (node (node (lf 1384489) (lf 12885524544) (lf 1384489) (lf 1384489)) (node (lf 12249124504285802504266) (lf 7010555472807673069606) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 8892402629997261095088) (lf 900799095412162576)) (node (node (lf 25841409253391) (lf 8707601867903835865096) (lf 25841409253391) (lf 25841409253391)) (node (lf 974937) (lf 107764488110140) (lf 974937) (lf 974937)) (lf 3522833) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 100066832859176) (lf 22541666230281) (lf 22541666230281)) (node (lf 136901614297241) (lf 127554355527716) (lf 136901614297241) (lf 136901614297241)) (lf 15638241477) (lf 3424633)) (node (node (lf 10268893319) (lf 954863182198292534) (lf 10268893319) (lf 10268893319)) (node (lf 1026937276696404162) (lf 17181474884) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 15906676909) (lf 1008919579315667022)) (node (node (lf 101716168335497) (lf 1080973869248512072) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412365) (lf 1044928579018129450) (lf 53331750412365) (lf 53331750412365)) (lf 8121147447) (lf 9150593946049359642640)) (node (node (lf 35737416605737) (lf 936823494652952584) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120901717) (lf 1044939574134423612) (lf 8120901717) (lf 8120901717)) (lf 3211559) (lf 864783491727163422))) (node (node (node (lf 110512261177481) (lf 109962437656616) (lf 110512261177481) (lf 110512261177481)) (node (lf 4362575931) (lf 97867943788586) (lf 4362575931) (lf 4362575931)) (lf 16040911015) (lf 1080971122617221136)) (node (node (lf 118759605084296) (lf 1008911876090232890) (lf 118759605084296) (lf 118759605084296)) (node (lf 57729259970569) (lf 792723698397610020) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946281) (lf 83572547584016)) (node (node (lf 8560118009301034107016) (lf 116562057658446) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62127843385361) (lf 801737494722134064) (lf 62127843385361) (lf 62127843385361)) (lf 141303956283625) (lf 7379454317788934766616)) (node (node (lf 132503030833297) (lf 104463134605326) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564270233) (lf 8560226103384309628990) (lf 14564270233) (lf 14564270233)) (lf 3227973) (lf 123151745138718))) (node (node (node (lf 43432789811215) (lf 8855337969871575646252) (lf 43432789811215) (lf 43432789811215)) (node (lf 12886466742) (lf 17181311024) (lf 12886466742) (lf 12886466742)) (lf 128108608430249) (lf 864783498371137576)) (node (node (lf 774711505958748292) (lf 14227767354) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 119311039013001) (lf 1071946878650122276) (lf 119311039013001) (lf 119311039013001)) (lf 141303419363561) (lf 92368640737296)) (node (node (lf 59927477755949) (lf 96766150443016) (lf 59927477755949) (lf 59927477755949)) (node (lf 1080987069898670224) (lf 8707908134668730171440) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17249018081) (lf 100065759117336)) (node (node (lf 3422855189) (lf 491540) (lf 3422855189) (lf 3422855189)) (lf 1585320401457348696) (lf 3375445) (lf 475166))))) (node (node (node (node (node (lf 1106053) (lf 1080969471201902622) (lf 1106053) (lf 1106053)) (node (lf 7852236821) (lf 2097172) (lf 7852236821) (lf 7852236821)) (lf 17181712600) (lf 3408215)) (node (node (lf 113259362508934) (lf 8855392013067104190508) (lf 113259362508934) (lf 113259362508934)) (node (lf 1581121) (lf 129754318340146) (lf 1581121) (lf 1581121)) (lf 132506789159081) (lf 13087637548)) (node (node (lf 30239724216359) (lf 16107044922) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560226109437932765320) (lf 7674728330355460833316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507191877809) (lf 900799095143514128)) (node (node (lf 15906218155) (lf 107761266884616) (lf 15906218155) (lf 15906218155)) (node (lf 102762974726248130400632900) (lf 101167015624754) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303956250849) (lf 1080947480969297944))) (node (node (node (lf 2617368583) (lf 1117024657037197342) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 1098982770468175892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990851) (lf 3178861)) (node (node (lf 14026940553) (lf 1080973869248479278) (lf 14026940553) (lf 14026940553)) (node (lf 565315) (lf 15972810812) (lf 565315) (lf 565315)) (lf 62129722712141) (lf 1080971125838446656)) (node (node (lf 57727649128487) (lf 113262583201856) (lf 57727649128487) (lf 57727649128487)) (node (lf 100949364644900102929465414) (lf 1044926379994873894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2007157) (lf 927820693310636048)) (node (node (lf 1450033) (lf 765686707470549000) (lf 1450033) (lf 1450033)) (node (lf 103367511432038938879508502) (lf 17181376572) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3490073) (lf 10201169944))) (node (node (node (lf 92918464454791) (lf 11274764328) (lf 92918464454791) (lf 92918464454791)) (node (lf 864792845495894168) (lf 96768163708966) (lf 864792845495894168) (lf 864792845495894168)) (lf 16443547845) (lf 3187075)) (node (node (lf 1261056275853262868) (lf 109963377180726) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 13893181639) (lf 17181769832) (lf 13893181639) (lf 13893181639)) (lf 13503521126143666995246) (lf 1117015865977405536)) (node (node (lf 128104984289445) (lf 116561655005256) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192783) (lf 8707718980185845383210) (lf 62128917192783) (lf 62128917192783)) (lf 16577781943) (lf 756688302966554648)) (node (node (lf 62125695672337) (lf 8560172030501967134728) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901705) (lf 1071964470836232252) (lf 8120901705) (lf 8120901705)) (lf 3359031) (lf 1116985074618007582))) (node (node (node (lf 7379454317793767399558) (lf 8855392010868080934952) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35738356244535) (lf 129753781469226) (lf 35738356244535) (lf 35738356244535)) (lf 66527500755017) (lf 900803493190197272)) (node (node (lf 303139) (lf 1080973869248479290) (lf 303139) (lf 303139)) (node (lf 114912455614661) (lf 828760198977306660) (lf 114912455614661) (lf 114912455614661)) (lf 62129856716849) (lf 79169937719312)) (node (node (lf 128654404575394) (lf 131955623329876) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912858284177) (lf 855780690384879664) (lf 114912858284177) (lf 114912858284177)) (lf 9445854497302812229816) (lf 8855211858086892765208)) (node (node (lf 864788446778294416) (lf 130851414065166) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 680011) (lf 8707800059272789360708) (lf 680011) (lf 680011)) (lf 3457353) (lf 100060658843678)))) (node (node (node (node (lf 106663500628100) (lf 13422362654) (lf 106663500628100) (lf 106663500628100)) (node (lf 11437512784544503578646) (lf 96761050169364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1892581) (lf 3375457)) (node (node (lf 26939175854089) (lf 100059450884142) (lf 26939175854089) (lf 26939175854089)) (node (lf 1441187619047702576) (lf 12752191550) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 8855486620552901755048) (lf 1597486)) (node (node (lf 100616656707719) (lf 7822320312737077985344) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302231115) (lf 8707800041680603316260) (lf 5302231115) (lf 5302231115)) (lf 141303419347153) (lf 954842291477364752)) (node (node (lf 1062946280693907620) (lf 17180983304) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134704738771141) (lf 855781789896507442) (lf 134704738771141) (lf 134704738771141)) (lf 3187075) (lf 7600923333064909127704))) (node (node (node (lf 13355786375) (lf 864783491727212584) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651826838) (lf 96768029491236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047258181) (lf 3342703)) (node (node (lf 5704425491) (lf 622638) (lf 5704425491) (lf 5704425491)) (node (lf 46734412161093) (lf 114361960628286) (lf 46734412161093) (lf 46734412161093)) (lf 110016382146554406048989228) (lf 1008916280780783688)) (node (node (lf 57727112224777) (lf 9150593972437638709312) (lf 57727112224777) (lf 57727112224777)) (node (lf 130855844044998) (lf 1153018273038991402) (lf 130855844044998) (lf 130855844044998)) (lf 16712114405) (lf 9664299024)) (node (node (lf 62125695688749) (lf 8707628889501600137224) (lf 62125695688749) (lf 62125695688749)) (node (lf 2023623) (lf 140750643200068) (lf 2023623) (lf 2023623)) (lf 3473695) (lf 8855392002071987912728))) (node (node (node (lf 110512261111943) (lf 8855301938875533361192) (lf 110512261111943) (lf 110512261111943)) (node (lf 9150449853405433495704) (lf 104464745218086) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 7047274567) (lf 878285499884830736)) (node (node (lf 101715094462601) (lf 8265096208204882935862) (lf 101715094462601) (lf 101715094462601)) (node (lf 8486430125394151096454) (lf 747687702123823140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1080995317913796814) (lf 16644595832)) (node (node (lf 101716705222793) (lf 1080977167783411788) (lf 101716705222793) (lf 101716705222793)) (node (lf 62127843418185) (lf 1153029268155433002) (lf 62127843418185) (lf 62127843418185)) (lf 1693419988264583272) (lf 927825091356770328)) (node (node (lf 62126769446929) (lf 1153035862943596552) (lf 62126769446929) (lf 62126769446929)) (node (lf 14564368585) (lf 1071971067906097212) (lf 14564368585) (lf 14564368585)) (lf 3375425) (lf 954857684640038942))) (node (node (node (lf 1417361) (lf 136350717116456) (lf 1417361) (lf 1417361)) (node (lf 35738356211743) (lf 11811651632) (lf 35738356211743) (lf 35738356211743)) (lf 66527500509225) (lf 100066497314846)) (node (node (lf 1368227) (lf 131948912148538) (lf 1368227) (lf 1368227)) (node (lf 114912455614601) (lf 936849888569327652) (lf 114912455614601) (lf 114912455614601)) (lf 62129454063665) (lf 756683905322778640)) (node (node (lf 33538393350187) (lf 136355548954736) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353737) (lf 140749300006960) (lf 132506252353737) (lf 132506252353737)) (lf 17248985325) (lf 954846689523777560)) (node (node (lf 3959873587) (lf 7010555459613533536270) (lf 3959873587) (lf 3959873587)) (node (lf 6241820749) (lf 8707908152260916215888) (lf 6241820749) (lf 6241820749)) (lf 3490125) (lf 1080963973643681822)))) (node (node (node (node (lf 1122437) (lf 622622) (lf 1122437) (lf 1122437)) (node (lf 135802102669491) (lf 1062947375842476052) (lf 135802102669491) (lf 135802102669491)) (lf 1876131) (lf 3490145)) (node (node (lf 1225023080250851336) (lf 116553870164014) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 141300197744825) (lf 15973417070) (lf 141300197744825) (lf 141300197744825)) (lf 7449976939) (lf 12214255651)) (node (node (lf 1035920284480454790) (lf 927847081589702720) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928820162629) (lf 8781713118765142343716) (lf 59928820162629) (lf 59928820162629)) (lf 141303419314353) (lf 8265006115321614434320)) (node (node (lf 61026184060967) (lf 738665109706276872) (lf 61026184060967) (lf 61026184060967)) (node (lf 16376307908) (lf 9002866889763781591090) (lf 16376307908) (lf 16376307908)) (lf 3375377) (lf 900803493458673688))) (node (node (node (lf 13356032135) (lf 1008898681950552104) (lf 13356032135) (lf 13356032135)) (node (lf 136902151184567) (lf 104464611000356) (lf 136902151184567) (lf 136902151184567)) (lf 7315693605) (lf 3252619)) (node (node (lf 2080579607) (lf 15033172014) (lf 2080579607) (lf 2080579607)) (node (lf 97926681115941660810297348) (lf 17181425726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175177957) (lf 131954482479180)) (node (node (lf 128104447402149) (lf 136352327729216) (lf 128104447402149) (lf 128104447402149)) (node (lf 130855776862350) (lf 140749837778986) (lf 130855776862350) (lf 130855776862350)) (lf 2023543) (lf 8855391997673941401616)) (node (node (lf 35737416622097) (lf 140749837500424) (lf 35737416622097) (lf 35737416622097)) (node (lf 1777753) (lf 1062977067757174888) (lf 1777753) (lf 1777753)) (lf 3195173) (lf 123155503644696))) (node (node (node (lf 110512261111941) (lf 7822320299542938452008) (lf 110512261111941) (lf 110512261111941)) (node (lf 67624193466427) (lf 134151559610406) (lf 67624193466427) (lf 67624193466427)) (lf 16577798375) (lf 878307490117713936)) (node (node (lf 118759605084310) (lf 123157516910646) (lf 118759605084310) (lf 118759605084310)) (node (lf 57729259986953) (lf 7674611236765148987428) (lf 57729259986953) (lf 57729259986953)) (lf 131957436235982) (lf 8264825971336519286800)) (node (node (lf 8560118009301034123428) (lf 15033172044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62127843418129) (lf 8707908131370195288106) (lf 62127843418129) (lf 62127843418129)) (lf 1693419988130267224) (lf 10200793112)) (node (node (lf 132503030833321) (lf 96766553096206) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950553) (lf 140753058463804) (lf 16711950553) (lf 16711950553)) (lf 3522881) (lf 109955994992670))) (node (node (node (lf 17043571204107) (lf 1008900880973905964) (lf 17043571204107) (lf 17043571204107)) (node (lf 34638576082975) (lf 127555160834096) (lf 34638576082975) (lf 34638576082975)) (lf 132506789404841) (lf 136352529055774)) (node (node (lf 88255274378863047984037892) (lf 13825065018) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 855774093315112996) (lf 128107668906181) (lf 128107668906181)) (lf 132507192107241) (lf 8264898028930557345808)) (node (node (lf 59927477723179) (lf 74770817384456) (lf 59927477723179) (lf 59927477723179)) (node (lf 1080987069898670280) (lf 8560226095687728234544) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1999084) (lf 819738700165857304)) (node (node (lf 4094058533) (lf 11811553300) (lf 4094058533) (lf 4094058533)) (node (lf 1843297) (lf 8781713142954398154832) (lf 1843297) (lf 1843297)) (lf 3490127) (lf 5100748830)))) (node (node (node (node (lf 1613957) (lf 14227767326) (lf 1613957) (lf 1613957)) (node (lf 101717107859607) (lf 134152767569940) (lf 101717107859607) (lf 101717107859607)) (lf 1892515) (lf 3309923)) (node (node (lf 9731956873) (lf 954868679756480558) (lf 9731956873) (lf 9731956873)) (node (lf 1153027620231119024) (lf 13153894460) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906726059) (lf 1597498)) (node (node (lf 26940786663461) (lf 7822347334334842257472) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285802504260) (lf 8560081975002093977638) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 9445818464106941382832) (lf 8265042144118633463824)) (node (node (lf 61026049810471) (lf 1153011673687425032) (lf 61026049810471) (lf 61026049810471)) (node (lf 729111) (lf 114361557975100) (lf 729111) (lf 729111)) (lf 3375385) (lf 927825091357147160))) (node (node (node (lf 40133852274697) (lf 92364077482024) (lf 40133852274697) (lf 40133852274697)) (node (lf 106115288604825) (lf 129753378816036) (lf 106115288604825) (lf 106115288604825)) (lf 15638241445) (lf 3449251)) (node (node (lf 12282175639) (lf 1080963973643714614) (lf 12282175639) (lf 12282175639)) (node (lf 954873085387358340) (lf 127557308317776) (lf 954873085387358340) (lf 954873085387358340)) (lf 1080994218402152620) (lf 13826023502)) (node (node (lf 128105521160359) (lf 13422395464) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434573) (lf 1062942977796046890) (lf 62127843434573) (lf 62127843434573)) (lf 16712130803) (lf 123154966773776)) (node (node (lf 26941055115281) (lf 1044909887320457224) (lf 26941055115281) (lf 26941055115281)) (node (lf 5973385241) (lf 1062953972912341052) (lf 5973385241) (lf 5973385241)) (lf 3326247) (lf 900812289282998302))) (node (node (node (lf 110512261243017) (lf 1008898681950797864) (lf 110512261243017) (lf 110512261243017)) (node (lf 35738222026797) (lf 12349423658) (lf 35738222026797) (lf 35738222026797)) (lf 16577781927) (lf 1116999919636250640)) (node (node (lf 1288081172555022350) (lf 1080969471201902650) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 57729796874249) (lf 7010555471708161441828) (lf 57729796874249) (lf 57729796874249)) (lf 62129856946257) (lf 756683904920043536)) (node (node (lf 32438747504683) (lf 8855446074954330406990) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192721) (lf 101166881407024) (lf 62128917192721) (lf 62128917192721)) (lf 141303956283577) (lf 8264898033328603856920)) (node (node (lf 106114751733905) (lf 107761669537806) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711884953) (lf 1153035866567475262) (lf 16711884953) (lf 16711884953)) (lf 3342661) (lf 376862))) (node (node (node (lf 43433863553039) (lf 109962706092076) (lf 43433863553039) (lf 43433863553039)) (node (lf 12886466742) (lf 12349489202) (lf 12886466742) (lf 12886466742)) (lf 136905372803301) (lf 1080956280485314600)) (node (node (lf 1026915284316102818) (lf 1080987063388209210) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035209) (lf 140748494700580) (lf 128107132035209) (lf 128107132035209)) (lf 132507192074449) (lf 8264916043329066860560)) (node (node (lf 59927477723173) (lf 97865662087176) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898621072) (lf 8781695110963702595632) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 17249018049) (lf 900803493190123544)) (node (node (lf 7852154917) (lf 12751192084) (lf 7852154917) (lf 7852154917)) (lf 1585320401457348688) (lf 3391829) (lf 105558217064478))))))
set_option maxRecDepth 524288 in
private def p17657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ae0758160854f0a9c15a42b7854e0ada1c6c38107190ca61f9832887170e041c5438787020e1a1ffc3f107fd18661fa80de81cb0fd4072432787e60c9a195c3f306550e9e30c83a68c13192430445db8c92176a2dbc6490b6d189632486288bdb18cc2f6459b8c66166a30fc63f0c790fa632583e88bd7192c2f545cd8b9a18ba30ec5cd0c49177e2e685de8c17191c315440d8c3e1032304c61d08190fa630583e8874f18241d346078c0e0e9a086c0e9021933b605d80e187ea0382675c3c507f70fc41fd4ce98a4a085461f4c038a7a300a1f0c3f507c1317e11e8c5e986703bc61941f581e607d226bc0f109ad0af615482bc820303b4080411981de046208dc0ef0235058e0788162822f03bc08b411581de0452089c0ef02250afe15482be85830aa416042cf85560b3a0b4c0f102d10596078816483e303cc0f840dd817e03720b3c0f102cd339e035800e99cb0dd42c0840899c70fac2ff4ce18166031a66fc2c90769337605c83f9878a0fc40658c8907f116a62d4861a997b14cc65e4cdb816632ca65dc2c7076931961048aec8c2f073427945ef8c3217ba2f1c2c50bee0b8c2f185ea8b470fc463286170c26186431f86430b460f2c021846f19750ff61f883fc99b30dcc02d80d507620c2a66bc3cb008611bc0658c4d0aa933561fa80b701c1179631f85e499a732240624cd1896e334265dccbb01953346259842a999f16042034ccd98ae1552665c53d0aa917862f885e087130e041c44cb38a5217fa326c3f5196516ae1fa82910b9e1744326863f0b5618f40708cbb874a1552306c2af17d916461e88cba800b00143068590984303c46104cc9816e031a663c11f14d9331601e80ca9987034c65fc0d5017e0922615c3b101a916962f385a48c8332fc32045d989222b1a2cec5d90b39166664385988be319342f847018396072438040cd81e230aa062c0cd073e0312201c5810805330630d85d7052532fe27986318c6618c265ec2b9072132ee298839498ab0fd462a4cb984d602dc629c28d18a6318263fc3f5036e01ec63f828e84530f2c1144cb7995a1542652cca50aa1326e1e18c9a8453031c6268550844f089c1d98228996b02fc1e980d699670384658cc53052132be2c58c92995b305431d404580a201140074cab8b0607941524ca987020abc1c34ca7802e01ca2e3c64d0b8d18163268605074d329610380c6994731ac1484ca187a60e5264fc5270aa1100e1b783d5080532760fb8a328baf17642eb4c9b980a185c30c8643193314a42a84c97836e0a422fac6330be9325601f80ca980f14f46034c9386ea1022648c585080d323e1e384690aa9323601f898899170abc55c4c758b9e175432686190b56185c63a80e08b6717642d94c898c26321e31f85a2990b150429f842a98ab31540704c718b9e19346384c69817209d46344c8387e20fec307864d016e09dc6384c7398e616aa634c3c507e231e407044d3865a134a2d8c5b118d20a3a640c0bb18c131fe2ea8c5b01c531f601d80ca98f7186430b4c799822031a63bc0b718c101a616583b480cf019c003806898eb0e7c1fe4b8f83de2e3a639c64d0c1d31c62d580e098bf0f7c62f45ff877e0e042ff4c6f980a31b61468c6b8c2e31a630c85d498cf0f6c241856a8b130f5c2c44c65878a0ff2631c2c7061531861fa826b01c116262c484068bc7192c2f145ff8716031c2d0c5ff0c96168262cc3d718b1317e05f80d698bb14ac297842a98b718642d84c598afa101a62bc6170c32190a62ac28d18a716ac32685ce81ef005407b4c51879e0e4a627c3cb01951186230845f076915b607784610ad9313632185a78c32169a625c43b0919312621d84be82cf127c0c3816683e703cc29281f2988f16ec2da4c4585920c2a621c18302c530f626e8c3c98830b2c0074c3f81e607ca61ec497095930ee1e783b48adb00dc08c45658aca0eac2b645a9819616562ca85a8820703b421f81029873111461bc0ed02050b0e15482c2986b00dc1da4c338066045a618c115083205a207fc0ed01fd30be07681f08b77191c2dd4c2d81da008422581028b1f16ec2c78627095917162dd86470b8930ae24f8164820b03b40824c298552008422582c0984f03b421f80fe8b83191c2e04637879e0e522eec6370bb907d629281f4984b050c07ec0ed01f9308e076802108960402610c4a102c9307e1e68404944719342d54a0d81e607d2438c871141a081c57d4977840a08244bb4871840a08245114827804a1144085480d852218f431f85d0901705bc12c88708f8b1f143df880d08d6202a2f3c6330bcd1f1e1ea837108091f1641387c708d21f12413c46d08de209a249c5150923124c2078490983b14640f64bb7824e047c4cd4b6587ae161c20342f785ee0ba41da430d861a13bc2768bb6861b2d8c2748b64860f0c341d48306983703b4225810498330f7406d4c178c22305632585fe8bef0c3c18d45938b2617da19ac2c70669135e250816889ab135c20c84d49827032c608c5ab0c9a167a06ec23d07be036a069c0dd075a034a607c44d09361322606c25d0519302e03784be981312d425e842a980f07bc1074c03879615421f0c26f18050e661c0839907c20e2a602c3f107720fac1fe4c0381760382600c3f106be0f142004bff87da0fc41aa83f9878a0fe25fec0e701ed) (ReplayFast.packedGroup 6 0x80c1308575146206343b4444f91b607c405989fd017202cc67181fb13f1031e03c8241047e08cc06388d50f6a258c05983bf104617f448042d582da2d72114c275017602bc2e58c5b01c9031e03c823f0466031c3bc8753076e1e12063c0790466031c40d822901721fb2063c23f00f20b4c1208233016e113c05980c70b3e288c16a8cd4845335dc114444f919e0edc47c432b861e0caa1f2c4bb0ae90ede057870f1a550e9e26188b48627129428d42b38c3e1552064c2af157901e6119823f04821dd43bb83b7019207bc03c80b303e227e203cc07901910ac665b8386815f02ec69240798a520ef41c0853d0b0a1e0c2048d6b067215d42b984a5088214d429083e50e96199433386d30f2e0fd405d827507de301c2e485cb0b8e17ac60a8c5b074e18e418f831d1b0603946a682b305620c4418980af00f2113c67743e588120ce429483bd070214f4634874d07ea02ec13a8c070b96171c1d38639058a35343cf84691ade1e8a064c3bd0b0a10246b583390aea15cc252852701921dfc634878081930ef429e80b3017217fc3fa87f701920f942f645ff877a0fd406485ff11c50ede12083b70f0732bc2c2806f0aea15cc2208535084212fa1dbc81f0b0a1dd405d87770a7a35ac1db87a511c91c3e62d85ca876f101c1db877501761ddc11f87e70f061c3c01f8d090b3e288c06f88f51ade344447d47e78eea02ec3bb853d0f4b07bc13a820f0b96316c6764777848225a411f82410eea08cc2c28c91081235ac1db83390aea15cc0f884a50a4e1ddc3cd8c690f491dde05987e711e21ddc47447e7816607bc4fc47758466090446d8775046623423bac529077a090411f82330b0a10246b583390aea07c425287750166232c3f287e70eef0fbc1578d471b051dd63ba877718d30fbc1578d48919715cc2ba8529016631e44658c931ae2007463448cb816e17fc4654c798166110429a842109b612fc0c68c6993f21eb64fe81f713e517f613a80bb18f233b21ccc48706e60c1a16ac39905aa236a1ccc39911a21df43f888d707d602dc65943998a7a0e6464d85fc87330e6448145fd91a223f440f8c690f61154e2948964873309d441242d387861eb2064c38105a617f43018c150c0a165431d80c905ae154a1c6c0b718f2335216ac96d1b0a2422169c38107320e3416a80c90b3e1654302864505a50b5616a82dd0c0a18e42a94d85905631a43dd47ad877a0f2c3d64d8387de0e2a176c2fb05da0ed222cc45908ae0ed26c0cd7f0ae932b61f78cad071517b61f7831d0bda0e2a6b6c17302f22cba544cd6d151135c625d80729adb35b40fd8d709aff11146bf45ff87de17fa6bfc18d020935ce29e870c95132aa46b98a889afb14a41f78d1e87130abc1c44d7b8a7a23426bcc53d0ef935de29e88d69aeb0f2c30f8c870aaa0e940634d7383ee290a6b8c205146135b66b68a809adf0da42044d6d83fe28d26b5c3d5080d35a616383650615359e1af83fe9acb09bc05d864b0519306602f8239017e3062321c64307f90aee15d8c508a37130428d4d6398e6356a6b0c3db09060c0a6afcd2b10f10a7e11981e1053d0b4e16985529abb099414f409b8082026a6adc3eb07f535666398c049a2300fc2348d109aaf09e403d80e49aab09d43078a2319d9354e13b80e29aa30074082464398ae300a2d3c03d1a72190c2d380ca812f01f404b4cdd807a33722efc5df0b71353e22182c09a9b14f42a942cf859e0ed26a5c07d1a0d35261c38d478bda0c7a1d1c3a30c3135162d986449a87190c6a0cc7b07f934fe25b82c0875f0ebc1854d3d858e0cba69dc04b017a035269cc46b0aad34de30f85e50a9934d602d80d287670eac1d980d49a67007c15f4d318766035a67fc3eb07720d341578cfe8107020c0074d2f98e60fea696c05901a50ec61d483b101b1112e22582c287470e8c1944d2b84ea33b2694c0bd001d349e163837c9a4b09d46034d23893a12fa690c2ad0a4e0e4268fccb70715347600f82c09a1f321c6874d0d855a0e4a64fcd0d05c50446088854708c516be05b83cb061e01f430c85ad0b5e187c2fa83290742327c1ca4481891212041604d1b816e037e03e80de80d317d42d74031806201a2618c3c5016630c268cc0c71a2f0e942a845a18b420312114c529016608a268ac3cd0815344e31286229a2334246268cca9a1f16b406f4d0d8746032a685c5270729342605c80ca9a0f0b1419440c18182003a682c3d70b0e102a681ca230c1e0ff260bcc17070d34063078a230c3117b62f6860098630fac6184cff8712305430883fa8b27164c31a4cfd878a058267dc447058133e6656838699ef0f5c2024cf5861e0ca2679c43117f930c61fd8611182a30c2678c3fb182e0e2a677c0050819320e21e82c08a9b320c2a64c3d8c3e30f463a82ad0a4e0e5a66cc0b719c131c60658c8718e1320e1d082e098eb11a42ab4c718c260582632ca230c1e058261ec5e50c3e11a417083a10aa90c9e1878326986314a41c54c1b8a620e425dbc5430ad1209e16383028e03006c1c9402f805e0ed206fc3f301bd192e1f88c708c930fc463a464787ba336231fc3c5190518f600e8c1a8c67081c632462f837a1c0207bc43901ed18ae0788c308c5310b461e4401824a2eda15ac129104d038e1fa80e2821303a4084416187e21002085c0e90215)) (q (ReplayFast.packedGroup 6 0x130c14584f30c62174a6c8c8fd11d6363e2948d709b1b11a423586f29b1709bc13588c09197232c3fe4d8980f60d5c0dc82710522174c2cd80989a8f351c1d286088657130c1954cdb800e021265cc3d506c6318a658c07b04e232c40724c118c5e070c4164bbf861e01f430c806906511666423803d1a12166404e4b95839607144164b9184ba32e25a3c26b0c9918261f78cda895312a425386088c6b09ac05b8cd51822313a2f7c35709560c7c27a85ef0c692cfe29e88c496672ccc5a38b9504b22efa599cb91167e094c5994b9184b609545c844f1895613c269ac417083e122c3a64cf9877a33e25c5cc4b08762e2a698cb1f07a633ec1ca4cbf875634c201cc0bd007115c61ee805b197e34d207fc77901fe11242b84bed855e11bc5f64d8781e603bc1164c2b875230aa6c2c2cb0071232e13588ca9b030f4c6a64d7f8052005c03246ff8cb61bfc038800e9afb0f7406a80d700be09226bcc0f3187e109c0074c99877a3262398c3dd163e0bd406a459386ae0d4c19f87308a9f0cac2c984f2873b153c1ce85569ae30fbc1de8d708c8314a41de81cb08d6190469c4d7188d20abc67cccf90aad014658f839500a233ea6b1c94b11b2259c29e82b09ac302fc02c8d5b8472036a6acc66f0ce2003a6abc0bd009a03526a6cb1f072a14cc68e42b1878e0fbc1578529056117f620885fc84bf097c0e2828a9a930f541b184049a8f0f2c0598d7c889f0dcc227438987de0e22692c46b08d21d72465c2670fe106560938194861b0c344654d098796331263ac3c118e931fe1388c7e91d323d44744345868e0d123f3c3eb0fcd332e05d8d5689ef0f2c66544558796342207bc45509ed039e07380f6988703c46214d1194463352678c3cd072532f61ec8c9093670f3c65e4943861e250a356ca8f051229b21bbc5850db10c0e65589b306ee32ac568857f1a8e1ab415482ab083a10541e783028d5b32ac1bb8cf100de3494211816515a21ab468843779a4a108c6558ad10556107405480a3054a15fc6a38ae1055231441bb4d47884e105429a85769a4b161420480a9054933c621182ab083a33c2688ca6515422b040bb868697e332ac1548b1f084e10545f885350afe26ca5f8c41500162fc40b58105084e28345444bf180de1a1a1c8c3cd07210c0e181830500ba1232270cbef16ee13845f84cf189a20cba570c4d1066d2b462118415181526ce2118415181615d24d2c6cd0d8b130c34746af8d5e1b12363c37315c1100636389b308022b4409589a499df00f41fc42d585aa2ba258fc3d307252b8615482ab00b60f7418249b38d8e26cc5708121163d33b615482ab1ac1338e0a38c26998317242f64cb787be0aac2a180bf07691e963d280e0996701f44ec4ca58d761acc15786c2904f0d944134c9d98ca0392649c01f1223110c16147178e2e24641a88910856b1c4413a870c81d303a415a4c8981e20594211800e98f310440804c699982301260dc26b0f15301e22d81149767116c10c81149717106425f4b8988b62dce2848c4a96c30bfc03249958ae626542bb4b5d84d61c4244ec02d0231117622e8114806700cc0894705913a01f438244af892e12ba580c02d022d2bc6016811295df00b422d8116959b1f2413c883c921f0f0448749a1804a2682518c45d022d0436012810c943702340444a1389ca27e62268470804f009c0d289a188a6042a4cac4bb0b1926461dc8d5a92d311c430e85be8b8b00a404344f987b2101a269c01117f9074624e845d09f2134a0cac02708a206540e885c50215258e64e8a1304062b9a4a1c2c506860ca249cca1b15de07f45c448e991d224f41a1894e91f32bc40fe8b8a91eb0d4c47a4345867e0d1449d48f5868e0d6449c48e9867a0d344a143d187a2306a04bc341012d23961e0816080a30f4c02880d491c70f4c1c98395088e01ac160805b1a520352467c01b087a0be617c82c091972ecc5b084eb1761208e235846910b1206e0ed84d08fef18c430a477b8886111c2bc46c78d8e04b4093813113211b1e363812f02462682363c77b13291af605080a9066113de27b8c4a8d5f1b1c23486ae8d6f2cb456f817316cd1ac635886b7160205f457b46b782f205ec5df46b195be2dcc0bf8b668d5b1af435b86b106a61ab235bc359069a1ada35ec6c50d5e0d1435e47e7877233c23d6c09d0b3a186a3d2c3b91ac51e5e00e80fc8f0701e4126478182be29a23bdc12915991de622280fe8db30f3420346d58daa0d541af87a28dab1b641a986d4896f12dc29985708eef121c6b4477587da0fea3b4c3ed06a60fea3aac3c506b600fc0b08c891a111d3607780ed02b1169630f874c85cb0f2c234803f01961694172474d9a16300a387cc090ae91b4e1b984870615199e1e7830a8c07106424545ff803e0e4a2e4c01d1afd16561e283fc889f0174055438b8c3a16e2169cd5919d9031e2188bfd188e042a03cc44f018e08fc03c82d30b9217fc29483eb01660e2c60a863b0c06165468c45ff8b9208fc22780c7046617fa332c1df054517fe6bc8c9a8bfb108429a439980ba0e622f6c5ed0f5a07f40fc8a348bdb27e4540820314611726119844f11a223f41db881e8a4300746c0451b87fa184c30f8c871949113e1208969018e0904119844f048208fc119877b0f121d5413a81ef03e227e45418a81052e) (ReplayFast.packedGroup 6 0x17b226cc44108860e5a25bc1c116d51156165830a87f30cf43ba43f1888a04121f3c449186d011e0238902862318dc18843a1968a2cbc0bc8ada864f321c684431b8c6e0b041cb4005800a008c481858306360f94445431b84c22aaa18cc35105af0b145df41e59a8e2592058c46f07de0abc67c40ad821e003a023c277116d001601183ed0786001429e8047015a07943a5834d01620fea0f2c3c307da350c2a88c990a4e0c62056c3c307da079416b83fb0c26187c0568c0285af0d3440741e5817214f410583c305ae18dc29381e485af0f0c1f6854b0f06160c28d8ba6808f00141e1802305ae011c18d8775069a1e7218dc53d0163184c30f8551015b149c058404784160f0c1f680470636152c293863701590c6e1fe86130c3e14f41e1855085af0c9c1e185950c26321c22a861f09ee14f405d860f0c2217ac51183ed07e20e841a682d705ba18141f3831a874334ac47543278b2a184c30f8c030a4e082c2a586370f060f0c2ca8613190e332430f8c030b06081c5d343198c6e1d420f2c3ed0c8502c62c1857280ef0a1414e404787860fb436e835507f6183c5118ccb0ee5001603b875700ee008c00283c307da02c402381e5069a0fec309861f0b0632ac11985730a4e0e7423787c883cb01bc0f28583195608cc2ba81670631011e058806f07860fb42a587e50cde19c43e5834d0b0632ac1fd806b049a15cc2ba87e10c26003c69f852704c2187c0238bc9073a0b744e240b187860fb4407834d07f6184430985eb0c3e321c05885510aaa149c2c18579094a12ec65385c911fe25dc4cf40b1878602c218cc7f50fae1f343df815f03522cba058c3a5192a1bb203bc023000a0f0c1f680b10efa01dc18c834d07f6184c30f8583195608cc2b98527073a11bc3b1431983ca1dfc2c18cab00de08cc3b2875d04c21db40d48b6e80ef1e741f683c3069a01dc1fd42c987860fb440340b1804602c4164831383ca160c655806f054608cc07f82110bd90b2601180b10b2a184c643860f144602dc00283c307da032c164834d0b4600fc2cc86fd0466160c6ae8cd485931c942ca8613190e183c5118618853f09dc66a40b18b2a184c6438005078631f40588cc90b0601bc0358aab096e04141018a44816316543078a23016e0fb438583f919aa0ad401f88c6800b00143ab800501620c4c1e78c51053e07941b982c8853f0c4c31b8c510a4e0f3c2c183c307da1bb41aa8bff0c26187c2a8839d0a6e0e942328cef07f21f2401d81e10466056c14f8bb504460b9c1da431386260c9c2c1806f19561f3c3fc82330a42098418c87c2864f02cc2c1806f144a1f4413087fc86271bb41aa8c31103d02c605886e105ef07942c188d281630f0c1f6835517fe30c430886130fd617ac30f8c87079e18dc6288527055a15441ce83a508ca032c01d8d690bee1fa2002c005062602c419342c98b0632ac1518575043a086c2598c3b19760bdc16484d90a3d0c9e3c5858300de32ac3b582330a4209843b1831981ea2bfa058c37301610c4e00283730efa02c60f283c3125902b63c18caa800b001405683cf0c6e314415680b10a4e0f0c1f680b70b2a183c3088613144617c42f5861f190e032c2a8839d00760e842328d690b06186439a830f067a0c9c18c8599062518661f68355124502b605680b187da0f0c49440778c1e288c03b40ad816e02b43048738815b02dc1f683550c12237a002cc7d0efa18dc62882ad016e149c1f683c307fa184c643861f0c2217ac3078a230c321c3434b86991a32032c2a8839d015a02c429d8539000931f63be80b70c122342496c0b70b2a183c3098a23190e186403a8c7d015524a668180778f1601dc13b87728b33069c0f08598924702dc684892304ca3352491c583053e211c31f883a8e170d341aa870a91bf1ec447e863f116901de36e80770ee5166605b83ed0b3218fc3848d09107516662cc871091a70a1415148c3867a248a403c52910411e4e1e183fd0c26187c6438d18836714f446c4023804624b44038793118606cc469852711be008c4968793100e230c0d9852911a70f0c1f68913069a0fec30980bf104224a44698b1e83671e4c011892d100e230c05f83c307da152c1ee81b3072a322c293871907fa183c3098a230c3e154429b83a51976037c49141b3804624a42948793004624b440388c307860fb42a583fd0c22184c30d8c150c3e16741c382ad073a11940d98c8b983215c20d9c3dd125a1c641aa8c170076017c4278719013a06cc4514c178612349c18348df994224a2461c8c307860fb41fe860f144634ac46f48d387a634c415687011a6e03642378239109d1e4e011892d0f2616543078a23100e234c3c948ff87da0d346cc48d391be335413b88a290b714f42a84821869a0abc60b83fa903b1be401f885a862330a41cb40238622008a3f7c3550ee910361a6872086230c4411a8cb5017e25ac06980d707ba34cc20680a706fd10364a58967069a322a188c31110421fbc1f683c30a7a0ff4309861f1936154440e831f8a4e3282188c31111a60edc47f431187da0f0c1fe860f1446365a03bc07b01c5008e41487b912d616543078a23120e335413b88b8800b008c1f6835500ee0c7c18d8005085a0c442064d9985ba0c7a6cbc9071a5623622cac3ed0b2936566988d938e020352145c1b904d2))) (q (q (ReplayFast.packedGroup 6 0x1465e807683c3118408c4157882a107424540c9883a0aac2118ae080ef01dc00285750b9203240ab804704460a54469415780ee001411a80c9854a034c00b80a500e6062c2ba4077850e160c011800500ee08fc11a886b08d6011c14b829b0a962ac424883dd1aae1b2c064800f00e200745c582248193105c20f848c80ef001414385830046152c069801700ee149c2bb85c9019201cc0c5829d02ae0a142a580bf01ae0f74411849110e101de00280d3002e078414385830046152c03b8299014a01cc0e9818b03ca15dc02386cb0a3e08b41ee8d57001e105c2148534845b152c1bf882309222f845ed831717b901de00282870b06008c2a5815703ca01da064c0d300de0c3406441e581a6005c65f854b017e035c6c383a907ba03241bf8823092235fc0328331005a164c11681f517e5055e06980171a5a017c025807302d6079420b841f01de03b4245815683cb0dfc00786ff082a1074357835709162afa0f0cb1f07a6353415482bb1aae1b2400741df866e140c19841b583fa2e5a064cbf1008900a60148084800b00140f281e10192161464883d509b6152c0ef81b51a4a17620dac58519220f5403c81b509b2069c3ce84690dba1ec41f782af0bde1daa0efc58519220f5415e84db0a96077c248864283bf01e40ef84d8836b01e40e982a482bf01044e340c983c206d4648858507aa032403c806702be1c04337415f8a96136c248866f0b4e1c92064c4db19220f542c2854b09b203242488ac708d211ac6a3885681930af40e98c4314d2112c06488eb10fe057c454444b91fa22d40af888885af008422541b58e161f1c1e581e109b6152c2c284d91a6601e424881b505ae135c42e41b58a96136c248894708d22e0443481b511690b5e234860c83c3152c16b81e1192216141ea82bd0cca1ebc3cc82af0a36074c3b38771188614dc3c346658b0a1d420f0c2d7192216141ea82bd03c21c2c03387510cca1c0440e898e8ccb1cdc39086650df11d4620485130ae91c2e2c280a90811078615e81e103a6310c38588e710fa1e04453470b957a29a415788fb1166057c443453782be2d3a16bc2d70a6e32442c284d907aa01e415e80670ec61b742aa879d0082272a29bc54b195e1f1c3d787990b0a136415e80790a371d842488bec85af136403c8537192216141ea8067057a01e420483390a3635bc33782d70cca1c94380c03d131d0b5e05b873912ba0b5c4a3466f8dfa217401f898e8ccb0abc02189ca8b4f11bc02189d28a6f136403c8caf0f8e161415e851b8a961244436894b17da259a15ec77b057913662c282a489af14a40598cad1a7107963db800503c90c6e17f8490800b00142938577000a149c18d44b78a8e1514604431b872e18dc26c8d1c861b105c21284be800b0ddc00242f98226045401a846085d30f341ca8cfb19e107de17a87010581055614a8ab6826f0b2c61d40ad82f22c62018c1f715e500160568287000a00c409b82331aee011c12681550f0909361db88d6806302b40188287000a01bc03585750aee0a5c14d8533020a093411982e910ee210c25580f503822b8a174c88b10d612ac13084b6849b011c112c6b11115011e481827511ad00c60568047006104de09b87b684472f045148203160904de05b83cb0e7e169c435404780e2063418d84f70ae500c614380050062011c2a584db1716136425f849d00e6007c2ff82bb072e0ea41bf88230ade0cbc2c98bf4808f1364143800509b612fc2108233187e3302018c4d909b6152c037806b18160c6c2b9816715a2109424e81f5001e04dc5c5824d018200c414a80a9008e2f7c5f184e317c900c6151821d043200c44118b9917ae2e045ac8b2917f6065c4054031879e01240188d84826f08cc1428664815b02b41118287000a04dc2ba857703ea14cc112807307ce0ba414c8047151d0ba617486d70ebe258c0e68b5e85d30a74132851b031e03c414e826509b6152c33784d70832108c24680c1061a0df41bf82c718760be419b422589b6152c00f82bb06fe208c2488a95175a0c5c5d84137844a01c40c582e8815b0a1c00282230e161d440e9857703ea14cc14e826500e202b43db81370a3735dc0aa413781da04dc62882a9001e0304087804f045a361417cc53700ea146a09bc4db06fe0b041868393026e0eac1d6822c815b0a1c00282230e161d440e9857703ea14cc14e80ad050905561e585511a2218e2056c1d3031e03c4038866f0846003c056810f0726055c17c81548ea3136c0398007003a007c2ff82bb072e0ea41bf81f5010a0cc42c989388e1708940e9807105d30c6c152422589b2136c03984bf003e17fc15d849d072e0ea41bf832f0ade164c5da4223850e0014037806b0446089407e857703ea0ba4255888a844b01ac03784db0a962e2c26c831b097e0a9424e80a917762ed42718bb8844701ac03781df054a0a74181831b0aee14cc0fa810504460892174c8f914390896445890311ae12ac47c81ef142d088e0568393058201740ae815505d208941118c3a863715bc26c831a8dc300f44c5469988d6215a34bc2f3190519c603d81bb013119be0b4818e815b0eb41d5822d1b0e02b2321c7b10ec62fb43ce461980fa0ca22ccc02900c115563d882af0f3914865d2820315e5147e223801f0585146e1e580b70aa2351407244f783ea) (ReplayFast.packedGroup 6 0xaca2e5c05b090e1d341ee805b061a1b4a2e3c0bb04de03922d3cc6b18090cae1ee85fe815f14f42f380ae85670acc195854b0b4e16342ab85b184fe362c55b45a78a96135a2abc54b19150cae15988eb065616bc294894680a30f4c02844f38fee13ca278c26b09e10ace2a782b28aa709ac2d3454f8f8e0fdc002893e85670acc2a682b30a9d15462738a908a9f0014174454d800a1e8228dc12513410ba65c888ec85670ba403782b30786175463d83fd07da1e9a159cc1b051a098c3b5420f878609bc6b282b303f6083a227c1e3089d0ba65c880b70b4e226c32582e900de21e2278c27111290b8e162833b05c51366002891a81170b2c04544cd837a072c44044c384de02ec32644a9803a061463c816487c30a0455b43bd882a003a1d3c35918790dd63178c11172a1be21b5c04308de1362070c5b101c10c76237839c841f14f405d820f0b96316c1f042b390b618e451183e0856314a42d7429d8a520e72145c39f1a2d097e1d282b2844b29f44c7812b148907de1cf8556816b09c464b40b184d63032002c00505160a741ec8405016a02c458f83950552111c0fb80d51a9a0aec3548d288163001405a80b1125502d6058828b053a0f642a680b5044a35346bd896711a223f405785c70a36251a112c28b053a0f6405a8225163e0aec1548d571af2003c07685ec844b0a74058854d0f8e259c05887390162362445a40b585160a741ec80bf016a06ce11c80d6816b0a2c14e83d9017e02d46ca854d0162101427c80050a96124c4b381b3044a0f64202806f172a08a60548a76844b06cc0f68739039e29da0d9c4690d3102d614580bf0a9a0a741ec84050f8e352460c873105160a7405883d9080a0ce4434873912ba259c0e4846b00fa0e9c2a740b1800a02c405a81b3167e0ac448a41b3853a35243e38005016202d4462871b124e01f411488e0816b02c4145829d07b210140028529016a1c6c1b88d6106ea24546c784f0816b14a400280b10d561aa41f783bd05160a741ec8405067202d449a84cd122a352460c892710a60c3c69c863b0bd60c7443d80711aae003a05ac36f06d2245449382af081608942f740b185160a741ec8405016a0dd41b5837101620e0c6b18d8f077a0e0c1c08945118e14f413780bb00de21fc12f8d90816b14a4058828b053a0f642028339016a333c0d984cd0952231a0d9c3831ac502d605a80b1077a06cc3868d730aa218e42e380af0e2106ce0e784a90aa6230205ac54b000a0a2c14e840301620ef40d985510c7235f451180b50952318445f40b18a520a2c14e83d9080a191c1ba83711ac20dac19c80b1099a251442e8641098622a2058c94b016221b2323c5290cca191c145829d07b2101419c84cd0e4a1994323828b053a0f6420283391832352439a86fd0c82130c38446658a52191c145829d07b2101419c84cd1b1222a4145829d1a92306432381cf1b1200142a681ed011222c403e89d68c8f153429485af120d1536145829d0b0213e2278c9130162213a266c3ef055e11a427844a984de1532253c4a7095218b426645ef877a0fbc1c3454d817614f41de83ef1a3e15342a845538aa60e7c5a3455384d617ba14ec28b053a149c6508552853b0a742d789028bdf2d1c1d285ee8c8b151c66f4643830a01ca306c1b7039220da302c16b00e5153631c86450b8e175c10781f9051913c61e3854c864b02fc6ad425f867e0fd412f81c50b9e174c51186050c62039419284f08c032c7c15488e28bcf171c30644d78ae2121c323432b87a60e5429385ae85170014195828b09ae179c17086008c1b18e464c46018f1609742d78c7f0a521dba2d7c26b04ba16bc1cf8c5489af0b8426b879d0806180229bc30f00fa14da300c2e10c02179a26bc2e109ae179a2d7c26b04ba303462a85570ba1135e26b878b04d630342e785af0f55135e26b86018f7236243b944d78b020da468a428b800a0cac30082e109ae1b743e382e10f3a0b84306834f08d21e2c3d5825d05161dca26bc2e10dba0b8430687c70f3a135c6c787b08c1b33943dc4601800a0cac2f3c2e10f2915361c38601182a179c31d854c8beb11ac1ce45ef901a15422ecc1b7013116be2f8840a8aaf187c68b453786820ca2205c351061e352a10ac21507690c661e68394861b0aac62042e984e206ac14842e59a8e24aa170c2e1061a0b943e3840a85cb0c6417480b70e220d5c47582e51b210ba617483188a3718e464742e99b2201ac17443198632102e05b85370e210c666728906861b2e44170c8e1016e152c170871b1a8e24ac1e6830d126a0d5c17289150b5e249c1b18319114a09dc0dd828117522dc45ee815104a10c661e58465016e32e401d80cb0b3e288c28d430d8806160448a840b06320da449342e187961f1c67289350aae0f3460f833906d6249c48a82c508d20b842f9830d1149155e48a8d8f12550b8630f85e50aae348417045a784e2226a29bc42911350c761ab84ab0639146e66a839184ee2292172c2e50a360ab429383908a370f2c01f846909b3032c626839c89af0dac60f448b82da2bfa225c263151910a60db8cb08657240c152829c861b0cfc040832a854b2e443db429d800a24c2116c5750ae614b460442258bea1802111c22304e209ac44c422391ba09dc45041e5803a0f9a03bc96315da2e1c0fe8a18800b)) (q (ReplayFast.packedGroup 6 0x18be1ec84048c5b1ab4546462588b630ca30cca8d13f6081c54c42a7862e0b6c15345ef82d612fa2f3c21302290d8626f832306c1170e2b68a9d04a6096c530456d84a60964531411988b6046221fc43f003a30da08cc56d023200d41da45bf94de047c52644af89be12ba2b1c0d10602019a17dc56305f61242075c5bf0b86000e085800301d5178e1e48c948bb70e0c1578d33130d16862c08d6e871316841c441fd940e07f454545bd8b7a305c1bf45d9938a0b745e445d5801601ca004c00900e5172e2238d1c8b7b0f6c1eb837e8b6330b461b843f0611155e2ab8a32877b03b41de8c368b570f4c6c9459f885a114416f84e908e110be21780e9054e176c2de41ef946a05b45304031971a00c45d240f584c207bc07a8ae88ae3317c1424161878605821e3c5410a7e10ac62e83c68acf0f7c2b345658032040a2abca6d025a2a4a167c461059d15561f6835507fd153e2aa87a68a9b0a1c02e454b86aa34bc66544d99432287c1028a0889af02fc2a1823d1b0d133647b826b124d132e2bd8c668137072404d4069874e183c03444c798ca3352262c783049512c66c588ca87130eec1c4447f87ba355a1f1c33b0bc50e6e03e88b080d301f41a4847f02c20f8c1cd80e300d21862242c35b11c911fe1a483ff074e183a23ac0b30fcd119e242856a889f15042b544339a22167a1f0c483060d0f2e00682ab010a0cc21e3c47f0ac90e9e511807d01c5039605b80e487470d7c6358160873b2ebc16e8bb886d701ec2ec4343803a190a195c27711750c761f68d0304bd0ba61af816085cb0acc47e42cd86b600fc6384059878601641ac8c3d0c250ac61a483ed07f6183c51185f1061e01f41d142a58c1e33aa12fc07b1aa5093623a8306833314a44c88c5706390176028891d00ba00120cac2cd07690176028891d07ee0654028805d059224aa02ec3f7032a0b446c0805c832b01440ca8051049a24741f6854b00ba066412f84d700a20f0c152835307f6184c30f8b3f193224aa0ccc05d00a20664028825f00ba0ac41f683c3054a0d4c1fd86130c3e180465086910a4e216a158c05d06560ac40f185ca856301742a5857084bf155c02e424d80a224520ccc6a10c01022e1a988c280bb0174028879500a2022c170891c811701440ca83cb123a066430982e505620e9c48a405d849a014412f82a50f2a014417482e500ba113c1e786d30eee022a172c2e512390ba60288195123a24541f6834d11c218fc452425f80a2097a159c3eb016614a43c942b193660aec0378637020a13da152c02312350a76002891c84bf0fdc67284d8849b152c1288a8d00a22384130806f10f508a60ba8a60832b001448c4053948a047c52c405180a200140ca80530566093423483c7045223ca126c00504990146028819500a6152c1fb858d153608e42d8424d91de16bc2938529194225420d8c58d155506662ca8004832b014c15983c7032a306c3dc8469053a1e2a0cac051056606540028b9111e506560848469078e152c1fb80590b1a184c54d8ac70c3e35d40a5839d04122912084cb91120d01661ac816080a701440298ce500b20424126890280b3014402982b3032a09fc6c58059130a0b440cc836d155e01ac16d8d311a662ab20ccc059130a0b444ff806f03320b7416f8aad11ca186c2eb8c29051a080c51b4199956e0f1c55881b10a2a098c5578343110906560298051021308e42a9843280a7014c2a58d8b04fe092c547405399ca014c152890280a704242a984330566119c02881e309b60a0455b8a7100a62abc47285030a1e183c30d8ab51566288c2f885d7092e0a3413186290c4e182c26384c50332250c07280b70f4d014e0f18a7109b60b4404682d905be2ab44c28053027a052469f8a4f146e2acc0bd8195013e2772084cce50212001417487a082130acc0848a9b15261454548834d0866088e13588f28213082c02881e3021229dc11182811561088e1448aa2821301440a9813f0212154c1f0410980a2136c08e82b3078e145427e85090aa616ac1408a4f130a2abc5598ab508a6065c01281090686125c26280b18b9a16fa028c22300a20dac15980b1000a218a114c26b053902c611488e50c26186c30f85d7016231d412f852704d632842948840816302c4422425f8c36175c148806f172908a61ac867f0d02211447182b110cd088e02882b319ca21ac11188e50c36175c058884684470d3443141b184be0a32028c2b305a2152c028849108de0dac563858d07b210141fb806f000a133411440518566339402882230a9609240d84223800a255a028c2b306d6088c23783c700a216aa256cd410ba9014605f82d1037a014214ec25d181a097e62a825f0ba10146028806f10f20ac4444422386d602fc67282b308de0b44135822300a223f460286130c3e0a72225c0050f4d0dae1b5844b0ec50dae225836b05c2218a225c2b305a2152c1b58ce5092211bc1288a9286d70acc168854b06d616342488ac708d211bc436436b8566152c1b58251089615340d8ca9b09b611bc54985150a2e13f42848a9114da2a5c54a8343069a06c40de84970962189c30584ca88670a04547436b8566152c128844b153602dc26d83c708de335c1b58a930a76145c27e850914da2a5c54a81bd0362125c21984c7095a1894316444b80de112c41642b38a9e) (ReplayFast.packedGroup 6 0xd861b0835706a61c7a1b0c71d06be24ea142c54d12b500c6142864300610a163238284854f0a9c16d85dd0bf60d82290c03f1395134e1b48d04899f0b744e644c3801a021406444ab89561a9c34581bb0cad12ae255868d036e1972255c1b9039e194a234c42d089a18a46898470841b12c410642cd87920b3215bc3ed0955005600a82b6854f10d4153443784de19fa213c3ed0ac90a861f682a08053027c014440182a6158a09fc13f1765032606480508653006419443f38312338a1e5c18d0ef10e8e1e58050873f0f14664428f8b2e288c07140e1839e0384147839f07450f060e784c2874f007c64986671a9d0e0621b8bfc867b0cf439942758daa1b5c3d983570f41096621b84d284570f7402a80d4833729345378197154d055e5598a8714ce066c52a40bb87b60c22028c69f00a20f02057c27501761e92043c4010d0501a605b852080a301a4028858307ca108c2138165141a0962034c6cd0cf21afc0ab834700d205843078a231a561a6a034c06900a2002c2138415060608cc5068c370bd901a635f8157068e19e403480af001a021c1be89e100fa193c1a381610c1e288c68d822a82af1b2c034c0510b0a01a46b58157158e1b3423486b2815f01441c08bf1046a0aa458f86790d8602bc34d4381870219e435f8423083a003404384cf0cc601f44d289e6870319e402886bf074e0e0411a8bf10cc50e062c383c305522c7c1f986c30d36198c29e80bb0d8e1aec1c086b28b0f161c36543a780a2161c365800d0cf2023404382a9163e1afc1e182b1074e01f42138a0d1966094c4ed43a78d7e0d241d3860f13221ad22b6c5351511014602883c10d560fe633c80050a990b4e0e7829080a30fdc02880690d9a1afc211841d099e16343628aca80a31afc355805107820b4c2b683c30cc615341fc861b0bae1a3c1348c968adb1b1c1e1866d0a9a0fe43078a2318ee19e2169c05108061b2a133c26705a50f0603486ce80a3014436680690d9e19e4028806902ae1acc02e86bf001a021c23489e300fa198a028c0510d6633942c083c109f219b21e0c0690d7e0f04326833b0ad9193632c87510ce915b61fb856d000a19422b6c2c50ada19e21e0c2c50d72197c33b833b0ad9014635986ab00d20f0436780510cf10f06365864d0d7e198c1e083f90c1e17c44a1807f0d1d193635580690a9a1ae22b6c0b7177d15961dc882081eb2a742b68a8280d31afc3b28c5900d203d421386ab0cda1b2c1a48a0d0d8215fc23a8527151217242bc40f581ea198a115c29f0ca503d611583030016109c20a8237048230fc34d8683186e01bc07a868685430fbc2b24259955629a412c8a8a850b00c4326864280d308ac034824304160a14150422b8eca1aaa034c76500d232dc34940698ec231641158cb704ca1afc005800d00d21a52115c69b0486109c05f8543045501a632a80691ab11d863b287610d551d9662c86cb0cf209ac360825d18dd1c2e1b98cec8d830aa41e886c28acb0aa41e886c0829b05342b246ff8dfe1c2a3b0c24317e1181e13589068bc3150c2c6432982920f9a171c2c5055e0c3c17185e1065117ae2f58759007e20c22f5c03d00821db21c0c33b058a0e041f782af0c0e17ac2fb475f932e0494567475d8eba1f441fb8005110510a605b8428871300fc1c444678a8608ec233432d865a2b2a2c5c1c90525161e1ec858b080d119e1eb858708cd1d7662c888c8ea301f405b8d0f0bc50b3e61a82ce8ad71504239856a84572834115454b87da152a1f1c2af07c51d36515812d14a51cde0958a2a871302cc1c4463d878a02e466244fb855e271a255c35519b912961338b8e8453127427d84be833b08a40ce84a50e1510f621e8d1c833b067439b817702d618f454f41e1876a08840f0442f889a11c431085bb033e03a20cec73702e205dc11484a502d61c2c537801d0e9a04740a281470266260c5518a4d085e06744ed80a100e510be22882dd002610d421780e9095625a23a6c4a504521cc438540fd82d603f239bc22902d628b452f8a61003a05f46128a5a8e6b05ac31e473182d61e5a390c02b019e018238cc0a903d511260b584491aa11c2e5168a3f02ee28d2380c01f058218dc16146ff8dfe08a60bf82288dff299c0b98aa48de3143462446d38036353a348c6d303df1bc4348816f03dd1bc63698a5b145a05e453046d38b92177e2ef86d314ce05bc55246d382fa05c453045df94b629e40bb8a6e8a9b153412e88f28a9b153439785df102d15362a688168bbf31fc45744399a620afa15bc439056e177c07343e58b060f9206cc3d301b101260248ce68d93161420446af85a20abc1a88d3315710e36059838c81b70f6c65d404587be01ac0228d2901b50cb619684d4893703cc07782268007114c24d819f00051ab65a482dd13551a6616e8b068d23296c5378173145d1a0666983fc8c2f11ac30b41bd837a20e21bac713039a246a0dfc37510f606fc42781c70de106fe0df81c10e3119fe133826d0fa511b623687228cdf02f4017420d91261f5413a88908337096c0cd820d111d199628c81ea8a4300f41df8c1319a9136626c86330a4119361028ae68c8f07ec018464395da07fc5c3410d802204346238bfc8c83065c26443ff86a60ffa150c57f054115c62b882a0895b12b4147463b806e045a31cc25d18a5)))) (q (q (q (ReplayFast.packedGroup 6 0xf42d48c008daf001447643279802068430983a5064d1b5601188ee8c9b30043b486e688db1ce4396872308da13ea315c47f001d151e55084ef154511761e7864c83430f0c2358ccd05d100ce58e862b08ba00cc5968b75034227ba097c12f0a8e25e40988a3c8da327d40938a028897010c4c7441b88961eea08ac115083630fa363c0b70d851b16431860910d11b0e1f6835519dd1afe40b82b70dd907de0fb86128b3f049c4bd4547825e04b4095898a826f167c3764035806a04da279c4f307f913462a38ba6837707340dd4313883a108c2688312837706ec417446d9b1a11b234ac4dd16f5156e271855a83c304f40f0400182da00021a2c3450d290d860468360881b10b420642898af60a22252c25d09491ae61e4861283830d2448b41af835e070441746b58772243a2f4c35b06aa242a0cec19d159112c600287a887c712c42f443bb87760f8a04cc075013106ce05f81b28897112c3ab429d853a24da301c4110c0504be4be8a77025e28ba134c2690fbd1a0e5c887108437087410d43e387de0f8a14ec29d1011010e021803d00821e6a021c72300861b6a292c52510b9199e1aa86f284431a0c333421f843e0882357c33d0e751a9e1a0835512411a6e0c38ca68d2b23a44a489550676257a333cbcb137a0b745e1434591ea0d12198c2ab066106460c880e88b7f16fc51a44538cce114c58d44c989922b744d8812f16d118a60b58164871718a4537412984b20e2c094468d85a20dfa017c02b005d199e229866715b91a2e5928b3b033e2f3a1b0c35d06c107a60f4806f03d9190657e8175168117ae2f586410da11a0e3418bc505be26ea341c2d905b626fa340c35106aa216233bc67717a519fe4cb89c102ea269a33ac675179919de57d8175167919d659d817515f1199e09089b08c5318a44ed465f89f235ac033465d80ca019c1ef866e8cb3125c01345c1812a2a82001c5c1000518a6047898283c300b400b80a703c11326264899702622bea264c12d025626fa229c75f0256047c4d1437b86420b441bd444d889a114c59342c185a20b02200c45309922682177c40105dd160e25082fc8ab70b7c1c642fd83060592177c2ff0b060c6c033855b0cdd050601681410b05042e1798c28800304b40c8843108a218a431086230b7616dc085800117f9088611083b483c31c8403282ef05fa07822c1c017014e2d821acc3590a370d542c1433d867a1caa238c19108a211c430e80ea8163146c05882a6881b13744fc43f182d60fc21acc35906a610321acc72b06b21c7232ac4431a39194e08e86248bb30efc66c434f8bb22f5a1a2c34512820d3c4a64649869e1ca20edc1db0e9601043a346418e0e010c37741db807a076a040c6410e0a01ec04087148c831b8c400807f0fa918ee4ab800512d91866464800511a9181e15787da8be3001439445db81660efc6c145c3902e207c157880e8b3f0014397437586ea21222b3c8290c0e24d2111c2231239158e3d08753000a1ed20abc19d02ad15260ce8aa483d705ac0f5439b80f60e6a187c07f061d151e14b829916bd14d608781588a4b00fc020876288d3137423442a788a61902086c1210219004e00982a6825304a42cf452387061aba217c2d10bb50e36094842e86170efc1c642e181860b820d2c30d0615009e19181a5004d06562a38194861f0c3c29143fb85560fea25ec1cf0979148e19d8d06898b31b42aa433186620142171c3bb06760b8a117c4c5045d120e241882689eb120c1ed8826898b0ed4230863a897b06e438444b1858a0cec2f88cf48917110c183438593fa2a7c1c28aa888e7291c53b812912f90bb621f818e83cb07940c742cf85da0b3a231c4eb157d0f1e1e183c6837b355417441ab835606f2204c16702dd0fee19b8050878f0ba4169cc6b05a50ea61e286808743148c2a4432f87520eac231416f874205bc2458b6e82df35b40b78ae486270aac197805085ef0c4c17b436d82ce15d2196c3ef0ac50cae066857485670aac159805080a7014c53e42b386da0cc2144c3df0ad631741e3856684f30674144827914f10a260ce8a6684f305b451f427787860fea0fcc47318b9038e13b80e283b700fc3df41d986be13d20aac1550347068c5468a7f03f227ea0e9c1d30df20d4c37a41d386be0d5443041a383ea186207ac0f50b86194c12a8a5c81c701ec0718c7302c105560aa858905360a540aa81d303b6076427c86d9098a32441d483ab075a0f5420485730aea12d425e837b0a6a106c292881b046230cc19b415582aa074c0d1823504f1068e0aa829b03b2076c0e9828904f208dc43687c90ec621ac37e886f00f602dc1af82b313d20b3443481a310ba30cc10f83cf0c890a260e9883a8347296456181a30659055614d815484f32b3441d41c597fe02dc68041bd838a06f2139cba116c60a245d5420d89620834195827304f21fca195c32b0fc51796135864905190f261e485e5190e327a048c091012602544b9409192fa02444eb421b84360ed2329c5c31501193e5e08b9304b62d12326c5a50c25106620c8c328c8f0bfc24941038296040a321c01b122118a6218812308a211c22fdc2d100cd146e0cb851a8bbb086457845978a1e0dfa153c091062e0a9a013c453004e132605884c88b0f0a1448e458386b60d7c49e4565801a02122b1c3bb1951) (ReplayFast.packedGroup 6 0x3b407985ec80c7109420b8c0a8063063c13c81f2801b018c07880ed0062069c14c8295001900c602081f301e203b413c816f01da03cc14b803080c71a7402081f301e203b4079826100c601a40378ae902ea2ccc327829b006315bc018406f80d201040f9826104b62e6c14d8bc080d301040f9826101e203cc59a829b0c9d018e02081f304c203c407680f304f2018c5988ad303fe2d0c2b782a280c703c4076806304b61adc0b68af680c703b407982d480bb01bc0f9404580160112028c00b0f8e0f642028ce518b232f403580a70152330c06a8d351a51003602081f315ea13440b98b368017014400582f70109002e20a800b00a20104082800d191207cc21184bf0dfd0146355806307f20a1c031805100ba19e2028c66305520144034852700ea01e462886b280f3018c24281f7059901d602882a9163e19b2034c05105520e5a031c0630d9d0146028807500d201e41b483a280f301d426140698cf201d403186cf0d961a7c331806906720e8a03ac0510016108c1558415001a01d402081f305ee0c0c64484bf00f2040435e827880eb018c33c805d0d9d01a6071868e80c701a403180c901460c4a034c05109a601a403182f70d5501a6031870b0d660a1c031868f0e160aa4034866d0cf232dc58f827105063294556406980c61a3c15980750d9619e413880e50d76288c150834d0549018e331809900d2002c006811b00c6031415483d10af6329429086b28237014415484f4818b01a4336409980d219b462c8098816702cc06240998d9a0214255811b0d961b041df82e90c3616741af809d02361b2c1af86c1077e0fac13484c109e61194174861b0b3a0aa401d85bd01320cc2134c11b0d961b041df82e90c3616741af809907f5046e154865b023630143098c870bb2194208dc3d10e71021e0bf8ae4810b01042ea4073946e05cc531406980e601a4261407380e602141d1407380a20f7c154800b00e6130c24184f9163e010465b868f048a075c13e862d0cae1a9433986930d461ad42a5408580a20f7c154800b0986120c20e800d196e046c1de800d0016019402882ab010a0cdc28384ff010d090644d87fd04e22382115c26b04d107ce115870303e61f44120868510f218044448c050c1e288c69588750562223402e8235846a068a158c1f30d0a18044448c050c1e288c158424184821daa13ac2ad070e149c6498576845709043b582751106184460a81f3045621fc15a8d8111110ad61c1832d055e33fc6998207153d08ae3e882750c1e288c120876b08fe1a143438879001e34ac11580bf10e90ac6120876b18be357c43a427583e61554441424190f207cc1208595110509063e8860f14460a7c4394095811e025464e423f8c26321c05c8ce0846f0ee41f582d307f908ce1dc83eb07fa184c64385d883e71d7444541df807e12141ad86b883b70aec1868c3a838b069c0e281d2806f00dc10f41d983b22ddc5be84df16fd07660ec84e909c62e0a0ecc69516f1074e27084e709da2fe20e2c4e509de2fda0d0c1a1017e0f4c3228d30834302fc2d54179834205e40bf8a78834328bc0be8a3e82c329b4098898082ab05541ac871f0c921cea0afc1f30ae5032e065896e82ab146c1b0894906a2255209bc0710181010602081a281bf11ec22740af809e1152034c2ab00a215940ef404180de0102023c63b104901061f2804080870fb41f58952808308fc02082370482162402180471049016605983a8808f1fc43ab86bf0f91010e02082410b1208dc11f85910086016402387b710d601a44b2405980b202bc05b80df107a1b0c46640df878a34ac2d68a23190e183c31e87ef10c502be13a87b1015e1df202cc847056e2302021c739056a0c2c36e4041847e010403c823306ee010c41586ed104a0f0c3f8875710521d54326845d101d010e021874512da24243dd895b0db6236a021c04300b21b5c1db861880b307c402c88d901970edc483405987860ba43078613144601640de877d19aa099407a81850bd901663c5805911d60f3c2d288c080871c441db870c808308fc020804306ee3244364858507aa0bec32f82bd0f8a032c0ed89d281971b7c37586e70e722fb437240438082209402086ed047e1f24143882b0086008c4094043864e1d5a020c23f0086032c1bb8c910d9216141ea82fb0cbe0104292898e80830af422580df008200f44a58959085e259a020c7a30f5e1e64020846f09f5037e23586e10a9e057c3ce40cb847e010c09b863b050e037c0e9886f050e037c1e1816102aa184c4318763190e0ac40e280b7059a032c1cf886500ea023c42e86c500760b1c1c583cf057616c41018a2e81bf037c3dd86c712b5037e06f802312b1037e1e1835f039a11ac0d082e901c60e9429d85390c1e18542d48a230c6219ac33487a701be185c25381d8826f0a1c36b8847026e241436c8788826f1b540d083a50b521e2a021c23f0b460fdc1bb8c910d9216141ea82fb0cbe0af437e81370e82010c23645a3847e0a1c2f887450dc61bf436e872f016e18241f685950e72168c30987250c3e0f3c68585f48be317c439e46e380461caa11fc071047d186630c87ec8be317c4374423f847e08d40f886e307ce17b2371c57718722a2215bc78b0e220adc47946db9aaa2ffa315c2bb0c551b5e48086d70ff51b6605b85a9878a)) (q (ReplayFast.packedGroup 6 0x9a402480a9045901d60d581af114606a442740498b9201d40248cf70842104460f856c80eb1084506404984d2127424f84b30822020c69e829500ea09a42088295093e07bc134808308220a54212804901e61084506815502a201da0aac4b3010a07a2041c5c9084a12cc24e8269093e0bbc041806b02a9020e1a2808302a906c65888bd102e62d520cec31f06261bd41ad885e820b007408284110c521a42080c3b318560f4c08083b482cb02940f3415787d60ee40e240398afa08ec01c40c587560eba004c009008301040ab8295018a02140d94157810a104402080c50c520672078c6991311038e296853301c503160ab80c500820acc0bc801d04ce104408240df893208fa06bc6a71231018e4f189e709ba2792028c14f03cd00e61eb80df055614ac0fb400987b20024667862f014e01ac05480390202035201cc06301e1002606b800900a2083413f800b01ae00e411e83d918b213e412481f11a76003c00e81650361014606b8039047a0f646678239037e1cc402840d783960f6406b807108fe0796034800e839708f40e5820d047201a41ec8c5903ca046c1958cc283cb079415ac4f70aed079601c81e4839700e40e581e581da0f642e48343059607942bb41cb847a0f6462c806903960b2c12441cb807208f41ec8ccf004631641fb82390662072c15a885106ea00143de42b5839e0ad437d433196ce2b7c1018a10859701c4165403989f218bc60e83d900d200e466d82cb9a76003a01cc23d029e30ac11e80690272053c01c82cb065b01c400742cb87b2333c0f5423d80d208f20e5c1cb039a1c6a11ec3d9197e034c11e82ca81e303b4078803086570f6400b82ca864f17fc007431f8d020c4c1a686f686370074302431390b2199c42a42bb8cfe0aec0bf8173135d0c3657c851915fd0ade32082b686170d5404e859b0c2a155202cc3eb00b10c0e2f487168513031414442ff851a128424e8030859700bc00740f3860e0e9c16580f28537266c0b989ac8533084c44e422d8b9207ba042c16702ae059c2e4808482af0314348804080eb01d417740c5853608b40208157018a1bfa116c1630081089e4e889bf02ee26b20abc157003a0fc40204157845a04cc17f82990082089c6178156844f0104116813305360a641138a0d08260a5217fc04105fa0bde208829485df2994550817314750bb6586817f17dd0ba651d8ac102fe2a8216ac2ff0636156432e42d38cea0b4c0bb817f15ad0b4e5a98173161d0aee4c9817713390ade5ad8bd902e62c5a03fc39b103201fc3ef40c9819219da15ac6f5000a1b7a159c49f04cd08f600b80d2831f08f40c741b395562b240bf8a44831f0f7c2bd818f0ad610840d942b187da0ffa155c57d0ae50a360b4803084cf18a40204243814e0bba11fc12708e108d602082aa845f0d0415783bb011e0f8c2fb41d3855e074a0d9c16d0ae9035e13f80bf0366035406b801700ca08743374201921a00fc3c741ff85b20b7c4d48173133102460488a7513c2023c4c4411188ee04420ecc97b12fa047c4bc41d386762fa20dac0bf047a150c1ef822e836306d40d84115842604520e2c23f19d506d60da8b0304022baa0dac209036906c650a8a0b03fe289a045c96b0116246a0b5c3c5098d039618f8738819707640e284eb03a5008e07288290046032c46c4023846a008a072c0230afe090c2b84023926a20a40118c5900d2002c2b3890704ba18e414683a50ba2187c4b78c9912cd011629f854101ca15da011c2b1004616342c8882912d6011446c826f04cd008e27c802302d606c2011c16b00460ac612e89068047246c011893284cf31bc4b3416b926a25ac62f859111b2259c4838267105105960b5816480a305ac02841f382d61c6209bc13703e507e60fc81f2808301040f942ab932a07ca066c16b01990aa617681f283cb07940f942a582d60caa0dfc16b037d03fe0b580fe854705ac37842a182d6348a114c16b04510a5e0b58ce2852b05ac6a8428982d61992004c16b0011046e08d81f2850f05ac613428382d6308213ec16b194d09e60b58c2281cb03940f94269896a07ca0c6c18d03e503e607c81f2820b05ac0824185830a07ca0c4c18903e5062e0c581f2830f061c0f9407180e207ca0c0c18103e5060e0c181f283cf05ac0f341dd83ba07ca0ebc1d703e503ee07d81f284c312e40f9416382d6058a0eac1d503e501b603681f283ef07dc0f9408381060cca12dc10101ad01162bf88290b22011412d8966808b08f426b804484b71d0c49a88b904e206dc12d400b99422c7c00585ca84b7328c60241658ade0592028c1f307b2096c05f80d500a2329a0b2c0310bfa059212dc27f041a1ac40b386b6845b01043cb40038b76000a0bcc179154a28d40bd8a6e8017002c3154137801604da0fcc00b045907de005870e834f002c0fc418f80160a220b7c00b190905b60058cd08107002c04140498016012208dc00b096d04060058d288183002c06040f38016339a072c00b1811038e005842a801f002c00740c981922c4c0b98b56819305fc0bb8ad8818b15bc26c40a385a2123a04cc3911011021602081f300f32aac522817314d101d603c8075010a0d041a48954810b1abc03cc59300f20d1c1a5872880f3164c393835f129901d64af833d06aa253a037c4bb03e5003600686a880d3) (ReplayFast.packedGroup 6 0x2a9415b8175168a03a4054828881d32a940ba8011052a0aec5a282211676145c21180a103d5037e14a80110a26143411040c7823a04cc0a1814700022e9a049c2c3088e15da008c27f0022195464985c9081215bc31b4015861208f2008c27f0022005420b8445010f059c0f74015802209fc0e0823d06e609341f08093073208845b980868023004407289830b8229ba008c0e504fe04140638015002209fc56e80850bde11045b68209141d031e21d850b016302142f740118a1e0042049c22107320a1a038c6030c5100560e381ad03860d1404682211556143c18d817880230c6c0434003839e06ea000c001000614641b9806b00e20562001c0010a1e140c28c800302f228d4526898303362a8c008801480070004001836f00e308f4614898315460b7454f40038002146400e850f154a140c26d83430c0a01c41688093149a066c5518003154d024e4d889a3137e269c216817101bd01c611e8c2906f20fac1f88321092e113403889b1134e065c15385cd02e203aa038c4010162067c5954003892e10b42c780e88003088400f800101da30a416b83cf034900060018159000214740ac800105fd000e282851100e2039c0f38aa501fa0b4406380e703ce2a940968a4d000606240d540038126063c57d80110702060c2da80031679024e0948092825b079c26d8b25179e2f2c216840d071a188c59d85b70302096418640fd825a039c11082bf0322345407e4191844204b415f80e70872079c2828183183e06744de868b0bd504b600f822081fb06745e840e784420a540eb40c7934626fc4e1840d0c42000c0c189a6812710b40c481830356156c569407183c601aa033c9a3138626f432c89748053145c5554025930625fc0fd898c802b00942288123018d00060358415079603945378a3500020e2c21089830b82004428781bf030e298400a8aa3086233cc2da85b90b76182c30e8191149a074455384e50326284c1bd8c0e802b01ac20a8a6f01ca00044c185c10a1e06fc0c38a6100e210841e58a350d2e2a7c07385b500520b4400a806701ee2e2455380031499019e2ae83848053143c1bf8492800301ac20a8a6f01ca005c00085090052276c04982d51541000607e806b000208f4033827b0012165a07ec06b00022a7c1e58a35082a29bc09682d104fa00542b7838480032a8c00b83cb146a105453780e50caa190c34d82d105ea298455085470002024c52689db01de002c2cc406b883a01740e5806b02ce05e2035c05d00d603f20e5c1cb03dd04661d680c10231108e59c801313d910861e5845309922e242b089b515da04ac5af441d80ba07a428881630a91105e02e80830bdd10560f3818a86ff15f41bf40498886017402485ee825b28d40968aa284f72a8454f82d9154507060e0827a87e3270c5e382dd17a90fae4d18b2305ba2c9a110c307044208f2107cc1f05ad063e0c481e704f202a40528307047a063c10782db1575083e0c481e701522afa0c7c18903ce02944c540e58dda105c388873f07e22d7420a86dd031e1d1412e85af18de03920c7c4170e22105436e820f0e1a0fc45ae873f0cc216440c787390e860fac1dc825d097a12b2107c3f10e7e32041078a230e8a183c60285910e71105e1f880090dba1a0c376441597220fc21ffc2c704790fee1e98d3b064d036e06d823c87ab0f5411e43f9814a00c2028c40304790106020805082cb01040b2430380820c0a03ac04100e906a602081a8837701040dd43f180821c6a100c0410401022e020808a837f01040df41f3808207ca04cc041013109060208240853b010414e41e9808207a2040c0410101088e0208222841b010410643e58082161a1f1c0410bc10f7e02084cc87b3010466142e180820b82124c04104910efe020884c877b010434443bb808219f20f3c04103cd07b602081ec876f010446243b3808224721d7c04110910eae02089168753010448d43a7808224621d2c0410d410e8e0208924873f010448f439b808220021cbc04112410e46020892a86ef01043c8437580821ef21b4c04110950d86020885286b301043ca434f80821d6a128c04104a10d36020858c85030104140434b808220ba1a4c041113d0d1602088a2867b0104448433b8082201219bc04110050cce02087f2866301043ea432f80822022195c0410e91093e020824e863f010449b4313808224ba17bc04111490bbe02089348597010449842b380822382125c04104950aae1978c44852b0a5439a8204852b1cd427b4205840a2aa451a820913f908161028a43040e27ca102c2050406281213fc10502f1016e02d823c830301040f3818080bf017c11e427b869e143c110423d91d608f412e8041101e08f414084f1153909a66518cfc84cf09ac0b5424784ba2a8211ec041122907ae02081ea8383142428581c0845b084c61f41c19792271416d8bd081af010406b8355038105ee020824680f3144403c40ad808209ea043c409045a021c0bd8afe810f021c056422d96de021c5c241cb8796177a0bec2f70c5105ee0bd8aa4810f05f404341c597962d440b98b0c835f06bc5a68173161506be0bf817715a906ae57e8bcf17aa04a44e141a9922e1c4c3ff890b0ea21e320aac06704fa075a079c2870309031661482d7018a30ea042c2690106021425981eb093e1a441344083893e))) (q (q (ReplayFast.packedGroup 6 0x2340304109811a0df207fc08d0bf5039604681ec815702ac07240af815e039202dc05b01c9029e05380e481fb0754072409f813e0392036c06d01c903c600881f881db004411a40eb826a045201cc011007103a62a683b280df0044037406585a20192071c2d1057d0336168849081930c1411e40c786ca08f2062c2f3047902c617a823c815f0d9c11e40a985ce08f202bc0570479029615c823c814311e411e4093860208f2045c2f104790136026823c80ab015411e4087879e08f2042c3db0479020e1c182748103054c12140458022011203cc01103ed008e17780230f720424414405d80ba0392000c11d15562a340a481350296000203bc2250a2a04ba038c489047901ae11e837101c900e60348038809f0dbc11e402184ba1792009c2d70b2200440c68013009e092c16b8021185a040c61483cf01da01c403580af064d01c616b8c29079e03b400881f9026e1912035c06b069a30a417380130022013c12582d7185a03b428181110aee038c0c284a280d70b5c614804f002601ac008824b01da04dc0ed406b802206141258217043a03d401ac3f707ca106c3fe82e11211004e009810b004230a416b80ed002230b4240848708fa07e4107834c8027004c0358077185a056c16b80ed004230a403880ed079e00d4193407182b60f3c22f80710742043c007407786220b5a038c0110a6201142b4406b80220622027c021185203b423f800e809329ac537802983f629ea009c013003610e402681e4802700a400d80930026006c0248cfb0a620e3c027825103ea01da027c069009e0c9a024c0290aed010610b821480531b4c1758643002618dc2b78029174e2bd41018a20805315bc00880690a62092c08d8c3b148a33a40fe4013985230b402782d7079e03b41934011802600440bc80130022021a009c17d0d22004600880a9009215dc224801305d10046020804906da01ac00880130c0a0d0c00f802901fe145c0f5402980520102035c0a504f901260668041802601e4041806b014a010404282a3082e0124222808a8083020c052807900260b4c020808100e1022e00881c5060e08f4356817301e1020e0f380790026020c169804100e20514040c0c5047a30a4040408383ce01e40098083036214440f54083810a0a8c0098145018a11144c4823d185202c42888bf505ba2fa2040c0fd002101e603c851303e501e60f98519018e15e2038cb5117de05dc5e5404187e60b4a009c041047a004c072835106b6255c19c8041047a004c072835106ba33dc04082850751004e00980cd00e2004c020823d00f210ec22180a50022020c04582db161205cc5a5408b85360042041c1ff002101e60358417002501c62e48013808208f4009807918520a5c052807080f308f41fc801105760b6c16f80c9087a06ba038c01101d2089c07582db02ee2d2a009c013089215da009c041047a02940508583002215dc2e5801300d615d42ae807080830ce402080e500d6029403c8083011501e619c804101ca0294062801101421f1c0358079066a0a0c37f40c587e61cd4183408b8bde0a8c245407980f2098c0458347067e0e9a03cc26301160eac1a98396808302340f58339008203140b180790dfd010604681e703d6121c201833901ae0a54131830700822a32062c2c703ce04cc0a28147018a0eb4631413383ce05140a38306825b0d8c11e40899a1a0f22040c0e500121684201823d199e16041e682bd0266020440f85c310321d5c1f7822f007e29cc0aa842e810302040998403199e0f342c082bd047a2d9407280090b4204ec044812d0f6104ee072823d0f56258401f863511ed02060998403199e0f342c082bd047a039400485a1027604f4100839f055e10bc2e2808113bd04f6072875101120dda09dc23d01ca0cac19b839b007e0204171413396ca100c00485a1050a06a2044c0e500fa0abc04489de825b100c3a8823c81cf28bc4bc808f13a9019e2bd80670ae9031e22481b280cf04b403484b3034e14bc0b7852b02da01bc2bd85310b92147c0b3840900d608a428981b100ce132c11e827d018d019e03581e701ca04e402080e700ce098c181412d8af615ca094c167039504161ee823c80e704f42ee406b988601cc28881dd03c6141428b8519014201ac08282790dfd04160b28307047a041400984a901d2063a082c165060e08f407f84a9031e03f6356817701f903fe183823d05da03f40bf80f081fb133c5f3401380260b7c16c899902fe2722009c0eb02fe2c2458a899b002627aa075c9d105b62faa074c2df05b227240bb89a880e7037c0ee82a501d20a040f180ff00e5037e06f8099048103a6052801081bf08ac12040bb817608f2063c39d136d019e23c82aa804f29bc4c181311545004614a8011004e0fcc11080a903d60044013829507e6088405480c703cd009e00880270b06019c280854908760a82033c011004e0a5411080a90a0e07aa013c011052a009c11080a901be00a614482a4804f0044013802903d5009e00880a10152037c075811d0276059c552802700ce270c26f89bc804f037c00880a901d60bf424a8167154a04ec08e80a1052a2a9c0748bc313e22c8c26f802681d701ac55540e9954a02840548aa10026276a06fc0e901be004407581eb052a088421d80df082d03ae07480df03e60042074ca350022) (ReplayFast.packedGroup 6 0xa32024c0390a321dec00f4039821600e4223801f803e0b0201cc319003e038a01bc0c7004500be28c8022805b013c011401587620052013c055004d00a62d08022804f0134007402589b6039200ec0bd06590066011806707c9001e00e8011031200945328a75000e004407d80f9004e26240c68ac109322a440818135157e0064528842d047e0b741608ab8804f29d400381491521007651d801d154100965508011030a28ec00ec203140100662768462800f004400e800700ba00941ad8027036e0eec00c4027906619ec2918835001603fc6468758804b00940db860d1066307c2918834804b0efc1d78c1f0a460da200ec007002e046c00e81b7004a20cc1aa8836804b091c01a401d800e005c1df811b075e15543078a23006a0dd412f834a80330ebc291836900160d3c07f8c8c802f0f542024007800e047400e81cb0552005c013811d0795005e003801d002e00c40a68038802f00b4003811d0796006400b80cd0ac200a200bc11d0796006401680170072001c01485610049006600c80371495009601181cd00b6029c08e80f704a2012200bc11d0072005c003843b005a29b40408a750096024c53e8561091a115c22c8025005e033c030402580b6024c20f80a108b20094127404b805a008c08e801d03960d7402e40498aa22a5a01cc97d005a008c0e68048805b047400c8007007210fc0164039823a00740e58007007214241544049803a04740e5805c80730064029814d000d007600c8007023a0074079802d83b2009e0138121024a28ba013c0190e6e291a00ec019000e04740088027012600740168a4a803b001c0138093003a004408e8037005b034407f805c804f007400c85bf004e28bc10189f6804f0474003802d003a009c01b85610c8e004408f8a3b0072008c28484fd147e290424b8405119e28e421a8317095e189c30582a706420c8c4ea809f0392035a01cc4e709da290407b8a3e806f331c519402d803a00a600c8052804f007400c8a2b0b7e080c4fa401d800e04740794019823a001c21f8019003a29b2012c01701810076003845b023a18946038b01022e007401b807705f50066003845b023a00640128b010039009632980068033001c00c8031087604740e5845b01de050428580231896028c0e680af010a01b4112855902320b3a00ec0910155006608e8019025205e200cc019023a001c312845b00ba2c04073812b1301006608e800708b6179c00c8007027e0474312816702f20174073838b025600744c24019823a2bbc003c007003204bc012874d002e00b4077800e804b049c08f8a3c803b00d41298038803301940148049003200740c28073009500760248007004e047400e83e7004a04c404e8ac480cb047439840298032001c02480650652023c0148095013b07ec5424095824e07ec5244049800e006408e811500ca0ca4024808f94ae049c5624049823a0064003801d186e103c024808f00cb0194098859e811f104c116406594a604944c54049800e006408e82990da2081c014ca4d024e2a8a003c01914ee001c2398a47024628bc1948049023a12a452d8a6f006a07c412a821114e1001e00c811d00ca001c10c804b095204bc0168a3102ce0784047400780ca29ac537811d15e2044c097800707ce00a2032c019023a084c0758af1025d00665368557023a0f2c08e8a93024e0584525802d003228c4053808e8033155c08e8a9302c200640938a4b005a01840328105012a0474549812714962c040b0409588c202fc578408f81961474011404b81ea00d201cc039083205a201cc0ef007200b400b800e80732764535897f011e12a40b3817900b900d608d804b007200d401e8846806b00e4423804b0566072404a8903006a30041af87ac806b02540878034812b012c15981c901be0a442e88c87016600d41eb803911fa027427b8318807323cc01a80b700e200e404a823b006a02145db85270096240c1aa853108ea23f204ac095118102de01c8903016e0abc01a859111f902de0ef804a807300d404a8039118102561598095006a2d9405c4095806a025462c80b8812b0ccc08d802307820aca01ac2b30096025448180c300690256025801112121ff41e280b70aa6192c2198291189e025402e409d985a0e4a00dc01b01c5012e3c5804b0012240a025c78b01a6027409d804a813b1e2c0698c5f009701a4025800b12a604f43fc404b80d20fdc602861b0b3a00ec159811b002e003c026804b06b602740e4883f01da109a069c78b01ba0fdc15980b901a604cc45e83f7056602e4069811b180a186c08885d7016a223a069c145020202fc08d80d301aa08e4082883f11e20d6c0cc4145820202fc48482c9020a0352080c06911fa0f4c2ff8100827b01a4159811b0aaa002c30d85d7016a225a06ec78b01ba04ee1fb80670046164415980b90236083411b88bc82230ccc3f080b9823602e40888909120614f464d88fc8173044409d80b882231644481820b027a019c011820d039e044209ec3c1021f019c01140b98172240c087878a8173240c033878b01720b34484813d05c903b629380ec827b021c481806712121694309855511e504ee105813380d20f4c1fd85ff0492096a087c10f0237004402e41118522169c40f410f804602360e7835f086e09a2032c08d00c9042e046868c80c3)) (q (ReplayFast.packedGroup 6 0xfc0014031816a000a017c30b007900a60288002804f099c001402198ee000a00fc3ed0079007601480028037008401e40158036000a009c2910005003600b811a80170974001c03d00160024001803505960cbc025860f1446097c17b400b803e003416540038006002c00880fd06c1003601e802107da00d417b832f0c7e0d62005c003023a011a001c00b003a00f417b80030016003400a83590b2209141c882af19fe109c103863300262e7200ac03d00420fb401a863f065d0036005800d0b220e42006c03d001601c4042802107da00341dc89910c22305401780270a4e0e1c2ed82ad002a0d62017c03d0042002c11d8245076e055c1ac4027801601c404280450ad1008e00080710091000e140803d0016000c00f82cb004200d404c832f02d606d41ac401f98b2002a001c01f015a00d400182f7013200ca00fc2f706c2041c1db40038006013402e401d98b20b2a005c035053a0fdc00c803d063e0a7401083c30eea184419783ed0022002c1fa835902d6001c555897104ae095400f83e914d22af418a81871591002e01e831f065e002403283c3003a01a408d800b063a0d2200ec03d063e0cbc004802f00ca00841f682770c2230541e1801d0046010c18e8069067a0414020802707b100be004831f001a002c1c8803d01da00ba011c3ff015e020c018401d803a0fdc14e401d823600f4011801d000d014e00080db004500f61d98011007a0172024c0010091013e004825d0502037c027814f0286054409c89b915ee2ef4590843108a2043410584a5049615f40af404f84ba2e6a020c10500810126011801f07fe02ea020c05f064900f601e804900a60154027804080ab09bc13687d88083010440a4053807a0124457826d00a901260298956807b00f4024805900a61e8202cc00912ad012602488cc80ab164402a4049807a1e9c1fb805912a60124111881680b301a42c881a1003203c202ac04912a500fe135803e807b005c1f280530002004400f83d112a6233401e8233085222b201ec3d112a60214002803d0f8208ec0388bb70a4e11d44ab403d807a0164408405398b20f92000c0630001008e011800080a302340004025804a0002027c3c70001013603080008007000c000404b85620002024c2370001011e02a8000808706f400040418782000201fc0e1000100e60298000806f19c4000402f9ae20002016cd67000100a60e7800080430d4c000401d86ae000200dc1b90001006601c8000802f001c002c00106ae0d7c1ae8339002e255a000c001065e011c08d801b003215543078a2306aa001c002801d0a4e00040b58d1b07220f7c2138036800b00140878001063e007408d801b008e0d540038011003e15543098c870c3e149c14585e3010e0e4a00ec05b0aed000600d8005021e030c00082510345000600e80210001007602d82b48033001400c401b8036011c014801d0043097401a401d805a00840148043007e046c1f285550c36175c037835500b62a940088005174e13145cf829304ca0124020802f003a06dc1398ba3173a181c234404380d2002c010881f005a008408d80290772301463486130392187c415852910b61fc411c87c8802b017c00a402180d2002c0148043004200d2023c02d000a011a01fc069001500a6002802900da00b6002810e805300a4002806a80530bdc197811b078600a402183fd0c1e288c12f803480530f0c08d800b077a0e9418e803480370d6400280670236006c1aa87a680371d5c3b98271023601ec147836a800b0024016804d07ee106c08d801b000a1d44028401b805a013400d80e91029006e028802d000a046c1a0803f009634544e7881f0036074a002c029103200b4026802912c201cc01483f70236001402783aa80e700b4026800900520fdc3a784b10f3d00b60048029005a1eac0168029103201cc08d802d005210a4458404f885222aa016c04f102e013c0048757005a046c01f804f067201d41e680890be60c3c3ef4075809e00b408d8389103d013e01682c500e60ce400483f7023601f403a8537000a1d442fc85b30b3a171c04d80770efa013c3b1407780121eea03ac02d0012046c3a887a680e70ecc014807307ee0e6c0028c59074501ce016811b00e6102c187833080e700b400485f90b3a0cbc1ac811b007e025a037c58b023501b6032833a80d7043c18f406580ca0e9a033c10f0ac50196002831280c7136c085402389b60422000c00100450146028802280c3136c03a405b80de008a02ac4db03d1014e26d83e2809f119c011404d9a0a008a025c5810045012628a80228083140c011403989b60d32018c10500b6032200fc01f0116007420380130072062c0b380310ade0e5201cc01f003a013c0358023025a031426a807f1436018a00ec04900d2002c00e801f00ba02a4045804b004603940018a6d00d205ec12880390082086c2a181370461012e033801d04a2004c26c801309ed0076024801f00ba031405480b10116004c00e804b009a01a4125813700a6075c29a832680a701a40848195076a0f8c2a28078809b012c00f8049014a08ec056820d0e02157c55b404b8092164400f80b1002603140ae81d7069a2a6a00ec04b00d2007406c404b864a091409940498026147c1024031992600c201cc21f05f1007e02e80490072004c00f841104c2) (ReplayFast.packedGroup 3 0x4402e8035003a00040058a6e8003000c00380010236001401a80090052009c3f84009800e00d4000820d0236007400985cf144600843ee8007002a004c2e78a23053e2092000c11b0022005c000801d0502037c55b8a71003200e401280530476008c015849b00ae003a003c00d000e1d5a001c01100060092003c00d000e00244124007803e046c016861b0bae007400380bf041a004a003c11b0012006c0038001020a007406a803b005d0036006811b006a002c019400d807a22dc0068339023600c42e9859b006d00c6018811a807b31641fb80090835000e02780028067)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17657 : (runProg 6 (evenMask 217) (s17657,get4 s17657 0) p17657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h70 h74 h78 h80 h87 h90 h94 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R (R (R (R u78 (R Z720 u74 74) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u73 := (R u109 (R u78 (R u77 Z651 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s17657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5270 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z1317 26),(R (R (R Z7182 u16 16) u74 74) u80 80),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R (R Z2460 u16 16) u64 64),Z3712⟩,⟨⟨Z320,(R Z5484 u102 102),Z320,Z320⟩,⟨(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R (R (R Z7344 u16 16) u80 80) u94 94),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127)⟩,Z2669,Z4300⟩,⟨⟨Z932,(R Z5744 u93 93),Z932,Z932⟩,⟨Z1883,Z7464,Z1883,Z1883⟩,Z2873,Z4809⟩,⟨⟨Z1122,(R (R (R Z6769 u16 16) u28 28) u80 80),Z1122,Z1122⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7681 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u126 Z3304 126),(R (R Z5004 u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5303 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1395,(R (R (R Z7256 u28 28) u64 64) u74 74),Z1395,Z1395⟩,(R u113 Z2515 113),Z3793⟩,⟨⟨(R u70 Z382 70),(R Z5546 u87 87),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R (R Z1674 u80 80) u94 94),(R (R (R Z7364 u16 16) u80 80) u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R u113 Z2720 113),(R Z4558 u102 102)⟩,⟨⟨Z992,Z5769,Z992,Z992⟩,⟨Z1996,(R Z7531 u94 94),Z1996,Z1996⟩,Z2893,Z4872⟩,⟨⟨Z1164,Z6794,Z1164,Z1164⟩,⟨(R u43 Z2222 43),(R (R Z7736 u28 28) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3433,(R Z5031 u102 102)⟩⟩,⟨⟨⟨Z160,(R Z5367 u93 93),Z160,Z160⟩,⟨Z1457,(R (R Z7304 u16 16) u80 80),Z1457,Z1457⟩,(R u113 Z2553 113),Z3862⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5662 u63 63) u93 93) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1780 u102 102),(R (R Z7384 u16 16) u80 80),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2787,Z4676⟩,⟨⟨Z1025,Z5797,Z1025,Z1025⟩,⟨Z2053,(R Z7602 u94 94),Z2053,Z2053⟩,(R u107 Z3033 107),Z4898⟩,⟨⟨Z1214,(R Z6852 u94 94),Z1214,Z1214⟩,⟨(R u43 Z2247 43),(R (R Z7775 u64 64) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3517,(R (R Z5200 u79 79) u102 102)⟩⟩,⟨⟨⟨Z188,(R Z5393 u102 102),Z188,Z188⟩,⟨(R u26 Z1524 26),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u113 Z2617 113),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R Z5716 u63 63) u93 93) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1858,Z7429,Z1858,Z1858⟩,Z2844,(R Z4772 u79 79)⟩,⟨⟨Z1065,(R (R Z5851 u63 63) u127 127),Z1065,Z1065⟩,⟨Z2072,(R Z7646 u28 28),Z2072,Z2072⟩,Z3096,Z4948⟩,⟨⟨Z1245,(R (R Z7062 u16 16) u80 80),Z1245,Z1245⟩,⟨(R u45 Z2297 45),Z7808,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3652,(R (R Z5247 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5276 u63 63) u79 79) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1327 26),(R (R Z7192 u28 28) u74 74),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3722⟩,⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R (R Z5498 u63 63) u127 127),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,⟨Z1627,(R (R Z7351 u16 16) u80 80),Z1627,Z1627⟩,Z2674,(R Z4382 u87 87)⟩,⟨⟨Z957,(R (R (R Z5751 u63 63) u93 93) u127 127),Z957,Z957⟩,⟨Z1887,Z7469,Z1887,Z1887⟩,Z2877,(R (R (R Z4825 u63 63) u87 87) u127 127)⟩,⟨⟨(R u70 Z1133 70),(R (R Z6773 u16 16) u80 80),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2177,(R Z7691 u28 28),Z2177,Z2177⟩,Z3309,(R Z5009 u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5309 u63 63) u79 79) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1408,(R (R Z7271 u64 64) u74 74),Z1408,Z1408⟩,(R u113 Z2519 113),Z3811⟩,⟨⟨(R u70 Z395 70),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2746,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z999,Z5775,Z999,Z999⟩,⟨Z2018,(R Z7560 u64 64),Z2018,Z2018⟩,(R u26 Z2962 26),(R Z4878 u102 102)⟩,⟨⟨Z1202,Z6811,Z1202,Z1202⟩,⟨(R u107 Z2228 107),(R Z7742 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3439,Z5039⟩⟩,⟨⟨⟨Z174,(R Z5374 u102 102),Z174,Z174⟩,⟨(R Z1461 u90 90),(R (R Z7309 u16 16) u80 80),(R Z1461 u90 90),(R Z1461 u90 90)⟩,(R u113 Z2557 113),Z3868⟩,⟨⟨(R Z589 u28 28),(R Z5682 u102 102),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u107 Z1818 107),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2810,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨Z1029,Z5807,Z1029,Z1029⟩,⟨Z2058,Z7612,Z2058,Z2058⟩,(R Z3047 u127 127),(R Z4927 u79 79)⟩,⟨⟨Z1218,Z6865,Z1218,Z1218⟩,⟨(R u43 Z2251 43),(R (R Z7781 u64 64) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3574,(R (R (R Z5207 u63 63) u79 79) u127 127)⟩⟩,⟨⟨⟨Z193,(R (R Z5407 u63 63) u127 127),Z193,Z193⟩,⟨Z1574,(R (R (R Z7331 u16 16) u64 64) u80 80),Z1574,Z1574⟩,Z2645,(R (R Z4117 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5722 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1866,(R Z7435 u94 94),Z1866,Z1866⟩,Z2852,(R Z4779 u79 79)⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R Z5861 u63 63) u127 127),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,⟨Z2083,(R Z7655 u94 94),Z2083,Z2083⟩,Z3102,Z4963⟩,⟨⟨(R Z1249 u87 87),(R (R (R Z7067 u16 16) u64 64) u80 80),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7822 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3671,(R Z5251 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5287 u79 79) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1387,(R Z7230 u74 74),Z1387,Z1387⟩,(R u113 Z2507 113),Z3759⟩,⟨⟨Z360,(R Z5522 u87 87),Z360,Z360⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,Z2679,Z4474⟩,⟨⟨Z971,Z5756,Z971,Z971⟩,⟨(R u45 Z1898 45),(R Z7478 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2881,(R (R (R Z4858 u63 63) u93 93) u127 127)⟩,⟨⟨Z1149,Z6779,Z1149,Z1149⟩,⟨(R (R Z2202 u105 105) u110 110),(R Z7701 u94 94),(R (R Z2202 u105 105) u110 110),(R (R Z2202 u105 105) u110 110)⟩,Z3325,Z5015⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5331 u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1412,(R (R Z7296 u16 16) u80 80),Z1412,Z1412⟩,(R u49 Z2526 49),Z3829⟩,⟨⟨(R u26 Z473 26),(R (R (R Z5571 u63 63) u87 87) u127 127),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨Z1748,(R (R Z7372 u16 16) u80 80),Z1748,Z1748⟩,(R Z2758 u62 62),Z4608⟩,⟨⟨Z1008,(R (R Z5782 u63 63) u127 127),Z1008,Z1008⟩,⟨(R (R Z2044 u101 101) u111 111),(R Z7579 u94 94),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,(R u126 Z2984 126),Z4884⟩,⟨⟨Z1206,(R Z6820 u94 94),Z1206,Z1206⟩,⟨(R u107 Z2239 107),(R Z7754 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3465,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,Z5379,Z178,Z178⟩,⟨(R Z1465 u90 90),(R (R Z7314 u16 16) u80 80),(R Z1465 u90 90),(R Z1465 u90 90)⟩,(R u49 Z2579 49),(R Z3984 u79 79)⟩,⟨⟨Z611,(R (R Z5697 u63 63) u127 127),Z611,Z611⟩,⟨Z1837,Z7406,Z1837,Z1837⟩,(R (R Z2835 u87 87) u127 127),(R Z4737 u87 87)⟩,⟨⟨Z1033,(R Z5824 u102 102),Z1033,Z1033⟩,⟨Z2062,Z7618,Z2062,Z2062⟩,(R (R Z3075 u28 28) u64 64),(R Z4931 u79 79)⟩,⟨⟨Z1224,Z6874,Z1224,Z1224⟩,⟨(R u107 Z2271 107),(R (R Z7786 u64 64) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3616,(R (R (R Z5221 u63 63) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z5420 u87 87) u93 93),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1580,(R (R Z7335 u16 16) u80 80),Z1580,Z1580⟩,Z2651,(R Z4208 u79 79)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5729 u93 93) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1874,(R Z7449 u28 28),Z1874,Z1874⟩,(R Z2864 u64 64),Z4789⟩,⟨⟨Z1099,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1099,Z1099⟩,⟨Z2093,Z7661,Z2093,Z2093⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R Z4975 u87 87)⟩,⟨⟨(R (R (R Z1301 u73 73) u90 90) u93 93),(R Z7138 u94 94),(R (R (R Z1301 u73 73) u90 90) u93 93),(R (R (R Z1301 u73 73) u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7834,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3680,(R (R (R Z5257 u63 63) u79 79) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R (R Z5297 u63 63) u79 79) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1391,(R (R (R Z7248 u28 28) u74 74) u94 94),Z1391,Z1391⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z5537 u87 87) u93 93),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1660,(R (R (R Z7360 u16 16) u28 28) u80 80),Z1660,Z1660⟩,(R u49 Z2688 49),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z986,(R Z5763 u102 102),Z986,Z986⟩,⟨Z1964,(R Z7485 u64 64),Z1964,Z1964⟩,Z2886,Z4864⟩,⟨⟨Z1158,Z6786,Z1158,Z1158⟩,⟨(R u43 Z2211 43),(R Z7726 u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3394,Z5025⟩⟩,⟨⟨⟨Z139,(R Z5336 u87 87),Z139,Z139⟩,⟨Z1447,(R (R Z7300 u16 16) u80 80),Z1447,Z1447⟩,(R u49 Z2532 49),Z3858⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1771,(R (R Z7377 u16 16) u80 80),Z1771,Z1771⟩,Z2773,(R Z4640 u102 102)⟩,⟨⟨Z1020,(R Z5789 u102 102),Z1020,Z1020⟩,⟨Z2049,(R Z7598 u94 94),Z2049,Z2049⟩,(R u43 Z3002 43),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z1210,(R Z6848 u94 94),Z1210,Z1210⟩,⟨(R u43 Z2243 43),(R (R Z7762 u28 28) u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3496,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨Z184,Z5385,Z184,Z184⟩,⟨Z1471,(R (R (R Z7319 u16 16) u64 64) u80 80),Z1471,Z1471⟩,(R u113 Z2604 113),(R Z4020 u102 102)⟩,⟨⟨(R Z615 u74 74),(R (R Z5704 u63 63) u127 127),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1849,Z7418,Z1849,Z1849⟩,(R (R Z2839 u87 87) u127 127),Z4747⟩,⟨⟨Z1038,(R (R (R Z5834 u63 63) u102 102) u127 127),Z1038,Z1038⟩,⟨Z2066,(R Z7626 u64 64),Z2066,Z2066⟩,Z3083,(R Z4938 u87 87)⟩,⟨⟨Z1241,(R (R Z7057 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u107 Z2275 107),(R Z7791 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3620,(R (R (R Z5227 u79 79) u87 87) u102 102)⟩⟩,⟨⟨⟨Z305,(R (R (R Z5463 u63 63) u93 93) u127 127),Z305,Z305⟩,⟨Z1589,(R (R Z7339 u16 16) u80 80),Z1589,Z1589⟩,Z2662,(R (R (R Z4252 u63 63) u79 79) u127 127)⟩,⟨⟨Z921,(R Z5738 u93 93),Z921,Z921⟩,⟨Z1879,(R Z7455 u94 94),Z1879,Z1879⟩,Z2869,Z4795⟩,⟨⟨Z1106,(R (R Z6764 u16 16) u80 80),Z1106,Z1106⟩,⟨(R Z2097 u102 102),Z7674,(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z4997⟩,⟨⟨(R u26 Z1313 26),(R (R (R Z7177 u16 16) u74 74) u80 80),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2456 u64 64),Z7843,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3688,(R (R Z5262 u79 79) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5271 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1324 26),(R (R (R Z7183 u16 16) u74 74) u80 80),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R (R Z2482 u110 110) u111 111),Z3715⟩,⟨⟨Z333,(R (R (R Z5487 u63 63) u102 102) u127 127),Z333,Z333⟩,⟨(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R Z7345 u16 16) u80 80),(R (R (R Z1623 u79 79) u87 87) u127 127),(R (R (R Z1623 u79 79) u87 87) u127 127)⟩,Z2671,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R Z933 u90 90),(R (R (R Z5746 u63 63) u93 93) u127 127),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1884,Z7466,Z1884,Z1884⟩,Z2874,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u70 Z1124 70),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2155,Z7682,Z2155,Z2155⟩,(R u126 Z3305 126),(R Z5006 u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5304 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1403,(R (R Z7260 u74 74) u94 94),Z1403,Z1403⟩,(R u113 Z2516 113),Z3794⟩,⟨⟨(R u70 Z383 70),(R Z5547 u87 87),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1675 u80 80) u94 94),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R (R Z2731 u101 101) u125 125),(R Z4560 u102 102)⟩,⟨⟨Z993,Z5770,Z993,Z993⟩,⟨Z2006,(R Z7532 u94 94),Z2006,Z2006⟩,(R u113 Z2921 113),Z4873⟩,⟨⟨Z1166,(R Z6797 u94 94),Z1166,Z1166⟩,⟨(R u43 Z2223 43),(R (R Z7738 u28 28) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3434,(R Z5032 u102 102)⟩⟩,⟨⟨⟨Z161,(R Z5368 u93 93),Z161,Z161⟩,⟨Z1458,(R (R Z7305 u16 16) u80 80),Z1458,Z1458⟩,(R u113 Z2554 113),Z3863⟩,⟨⟨Z565,Z5668,Z565,Z565⟩,⟨(R Z1782 u102 102),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2797,(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z1026,Z5798,Z1026,Z1026⟩,⟨Z2054,(R Z7603 u94 94),Z2054,Z2054⟩,(R u107 Z3035 107),(R (R Z4900 u63 63) u127 127)⟩,⟨⟨Z1215,(R Z6853 u94 94),Z1215,Z1215⟩,⟨(R u43 Z2248 43),(R Z7776 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3525,(R Z5202 u79 79)⟩⟩,⟨⟨⟨Z189,(R (R (R Z5396 u63 63) u102 102) u127 127),Z189,Z189⟩,⟨(R u26 Z1530 26),(R (R Z7324 u16 16) u80 80),(R u26 Z1530 26),(R u26 Z1530 26)⟩,Z2626,(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5717 u93 93) u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1859,Z7430,Z1859,Z1859⟩,Z2846,(R Z4774 u79 79)⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),Z5854,(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,⟨Z2080,(R Z7647 u28 28),Z2080,Z2080⟩,Z3098,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z1246,(R (R Z7063 u16 16) u80 80),Z1246,Z1246⟩,⟨(R u45 Z2299 45),(R Z7811 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3653,(R Z5248 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5281 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,(R Z7194 u74 74),Z1360,Z1360⟩,(R (R Z2486 u80 80) u111 111),Z3735⟩,⟨⟨(R (R (R Z352 u69 69) u79 79) u87 87),(R (R Z5502 u63 63) u127 127),(R (R (R Z352 u69 69) u79 79) u87 87),(R (R (R Z352 u69 69) u79 79) u87 87)⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R (R Z7352 u16 16) u64 64) u80 80),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,Z2675,(R Z4384 u87 87)⟩,⟨⟨Z959,(R Z5753 u102 102),Z959,Z959⟩,⟨Z1888,Z7470,Z1888,Z1888⟩,Z2878,Z4840⟩,⟨⟨(R u70 Z1137 70),(R (R Z6774 u16 16) u80 80),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2178,(R Z7693 u28 28),Z2178,Z2178⟩,Z3310,(R (R (R Z5011 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5311 u63 63) u79 79) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1409,(R (R Z7293 u16 16) u80 80),Z1409,Z1409⟩,(R u113 Z2521 113),Z3818⟩,⟨⟨(R Z404 u80 80),(R (R Z5559 u87 87) u102 102),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2750,(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z1001,(R (R Z5778 u63 63) u127 127),Z1001,Z1001⟩,⟨Z2020,(R Z7569 u94 94),Z2020,Z2020⟩,(R u126 Z2973 126),(R Z4879 u102 102)⟩,⟨⟨Z1203,Z6812,Z1203,Z1203⟩,⟨(R u107 Z2229 107),(R Z7743 u28 28),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3460,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨Z175,Z5376,Z175,Z175⟩,⟨(R Z1462 u90 90),(R (R (R Z7310 u16 16) u28 28) u80 80),(R Z1462 u90 90),(R Z1462 u90 90)⟩,(R u113 Z2558 113),Z3875⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5683 u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u107 Z1819 107),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2811 u63 63),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z1030,(R (R Z5813 u63 63) u127 127),Z1030,Z1030⟩,⟨Z2059,Z7613,Z2059,Z2059⟩,Z3052,(R Z4928 u79 79)⟩,⟨⟨Z1219,(R Z6868 u64 64),Z1219,Z1219⟩,⟨(R u43 Z2252 43),(R Z7782 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3578,(R Z5210 u79 79)⟩⟩,⟨⟨⟨(R u78 (R u70 Z284 70) 78),(R (R Z5411 u63 63) u127 127),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1575,(R (R Z7332 u16 16) u80 80),Z1575,Z1575⟩,Z2646,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5724 u63 63) u93 93) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1867,Z7436,Z1867,Z1867⟩,Z2853,(R Z4781 u79 79)⟩,⟨⟨Z1095,(R (R Z5865 u63 63) u127 127),Z1095,Z1095⟩,⟨Z2084,(R Z7656 u94 94),Z2084,Z2084⟩,Z3103,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R Z1251 u87 87),Z7077,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u45 Z2330 45),Z7823,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3672,(R Z5252 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5288 u79 79) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1388,(R (R Z7238 u28 28) u74 74),Z1388,Z1388⟩,(R u113 Z2508 113),Z3760⟩,⟨⟨Z363,(R (R Z5532 u87 87) u93 93),Z363,Z363⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z7357 u16 16) u28 28) u80 80),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,Z2680,Z4476⟩,⟨⟨(R Z983 u87 87),Z5757,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1899 45),Z7479,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2882,(R Z4860 u102 102)⟩,⟨⟨Z1152,Z6780,Z1152,Z1152⟩,⟨(R (R (R Z2203 u74 74) u105 105) u110 110),(R (R Z7704 u64 64) u94 94),(R (R (R Z2203 u74 74) u105 105) u110 110),(R (R (R Z2203 u74 74) u105 105) u110 110)⟩,Z3337,Z5017⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5332 u87 87) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1444,(R (R (R Z7297 u16 16) u28 28) u80 80),Z1444,Z1444⟩,(R u49 Z2527 49),Z3830⟩,⟨⟨(R u26 Z475 26),(R Z5573 u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1749,(R (R Z7373 u16 16) u80 80),Z1749,Z1749⟩,(R u126 Z2762 126),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z1016,Z5783,Z1016,Z1016⟩,⟨(R (R Z2046 u101 101) u111 111),Z7584,(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,(R u126 Z2989 126),Z4885⟩,⟨⟨Z1207,Z6824,Z1207,Z1207⟩,⟨(R u107 Z2240 107),(R Z7755 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3467,Z5047⟩⟩,⟨⟨⟨Z179,(R (R Z5381 u63 63) u127 127),Z179,Z179⟩,⟨Z1467,(R (R Z7315 u16 16) u80 80),Z1467,Z1467⟩,(R u49 Z2588 49),(R Z3996 u87 87)⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z5698,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1840,(R Z7414 u94 94),Z1840,Z1840⟩,(R Z2836 u87 87),Z4742⟩,⟨⟨Z1035,(R (R (R Z5827 u63 63) u102 102) u127 127),Z1035,Z1035⟩,⟨Z2063,Z7619,Z2063,Z2063⟩,(R Z3076 u28 28),(R Z4932 u79 79)⟩,⟨⟨Z1238,(R Z6877 u64 64),Z1238,Z1238⟩,⟨(R u107 Z2272 107),(R Z7787 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3617,(R (R (R Z5224 u79 79) u87 87) u93 93)⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u69 69) 70) u102 102),(R (R (R Z5430 u63 63) u87 87) u127 127),(R (R u70 (R Z296 u69 69) 70) u102 102),(R (R u70 (R Z296 u69 69) 70) u102 102)⟩,⟨Z1583,(R (R Z7336 u16 16) u80 80),Z1583,Z1583⟩,Z2659,(R Z4216 u79 79)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5731 u63 63) u93 93) u102 102) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R Z7451 u28 28),Z1875,Z1875⟩,(R Z2865 u64 64),Z4790⟩,⟨⟨Z1100,(R (R Z6732 u16 16) u80 80),Z1100,Z1100⟩,⟨Z2094,Z7663,Z2094,Z2094⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R (R (R Z4978 u63 63) u87 87) u127 127)⟩,⟨⟨(R (R Z1304 u73 73) u90 90),(R (R (R Z7173 u16 16) u74 74) u80 80),(R (R Z1304 u73 73) u90 90),(R (R Z1304 u73 73) u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7835,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3683,(R (R Z5258 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z5298 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1392,(R (R Z7251 u28 28) u74 74),Z1392,Z1392⟩,(R u113 Z2512 113),Z3764⟩,⟨⟨(R Z378 u16 16),(R (R (R (R Z5541 u63 63) u87 87) u93 93) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1669,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z1669,Z1669⟩,(R u49 Z2694 49),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R Z988 u87 87),(R Z5764 u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1965 u6 6),(R Z7503 u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2888,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z1159,Z6788,Z1159,Z1159⟩,⟨(R u43 Z2212 43),(R (R Z7733 u28 28) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3395,Z5026⟩⟩,⟨⟨⟨Z141,(R (R (R Z5339 u63 63) u87 87) u127 127),Z141,Z141⟩,⟨Z1448,(R (R Z7301 u16 16) u80 80),Z1448,Z1448⟩,(R u113 Z2549 113),Z3859⟩,⟨⟨(R u43 Z531 43),(R Z5653 u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1772,(R (R Z7378 u16 16) u80 80),Z1772,Z1772⟩,(R u126 Z2775 126),(R (R (R Z4648 u63 63) u102 102) u127 127)⟩,⟨⟨Z1022,(R Z5791 u102 102),Z1022,Z1022⟩,⟨Z2050,(R Z7599 u94 94),Z2050,Z2050⟩,(R u43 Z3007 43),Z4894⟩,⟨⟨Z1211,(R Z6849 u94 94),Z1211,Z1211⟩,⟨(R u43 Z2244 43),(R (R Z7767 u28 28) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3498,(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨Z185,Z5386,Z185,Z185⟩,⟨Z1477,(R (R Z7320 u16 16) u80 80),Z1477,Z1477⟩,(R u113 Z2605 113),Z4032⟩,⟨⟨(R Z616 u80 80),(R (R Z5706 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1850,(R Z7422 u64 64),Z1850,Z1850⟩,Z2840,Z4748⟩,⟨⟨Z1040,(R (R (R Z5836 u63 63) u102 102) u127 127),Z1040,Z1040⟩,⟨Z2067,Z7627,Z2067,Z2067⟩,Z3087,Z4942⟩,⟨⟨Z1242,(R (R (R Z7059 u16 16) u80 80) u94 94),Z1242,Z1242⟩,⟨(R u107 Z2276 107),Z7798,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3633,(R (R Z5229 u79 79) u87 87)⟩⟩,⟨⟨⟨Z308,(R (R Z5472 u63 63) u127 127),Z308,Z308⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R Z7341 u16 16) u80 80),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,Z2663,(R Z4258 u87 87)⟩,⟨⟨Z922,(R Z5739 u93 93),Z922,Z922⟩,⟨Z1880,(R Z7456 u94 94),Z1880,Z1880⟩,Z2870,Z4796⟩,⟨⟨Z1108,(R (R Z6765 u16 16) u80 80),Z1108,Z1108⟩,⟨(R Z2098 u102 102),Z7675,(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u126 Z3301 126),Z4999⟩,⟨⟨(R u26 Z1314 26),(R (R (R (R Z7178 u16 16) u28 28) u74 74) u80 80),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2457 u16 16),(R Z7847 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3691,(R (R Z5263 u79 79) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5272 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1325 26),(R (R (R Z7186 u16 16) u74 74) u80 80),(R u26 Z1325 26),(R u26 Z1325 26)⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3716⟩,⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R (R Z5493 u63 63) u127 127),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,⟨(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R (R Z7348 u16 16) u80 80),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127)⟩,Z2672,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R Z934 u90 90),(R Z5747 u93 93),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1885,(R Z7467 u64 64),Z1885,Z1885⟩,Z2875,(R Z4816 u87 87)⟩,⟨⟨(R u70 Z1127 70),(R (R Z6771 u16 16) u80 80),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2175,(R Z7684 u64 64),Z2175,Z2175⟩,(R u126 Z3306 126),(R Z5007 u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5306 u63 63) u79 79) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1404,(R (R (R Z7264 u64 64) u74 74) u94 94),Z1404,Z1404⟩,(R u113 Z2517 113),Z3800⟩,⟨⟨(R u70 Z391 70),(R (R (R Z5550 u63 63) u87 87) u127 127),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R (R Z7366 u16 16) u80 80) u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,Z2734,Z4572⟩,⟨⟨Z995,Z5771,Z995,Z995⟩,⟨Z2015,(R Z7533 u94 94),Z2015,Z2015⟩,(R u113 Z2928 113),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨Z1167,Z6801,Z1167,Z1167⟩,⟨(R u43 Z2224 43),(R (R Z7739 u28 28) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3436,(R Z5033 u102 102)⟩⟩,⟨⟨⟨Z172,(R Z5369 u93 93),Z172,Z172⟩,⟨Z1459,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1459,Z1459⟩,(R u113 Z2555 113),Z3864⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5671 u63 63) u127 127),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u43 Z1789 43),(R (R Z7390 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2808 u63 63),Z4696⟩,⟨⟨Z1027,(R (R Z5801 u63 63) u127 127),Z1027,Z1027⟩,⟨Z2055,(R (R Z7604 u64 64) u94 94),Z2055,Z2055⟩,(R u107 Z3041 107),(R (R Z4902 u63 63) u127 127)⟩,⟨⟨Z1216,(R (R Z6855 u64 64) u94 94),Z1216,Z1216⟩,⟨(R u43 Z2249 43),(R Z7777 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3545,(R Z5204 u79 79)⟩⟩,⟨⟨⟨Z190,(R (R Z5402 u63 63) u127 127),Z190,Z190⟩,⟨Z1572,(R (R Z7326 u16 16) u80 80),Z1572,Z1572⟩,Z2628,Z4085⟩,⟨⟨(R Z749 u16 16),(R Z5719 u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1863,(R Z7433 u64 64),Z1863,Z1863⟩,Z2847,(R Z4775 u79 79)⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R (R Z5856 u63 63) u127 127),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,⟨Z2081,(R Z7648 u28 28),Z2081,Z2081⟩,Z3100,Z4957⟩,⟨⟨Z1247,(R (R Z7064 u16 16) u80 80),Z1247,Z1247⟩,⟨(R u45 Z2303 45),(R Z7816 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3654,(R Z5249 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5282 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1371,(R Z7197 u74 74),Z1371,Z1371⟩,(R u49 Z2505 49),Z3756⟩,⟨⟨Z353,(R (R Z5507 u63 63) u127 127),Z353,Z353⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,Z2676,(R Z4408 u87 87)⟩,⟨⟨Z960,Z5754,Z960,Z960⟩,⟨Z1889,Z7474,Z1889,Z1889⟩,Z2879,(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u70 Z1140 70),(R (R Z6777 u16 16) u80 80),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2179,(R Z7695 u28 28),Z2179,Z2179⟩,(R Z3315 u127 127),(R Z5013 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5326 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1410,(R (R Z7294 u16 16) u80 80),Z1410,Z1410⟩,(R u49 Z2523 49),Z3820⟩,⟨⟨(R u26 Z462 26),(R (R Z5561 u87 87) u102 102),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1731,(R (R Z7370 u16 16) u80 80),Z1731,Z1731⟩,(R Z2756 u62 62),(R Z4592 u102 102)⟩,⟨⟨Z1002,Z5779,Z1002,Z1002⟩,⟨Z2032,Z7570,Z2032,Z2032⟩,(R u126 Z2978 126),(R Z4880 u102 102)⟩,⟨⟨Z1204,Z6813,Z1204,Z1204⟩,⟨(R u107 Z2230 107),(R Z7749 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3463,Z5042⟩⟩,⟨⟨⟨Z176,Z5377,Z176,Z176⟩,⟨(R Z1463 u90 90),(R (R (R Z7311 u16 16) u80 80) u94 94),(R Z1463 u90 90),(R Z1463 u90 90)⟩,(R u49 Z2576 49),Z3881⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z5686 u63 63) u102 102) u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u107 Z1827 107),Z7399,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R Z2813 u63 63),(R (R Z4720 u63 63) u127 127)⟩,⟨⟨Z1031,(R Z5818 u102 102),Z1031,Z1031⟩,⟨Z2060,Z7614,Z2060,Z2060⟩,(R Z3073 u64 64),(R (R Z4929 u79 79) u102 102)⟩,⟨⟨Z1220,Z6870,Z1220,Z1220⟩,⟨(R u107 Z2269 107),(R Z7783 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3613,(R Z5213 u79 79)⟩⟩,⟨⟨⟨(R u70 Z285 70),(R (R Z5414 u63 63) u127 127),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1577,(R (R (R Z7333 u16 16) u28 28) u80 80),Z1577,Z1577⟩,Z2647,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5727 u93 93) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,(R (R Z7444 u28 28) u94 94),Z1869,Z1869⟩,Z2856,(R (R (R Z4783 u63 63) u79 79) u127 127)⟩,⟨⟨Z1096,(R (R Z5867 u63 63) u127 127),Z1096,Z1096⟩,⟨Z2085,(R Z7658 u94 94),Z2085,Z2085⟩,Z3104,(R Z4970 u87 87)⟩,⟨⟨(R Z1252 u87 87),(R Z7098 u94 94),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u45 Z2331 45),(R Z7826 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3675,(R Z5253 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5289 u79 79) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1389,(R Z7240 u74 74),Z1389,Z1389⟩,(R u113 Z2509 113),Z3761⟩,⟨⟨Z372,(R (R Z5533 u87 87) u93 93),Z372,Z372⟩,⟨Z1656,(R (R (R Z7358 u16 16) u28 28) u80 80),Z1656,Z1656⟩,Z2681,Z4496⟩,⟨⟨(R Z984 u87 87),(R (R Z5760 u63 63) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1949,Z7480,Z1949,Z1949⟩,Z2883,Z4861⟩,⟨⟨Z1154,Z6781,Z1154,Z1154⟩,⟨(R (R (R Z2204 u74 74) u105 105) u110 110),Z7708,(R (R (R Z2204 u74 74) u105 105) u110 110),(R (R (R Z2204 u74 74) u105 105) u110 110)⟩,Z3339,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5334 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1445,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1445,Z1445⟩,(R u49 Z2528 49),Z3831⟩,⟨⟨Z512,(R (R (R Z5576 u63 63) u87 87) u127 127),Z512,Z512⟩,⟨Z1754,(R (R Z7374 u16 16) u80 80),Z1754,Z1754⟩,(R u126 Z2769 126),(R Z4628 u102 102)⟩,⟨⟨Z1017,(R (R Z5785 u63 63) u127 127),Z1017,Z1017⟩,⟨(R Z2047 u111 111),(R (R Z7588 u28 28) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z2996 u90 90),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z1208,(R (R Z6839 u28 28) u94 94),Z1208,Z1208⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7758 u28 28) u64 64),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,Z3488,Z5048⟩⟩,⟨⟨⟨Z182,(R Z5382 u102 102),Z182,Z182⟩,⟨Z1468,(R (R Z7316 u16 16) u80 80),Z1468,Z1468⟩,(R u113 Z2602 113),Z4004⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z5699,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,⟨Z1841,Z7416,Z1841,Z1841⟩,(R (R Z2837 u87 87) u127 127),(R Z4743 u102 102)⟩,⟨⟨Z1036,(R Z5828 u102 102),Z1036,Z1036⟩,⟨Z2064,(R Z7622 u64 64),Z2064,Z2064⟩,(R (R Z3077 u28 28) u64 64),(R Z4934 u79 79)⟩,⟨⟨Z1239,(R (R Z7053 u16 16) u80 80),Z1239,Z1239⟩,⟨(R u107 Z2273 107),(R Z7788 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3618,(R (R Z5225 u79 79) u87 87)⟩⟩,⟨⟨⟨Z300,(R (R Z5453 u63 63) u127 127),Z300,Z300⟩,⟨Z1584,(R (R Z7337 u16 16) u80 80),Z1584,Z1584⟩,Z2660,(R (R Z4224 u79 79) u102 102)⟩,⟨⟨(R u26 Z894 26),(R Z5732 u93 93),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1876,(R (R Z7452 u28 28) u64 64),Z1876,Z1876⟩,(R Z2866 u64 64),(R Z4791 u102 102)⟩,⟨⟨Z1102,(R Z6739 u94 94),Z1102,Z1102⟩,⟨Z2095,Z7664,Z2095,Z2095⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z4993⟩,⟨⟨(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z7174 u16 16) u74 74) u80 80),(R (R (R Z1305 u73 73) u90 90) u93 93),(R (R (R Z1305 u73 73) u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7836 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3684,(R (R Z5259 u79 79) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5299 u79 79),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1393,(R (R Z7253 u28 28) u74 74),Z1393,Z1393⟩,(R u113 Z2513 113),Z3767⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z5544 u87 87),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R (R Z7362 u16 16) u80 80) u94 94),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R u113 Z2708 113),(R (R (R Z4550 u63 63) u93 93) u127 127)⟩,⟨⟨Z989,(R (R (R Z5767 u63 63) u102 102) u127 127),Z989,Z989⟩,⟨(R Z1967 u6 6),Z7504,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2889,(R Z4868 u102 102)⟩,⟨⟨Z1160,Z6789,Z1160,Z1160⟩,⟨(R u43 Z2213 43),(R (R Z7734 u28 28) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3399,(R (R Z5028 u63 63) u127 127)⟩⟩,⟨⟨⟨Z158,(R (R Z5362 u63 63) u127 127),Z158,Z158⟩,⟨Z1449,(R (R Z7302 u16 16) u80 80),Z1449,Z1449⟩,(R u113 Z2551 113),Z3860⟩,⟨⟨(R u107 Z547 107),(R Z5657 u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1778 u102 102),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u126 Z2778 126),Z4656⟩,⟨⟨Z1023,(R Z5792 u102 102),Z1023,Z1023⟩,⟨Z2051,(R Z7600 u94 94),Z2051,Z2051⟩,(R u43 Z3009 43),Z4895⟩,⟨⟨Z1212,(R Z6850 u94 94),Z1212,Z1212⟩,⟨(R u43 Z2245 43),(R Z7771 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3500,(R Z5198 u79 79)⟩⟩,⟨⟨⟨Z186,(R (R Z5389 u63 63) u127 127),Z186,Z186⟩,⟨(R u26 Z1520 26),(R (R Z7321 u16 16) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,(R u113 Z2614 113),Z4036⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R Z5712 u93 93),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,⟨Z1853,(R Z7425 u94 94),Z1853,Z1853⟩,Z2841,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z1041,(R (R Z5842 u63 63) u127 127),Z1041,Z1041⟩,⟨Z2068,(R Z7634 u94 94),Z2068,Z2068⟩,Z3089,Z4943⟩,⟨⟨Z1243,(R (R Z7060 u16 16) u80 80),Z1243,Z1243⟩,⟨(R u107 Z2277 107),Z7803,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3635,(R (R Z5230 u79 79) u87 87)⟩⟩,⟨⟨⟨Z309,Z5477,Z309,Z309⟩,⟨(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R (R Z1620 u87 87) u93 93) u127 127),(R (R (R Z1620 u87 87) u93 93) u127 127)⟩,Z2664,Z4274⟩,⟨⟨(R Z930 u90 90),(R (R (R Z5742 u63 63) u93 93) u127 127),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1881,(R Z7458 u94 94),Z1881,Z1881⟩,Z2871,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z1110,(R (R Z6767 u16 16) u80 80),Z1110,Z1110⟩,⟨(R Z2099 u102 102),Z7678,(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u126 Z3302 126),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R u26 Z1315 26),(R (R (R (R Z7179 u16 16) u74 74) u80 80) u94 94),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R (R Z2458 u16 16) u64 64),Z3707,(R (R (R (R Z5267 u63 63) u79 79) u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5273 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1326 26),(R (R (R (R Z7187 u16 16) u64 64) u74 74) u80 80),(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3718⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z5495,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,⟨Z1625,(R (R Z7349 u16 16) u80 80),Z1625,Z1625⟩,Z2673,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z941,(R (R (R Z5749 u63 63) u93 93) u127 127),Z941,Z941⟩,⟨Z1886,Z7468,Z1886,Z1886⟩,Z2876,(R Z4817 u87 87)⟩,⟨⟨(R u70 Z1131 70),(R (R Z6772 u16 16) u80 80),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2176,(R (R Z7688 u28 28) u94 94),Z2176,Z2176⟩,Z3307,(R Z5008 u93 93)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5307 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1407,(R Z7270 u74 74),Z1407,Z1407⟩,(R u113 Z2518 113),Z3810⟩,⟨⟨(R u70 Z392 70),(R Z5555 u87 87),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2737,Z4576⟩,⟨⟨Z996,(R (R Z5773 u63 63) u127 127),Z996,Z996⟩,⟨Z2017,(R Z7534 u94 94),Z2017,Z2017⟩,Z2946,(R Z4876 u102 102)⟩,⟨⟨Z1201,(R Z6809 u94 94),Z1201,Z1201⟩,⟨(R u43 Z2225 43),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3437,(R (R (R Z5035 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨Z173,(R (R (R Z5372 u63 63) u93 93) u127 127),Z173,Z173⟩,⟨(R Z1460 u90 90),(R (R Z7308 u16 16) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u113 Z2556 113),Z3866⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5679 u63 63) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u107 Z1815 107),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2809 u63 63),Z4700⟩,⟨⟨Z1028,(R (R Z5806 u63 63) u127 127),Z1028,Z1028⟩,⟨Z2057,Z7608,Z2057,Z2057⟩,(R u107 Z3045 107),(R Z4921 u79 79)⟩,⟨⟨Z1217,Z6864,Z1217,Z1217⟩,⟨(R u43 Z2250 43),(R Z7779 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3572,(R Z5205 u79 79)⟩⟩,⟨⟨⟨Z192,Z5404,Z192,Z192⟩,⟨Z1573,(R (R Z7328 u16 16) u80 80),Z1573,Z1573⟩,Z2636,Z4087⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5721 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1864,(R Z7434 u28 28),Z1864,Z1864⟩,Z2850,(R (R Z4776 u79 79) u102 102)⟩,⟨⟨(R (R Z1093 u69 69) u93 93),(R (R Z5859 u63 63) u127 127),(R (R Z1093 u69 69) u93 93),(R (R Z1093 u69 69) u93 93)⟩,⟨Z2082,(R Z7652 u94 94),Z2082,Z2082⟩,Z3101,Z4962⟩,⟨⟨(R Z1248 u87 87),(R (R Z7065 u16 16) u80 80),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u45 Z2306 45),Z7819,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3656,(R (R Z5250 u79 79) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R Z5284 u63 63) u79 79) u127 127),(R (R (R u65 Z34 65) u69 69) u73 73),(R (R (R u65 Z34 65) u69 69) u73 73)⟩,⟨(R Z1383 u28 28),(R (R Z7229 u74 74) u94 94),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2506 113),Z3758⟩,⟨⟨Z359,(R (R Z5521 u87 87) u93 93),Z359,Z359⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R (R Z7354 u16 16) u28 28) u80 80),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2677,(R (R (R Z4420 u63 63) u87 87) u127 127)⟩,⟨⟨Z970,Z5755,Z970,Z970⟩,⟨(R u45 Z1892 45),Z7475,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2880,(R Z4853 u93 93)⟩,⟨⟨(R Z1143 u94 94),(R (R (R Z6778 u16 16) u64 64) u80 80),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2195,(R Z7697 u94 94),Z2195,Z2195⟩,Z3318,Z5014⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5330 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1411,(R (R Z7295 u16 16) u80 80),Z1411,Z1411⟩,(R u49 Z2525 49),Z3825⟩,⟨⟨(R u26 Z469 26),(R (R (R (R Z5565 u63 63) u87 87) u102 102) u127 127),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1742,(R (R Z7371 u16 16) u80 80),Z1742,Z1742⟩,Z2757,Z4604⟩,⟨⟨Z1005,Z5780,Z1005,Z1005⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z7577 u64 64),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,(R u126 Z2983 126),(R (R (R Z4882 u63 63) u102 102) u127 127)⟩,⟨⟨Z1205,Z6814,Z1205,Z1205⟩,⟨(R u107 Z2238 107),(R (R Z7753 u28 28) u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3464,Z5043⟩⟩,⟨⟨⟨Z177,Z5378,Z177,Z177⟩,⟨Z1464,(R (R Z7312 u16 16) u80 80),Z1464,Z1464⟩,(R u49 Z2578 49),Z3976⟩,⟨⟨Z599,Z5693,Z599,Z599⟩,⟨Z1833,(R Z7402 u94 94),Z1833,Z1833⟩,(R Z2834 u127 127),(R (R Z4728 u63 63) u127 127)⟩,⟨⟨Z1032,(R Z5819 u102 102),Z1032,Z1032⟩,⟨Z2061,(R Z7617 u64 64),Z2061,Z2061⟩,(R (R Z3074 u28 28) u64 64),(R Z4930 u79 79)⟩,⟨⟨Z1221,(R Z6873 u64 64),Z1221,Z1221⟩,⟨(R u107 Z2270 107),(R Z7784 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3614,(R Z5216 u79 79)⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),(R (R Z5416 u63 63) u127 127),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1578,(R (R (R Z7334 u16 16) u80 80) u94 94),Z1578,Z1578⟩,Z2648,(R Z4206 u79 79)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5728 u93 93) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1870,(R Z7447 u28 28),Z1870,Z1870⟩,Z2859,(R Z4785 u87 87)⟩,⟨⟨Z1097,(R (R Z5870 u63 63) u127 127),Z1097,Z1097⟩,⟨Z2092,(R (R Z7659 u64 64) u94 94),Z2092,Z2092⟩,(R u126 Z3195 126),(R Z4973 u87 87)⟩,⟨⟨(R u26 Z1255 26),Z7110,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 Z2334 45),Z7833,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3677,(R Z5254 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R Z5291 u63 63) u79 79) u102 102) u127 127),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1390,(R Z7244 u74 74),Z1390,Z1390⟩,(R u113 Z2510 113),Z3762⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z5536 u87 87) u93 93),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1658,(R (R (R Z7359 u16 16) u28 28) u80 80),Z1658,Z1658⟩,(R u49 Z2682 49),(R (R Z4509 u63 63) u127 127)⟩,⟨⟨(R Z985 u87 87),(R Z5761 u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1955,Z7483,Z1955,Z1955⟩,Z2884,Z4863⟩,⟨⟨Z1155,(R Z6784 u94 94),Z1155,Z1155⟩,⟨(R (R (R Z2206 u74 74) u105 105) u110 110),Z7710,(R (R (R Z2206 u74 74) u105 105) u110 110),(R (R (R Z2206 u74 74) u105 105) u110 110)⟩,Z3392,(R Z5021 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5335 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1446,(R (R Z7299 u16 16) u80 80),Z1446,Z1446⟩,(R u49 Z2529 49),Z3854⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1755,(R (R (R Z7376 u16 16) u64 64) u80 80),Z1755,Z1755⟩,(R u126 Z2771 126),(R Z4636 u102 102)⟩,⟨⟨Z1019,(R (R Z5787 u63 63) u127 127),Z1019,Z1019⟩,⟨(R (R Z2048 u101 101) u111 111),(R (R Z7596 u28 28) u64 64),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,Z2999,Z4890⟩,⟨⟨Z1209,(R (R Z6847 u28 28) u64 64),Z1209,Z1209⟩,⟨Z2242,(R Z7759 u28 28),Z2242,Z2242⟩,Z3489,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨Z183,Z5384,Z183,Z183⟩,⟨Z1470,(R (R Z7318 u16 16) u80 80),Z1470,Z1470⟩,(R u113 Z2603 113),Z4012⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z5701 u63 63) u127 127),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,⟨Z1847,Z7417,Z1847,Z1847⟩,(R (R Z2838 u87 87) u127 127),Z4746⟩,⟨⟨Z1037,(R (R (R Z5831 u63 63) u102 102) u127 127),Z1037,Z1037⟩,⟨Z2065,Z7623,Z2065,Z2065⟩,(R (R Z3078 u28 28) u64 64),(R (R (R Z4936 u63 63) u79 79) u127 127)⟩,⟨⟨Z1240,(R (R Z7056 u16 16) u80 80),Z1240,Z1240⟩,⟨(R u107 Z2274 107),(R (R Z7790 u64 64) u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3619,(R (R Z5226 u79 79) u87 87)⟩⟩,⟨⟨⟨Z302,(R Z5459 u93 93),Z302,Z302⟩,⟨Z1586,(R (R Z7338 u16 16) u80 80),Z1586,Z1586⟩,Z2661,(R Z4244 u79 79)⟩,⟨⟨Z906,(R (R (R Z5737 u63 63) u93 93) u127 127),Z906,Z906⟩,⟨Z1877,(R Z7453 u94 94),Z1877,Z1877⟩,Z2867,Z4794⟩,⟨⟨Z1104,(R (R Z6755 u74 74) u94 94),Z1104,Z1104⟩,⟨(R Z2096 u102 102),Z7673,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z4994 u102 102)⟩,⟨⟨(R u26 Z1312 26),(R (R (R Z7176 u16 16) u74 74) u80 80),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2435,Z7837,Z2435,Z2435⟩,Z3686,(R (R (R Z5260 u79 79) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z5302 u63 63) u79 79) u127 127),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1394,(R (R Z7255 u28 28) u74 74),Z1394,Z1394⟩,(R u113 Z2514 113),Z3773⟩,⟨⟨(R u70 Z380 70),(R Z5545 u87 87),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1673 u94 94),(R (R (R Z7363 u16 16) u80 80) u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u113 Z2714 113),(R (R (R Z4552 u63 63) u93 93) u127 127)⟩,⟨⟨Z990,Z5768,Z990,Z990⟩,⟨(R Z1969 u6 6),Z7507,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2891,Z4871⟩,⟨⟨Z1161,(R Z6792 u64 64),Z1161,Z1161⟩,⟨(R u43 Z2214 43),(R (R Z7735 u28 28) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3432,(R Z5029 u102 102)⟩⟩,⟨⟨⟨Z159,(R (R Z5365 u93 93) u102 102),Z159,Z159⟩,⟨Z1456,(R (R Z7303 u16 16) u80 80),Z1456,Z1456⟩,(R u113 Z2552 113),Z3861⟩,⟨⟨(R u107 Z548 107),(R Z5659 u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1779 u102 102),(R (R Z7383 u16 16) u80 80),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R Z2783 u102 102),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z1024,(R (R (R Z5795 u63 63) u102 102) u127 127),Z1024,Z1024⟩,⟨Z2052,(R Z7601 u94 94),Z2052,Z2052⟩,(R u107 Z3028 107),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z1213,(R Z6851 u94 94),Z1213,Z1213⟩,⟨(R u43 Z2246 43),(R Z7772 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3506,(R Z5199 u79 79)⟩⟩,⟨⟨⟨Z187,(R Z5392 u102 102),Z187,Z187⟩,⟨Z1521,(R (R (R Z7322 u16 16) u28 28) u80 80),Z1521,Z1521⟩,(R u113 Z2616 113),Z4040⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5713 u93 93),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1856,Z7426,Z1856,Z1856⟩,Z2843,(R Z4768 u79 79)⟩,⟨⟨Z1044,Z5843,Z1044,Z1044⟩,⟨Z2069,(R (R Z7643 u28 28) u94 94),Z2069,Z2069⟩,Z3091,Z4947⟩,⟨⟨Z1244,(R (R Z7061 u16 16) u80 80),Z1244,Z1244⟩,⟨(R u107 Z2278 107),(R Z7807 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3641,(R (R (R (R Z5234 u63 63) u79 79) u87 87) u127 127)⟩⟩,⟨⟨⟨Z310,(R (R Z5480 u63 63) u127 127),Z310,Z310⟩,⟨(R (R (R Z1621 u79 79) u93 93) u127 127),(R (R (R Z7343 u16 16) u28 28) u80 80),(R (R (R Z1621 u79 79) u93 93) u127 127),(R (R (R Z1621 u79 79) u93 93) u127 127)⟩,Z2665,Z4298⟩,⟨⟨(R Z931 u90 90),(R Z5743 u93 93),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1882,(R (R Z7460 u64 64) u94 94),Z1882,Z1882⟩,Z2872,Z4808⟩,⟨⟨Z1113,(R (R Z6768 u16 16) u80 80),Z1113,Z1113⟩,⟨(R Z2101 u102 102),Z7679,(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u126 Z3303 126),(R Z5003 u93 93)⟩,⟨⟨(R u26 Z1316 26),(R (R (R Z7180 u16 16) u74 74) u80 80),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R (R Z2459 u16 16) u64 64),Z3708,(R (R Z5269 u79 79) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17657 ok17657)
