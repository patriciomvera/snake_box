import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38352 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 107763145932836) (lf 57349)) (node (lf 123158188531870) (lf 1135006073083625524) (lf 123158188531870) (lf 123158188531870)) (node (lf 5302198343) (lf 1144024264971190300) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 9371846814931498893376) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 8781695121958818873412) (lf 79791760533807327459983364)) (node (lf 1044928033423917192) (lf 9297870661063897497616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960629901) (lf 8265006123018195828766) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 1044957720103157796) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593097067841052682) (lf 107212047581200) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8929061901273753084066) (lf 1134999473395925016) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 974931) (lf 113261241024556) (lf 974931) (lf 974931)) (node (lf 1135041812513849524) (lf 97865662087176) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 954862087049461892) (lf 1144001175226966046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998013082) (lf 927828389891653660) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321741) (lf 139654889193596) (lf 6510321741) (lf 6510321741)) (node (lf 2089213) (lf 134149948997646) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1597579) (lf 3162419) (lf 129753513033766) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874249) (lf 6641584558137745408030) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 9371954907919625748556) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 113259361976336) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532717255) (lf 105564391079976) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127393965) (lf 14161526846) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 286744) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 14227767320) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023647) (lf 112162266251316) (lf 2023647) (lf 2023647)) (node (lf 7986913385) (lf 9002677717688710758412) (lf 7986913385) (lf 7986913385))) (node (node (lf 1261021641035644936) (lf 878301994438541356) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115691405495) (lf 810742494416699420) (lf 106115691405495) (lf 106115691405495)) (node (lf 1826911) (lf 8265006135112823734324) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 765702107344224292) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 15570108464) (lf 11074084997)) (node (lf 10847144912192706764834) (lf 1008922877850550356) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1044953874296242312) (lf 100066161770526) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1908841) (lf 14161117196) (lf 1908841) (lf 1908841))) (node (node (lf 42332338626571) (lf 3342701) (lf 42332338626571) (lf 42332338626571)) (node (lf 129753983303820) (lf 9371846788543219826704) (lf 129753983303820) (lf 129753983303820)) (node (lf 44535388905489) (lf 9371765736944066543656) (lf 44535388905489) (lf 44535388905489)) (node (lf 1958121) (lf 1099005866588143720) (lf 1958121) (lf 1958121))) (node (node (lf 88520417992841) (lf 1335324) (lf 88520417992841) (lf 88520417992841)) (node (lf 16577454263) (lf 1144014369366392856) (lf 16577454263) (lf 16577454263)) (node (lf 729113) (lf 109963645616186) (lf 729113) (lf 729113)) (node (lf 17114833147) (lf 801717704855011340) (lf 17114833147) (lf 17114833147))) (node (node (lf 12550660251) (lf 12886237248) (lf 12550660251) (lf 12550660251)) (node (lf 21475369008) (lf 819754091852234780) (lf 21475369008) (lf 21475369008)) (node (lf 15101304993) (lf 9297996782744185028662) (lf 15101304993) (lf 15101304993)) (node (lf 3244303) (lf 107762877497392) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 130854635290686) (lf 11208302727)) (node (lf 57727649128487) (lf 1008885487810838544) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928551710733) (lf 9297969747952281223198) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 10738098224) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787525) (lf 3539321) (lf 112709673787525) (lf 112709673787525)) (node (lf 63225878470707) (lf 139646432673816) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 7822338313941447966760) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 10738532360) (lf 8389566549) (lf 8389566549))) (node (node (lf 29138736029715) (lf 116553870237724) (lf 29138736029715) (lf 29138736029715)) (node (lf 12886393000) (lf 1135019264605519896) (lf 12886393000) (lf 12886393000)) (node (lf 1810643) (lf 138551887888456) (lf 1810643) (lf 1810643)) (node (lf 16980599029) (lf 882793497424855054) (lf 16980599029) (lf 16980599029))) (node (node (lf 88521357615247) (lf 15033172035) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115943859833552900) (lf 900822184887795740) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 7822284280641524072506) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 107762877595716) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 130852890460196) (lf 77978150488493595035746308)) (node (lf 319523) (lf 1144021519816441908) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 1144026463994478620) (lf 15503794375) (lf 15503794375)) (node (lf 6778560549) (lf 7822347334334842257472) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 3539285) (lf 110512261111943) (lf 110512261111943)) (node (lf 10994736873683535806474) (lf 7084306408210998558736) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1062970472097464460) (lf 9298059819944828796958) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726093) (lf 1062972118746890278) (lf 15906726093) (lf 15906726093))) (node (node (lf 87420906365063) (lf 9664225296) (lf 87420906365063) (lf 87420906365063)) (node (lf 1482805) (lf 837764092583575576) (lf 1482805) (lf 1482805)) (node (lf 581655) (lf 139649520484396) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 127552476479496) (lf 2023543) (lf 2023543))) (node (node (lf 2080579607) (lf 900812295390167080) (lf 2080579607) (lf 2080579607)) (node (lf 35738356244535) (lf 1144001175226662940) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369941) (lf 7600878312461798129716) (lf 8389369941) (lf 8389369941)) (node (lf 2089153) (lf 1098966279941685268) (lf 2089153) (lf 2089153)))) (node (node (node (lf 872488965) (lf 3309875) (lf 11408900138) (lf 872488965)) (node (lf 125905692598437) (lf 1135014321366990912) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 7379454321087469649950) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 9298167936022699835476) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3228003) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 139647641436176) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071978770998051014) (lf 116559507521576) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 69826438291535) (lf 680016) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44531361898505) (lf 107214597963800) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 819754091852234776) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023575) (lf 138550545711156) (lf 2023575) (lf 2023575)) (node (lf 206716105818200) (lf 10738565132) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 1261056275853262856) (lf 12080930868) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 105015911309471) (lf 1144008871808172060) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 9371846808334429126708) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 90170691551268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3277119) (lf 107757508788272) (lf 13221601413)) (node (lf 127005875314855) (lf 1144030866671910996) (lf 127005875314855) (lf 127005875314855)) (node (lf 5167996939) (lf 112160789856286) (lf 5167996939) (lf 5167996939)) (node (lf 13282128667113555558440) (lf 950367283044712462) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957921293) (lf 3342703) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055115281) (lf 86863432089624) (lf 26941055115281) (lf 26941055115281)) (node (lf 12396644407632502292496) (lf 7822257249148155150376) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577896691) (lf 6124949611188743929864) (lf 16577896691) (lf 16577896691))) (node (node (lf 87970662170764) (lf 98966985670684) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802505322675) (lf 1008908577555300376) (lf 135802505322675) (lf 135802505322675)) (node (lf 123159866671304) (lf 123157785346106) (lf 123159866671304) (lf 123159866671304)) (node (lf 17114816755) (lf 127552744914956) (lf 17114816755) (lf 17114816755))) (node (node (lf 1279038238836817932) (lf 13422362691) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581217) (lf 918833285130780700) (lf 1581217) (lf 1581217)) (node (lf 876645) (lf 9371810780636921724982) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 134151156957232) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 129755526299716) (lf 13355835527)) (node (lf 57727112224777) (lf 756683904920027152) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 7600878300367170224158) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1826976) (lf 15906726091) (lf 15906726091))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92487031319405306755432466) (lf 819741997224149016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206597) (lf 9371873823335123632168) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 6125057697579801018376) (lf 7852433461) (lf 7852433461))) (node (node (lf 29138736029701) (lf 139648916504604) (lf 29138736029701) (lf 29138736029701)) (node (lf 11585104751532957909018) (lf 1144030862041055256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827019) (lf 123158993305676) (lf 1827019) (lf 1827019)) (node (lf 16980549853) (lf 90169483231246) (lf 16980549853) (lf 16980549853))) (node (node (lf 105014166282383) (lf 16912449603) (lf 105014166282383) (lf 105014166282383)) (node (lf 125908377215173) (lf 1144016568389681180) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 9371846811632964010042) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 134151156957264) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 1044925280483409956) (lf 1335429)) (node (lf 1368227) (lf 954870335600754742) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 1144027563506122780) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 9298113881832055013440) (lf 15638241445) (lf 15638241445))) (node (node (lf 756683911430455428) (lf 3359067) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167022219) (lf 9371702673355143708688) (lf 129205167022219) (lf 129205167022219)) (node (lf 61028331806795) (lf 9371900839435329765406) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906676941) (lf 1099000916034355242) (lf 15906676941) (lf 15906676941))) (node (node (lf 113810124955783) (lf 900827137522073616) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987297813) (lf 1144008871808172056) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827033) (lf 9371756731943835041836) (lf 1827033) (lf 1827033)) (node (lf 974903) (lf 882780299124572168) (lf 974903) (lf 974903))) (node (node (lf 2080563207) (lf 1008898681950502947) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956087) (lf 900812289282998300) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369885) (lf 7084387492795500675124) (lf 8389369885) (lf 8389369885)) (node (lf 1843393) (lf 1098959680723877908) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1409392645) (lf 3522869) (lf 127554758180906) (lf 1409392645)) (node (lf 125906229502117) (lf 927851487487967304) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 9297915704756752678942) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 950337595827666952) (lf 15638257863) (lf 15638257863))) (node (node (lf 10403045515) (lf 3178857) (lf 10403045515) (lf 10403045515)) (node (lf 59926403915789) (lf 7084387473004291375120) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092016033906830) (lf 7084360464600666636328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718443) (lf 15839518828) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398541) (lf 112163272884248) (lf 44533509398541) (lf 44533509398541)) (node (lf 11437512784544503578646) (lf 1008905279020367896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 109963377180726) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 738667310071709708) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 12215148598) (lf 1946378259) (lf 1946378259)) (node (lf 864796144299327646) (lf 12885426204) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1826975) (lf 9298113875234985246772) (lf 1826975) (lf 1826975)) (node (lf 3326217) (lf 11141382182) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 104465550524466) (lf 7231862348606289805445)) (node (lf 1035920284480454790) (lf 1144052856904466556) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772262603) (lf 139648580960286) (lf 15772262603) (lf 15772262603)) (node (lf 15638241481) (lf 116009215361044) (lf 15638241481) (lf 15638241481))) (node (node (lf 80999653353768227677749252) (lf 3309941) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369129474381414440) (lf 100059182235672) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1745107) (lf 7379562412976084877352) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 630578719991365640) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 107214597963804) (lf 10134659219) (lf 10134659219)) (node (lf 12953510069) (lf 918839882200645656) (lf 12953510069) (lf 12953510069)) (node (lf 680011) (lf 112163071557696) (lf 680011) (lf 680011)) (node (lf 16846250171) (lf 882782498147827724) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164980977407000588) (lf 13691805772) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 1144013269854748700) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 9371864823832450269238) (lf 843843) (lf 843843)) (node (lf 3293461) (lf 1310800) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3457357) (lf 15838576720) (lf 1122313)) (node (lf 128104447402149) (lf 837748699420655632) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947084) (lf 9371765731446508404766) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 14161281104) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816485367955) (lf 918821190502694936) (lf 102816485367955) (lf 102816485367955)) (node (lf 8117540287063797563540) (lf 9371954888128416448552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576181) (lf 8560027915313891016712) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 83418980840614172431630340) (lf 10603749406) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276699) (lf 756691601501437980) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056403) (lf 123159127523406) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 78070694674446) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843104910) (lf 819754091852234787) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125907840311429) (lf 954868679756480540) (lf 125907840311429) (lf 125907840311429)) (node (lf 1597603) (lf 9371900854828492554298) (lf 1597603) (lf 1597603)) (node (lf 3473695) (lf 91270471270436) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335431) (lf 3178801) (lf 104464745218086) (lf 1335431)) (node (lf 29140078370853) (lf 954870335869190202) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 1135030259721961500) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 9372081002112122585152) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812294115631238) (lf 3408225) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 8633913990596238000266) (lf 100065222246416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100948774286038799349235726) (lf 94569274638376) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906480301) (lf 1826864) (lf 15906480301) (lf 15906480301))) (node (node (lf 927828394321764490) (lf 13086457880) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12148170917) (lf 12885426200) (lf 12148170917) (lf 12148170917)) (node (lf 1728711) (lf 100067638165556) (lf 1728711) (lf 1728711)) (node (lf 17114783975) (lf 639588116121894924) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671546503) (lf 11543085091) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 1008898681950502940) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 9297996781644673400884) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 9932767252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 11945787440) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 927853686511222860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 972888033719779464) (lf 6862963501421172195358) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911015) (lf 855758701561626632) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 7527136352371890192400) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 7600878305864728363048) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 1044957721847988286) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389090457605750796) (lf 139651063988248) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282388647) (lf 918834384642424856) (lf 12282388647) (lf 12282388647)) (node (lf 794713) (lf 123157516910646) (lf 794713) (lf 794713)) (node (lf 8389615675) (lf 93467883945996) (lf 8389615675) (lf 8389615675))) (node (node (lf 2080595979) (lf 12483584058) (lf 2080595979) (lf 2080595979)) (node (lf 1581121) (lf 14227767324) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 9372080995515052818484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 11409817642) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 107764890763326) (lf 4764803079)) (node (lf 26940786663461) (lf 9663873040) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 7527082316872943042590) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1049465172316979368) (lf 1004407180440879124) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95117487743115) (lf 3424633) (lf 95117487743115) (lf 95117487743115)) (node (lf 11215908654132547092496) (lf 112155286536216) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 9371810772940340330536) (lf 1744981) (lf 1744981)) (node (lf 8389566579) (lf 81372987424776) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013756563) (lf 112155286855708) (lf 12013756563) (lf 12013756563)) (node (lf 105565331554472) (lf 1144019866924613656) (lf 105565331554472) (lf 105565331554472)) (node (lf 614427) (lf 138551351017536) (lf 614427) (lf 614427)) (node (lf 1711436586065756268) (lf 81373390077966) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551960965571011592206) (lf 14227767363) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 46734412161093) (lf 1008906378532012060) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 9371954895824997842998) (lf 1925349) (lf 1925349)) (node (lf 3473689) (lf 16375873652) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852274697) (lf 3211601) (lf 134155988795496) (lf 40133852274697)) (node (lf 11342749833) (lf 1143993478645252112) (lf 11342749833) (lf 11342749833)) (node (lf 130305886871693) (lf 7379562407478526738462) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 14161313828) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 3441023) (lf 43432789794827) (lf 43432789794827)) (node (lf 133603213631667) (lf 11274616856) (lf 133603213631667) (lf 133603213631667)) (node (lf 729159) (lf 102266124582956) (lf 729159) (lf 729159)) (node (lf 139104664330421) (lf 93467615510536) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 98966046916740) (lf 819741998096760862) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001260109995) (lf 837756396002066460) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 138552693194836) (lf 2056347) (lf 2056347)) (node (lf 17114816703) (lf 9530114062) (lf 17114816703) (lf 17114816703))) (node (node (lf 123705863954577) (lf 864790095440904244) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412634141899923931268) (lf 927851479636181020) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 7600959383852160712768) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 11006246948) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 11006509092) (lf 90117)) (node (lf 1008911880453079184) (lf 1144013269854748707) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6912860231) (lf 954875276826345500) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 8265060184905422045248) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 92368640737296) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464516) (lf 9298023791147809767454) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788191944845590572) (lf 14161330214) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593097067841052678) (lf 107212047613968) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8929043885775664726162) (lf 1144006672784883736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 679959) (lf 116559775957036) (lf 679959) (lf 679959)) (node (lf 1103514964915290292) (lf 104462731952136) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 116560313360516) (lf 1144021518340046878) (lf 116560313360516) (lf 116560313360516)) (node (lf 1126002723126591642) (lf 954849988058529820) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402717) (lf 6863008549512073887796) (lf 8389402717) (lf 8389402717)) (node (lf 17114833121) (lf 738678309751390228) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1335443) (lf 3195187) (lf 130853024677926) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 918841539252813888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135164195684672269221896) (lf 6715371534432717832222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 9372081008709192351820) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033271307) (lf 3539297) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416811) (lf 116557896908816) (lf 59926672416811) (lf 59926672416811)) (node (lf 113813078204559) (lf 109962437656616) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298226494919463764140) (lf 14966833214) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 26939175854093) (lf 1335320) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148056213) (lf 15033171992) (lf 12148056213) (lf 12148056213)) (node (lf 1826967) (lf 113261777895476) (lf 1826967) (lf 1826967)) (node (lf 7852597337) (lf 738678309214519308) (lf 7852597337) (lf 7852597337))) (node (node (lf 10330573011789929414664) (lf 837764099630121004) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691405471) (lf 837764092583575580) (lf 106115691405471) (lf 106115691405471)) (node (lf 794719) (lf 9298023803242437673012) (lf 794719) (lf 794719)) (node (lf 3318163) (lf 90170691289124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3162431) (lf 15838576688) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 1135023662652096547) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 102265185058846) (lf 1663051) (lf 1663051)) (node (lf 7047274569) (lf 14966423564) (lf 7047274569) (lf 7047274569))) (node (node (lf 24740957888523) (lf 3162479) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062944631225090188) (lf 9298167898639304491024) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395921) (lf 7084387486198430908456) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941737) (lf 1071986468652433516) (lf 1941737) (lf 1941737))) (node (node (lf 88520417976457) (lf 548892) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282290327) (lf 864793387331960856) (lf 12282290327) (lf 12282290327)) (node (lf 15101272277) (lf 112162668904506) (lf 15101272277) (lf 15101272277)) (node (lf 16980599027) (lf 104463000387596) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 12885450816) (lf 12550627475) (lf 12550627475)) (node (lf 12953575585) (lf 837768490630152220) (lf 12953575585) (lf 12953575585)) (node (lf 15101272225) (lf 9371783759039157452854) (lf 15101272225) (lf 15101272225)) (node (lf 3293455) (lf 10738073648) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 134153170223166) (lf 13355786375)) (node (lf 57727112241161) (lf 1134986279256260624) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 9371756724247253647390) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 14966587440) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 92484965266054652776169490) (lf 756691601501437976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510599237829) (lf 8265060171711282511912) (lf 121510599237829) (lf 121510599237829)) (node (lf 8389566517) (lf 87970057682952) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944596496389) (lf 116561319460892) (lf 15944596496389) (lf 15944596496389)) (node (lf 12886376616) (lf 1144026463994478616) (lf 12886376616) (lf 12886376616)) (node (lf 1810635) (lf 139651399532616) (lf 1810635) (lf 1810635)) (node (lf 16980599021) (lf 87970460336142) (lf 16980599021) (lf 16980599021))) (node (node (lf 105014166282395) (lf 15033983072) (lf 105014166282395) (lf 105014166282395)) (node (lf 117111747322053) (lf 927843783054671900) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 8265006138411358617658) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 127554087092304) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 134151425392676) (lf 1106053)) (node (lf 352291) (lf 878307492667850806) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 954876376337989660) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 8265069192104676802624) (lf 15906709733) (lf 15906709733))) (node (node (lf 92918464454789) (lf 3359063) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884532266470469812234) (lf 7379454313390888255504) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707854107422429315212) (lf 9371846796239801221150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 14161362986) (lf 15906726061) (lf 15906726061))) (node (node (lf 113809185431687) (lf 13087408144) (lf 113809185431687) (lf 113809185431687)) (node (lf 29140480991253) (lf 900814488306286616) (lf 29140480991253) (lf 29140480991253)) (node (lf 974871) (lf 6862999537914772619308) (lf 974871) (lf 974871)) (node (lf 974963) (lf 129751499767816) (lf 974963) (lf 974963))) (node (node (lf 1677910023) (lf 918841537642201128) (lf 1677910023) (lf 1677910023)) (node (lf 35738356244511) (lf 11274616860) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820701) (lf 8264961099116549947444) (lf 6241820701) (lf 6241820701)) (node (lf 17114603713) (lf 90169885884436) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 104465013653546) (lf 1409359877)) (node (lf 99517145063557) (lf 1144019869408149568) (lf 99517145063557) (lf 99517145063557)) (node (lf 110514274869385) (lf 7527028273677414498334) (lf 110514274869385) (lf 110514274869385)) (node (lf 6912794663) (lf 9372081013107238862932) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3260771) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 9297969740255699828752) (lf 26941055082509) (lf 26941055082509)) (node (lf 999912930287337614) (lf 123156577386536) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13503584176538450182222) (lf 1728592) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 44533509398543) (lf 107214866432024) (lf 44533509398543) (lf 44533509398543)) (node (lf 1098977826827436180) (lf 837768490630152216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002143725928598) (lf 139650057355316) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693418338862825560) (lf 87970326118412) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1261056275853246472) (lf 12080144436) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200551866551) (lf 12080021532) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 9371864822732938641460) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 1044925284241702948) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3326271) (lf 1044942872669356080) (lf 11074183301)) (node (lf 127004935774343) (lf 1135030259721961507) (lf 127004935774343) (lf 127004935774343)) (node (lf 7181295691) (lf 116558836432926) (lf 7181295691) (lf 7181295691)) (node (lf 15638257865) (lf 1004410478573158414) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143965709) (lf 3482023) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737416605713) (lf 92361661317144) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 8264979106917989695528) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 630578717843881992) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170760) (lf 98960543219740) (lf 87970662170760) (lf 87970662170760)) (node (lf 105015642742935) (lf 1135009369000722456) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 138550948364346) (lf 761931) (lf 761931)) (node (lf 17114816747) (lf 129751768203276) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164980977407000588) (lf 13423370312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 954862082686615580) (lf 565315) (lf 565315)) (node (lf 942181) (lf 9298059833138968330294) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 11946688562) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3539273) (lf 130855037943876) (lf 11208417415)) (node (lf 57727649128457) (lf 9663905808) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551661581) (lf 7822239229252087496734) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 122608298491966) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816619602099) (lf 837756396002066456) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510330671253) (lf 9298113868637915480104) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 738665108900970504) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 139651063988252) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957843482) (lf 1135030259721961496) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056415) (lf 138552156323916) (lf 2056415) (lf 2056415)) (node (lf 16980484317) (lf 91268994875406) (lf 16980484317) (lf 16980484317))) (node (node (lf 105014032031887) (lf 16913031292) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111478853765) (lf 900825483422728220) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 9298077849736501100602) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 1099005863165591656) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 93469628776486) (lf 1597573)) (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 8486430125394151096454) (lf 1008922871206674460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 9371900858127027437632) (lf 16443613413) (lf 16443613413))) (node (node (lf 900799099506311300) (lf 3391835) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837764100167843978) (lf 94567664025616) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 61028331806735) (lf 9298167906335885885470) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 679984) (lf 15906676909) (lf 15906676909))) (node (node (lf 711647915559436422) (lf 918841536031588368) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1387137825643986964) (lf 12080021528) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777863) (lf 9371765739143089799212) (lf 1777863) (lf 1777863)) (node (lf 8523800631) (lf 8560172030501967134728) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691241495) (lf 1008898686447255592) (lf 3691241495) (lf 3691241495)) (node (lf 69823350956063) (lf 918826688060915740) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305045) (lf 7379535397975390371892) (lf 15101305045) (lf 15101305045)) (node (lf 139654889996480) (lf 97866467393556) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 129753781469226) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 954873085252239432) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595131529) (lf 9371702681051725103134) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1004392885984198664) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 9297996761853464100880) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 9297969753449839362088) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 15973638254) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398537) (lf 116561319460888) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437512780695877238806) (lf 1135006070465789976) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729173) (lf 112162400469046) (lf 729173) (lf 729173)) (node (lf 8523849851) (lf 747674507178983436) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378251) (lf 12214362166) (lf 1946378251) (lf 1946378251)) (node (lf 1144019871287689398) (lf 13422362652) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843297) (lf 9371900851529957670964) (lf 1843297) (lf 1843297)) (node (lf 3358987) (lf 91270203179046) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1105927) (lf 3440961) (lf 11946033202) (lf 1105927)) (node (lf 8486322021408760414342) (lf 79166716444688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 6715425577628246376478) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 950349691261059092) (lf 15638241449) (lf 15638241449))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1369121227708629008) (lf 102258473926680) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728707) (lf 7527136365566029725736) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 8559919828922833928200) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 107214866432028) (lf 10403094675) (lf 10403094675)) (node (lf 12282405033) (lf 954868679756480536) (lf 12282405033) (lf 12282405033)) (node (lf 1007699) (lf 113262583201856) (lf 1007699) (lf 1007699)) (node (lf 9372081034555501134010) (lf 8560172032700990390284) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1279072873654419468) (lf 13826023502) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630403) (lf 837769590141796380) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 9298113876334496874550) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 15570567272) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271623) (lf 3490125) (lf 15972810832) (lf 13745036271623)) (node (lf 11342766217) (lf 864770297587531792) (lf 11342766217) (lf 11342766217)) (node (lf 100344827939107644646129676) (lf 7379535385880762466334) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846250155) (lf 129756533358700) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 133603213615283) (lf 1008893184392282136) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002018649834406036) (lf 9372080988917983051816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706483601589) (lf 747672308155727880) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840616371454885892) (lf 13087522846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015911211163) (lf 10603446300) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728667) (lf 138552290541646) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 97866064740366) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140627843072142) (lf 819754099167117364) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377182341) (lf 1008911876090232860) (lf 125908377182341) (lf 125908377182341)) (node (lf 8929278100447367282850) (lf 9298167921729048674362) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 747687703466000420) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 107763280150566) (lf 1597575)) (node (lf 24741763391493) (lf 1008913531397734458) (lf 24741763391493) (lf 24741763391493)) (node (lf 57729796874309) (lf 1144037459110920220) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 9298113886230101524552) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812294115631236) (lf 3440993) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1053944578863022218) (lf 102264245534736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465358) (lf 98967321215016) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590605) (lf 116011227922480) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 927828394321764486) (lf 107212987154456) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12148170901) (lf 13422362648) (lf 12148170901) (lf 12148170901)) (node (lf 2023635) (lf 102266661453876) (lf 2023635) (lf 2023635)) (node (lf 17114783927) (lf 78074720927756) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282224791) (lf 11544059948) (lf 12282224791) (lf 12282224791)) (node (lf 69823216672799) (lf 1134999473395925020) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353237) (lf 9371783757939645825076) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 129752305074196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 12751192112) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 954875284275494988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044945627757707400) (lf 7527046288075924013086) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781927) (lf 1004407179635572744) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119165653132) (lf 8265006115321614434320) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535523123217) (lf 7822239234749645635624) (lf 44535523123217) (lf 44535523123217)) (node (lf 1144045712696983758) (lf 1099000917376532542) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389090457605734408) (lf 107212987154460) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12282388631) (lf 954863182198259736) (lf 12282388631) (lf 12282388631)) (node (lf 6510288921) (lf 138550679928886) (lf 6510288921) (lf 6510288921)) (node (lf 8523833459) (lf 9395634188) (lf 8523833459) (lf 8523833459))) (node (node (lf 3959676955) (lf 12482797626) (lf 3959676955) (lf 3959676955)) (node (lf 21475369022) (lf 15033171996) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457348688) (lf 7084387493895012302902) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293453) (lf 93469226434602) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 12751339582) (lf 2617368583)) (node (lf 22542605918217) (lf 819734300642705424) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 7600869293167915466782) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1062972117538930708) (lf 1925227) (lf 1925227))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 1466419) (lf 116553869918232) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 7527172394363048755240) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 9002677715489687502856) (lf 7852679253) (lf 7852679253))) (node (node (lf 7748434236364146507923) (lf 112163272884252) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565331554472) (lf 954873077803057176) (lf 105565331554472) (lf 105565331554472)) (node (lf 1007643) (lf 139650862661696) (lf 1007643) (lf 1007643)) (node (lf 1711436586065756252) (lf 738678309348737038) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10551960982613777399830) (lf 14228676692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943860034904130) (lf 1135007169977434140) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 9372080996614564446262) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 104464342712382) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926016521) (lf 3244369) (lf 130857722298476) (lf 40134926016521)) (node (lf 15637749925) (lf 6198817656675055681552) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 7527136360068471586846) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 14966620196) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 43432789794823) (lf 3473791) (lf 43432789794823) (lf 43432789794823)) (node (lf 133602945163411) (lf 864783491727163416) (lf 133602945163411) (lf 133602945163411)) (node (lf 974937) (lf 105564659515436) (lf 974937) (lf 974937)) (node (lf 134705544077493) (lf 9127198728) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 116558232961156) (lf 1008913529518686238) (lf 116558232961156) (lf 116558232961156)) (node (lf 855786745484361882) (lf 864777994168942620) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9224371956932425629850) (lf 139652204838996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783983) (lf 127552879132686) (lf 17114783983) (lf 17114783983))) (node (node (lf 123708011454623) (lf 878307492533633076) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 954873077803057180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 7822320312737077985344) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 1044925280483147812) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 127554355527716) (lf 90119)) (node (lf 123158188531856) (lf 1144013272338382900) (lf 123158188531856) (lf 123158188531856)) (node (lf 98531217785703672605851654) (lf 1008918473160097820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 9298077853035035983936) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454791) (lf 3473749) (lf 92918464454791) (lf 92918464454791)) (node (lf 10994520700901422022666) (lf 6715371526736136437776) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 990904631520952460) (lf 9371810767442782191646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429720636300764741676) (lf 14966636582) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 87420906365067) (lf 756694357259911184) (lf 87420906365067) (lf 87420906365067)) (node (lf 8929061900174174208146) (lf 11543085080) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778311) (lf 123156845821996) (lf 778311) (lf 778311)) (node (lf 9298262528114529304756) (lf 107761266884616) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 1008893184392282140) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 7379517383576880857140) (lf 6510321693) (lf 6510321693)) (node (lf 17114833089) (lf 87970862727188) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1597587) (lf 3227955) (lf 134151559610406) (lf 1597587)) (node (lf 99517413531813) (lf 954870336271843392) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527523827993837576) (lf 6862945487022662680606) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274567) (lf 9298113889528636407886) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 123154966773776) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532717199) (lf 112161460944936) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 13154017348) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 548888) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443154597) (lf 16912449560) (lf 16443154597) (lf 16443154597)) (node (lf 2023623) (lf 116560312827956) (lf 2023623) (lf 2023623)) (node (lf 1693418338862825560) (lf 765699906978791436) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1261056275853262868) (lf 1008900885470511148) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115691372703) (lf 918828887084204060) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 9371810779537410097204) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 11007164452) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3211583) (lf 15972810800) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 1135023662652096579) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302231115) (lf 105563719991326) (lf 5302231115) (lf 5302231115)) (node (lf 7047258185) (lf 122606285078542) (lf 7047258185) (lf 7047258185))) (node (node (lf 42333143932939) (lf 3211631) (lf 42333143932939) (lf 42333143932939)) (node (lf 129753983254668) (lf 9371954874934276915216) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750363153) (lf 7527109343968265453608) (lf 53331750363153) (lf 53331750363153)) (node (lf 15973843176) (lf 1099008066416705644) (lf 15973843176) (lf 15973843176))) (node (node (lf 720655664502898824) (lf 1597468) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16577388711) (lf 900822184887795736) (lf 16577388711) (lf 16577388711)) (node (lf 14564368585) (lf 113262180548666) (lf 14564368585) (lf 14564368585)) (node (lf 16980599019) (lf 107761535320076) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 13087801408) (lf 12550627467) (lf 12550627467)) (node (lf 1581247) (lf 864790088797028380) (lf 1581247) (lf 1581247)) (node (lf 1013431976714764448) (lf 7527136373262611120182) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326223) (lf 127554087092272) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 13153992772) (lf 10134610055)) (node (lf 26940786647049) (lf 1143993478645219344) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 6863008537417445982238) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1310803) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 3219847) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031319406406334308386) (lf 10603446296) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 134705007239381) (lf 9371864816135868874792) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852564565) (lf 1044923083607834632) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004497941) (lf 123158389325852) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 1008922871206674456) (lf 1531963) (lf 1531963)) (node (lf 2056413) (lf 113263388508236) (lf 2056413) (lf 2056413)) (node (lf 139105067245805) (lf 1044923084010487822) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88521357582479) (lf 16912449571) (lf 88521357582479) (lf 88521357582479)) (node (lf 125907840344261) (lf 954865381221548060) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 9298023806540972556346) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 129753110380624) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 882795692287361060) (lf 1138821)) (node (lf 417827) (lf 900827140072210486) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 1008919572671741980) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 9298086860234290741312) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 102815948431499) (lf 7600815242275805528080) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062970472097415308) (lf 9298077834343338311710) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639757) (lf 14966669354) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113810124972175) (lf 878301992559493136) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987412517) (lf 918828887084204056) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038938879508502) (lf 7527082324569524437036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1040503) (lf 130851011411976) (lf 1040503) (lf 1040503))) (node (node (lf 3691192343) (lf 954855485616971816) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956091) (lf 810740295393411100) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369933) (lf 9297978767246163886132) (lf 8389369933) (lf 8389369933)) (node (lf 2072801) (lf 93468420816916) (lf 2072801) (lf 2072801)))) (node (node (node (lf 2483101701) (lf 3391797) (lf 107763548586026) (lf 2483101701)) (node (lf 125906229469349) (lf 1144021520621748288) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 7600815249972386922526) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 9372081019704308629600) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3309923) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416805) (lf 9371756716550672252944) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998050958) (lf 138549740404776) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1648386740300103782) (lf 15570985064) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 26939175837705) (lf 107215269134360) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499191) (lf 864790088797028376) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 102266795671606) (lf 1777753) (lf 1777753)) (node (lf 206716105719896) (lf 90169349013516) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 1269787) (lf 13087703092) (lf 1269787) (lf 1269787)) (node (lf 140200551866527) (lf 12214255644) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827023) (lf 9371873829932193398836) (lf 1827023) (lf 1827023)) (node (lf 3227913) (lf 1098968479770247204) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 127550328799280) (lf 13221666949)) (node (lf 819747502366670982) (lf 1135030264486920288) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302214667) (lf 123155906297886) (lf 5302214667) (lf 5302214667)) (node (lf 15638257833) (lf 122605076611086) (lf 15638257833) (lf 15638257833))) (node (node (lf 42334217707533) (lf 3178869) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416572945) (lf 229400) (lf 35737416572945) (lf 35737416572945)) (node (lf 680003) (lf 9297996775047603634216) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 76974940848136) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662154376) (lf 107214463729692) (lf 87970662154376) (lf 87970662154376)) (node (lf 135802505322663) (lf 1144016568389681176) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007709) (lf 139650460008506) (lf 1007709) (lf 1007709)) (node (lf 17114816699) (lf 130851279847436) (lf 17114816699) (lf 17114816699))) (node (node (lf 1279072873654468628) (lf 13690830883) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 581699) (lf 1008905279020367900) (lf 581699) (lf 581699)) (node (lf 827459) (lf 9371846809433940754486) (lf 827459) (lf 827459)) (node (lf 3178773) (lf 12751994942) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 134153572876356) (lf 13356032135)) (node (lf 11342766245) (lf 810727101253779472) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947140) (lf 8264961087021922041886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 116011631378500) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401546) (lf 3441021) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 100617462112403) (lf 864777994168942616) (lf 100617462112403) (lf 100617462112403)) (node (lf 134704470204565) (lf 9371900844932887904296) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 90169080578056) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465157) (lf 10603487262) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104749883086422042) (lf 1144037459110920216) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1826971) (lf 139651667968076) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703836) (lf 93468018163726) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191075032088930599054) (lf 17046986878) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 918839882200645660) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 9371873833230728282170) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 1099008062188847212) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 11140464678) (lf 1138823)) (node (lf 1466531) (lf 1135014320695902262) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 1135023662652096540) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 9298167925027583557696) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944578930204834) (lf 6641602564839673528336) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 61028197556295) (lf 9371954882630858309662) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484301) (lf 1728560) (lf 16980484301) (lf 16980484301))) (node (node (lf 7600770206283894702214) (lf 1135014318145765392) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1387172460461703188) (lf 12214255640) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023641) (lf 9371783753541599313964) (lf 2023641) (lf 2023641)) (node (lf 17114783987) (lf 1044909887320621064) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671546515) (lf 1008898681950724136) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148511) (lf 927833887449874460) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 7822257255745224917044) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 104463537258516) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 130853293113386) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 1135017070347386952) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906121) (lf 94568603549726) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577847527) (lf 14161084424) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 3309929) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 9371783738148436525072) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 9371756729744811786280) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 16376291444) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035244958226898321416) (lf 123158389325848) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11437512784544503480342) (lf 1144013269854748696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973385241) (lf 113261912113206) (lf 5973385241) (lf 5973385241)) (node (lf 8389615731) (lf 91268860657676) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 13087719478) (lf 3959660571) (lf 3959660571)) (node (lf 1144019871287689374) (lf 13690830876) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 12986944728738600517712) (lf 9298167918430513791028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 1044926383753330726) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 127555295051826) (lf 1006706695)) (node (lf 1035927981061849222) (lf 711647907975200784) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772278987) (lf 6862999530218191224862) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 1004396185324437524) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369129474381414416) (lf 105557411463192) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1990867) (lf 7600923341861002149928) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 720654014831771656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 107215269134364) (lf 12013707411) (lf 12013707411)) (node (lf 12953510057) (lf 1008911876090232856) (lf 12953510057) (lf 12953510057)) (node (lf 679963) (lf 116561118134336) (lf 679963) (lf 679963)) (node (lf 2072701) (lf 1044912086343876620) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 14227767331) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 864791188308672540) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 9371900852629469298742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408153) (lf 15839002732) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13745036271621) (lf 3359055) (lf 16375513168) (lf 13745036271621)) (node (lf 15637749927) (lf 900799095143366672) (lf 15637749927) (lf 15637749927)) (node (lf 130305886871749) (lf 9297996769550045495326) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 130856850292846) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204107) (lf 3383707) (lf 17043571204107) (lf 17043571204107)) (node (lf 133602810945683) (lf 1134993975837704216) (lf 133602810945683) (lf 133602810945683)) (node (lf 9002984002601856041108) (lf 98967589650476) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 91268592222216) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283283) (lf 819741997224189982) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001528610987) (lf 810734797835190300) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056395) (lf 139651802185806) (lf 2056395) (lf 2056395)) (node (lf 14093884494345342271550) (lf 104463134605326) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8191210140077751713934) (lf 819754092724666420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670172896167502018) (lf 1135012667535654940) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 9371954898024021098554) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 8560036937906308562980) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 11140726822) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 1135014320964337722) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 1144052852273938460) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 9372081006510169096264) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 105562780467216) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 100066832859176) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590573) (lf 14161428530) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927828394254614662) (lf 107213658325016) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443154611) (lf 13690830872) (lf 16443154611) (lf 16443154611)) (node (lf 1728663) (lf 105565196386356) (lf 1728663) (lf 1728663)) (node (lf 16577781943) (lf 639588118269378572) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 11543273516) (lf 12282159239) (lf 12282159239)) (node (lf 11732417495893935570974) (lf 1144006672784883740) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 16980353229) (lf 7379562419573154644020) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 134150351650836) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 13153894448) (lf 9463472261)) (node (lf 1368103) (lf 1135019269370642508) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 9371720695450234617886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15503777959) (lf 1044957718224109576) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 129753983303844) (lf 9298023783451228373008) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750412305) (lf 8264961092519480180776) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960233) (lf 1062972120760156228) (lf 16040960233) (lf 16040960233))) (node (node (lf 79724190736521) (lf 107213658325020) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388723) (lf 1008906378532012056) (lf 16577388723) (lf 16577388723)) (node (lf 729161) (lf 139650191573046) (lf 729161) (lf 729161)) (node (lf 8523833451) (lf 76971183046668) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671579283) (lf 13087752250) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 16912449564) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457315920) (lf 7379535399074901999670) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 1062942981286101034) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 127556100358206) (lf 9597689991)) (node (lf 57727112241189) (lf 837748699420622864) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 7822230222052832739358) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 1098994317488193556) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 3473785) (lf 112711552835723) (lf 112711552835723)) (node (lf 32439284441139) (lf 123151744991256) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 7600959370658021179432) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679221) (lf 738678308946083848) (lf 7852679221) (lf 7852679221))) (node (node (lf 1220629) (lf 116553869975580) (lf 1220629) (lf 1220629)) (node (lf 12886393012) (lf 1135017065582231576) (lf 12886393012) (lf 12886393012)) (node (lf 104576584825608356753915930) (lf 116561655005256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436586065690716) (lf 87970460073998) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10551960982613777399822) (lf 15033172003) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681079912863791333380) (lf 1144014369366392860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 7379562422871689527354) (lf 1876163) (lf 1876163)) (node (lf 3522841) (lf 1044939577892864062) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 134156257230956) (lf 40134926082057)) (node (lf 128104447385737) (lf 86871082516496) (lf 128104447385737) (lf 128104447385737)) (node (lf 121509793800333) (lf 7600923336363444011038) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478765) (lf 1004407181514620964) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9961376916589078724614) (lf 3506559) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 133603213598867) (lf 918826688060915736) (lf 133603213598867) (lf 133603213598867)) (node (lf 729111) (lf 109962706092076) (lf 729111) (lf 729111)) (node (lf 1135041812513980628) (lf 882780298319101960) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116560313360530) (lf 1144001175226703902) (lf 116560313360530) (lf 116560313360530)) (node (lf 1126004372998078634) (lf 900806791724777500) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 138553498501216) (lf 1810525) (lf 1810525)) (node (lf 17114718399) (lf 129751902421006) (lf 17114718399) (lf 17114718399))) (node (node (lf 105563922088080) (lf 1008905283517022260) (lf 105563922088080) (lf 105563922088080)) (node (lf 8412670172895966150788) (lf 1008916274136809500) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 8265042170506912530496) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 97867541135396) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155655) (lf 3260711) (lf 129753378816036) (lf 155655)) (node (lf 303139) (lf 1144013269854871604) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 1135019264605519900) (lf 13893181639) (lf 13893181639)) (node (lf 7852564517) (lf 9371864829330008408128) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499207) (lf 3490133) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736881380184383522) (lf 6862945479326081286160) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1062962225558880396) (lf 8265042151815214858270) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788191944442740780) (lf 1004407181648838694) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 113809185431691) (lf 9663963152) (lf 113809185431691) (lf 113809185431691)) (node (lf 8929061901273685835922) (lf 810742494416699416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974919) (lf 138550008840236) (lf 974919) (lf 974919)) (node (lf 1135041811574325428) (lf 9127460872) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677910035) (lf 13087604776) (lf 1677910035) (lf 1677910035)) (node (lf 1564735) (lf 1134993975837704220) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 7527091336166825705524) (lf 6241820749) (lf 6241820749)) (node (lf 2089185) (lf 10738630676) (lf 2089185) (lf 2089185)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 1044926379995037734) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 1008913531800387648) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877768) (lf 7084306415907579953182) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 9372081009808703979598) (lf 7047274535) (lf 7047274535))) (node (node (lf 80396297311661228071944203) (lf 3195235) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 59926403964965) (lf 138548129792016) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 113260972589096) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826438324303) (lf 14161576004) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 26939175854089) (lf 1597464) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443154581) (lf 17046683672) (lf 16443154581) (lf 16443154581)) (node (lf 1630359) (lf 123157382692916) (lf 1630359) (lf 1630359)) (node (lf 206716105818216) (lf 87970325856268) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10330573011789929414664) (lf 12080021539) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200686117023) (lf 1008900880973791260) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 9298059832039456702516) (lf 1040479) (lf 1040479)) (node (lf 3350935) (lf 882795697656070180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3244351) (lf 16375513136) (lf 11074117765)) (node (lf 100616656707719) (lf 1135023667417153620) (lf 100616656707719) (lf 100616656707719)) (node (lf 7181279307) (lf 109961766567966) (lf 7181279307) (lf 7181279307)) (node (lf 7047028777) (lf 14161133582) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737416605737) (lf 9372080975723843518480) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396576851988690042896) (lf 7600896320263237877800) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852679219) (lf 720652915320127496) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724123619464) (lf 98959536447516) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015642841239) (lf 954865381221548056) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 116560715481146) (lf 15101272265) (lf 15101272265)) (node (lf 16980598971) (lf 9395896332) (lf 16980598971) (lf 16980598971))) (node (node (lf 837756402512576650) (lf 13422362659) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575585) (lf 900818886352863260) (lf 12953575585) (lf 12953575585)) (node (lf 843877) (lf 9298023804341949300790) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 129753110380592) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 127556503011396) (lf 11208351879)) (node (lf 57727649128485) (lf 711647907975233552) (lf 57727649128485) (lf 57727649128485)) (node (lf 59929625501773) (lf 7379517371482252951582) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846266603) (lf 1728672) (lf 16846266603) (lf 16846266603))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 92487031301390908245950482) (lf 810734797835190296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771141) (lf 9298086847040151207976) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564533) (lf 1098966279136378888) (lf 7852564533) (lf 7852564533))) (node (node (lf 46731190542357) (lf 138551552344092) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 1135023662652096536) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810587) (lf 116561923440716) (lf 1810587) (lf 1810587)) (node (lf 16980549869) (lf 1062937482520002574) (lf 16980549869) (lf 16980549869))) (node (node (lf 105014166282391) (lf 16912769148) (lf 105014166282391) (lf 105014166282391)) (node (lf 112713432342661) (lf 1135009369000722460) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 9371810782835944980538) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 130852622024784) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 8560172045895129923620) (lf 1204357)) (node (lf 1351843) (lf 918841538581725238) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 1135020364117164060) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 9371873836529263165504) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261177481) (lf 3490135) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167038635) (lf 8264898028930557345808) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695823) (lf 9371864810638310735902) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 1004410480452206634) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124955787) (lf 878307490117713936) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 1008900880973791256) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777875) (lf 8264952087519248678956) (lf 1777875) (lf 1777875)) (node (lf 974951) (lf 134149546344456) (lf 974951) (lf 974951))) (node (node (lf 2080563219) (lf 954870334661230632) (lf 2080563219) (lf 2080563219)) (node (lf 35738356211743) (lf 819747494782369820) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241755165) (lf 9371765743541136310324) (lf 6241755165) (lf 6241755165)) (node (lf 2072769) (lf 9932505108) (lf 2072769) (lf 2072769)))) (node (node (node (lf 4630585349) (lf 3506485) (lf 11409162282) (lf 4630585349)) (node (lf 99517413499013) (lf 918844288233209928) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107668906181) (lf 8264898036627138740254) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 122605076635662) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3342691) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416781) (lf 9371765723749927010320) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071978770998018190) (lf 139649252048936) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1648378493627318350) (lf 15839420524) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 44531361882121) (lf 109964249595928) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638307680295) (lf 954862082686615576) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 105565330604086) (lf 6510288981) (lf 6510288981)) (node (lf 206715971502168) (lf 7231862344203410636812) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 2080612379) (lf 12214255651) (lf 2080612379) (lf 2080612379)) (node (lf 140200551833759) (lf 12482723868) (lf 140200551833759) (lf 140200551833759)) (node (lf 2089183) (lf 8265096207105371308084) (lf 2089183) (lf 2089183)) (node (lf 3293449) (lf 91270202916902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 129749620490288) (lf 13221798021)) (node (lf 1035927981128999074) (lf 1144037463741677664) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893214411) (lf 138549069316126) (lf 13893214411) (lf 13893214411)) (node (lf 128108608430249) (lf 1062972117136277518) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217805837) (lf 3228021) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132547092496) (lf 98959536390168) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 942163) (lf 9371783751342576058408) (lf 942163) (lf 942163)) (node (lf 16846348531) (lf 7231754255613330292744) (lf 16846348531) (lf 16846348531))) (node (node (lf 3422724115) (lf 100066497314844) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 900825483422728216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 109964048269376) (lf 761883) (lf 761883)) (node (lf 16846315707) (lf 134149814779916) (lf 16846315707) (lf 16846315707))) (node (node (lf 1279072873654468620) (lf 13690830915) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 614467) (lf 1135006070465789980) (lf 614467) (lf 614467)) (node (lf 876647) (lf 9298077847537477845046) (lf 876647) (lf 876647)) (node (lf 3227925) (lf 13154648132) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 15570108496) (lf 7305658333200028598407)) (node (lf 92919941079177) (lf 819734300642738192) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344237589254090412032012) (lf 9297978755151535980574) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 10738098256) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3506557) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133602945179827) (lf 900806791724777496) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002018649834406084) (lf 9298167911833444024360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 7231862342004387381256) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 10940039198) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911276715) (lf 1144052852273938456) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728715) (lf 116562057658446) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 9529851918) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104918) (lf 17047249022) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 927847081589604380) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 9298113878533520130106) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 747687701318516772) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1044926379994775590) (lf 1204359)) (node (lf 1351717) (lf 1144021519950659638) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1144030862041055260) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 9371954901322555981888) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812293645844612) (lf 3375457) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1053936882281627786) (lf 98965710602256) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 9372080983420424912926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 778288) (lf 16980484269) (lf 16980484269))) (node (node (lf 927820697673220230) (lf 1144021517400522768) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1387172460461588500) (lf 12482723864) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1777815) (lf 9371954890327439704108) (lf 1777815) (lf 1777815)) (node (lf 16577880247) (lf 720654015100207116) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 1134999473396146216) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 954855485616750620) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980386013) (lf 8264979113515059462196) (lf 16980386013) (lf 16980386013)) (node (lf 3187075) (lf 107762072190996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 134151828045866) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1144024269602144328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044953874296258756) (lf 6641602572536254922782) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911047) (lf 14966390792) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125901) (lf 7379562399781945344016) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 7527091329569755938856) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 1004410481794383934) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389073414974177288) (lf 138551552344088) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12819292339) (lf 864791188308672536) (lf 12819292339) (lf 12819292339)) (node (lf 6510288969) (lf 116560447045686) (lf 6510288969) (lf 6510288969)) (node (lf 8389615723) (lf 8560036924712169029644) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080595987) (lf 12482723875) (lf 2080595987) (lf 2080595987)) (node (lf 1144019871287656606) (lf 13825064988) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12986944728738600517712) (lf 9371954894725486215220) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 93469226172458) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 134152364916786) (lf 2617319431)) (node (lf 1384489) (lf 774698303697911824) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 7379508364282998194206) (lf 13893197963) (lf 13893197963)) (node (lf 15638012073) (lf 14161182740) (lf 15638012073) (lf 15638012073))) (node (node (lf 81000834017453136398098436) (lf 3408249) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1369129474381381648) (lf 109955994845208) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728659) (lf 9298023796645367906344) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 78074452492296) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 109964249595932) (lf 12013723795) (lf 12013723795)) (node (lf 12953493673) (lf 1135012667535654936) (lf 12953493673) (lf 12953493673)) (node (lf 1007691) (lf 123158187999296) (lf 1007691) (lf 1007691)) (node (lf 14020088513050675347548) (lf 720657313769357326) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 34636696838159) (lf 14228414548) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 918834384642424860) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 9298167919530025418806) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 15973220462) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 129757942218856) (lf 22541666230281)) (node (lf 128104447402121) (lf 1008885487810871312) (lf 128104447402121) (lf 128104447402121)) (node (lf 112713566560397) (lf 9371783745845017919518) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 134154579869812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789811215) (lf 3408255) (lf 43432789811215) (lf 43432789811215)) (node (lf 102816619585683) (lf 1144001175226662936) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002017000365523092) (lf 100067101294636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 8560036922513145774088) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117110136283269) (lf 819744752982736926) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816351084699) (lf 819741997224149020) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 123159530176596) (lf 1663131) (lf 1663131)) (node (lf 17114816751) (lf 107761669537806) (lf 17114816751) (lf 17114816751))) (node (node (lf 106113677910161) (lf 837768497676632116) (lf 106113677910161) (lf 106113677910161)) (node (lf 7822338331541218279556) (lf 1144019866924613660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 9372080998813587701818) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 93469494558756) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3309873) (lf 127554489745446) (lf 1335435)) (node (lf 88255274414894044227608610) (lf 1144021520219095098) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259970569) (lf 92369580261406) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 9298167931624653324364) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131685) (lf 109960827043856) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644899552838074382) (lf 102265856147496) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307497500845) (lf 1004407182454145074) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1187857) (lf 94568939094040) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 13825064984) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827015) (lf 109963242962996) (lf 1827015) (lf 1827015)) (node (lf 1144050111280365750) (lf 81373255860236) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 819742003734659206) (lf 810742501865848876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732696719070832541726) (lf 11543085084) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1135030266232471756) (lf 7822284277342989189172) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3285391) (lf 1098959680724140052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 655408) (lf 10000343173)) (node (lf 10846928731713944436742) (lf 1144026468625399884) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1044953874296258696) (lf 98966650126366) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9076870068535266164902) (lf 1062972116733624328) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559947) (lf 3309933) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062944631225090188) (lf 9371810759746200797200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 9297978760649094119464) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958125) (lf 1062977070374420584) (lf 1958125) (lf 1958125))) (node (node (lf 88520417992845) (lf 94568939094044) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819292327) (lf 1135007169977434136) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 105565599039546) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 1044912086343614476) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579275) (lf 12885426211) (lf 10671579275) (lf 10671579275)) (node (lf 175926223028272) (lf 17046683676) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305049) (lf 8264979114614571089974) (lf 15101305049) (lf 15101305049)) (node (lf 3162383) (lf 1310768) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 129755123646526) (lf 10134560903)) (node (lf 26940786663433) (lf 864770297587499024) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 8264952079822667284510) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 122606956314666) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743109) (lf 3506553) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439284424723) (lf 138546786828312) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762089264516544363790356) (lf 9371846801737359360040) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566565) (lf 87970057420808) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944596496403) (lf 116559171977244) (lf 15944596496403) (lf 15944596496403)) (node (lf 12215287976) (lf 1008918473160097816) (lf 12215287976) (lf 12215287976)) (node (lf 1827037) (lf 123158724870216) (lf 1827037) (lf 1827037)) (node (lf 1711436585663037532) (lf 10738581518) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10551960982613777367054) (lf 15033720928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 97926681115941660810297348) (lf 864793387331960860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 7527136375461634375738) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 1098982773421408318) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79790579942186610048679940) (lf 3375445) (lf 134156391448686) (lf 79790579942186610048679940)) (node (lf 15637749897) (lf 6862900443329807499280) (lf 15637749897) (lf 15637749897)) (node (lf 130305886822541) (lf 7822284265248361283614) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792429645) (lf 1044951123033391140) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9961593089371192508422) (lf 3539327) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 6863008549520194945170) (lf 1008898681950502936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 680007) (lf 112161729380396) (lf 680007) (lf 680007)) (node (lf 1135041812513980596) (lf 1044909887320358920) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 954862087049461892) (lf 1144003926154002462) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004372998078618) (lf 918821190502694940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321749) (lf 139653010145376) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 130851414065166) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123156108132496) (lf 1008905279020490804) (lf 123156108132496) (lf 123156108132496)) (node (lf 1630279) (lf 1135017065582231580) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 9298059838636526469184) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 104464611000356) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p38352 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20da90fc5850a76470c0d2921d9136486e46d87d6a13f427c8e35195a32a076a90cc8eb11d21d7290bc733237d485628687d311ea222a909c84f10aa23d445087eb113e076c2a785b8a37f0e448df91c8a323464447948cf91a6233a908c6b90951477e8ef87eaa41f1d2c3a485f2a39f13543a486d48fe71fcc8e783bca41b16bc3a683ad0efd482e08684aaa41313442cc84f2a40f1344279520587c613ba901c0bd039d480605e8144a3ff134427751fd9142227a8fdd1d30b7147e60da81cca3ef07348fac7e10fa946360d78189231a076a8f9d0a5034947c60c491b6a3df066404dc40b0a55026604c800b013547b627e85b8a3d7059c8d2c4cb234947a6175837aa3cf1ce43ad51e585ba41428f1c2eb06fd478635886b50be547662d391d8a3bf23d444b51a78b4e469a8eec5b1074a476e0cd81eea3b316e444b88f5234f1fac47991a6a35316448d451d7837e04140f651ad8a6a132c8d6483b90b220ea8ead08f23a70eec8e8c89f239f228442a51afa35e22028e6c897239723d447951c98b4e1c4c1c88772a38f169c389839b0ee547161d4819b212d46a61c991a8a38714ec2dc51c18ee646fe47988f5237b213c1dd51bb880e10fa8dcc8eb11d146de2d4838b0376076a8dac8ed110613828d9c0cb00f23b1a441c8db110546c62d38733231e1dcc47491af91d623da8d6c4e1034a46ae44088eb0fa946a62d38733231e23a447587ed11ee469e0ed850b0ee54696270888311b61f8c0e651a38eb616e485fd0bf11d1468636b875aa33f22843f9519da18207323f0c8eb0fc1466e3949199913e228446f5197871e42448cac3bb23271fac8c8c8f5109d463e399875aa31b07343f5918b91ea1f7a87bc5ab21ed46260df81ee844300ec11051878b320f8c27851858a8206a2857c457215d460e05690fa9003020c40088e30f55460631e863b0a554516108863d228945fe2f385eb02b20c128bec5eb0bc20184128517b91be45e645087daa2ef02b4073482190421fda86fc60f21be19628bac66b015a0adc14c5173859e449689287f881e302dc2bd40ed81da0034078448d8c7219c42468254a2e319ac14a516f8c321bfa8b6c66322d145ae08980650a550dc61b881eb076145a60528288a2cf164c279516581660a5a8b1c3cb08d60f828b0c57b015e11dc077515fa2221fda8aec00b0225456e10a831d0d9a0c0a430c89510c14566077915788f212042bd5155881210fa8a9c15522a301140bc514f8c5e17ca8a6c40b004d452e1e584db07bd034604f812301a145262a2852aa28f1a2c2f9514580da094a869c04d21a5450e0e281c3004d450622d91128f6f23943db513f90221e6c87a47958f2a002289ec1c306fd1e663cc8008a27719cc2bd513991a622f289bd11d05ad0ff61e8847f07f944d62a284f2a26711ec23a857aa2631f34410c8e3104144be0d487a98f521f72468c57509111e8e37681730f462342896c82511a62042341c65d0c461a0c2ea88b911c62292895c3d107f944a6036852aa24f019c128512591ca206a87fc24d049e00542f0829a9183083c87f47a78f4e2302891c8e310014486107804f0c3a08e2402c8b90d091e6e3cd8804915f17543d388ae901b0f4c03484a70c6e104a3cbc80d0f2e206416846698cce19a42bd511f85a2447640088e31031446e00e828d0609446640c82d2a22f1b3437f480f91ca203a88ac00b001a09442f08296904f19ac14b42e3829e0b8a3cfc79f104d1ed688887b4a2270f44027861d07f11f461e8804f0c3a0fea3d1c7a30fa14446471880ca21f200c411c8e51045001e106800700a60b9c1968252891b005414b4487891a158c243510d88a61222885c8bf0f7722543dd47b98f724426469885ea20f1b341825105841e013c30e8236a20722f43fdc8d30ff5440633a80b9053143fe30d86cd060a003c11d48a98f3622a42ea50fd816643ee3388296a1f3203447188b8a1ef164c2a185c4a1eb082c02d8242823723d43f541198232005408d50f3863a43c619b835ca1df0c4476c50ed80ae189c12150eb817215ea874c0b30cd60a6a873c8d911b6214a872c8cb10d1438e2d585470b8943862d584d10a8614aa778c26104b23bc285ac5ab216942c62d690b0a1bf10bc214852aa1bb19cc14b50db8a5615ec36785f30e961c7a86cc38321af1d443a785f2a1ab1a6c0fa8441837e009a21dc4410a2610ea869c3d109da18641fe50d18cde19b42bd50cf913243364758880a19706fc05d50c98b16137c863c1cb218b220c46d87e2a18716140e585b721831f8485fc8eb113142f6222846e8963115c25850bb880e42e632b843ea16f16b420390b5889e12aa859c5ab2163101c25750af880e16ac25550ad8e8e1db2855c44f090542a63a686d30609429e338829aa14b1fac47a87d2a14716a40dd873f03ba42863b9909f8fe6228447e509d836a0da242ec6750af50df642e88e510f10dee1be857906f5426e3308682a133188c33186ae8d3706540de81f48d1b1a3434d85f2a12316a40d790908d1f1a3c34e85f2a12f07040f7509585ba0cc2849c5410e5142461c7908ca11f168c297857f0b7142360c981daa1171604261846ea11316042d184c30b6b14ec2da40af815602bc2bd508782aa0c0a842c20704413cbe7978033005a3b3a797cf2f00523bba841c04501d1) (ReplayFast.packedGroup 6 0x449a8c1c213230543a610990e8a20f085488348c18642230286ec21321b912c62d684b0a153085485450a78426429a11dc20f047508e6107823887eb0f441fa43fb87a20fea36ac4d50da9056e26b815a846b083c11a4237841e08da119c20f0465094e108825284ab084412a429384260a4a2e2c5ab0b8909461088250849f0844127424d8422093227bc4d109ed13c626884f089eb134427a445987aa11621fbc3d107ed0fe61e883f8895716b4255441387a6104a14dc21305350a5610982948533084c14c429784260a5a256c5ad095912a62d684a8895f16b4257477f8b5e1dfa182c21506090c1e10a83068607085418142ff842a0bfa180c2150601421e10a908683e716c40f941ed8b6207b284bc5b1212d07be2d881ee83e316c40f853078a8e237293bc3a924ed473e38a91cea2eb084c8ba51018426440234dc5b10d354c16021809083eb16c40fa5303881214aa980c18d0b6b14ec2d181a9243a16d297fc44f091144be89788a2a5f7493439452b7807a024294bc18d0669488e26886f5252d48860b592b6884b191c21251d78c5e19628e1c5ad080e14aa8dac5b123ad1f6637587d8a273190421b48dd8b56488242fc6852272217a44fc59123f1220637592fa90e706bc84f486991de228443947d9899616443ec47db910e23ba3ecc75b02de46d23ebc5a32386227c44d88a111b6237c3eb92d689df168c91141a780fa191c0d3442589a201f42a088dd0a16141c0d487d90fb6232c450886911be109439783d70dae13ba0d3c54102ce496497f88810a1623ac3ea81a6a5ff150437092590e57495439552fd820a042401352598a82164492c52d78a8201f432392d6a5f716448d245b98b4616e2975c53925d54be63888728a5ef1ce48d152f591d21d6a979d1f70341237626885410c8e4bc4396850911ba237c46588a110d21f6c21281a107ae057427852f18a8201f432381a922f61cb2977c59509054bb638687330b221b8c975d2650eb54ba62d4818903b54b9e2c5816723f1469e10791a6a527168c94952e582ba0682971c15d240d4b863a287430be54b7e386872ca5bb159c2bc876c90cf236c43344df8996059c8fc90c509bd4b6e90e81a090d71f5c46d885307751f763ee842310b221aa3f4c8590fd14b662c58167034247d48fc52d7a56606a292bc5a70e7e495a96ac72d11aa23ce47a85a711e61dca969c53925a316148fdc5a3071a47ea412c8d310494b3e8cc872ca59b1cfc2d383970e261dca965c5850e7e4b260da839923b3476427e84fb21414b1e26b852aa58b06f422052c38a721cfc1cc91d8a41716c4203920aa5831c4439652bf81c2009a95ec4cb09bd4aee06581cea5734a8c1e052b78dd246b295ac16723591fce2d487f2a567142c39652b18fc22142213c401084d49be2c7926ea34b05bc8d2528f861e07323f5c3930e1a16a40c48541251e1faa3d0c009112a1e82957c585035e1fd62d487f4a1f7084c87d52ad83120692955c07703514aa60ae81cca11b16a41cd908ca423101c90848879142221a3e5c8590f9521d647a8874a54f1d1c8f14b0b80ee01ec5854827807a039a0d5c213104d06860d584fd03414a962ad854d03994a8e0d292a1a436214a94fc4cb0a6605bc374858b09c148162689204a30f13448c3529d90ae0f0294dc39107754a362d1928ca5330f9424352498b46492294bc3e909dd0fc61f88050a26b13442cd86f9226943f638d90fd24194a560d681cca47b14d491e5293a4724a4644f88a110aa0f02947c8f5109e23543e983bf0e5a09ac0d4528da3a648e2924d24924714a2e0c6833304c606a2944c6950b3a1db2943c18923294a160b381cca32b16a48ca52658e5223a693288e8a3270e2c0c483bb232646da941c59102ca48ac8fa81a4a1fb1d341d581c121fa49da940c3992143169c85052678a82499a93fc5410b22132c0b386e109c249f692a8728a383169c8e0527b8e6649d292cc4cb02ce496293cc17702ea009a93bc5b1033607040fa52758dc6468a939c1b5245549c62cd876ca4df032c0e5526d889e15ea935c6f50dde17ca934c539211e1ba48cd52358b46160c39992348fd71fac47981db0ab61dca933c1a522f61ca2932c8eb11ad498e3f388a111dd498639c925f8dc61d6a850d0a103b549762b2856706fd496e26592598dc21382279c4d10df213ca8e2c5b1238947ae2c885410dc247aa92bc70d071a47023f9c7f303b546468c883bca40303cc90051db8ace157c8ed5255a19a235a929c6e90e51494638691b0a347168c29c8583234520d61988369106a20fe475883e906723d4419524f91ae1ca2926d1cb11a9222e47a888b0a19492e38a87190be549268e883bea48f156c8e3485790b2215a922c8fb10ef232c43b52438d2a1222920c1670dc246b2845d08b0ab2073a91fc079035148f60b381a4a13f16a41cd909ea4771b8c39452398a7216142dc52378b461c4439f8397246b1dcc8e685b8a1fb43f41c0523387120eea16ec2dd213948c62d883ad212d48be26a857aa45b1ccc8e3522b82ca0732914c3d91fc1469e3088234a31707348c591a6a44f16c4913509f8e66427c84652278746425a912c8f511e64722911c585238547b6427885511ea22843f5889f23da076a8b3c4d122cd1fd68e181891146076c42c87f4a44316542e2483791b6)) (q (ReplayFast.packedGroup 6 0xe6c91a54318afe16daa17c6b9095150b61c0919f8cea02e414b4839907220dc8cf908d91f24232a15c1c1254d50a630b9427808e08eaa12c70d0e51195632786550be5508e30994218cca17caa0fd19926115076175941b8e9a0dfaa0cc7b907b94f1e07b93c70935505e07b81d8a60301dc980541590c61ffaa09c61507f150460df810f03d9503e0d781daa81b104c295533d8b0e42f499e84dca8171cac26e54098dd605bc7ce47a58f4a237aa03c7df023621d49e6d3cd03b150162f186fea8074fb486085b8a803237c9ffd1fd0b714ff636586fea7f702a407353f9912a1ca29fbc74d0efd4fd6292843ea7e7101c25453f191324cbe3f091b9265d4fbe2ab8470a7db06bc0e653eb888a15729f4c04907ed4f9e3ca88b8a7cb15dc24453e3880248e299dc57f0a5e12fc1ec933aa6834d0427053e187f6185424453df80ce09529eec64725814eb69d6876c900b223c40253db8cbe15729ecd1df0b6d4f562d885250a324f529ebc2f90da94f563bf81e30af54f4e30e912aa7a31c4493453cf90ee22729e6c50909314f2e25a9238a7930e540dd930ca78f15640ec53c5a7161f529e1c8910d594e2e065938aa783063491e53bf875e07ba9dec3e323494eee2ba876ca77349f427053b780920fe29dac41121c14ece28585b4a76302a407541a383461382211c86708454ebe2c4816b0dd613829b0c53f0dae13dc1eb936108454eb62ba848aa757092438e863ea753010c04953a78e360ebc3bf53a581e607d240fc7a1103d4e8e43887e4a7430174049539f81264e7600b81788137019404d539b8e664d229ccd2e10af54e5e0d293958a161ca29c9c64108794e46021803d090d4e3e241938d80920fea9c5c58f0fc221b40e5855908dd4e2602280e6a70f46ac0d0538588a217ca346c68d2707114424153818e2e0bbc36a537f8ab61dca923c11b23964236923908ca6fb1ba40b59266a6f717cc9bcc4550d6612a29bbc8f723724c6a9bac54125d94dce0e082eb24ee0dfc1bd875122c94dc634288a511654dbe399870d0ee1471e8e3924d261145ee9ad917b25814db60e081f4a6d700740bc5369807a12129b3c5e30df90bb60cb82eca6cb02cc87d5363a6b645ec984534987364d248e353618a1206a29afc50908454b8e3868772894b1b5c9714459a1a2129422c535d880e12aa9adc18d03514d663869234a6af100424c535590ca22ca9a9c04307ed4d4628b81f4a69f11442bd534d815203ba87fc19d21fd4d2e33c86c4a69323f48cf81dea18f16440b390c724b14d1e0c481af03b14d162bf86e1211e433c26e53438b0a16e40d78897023607629a0d0cd113216e299fc5790efd4cf64388884a6774af48669339913216da99bc195004d4cd638693338e661dca998c1ed03820eca997d2a50eb50bb6176815aa65b18641fc5255a4aa1372995c44f09511c1e200849c8e031c1c2ed8700a65314d43708589249f13848d690cd0a16493a8b9d17321094c9e2228498a64b17f48425323832a056a990c63904a947b62c78167247a0f648f6531f8f42223298ec41911154ace90d88950a824acc91e531b8b22479a98cc54102ce49640d1d1ab03454c5e0a0808b11e94c5605680eea6271e543e653118dc24c22987c04f0c3a08ea975c11b2587225c2de5239888a125a90fc7e111b1484e02683f8a3df113c25551eda3564af28d2c407086d463690e84eea2e300fc02184f0a2d306748b1c0630a55446e36b815d09e9445602584f4a1ff065c01350ed8b064baa86ac58b234943262d1921ea187168c90950a38b524632778c5a323d9001e108800691eb16c486a48eb89964322472c5a32185238e0dd92c291b714e491b48d98b2248aa469c399214508863048220919716448c748c98b4648e2463c5b123dd230e10990fe9177084c8b848b7841245a2456c60122c51236109848c9157097c77848a7803e446a171c20d05c5228613190ec90b3084c88a41dd8b52077211fc209047d16f62d185bc85cf083417342e5841a0b92174c20d05d1090e1048242848b0824122424184120902144c20b05110a1610582848517082c145428784160a1a1eec3cb07b90f7e1e583de87b70f2c1ed43e187960f8210fc207043d088e10382228933169424c44e18996138226ec4cb09b916ee2d185ba8ee7169c3b941d98b5207620efc5a903bd1dc62d38770893f169424f449d8b4a127224bc5a5092d126e2d2849a843b081c10e483190b220c23d2c8a10f491f2645087c88fcf22843f347cf91a61f3a3d6c8d30f59219647288648f3323943cc47f991ca1fe2452c8e5117521c646588708a1b236c286489591b623623d9c8eb0f6521b6475886c905b23ac416455d91ea1572053c8f5014d20f647a883c909b21344644893909a22da43ec84d10f9218e4268862880b225420247c3912a1f0a3d7c8950f5d21264638848911f238c447479591c61e52448c8e31185210e47188428f7f238c3df45d591561752447c8a50ba9223645685d490cb229c2ea455d912215723d9c8930ab91436446850c8f4b223c286440590ca1012053c7b3014d00263d280088f3b1e7400452818e7e06ec940530d8326076e2d481daa61714ec2dbc5a30b6d48162a2859924091dd62d38774a6131c4484952238b36488a8c4c5b1231145b6105916ca2cb084c8b251278422) (q (ReplayFast.packedGroup 6 0x189c202864908da22c433d888eaa8f14ec26280790b7a48749ad554586ae0164536400980120f7aaa1d3550c9154b629d84ef0b7216f45368581098a2f248c38bc6aa23084410782809cc3012c27b47198096013c2784625a59e16da267c5df002217bc0bc86ff240d01663c4805888331b5c8cc42d784aa1c6431c877e80b30d5c1aa8d190f2254c429d835704ae550c16b805926b6486ca9642d7831a43245d54059823e2eac0158711031a14ec2d18585233213bc0af88db112e226c41988950e5a17e416b850d0c4a016420c94f885af50cc1dc84cf1cc20b5c40e88250f365442730c3c91cc1550e1ab8d2aaa830f8ca60547f83261c4429c839b28fe50f6a1e85b8aa7f00ac97481df0aaa06bc0dc81b700aa14340b983cd262554b644d84ef175551e644a921b2a59461e2a29205230e1b5c0ae9478a86708241068332a45b1e44a988d8b06ae0d5468c85390e2248b43c78789166650cc59a522d87921e3c3c4922d1b7251945e7522d832614e42c185b9112e226c08d91cb112a486c91692c1035219040388bd1035e0764079953f02962ab2a9fc07100f203dc6d48dad2a7b15148dd553b8b0616da9dec6570a8a4ef2a9cc541034954b62a09309094a0692843c5430b2654ac36690872a5951e63889478aa6f1b34a9ac6130dfd54ce2a185932a5347fca949206aa630d5c693552f8b3213daa96c6ff0c3213c2a95d20723fe0554a94c04d02f1549e2b285670701549639995238e5249343b85521801603a2a8fd18104a9485606584c1026d38e62d2818d0e221504200807929a638e490a551d8d36546c0fa88f50aee103c255551b8a4e0664255951988ae009aa8bc4af095a149c2bb81f4aa2b15148c3549d8a8a10faa1ac045009213c295ad4e725694bf63058280a56b4bf4220d4e703e607c40cc8440a49f022c04280269bb3011ca4e4d8b9bb21e441ab924f286a36bc1aa8d8b0f1e36d42c486e1031a4ad45e6550d8152045aa70d4c11b4d493e927878f1bb20d5ca1a94e106aa5432a89d30f0501493ea7094351bb20d5c1aa86e1249e4ca40b38bc0aa230ba44508332880b154422284471116223402c8404aa1f14ec2dc54e186ae5382a86cd8d031a516c5e7550b811e052aa84c64911261ffaa1ac3570f1e37643c8835516622cbc5948b3329461c4437094350e51541e2ba8482aa0b0e8c0e0837ea9ff07040f8443d8a2e149c21e5199a612466427754e19bb234929e8c40f021612aa927d435261137666ec8791294653fc9e886e90afe05ac92753d19bb253fca70835527a22b42a81c5e70e05530604794c0aa033f2c7c3830b1f4953fea708bb8a9fb4b3464854758e2251d2a7dc7132469539e0de819503dd4d062bf9340a99f50541ee5323837a4c8a9bec3a303e13766a70879115ba53843c894cf06ae0d546098dd9031a2f626ecc16b0dd20f249be8f8929ce3762a27c18928a1031e063944ea9c3533c1e494e106aa1e4459094a30dd2162c0b793b90f12522aa7cc64901061ebc45a54f7913213baa7ac18d28a153ce0de857aa9e3063486454ef815a53b601e80e8a9d712d4a74c4450935539e3c28700a9cb1b5c93354c982d65322a71c547217153860b28f86a66f066499b54df80f206825adc5330a7a2d6aa6ec7110e1a2f723d2c7a50e59536e370927ca9b3023c2a3843ea9af06bc97454d58e721d72a69c54100f24d6aa68c70d24fd49f693e84dca99f0d5c0be54cd8dc64bdaa65c58328e953262c491ac905f1d2c3bf431589c220bc18a54c78d72045aa62c6810eb9530e15d90e90589530632b843aa97f1c443868ddaa8eb1b8ca3a54bd8dc61b846d754bb8d2e0b12a5ad4b5297a52ec81454bd853e0aac79c54bb854a3ceaa5acff9296a3fdaa5cc29f055a40caa5bc2a7208552d61508f2ca967178c38154b1809652be30d823aa95b52b462083991a5952b61cb839b1885528e29c94a2a9571a5c15e51f3831247cc97454a9809a44aaa53c54d0b7152968e685b6a94714cc2a08b64a94318c4317852aa907520c7ec549f91e616daa4ec617057208eaa4dc18d0349526637485872771525e1ec92bca92b1ba45555493873634daa48c7330dc6471aa47c6e325f71ccc97d8772a91b1ca48cc85b6a9171c343888b409bb31c343888dd8a913150444a921b0e5a142c0d2548786fe43741bd5485801a0a5a99ec3d92679520e7e5830d1f49520615b81aaa8ff153c2a690a0a8fb0a3c2f9483b907623faa3dc5330dc216249dc5479831a499a417c887105d51de92692cca8eb49949305473901e206aa38c1b528df16440e7546d9e2e3b540968f5ca7db16149f6546b871e064c86183baa8d3161446490c127d950e6a1c8436a8cf1e9c34250f98cc217fc34290f9051151961cd92aea8c705940d254618d2a42aaa2fc6b9265523ce4798896a19f433c94f545d80ee06820c1c59d0d2a120a0bec183001e05f2472c4c301962392a2dc167219151663708728a8af1b843ad5455a63646e43f65453801a024aa28c1652191513e06580bf07ba00264318008a89b011c073544b8166009aa24c8af00e60022a23c167265151168478899219a4962a21c865108a0e728cec1670b1606bc8ce84eea8834304277543f8dae2254984543da48e225aa1dc061256d50e6021912aa86f0f542bd5311a62250d68cc908ea867) (ReplayFast.packedGroup 6 0x16bc6748a9101c604fc2338ce48b4316b42d88c2d14f6038c09f8467185513ce2d68a851972038c09f8cb708cf12d4726445d91e60b3c15c8e69044a08c411785a10b5e16ac2d8855f0a2233c46178a8f01c604fc6718b991c9e38bc726846308ba119c0d78e4b22561c346658cbd07364c343f687e10f66072c399815d09e633ba665c5b10b5630bc2d78cf10ada15ac4698cc9199523ce16782251d1223cc666870d11a533360dd85ad0b5e16ac6788ce9097a33346608ced112e046c0ee838b06a23362676c5af0b5633c4673c5390b7933362d785ab19e206ec1ca85390b5e16ac67885ad25d633a265dc52f286123ce11285ad0ada15ac2d785ab0abe14444798cf119d2333c25e838307020bac18f8321070e330490381931d8633b2479c2b9044a15b42b585ab0abe23cc665838305d60c8465e876d03264e6c67748f3857208942b6856b11e60e1c1c08c9e91e716b42b6856b11e6142c38981df0236225c65d8cc7197233261758382997713ec25e85bc91e716b465d8cc7097a332466685830e6623cc2dd4cc98b5a331c25e856b0abe1db437c8cc90a7215fc975855b293d32ee2d6856d0ad6157c288838305d60c7c190876d240e32ec6738cbf19d612f40c98ec38a5e50c48ef81de99771ccc91a84fd0a5e4d2465d4e898b62089460f42cf9cd20894167814315061e5e2d685b1183e03dc65342cf9d1a029415c829d0b5a16bcac083b90f2e047cab582cf0cb6173c3308663103a3b0c3cd90f51d12560e31c86ba8f2f3a34ac083b9014a0ae4112829d1506049c71f86610f2e0a22ac0c2b90ad616bc2d5855f064a55fe3b68792aafb224c405557b8b5e16ac2d8957aaad755ac167557b995e307c65592cb171555e631c9126aaef00cc10e47b9806a0f743dc80d2aaeb00b4842557380da019c2555571a2061a12ab7c0a12adb198c169956ba8e60a22ab4c05b0c4e559e169911d048555962e385cf0d09558e0508288a5d703dc25e92eb03b9558620084b90931557e3668302aabb00f409e8784aab71adc20684a8aab31664227869107da120a9ccc59d2731555e219860f00860feaaaac537097216daaa9c1530162009aa9dc5372a75554629b85bc8d0717dc341554f80ce0b5aaa6c19b074a07dc0f9554ba79e125aaa4c5852a8f474c2dc55459e763fe41589042aa630a5414d80ad058954b6021860f08660fe2a91c2b3008e03ba779c70d2a453bae2cd859d22553ba6008801f01cd22c6458826704c209ac77448b1916209a412e8ef2916322c4775515da2ba03a2a37c00f01d14f668189005053e41026c1c03f012d0a9e9ec8d831e720a9c7964d838552360a9eccf4b200e0a9481953bd84ba087a9d9c00b002e05ea9c5d3390af54d7e12e82611ff14ce60f080b10225126e30b849b046d48b602092158c2e08da7f7d05d06ce40c26c9c7cb114504ee065813a9b13186c11a43178dd20c5a6c2d0031e8e0aac81f4d8385623fda62cc0470465314e6c5835e979300241af4a6d824604c49ec81d893e302bc9c4494b8faa1f840e44949a182073a418c7e126710c5e94f816f111220c418b49478ce20a52458c2631fdd1f36a2092728b6b185c11a4181808a060224dc0110026492a0e9c63927bd07260e4854f03a5101629c85b880130d5c0048b1280e7126c2a585b680b30574a8a40098b6a0f5c1e8800907921e44a98853b245a362c26c835706aa095c02c8b751292252c4a38a6d1782551c388818d2a5a2f1c44b8899113615148c383eb1066225490d947917924c24960935b034a159c2be859b098601d40398bcf0db210141998335029e0e1c0b994e703e207bc3e680650f2a027401345b580121e44a98853b1b160d5c1aa85b5023e2f04aa3818d2a5a2f1c44d8545112a486c984911b034916d6004954488db16042db43a7874e4ad2004c05906ae002454b443d8222043c01340098f2254c429d84ef1136486c004818d035201e4864815d11321f841e4922d1b160d5c8cc86d7116210f423684f50a2e16d2458d1990a7613bc44d921b031a06a403c90c902ba226443687e118ae15148c388b118b111b63c895310012063429d84ef1136486c0d483c908da1e44a98800923321b5c6c5818d219205744f88517240e159c90483c900b20f140f88f2913eb01243c249f186ae362c3c895310792002429d84ef1136486c0c681a900f210f48cc86d72192057444c87e10b6a481c2b383c503dd1e1605480e88b6b489c2a28da71b2606d4a37846d825a3efa21ec18d09de226c2c2859b28f2145c2a292271b26236c3c28da880131e44a9884ef113221b43f08585079248b46c5835706aa314c6c4935f1b0e032c23684d90b0a13bc44c889b13e227d49af8d870012057445187cb112a4ecc2b3859b1b1a10f46c28079242a16d4079818503d910f6277889b2436225429d854509ea1b5c397872925ee19042858d830352489c038843c8013032c3f0800927154d7e277889b2436219c44a85850a764d7a6c4c4c3098a12f46c38d85277a36229afc59926be4ecc0ae95390342142c03c87291b0a1b5c902535f8a760f5c1f18d8500f24d7c2da53b38a7613c427b85450dae361439480792765002690d9539039652240d08187031606cc2fd807500f20022845c0ad01d122c606585850dae13d4236c3d72115101643685a30bf2)))) (q (q (ReplayFast.packedGroup 6 0x1c9e39384fb0e5d495692a872ea4fb14f42c383d90dd249f2ad7c38d0e1a161c37091b091031b8c44055ad8b1a0f64a6d54998a8205aca4c55ab871a0e245ee55a98a261712ad3c5a72396222c2a992e2ab4b171428985170956568e2bb81eca92f161ca4b556984c255a2a92c5852879532638695248dd71baca6452bb8b1e4aeaa31c18d28c556862a092aaa6c715049b1517b8a8245ea22cc56308b1558e1509562a77b17f49de54b7853e52da9a2c52f268950761d5941cab3f1504960535b8a824d6a8d4c1af2351567639991c8aa4702b4a914b5b8a822d6aacdc0b305254efe0cd93bea8570ea4a1553af8a6a4eba908c5af242108861038220915b00d4456556b8a8655aaa58c3292961488e2a29222ab331cfc1c692e2ab2f0bcc8e7559585b60db414182c0a483164492055938a661f628ecc73307264762a8cc4af095a103ca8c514989a24522ac8c4b90802125aac7c11b0b521ce48db81bb0a061572ac6c57b08b302d422c48818e1a49948c747d99102156c3ec558b838216c43a3859d0af556260e081ecab0f1114ab05585871226d2977c8f723721d5a7fdc5430b2647fa7fac3d107aa4bba77bc7db0eb122ae4588ffb11563fd41328ef683b70e643b9850b03b5560e1b9857aab0354c415e4a398e8e15ea518ca39096a12fc5184a39947212e4517542f87a20f540c1501787aa0f4ca174ffb91623bfc7fd825b202d55ee51f8a3707b22922ab7c70d24d155b60838457095555ae2c984f08ebf002c0bc47598eb215343af54ad89de473496654a98a9a156c3fa54778a8251dc9604e7b9d3239ec7464e5f9cbe17d2a40c31b06fd0ff6024861507f950c6005800d0239279e4f389eb0be54e6e10a821307054d260569480a61b19dc2f952eb8c524b2602d956691430824450482190420ba290ad2a70f25457e17583609cf70a7c73d5099802203ba762c04724293aee13a86c49d7302b41494eb78c22011c11b4e9f890603ba2fac5ab0b6217d2747c33f076d0a1e33182869d0f18cc1274e818d8e0ba2735ce431cd639ea73ec26705563262615ce69077230aa735c2ab1d31398e319833f049d396630686589c8b1a943624e3d83764ba271dc61104fa38de02082368f4709dc3d14e3385d60eda65cc0830f5e1ff253bc2a12add29be71b82651cf5299e5338a6f14f251fc53b4c798c66094a547c6970ed929ee63f83d918f123ce8af82228f4718cc2afc06104a5148633082888007000c7318e99151e148453d83090ada15ac2d785ab0b62157c2888319064a0c8c9038cb906fe23cc7438ebb1cb23a7c12f82610d8e053c71d8eb92aae3adc01c84db0c0a312c6a38d7b1aee4b2c3d14cb98b5e16c46134a7b84ae16bc2d8824f049a18cc030831914f6309e1e283b694f715b42b58e8e8a430d442908a8f0ada15ac18c833f06fe30ac7354521951e15ac29085af0b56148c2af8319064a0d3c6138a7a951f3a640018e3d04ae32e4127824d0c6601845478e8104d638ca547c25704ce09945474cb984ae0d4419f8e45197239f413382651d720b3c71d4e6b997239aa761c639049d3afe18c837e9d23019c1264e8f86fe23cc71d826b1d7132e665c85af0b62356c7478e451d213af66228d5301ee2a72751c65d0d093a467428c4507223102742c393073634ba65cc5af0b6232e46a68393188532e62d785b107160e3462848f38b5e16c44798c51197234f273ac4932131398e3aa85af0b561e4c72fc3c91cd139162b6856b23c538f673d8e9904b23a12612c06104a12a3e127824d0c66018471e479780c20932233d47305a90b3e030809d8c660942001c003184a119c7228797150602741e380bd0291027600180bd08ce30941e38e450f2e2a0c04e82cf02990276731829d013a02cc1608e5f0d7e55b473a47978b5a16c408f879702322a3a722c35718492a3e1e38e4488cf30941ab856d0ad62a3c1bf82eb08ce3a8a671d47f16e1119e2d88467183e0e6c64e4c2b8b5616c41004c25800602f461285af0b5652ec3c94c27856a55fa612cc250ada15ac6138a7b0701309e2b5855f064a0ad43b68c2a984b08946128ce31d4530962d785b1184a16bc2d88e91184e0e6466c4e918b5e16c41c5838d18653a3e2d785b11d1334fc72dcc450732356a72ac5910e724b22727c0571509392e0308e3f8c720942717c7f910360b4a676c0a50511338e2d785b10769333e2108648999b047c08c4cc981660472167c5ad0b62017408e4003853a0b3c74c8e430612000c664829d059e3a64721830900060b441dc85ab0b62080c7344ccb8cc60a22664c11f05a532de08f80e88beb08047344003840e0a7440e88190ff64444110821d043e000c01680370bea17242fe86070c0632dc15b82891d1e3954748847f09da52a265bccb71d7d331e02d8a8494f716bc2d88a7b076d33163d9889899730e546a64c25998630941c98cce996f38fc72d8ec51d7a13b4aab4c2d80b6090a615c5af0b561e4a547d57b193d2a16314824294f72a141da48f38b6252b208ac0a902290b3e1678e7a91a7016c31382428b4316b42d784f38ce2560a233c5af195d117605990a6859f0b3c1598e42859f390c74c8e69044a16b416788f308ba16842338a7b09e61c344698a85150e038c09f8cc51c9a12d46634a858ada15ac6644a7b88ce51fc2d044678b5a) (q (ReplayFast.packedGroup 6 0x22648dc96be81f35b3c5e780c50e021ba493487112d922f6a062c587018a36cc38080f90b0e03140b686e32db235dc3c3817d16d205947c4416d8b1a304c5fd8bcb0a7a22043c38c16818b161c07c8e291c3629145218db1182a14f4712858f035e1c341c993f92cfa0eec8e086dd0dce063c0c8884f10a2214c39e91cb0fc222543ba81cd039e1cb4311816d0189161e07c870102fa14cc6d386e11f12161c3ec91a902ce2cc43c38b348b0f369c2c3853324422eaa6d3c53324fa5b446d38b33031247b2062c0c5263d5b3e69490d58a661ba486a527d97fe2f3c60c927d0e1a5b3ab6fc18902ca06bc2c796dda3ee54e2b6dc3d708755b4e5d5816716254886910888115ba1e1c57056d18a66488437490d515bd03e607c96d12da636ce6d796d90f0e36cab6cc70d07265b5639991c0ada703e438090b38dc63f6207cd6d11c5236c460a858f01f238963c38e2a81f306bc5218a450e1a0e4c9fc95dd0776470436e86e7031e064442788510e7a472c85995cf0fc21dd471281cd0d5203e40b6931eada35b44b698d270f0e5b52b6bc3931a555b563708bab235234aab69d6d10a661f645dd85870a6622043ec8787177d5b46b658d290a66435460c93f92d9f1e1c60e50d5835e4352b66c7012d1e0ee42d987930e360eac7f493f7096a1ae46b756cb8dd234a2b64c3b90b661e4c38d83ab1fd24fdc25a86b91ae55b1e6f796c587160eeab61c2cd077d4c9e25a9326ad831afc9fb56bf9fd2118c3ac546b8a7251aab5ec6b92d6913761ec85330b0e1372b5dc8e110ae0eeab53c6b91ae152f6b5394bd1b695ae638e930281d70acc07556b7859a32aab5ac71b07564fda1fac61507e95ace3709254ad634fdc8c18380ad5f03cc0a256ad871e064cb3053f987261c34aee83bb09fa4fe442956ab8b1a5312b54c64728155a9e18494bd0dd238a2b52c6f70de217cab51c1bb07165a8427e9194ad430e2c0dd83bb232a5a5c429540b8a66502a859c70d2396573c8598774ad0b444cb4283f8ad3f0e4c593569d896e42f2b4dd0d70af55a661c99334ad2f22549ca56958dc24bba434c86908e559deb3b8472ad2703cc05e807102895a4619d852aad1f1b8c3708d24a2cf150c8b3568d8a8e101c21c568b844a0d82b44c231057945361e9914cad0f0b2c68456858c2a0af2b41c70d24755a061eb956aacff150ca1a9636acfb1c34aee5239a4722a82a1cc4070a8e50e4af0567b90a60efa9bfc5410e1a0e4c9bf5499a932235a859c0f30d4a42cab3cc7b30fd959de1eb96758dae3feab39c6570d8959c60b58f9cabf71634afd566b912a486c41b959f261254e48c28331066a1b1c0a7966aacdf228402b8800acdb0894a5d566b85d2443c45056698e164c7ab33c3931afd091e1238026accb200c41182e89c670e0c7198380acc70e3c69c56618b1a579234ec6f50d3a1db2ae9c11b2396574a0d2c7110a82213c4298833112a486c1989309061e0692123d0ff048e02140858e17881e01ba1ccc3991bc60e4c6fa439987160e6470b565f8bbe17bc37f565d9aae596e1c58d48acb3005c123819d220e0d3ab2bc07d035159560239606a80b175ca024e1596d637cc8c98e14aca717742f686feaca317942f6871f2b854ee629993b8ac9f02a4b25564d85660e0ab25c05d022559268e58774a7a7013c9e95647864659160258238a6ff1ca446a811b23964dfc974564380965832b20c5d90bb61d4ab1fc155060958f636486ff0bae1c7ab1dc6d10e3d58e6126824f00d64602b1bc54322ce4cb4ab55635a1fe14aab19c0b9053558c62059148ac5f083c10982baac5b472c971562b844a0b12b14c15506fd496e299925aac4f185c11c56258cd60a6ab11c6cb0ea558862ec85e70dfd587e02e8090a5df1ccc97754178bb2179c37e43498312505a1a3c349068e14aa977d2ef26695876288857aac371b34af756198c26185427b56178a2a1dfab0ac40b087d584e37195f4ac2301c40a5560f896a11b2b06c617047503ae05680eaac170a341c056098cf20b02b03c61b047158166bf83991a91523e386948e990f4bc4643472f8c261bf2315c331066a0ba4315872ea11b1fbc84656038e1a4a02b00c5ad080e452292ac6470b0e0f6492a55ffa49a4cd2afec6e30e1a466a24cc4ff093157ee39c94c4abf308bc16255f78d02033423855f58a7216e444d889524364e5aaf9c4072ad957c620395b4abdf186c37f55ed83125682a81c5d92a0557ae37484e0abd3186c3b655e7a55a4874a87528183124a02af2c3bb232a21442ad9499a372497a910d4990a164882af1c00b001a044aaf0c547237546f61c991bd2bab046c8e595d4abbf0b2c1e055dd872646542ad91c0abb706ec1c587f2a7df15349f755d9860a0d3a910c5872441575e38e840d21c157561c995d3a5c6156c97455d1871a4644acc50a58716062471e90a52309573e08d91cb03ba156c97155cd8a821cb2ae5c8e90ead57263268653241d571e388870d1b915716ae286e30dc2367aae2cda30dd23842ae1c3d309a614aa5fcd5bf096a2fe2ae0c0d901be009aadfc4b3097e303292ac53324a956f62ec85e10cb156ee81e904709b63e3aadcc40b00dd56de1c9838d18a956d621f84392b67183c89555b180ba00f404a52538a66494a4afc95f12c6009a4a7c951129e009a397c79f0ba9) (ReplayFast.packedGroup 6 0x73c90081d8818b03ec1dc80c50f251bae16683c0818b03ec87b88b301f6031498390f716b61c8c59381890dd635ea459c8b3237a38ac86a8c1c91672d9c86a8ade8e470e4ca4740c5818a03ecb6c8d6c8e4314642bd46dd87c615148a680870871190e2c491e683af038c0a640fb81f634a40eb919301f62c4a0ebc1d701f6346a226c5952b524caa1edc38b1a35075e0eb80fb0899075e3c383db07561c6c9fb86c11fba075c3808fdf0e4652f42c3c3bb23a2290a0ebc3ab07b61e1c38d93f71fb6031407d8d210d72349c6918539148612e444d8d1f2436075a226cd19232e2eaa1edc0fb018a0e1c1c7878707b6346436b874d0e364fdc9eb8d27135226b4b478d210d4a1ae435f91e10a72290c90285991a460fb444b8d1f0906100443a84b90886125a1edc38f01f634643c3838701f6031438d93f71a4e348435286b90a72290c6918897113621d490d842307b6347a211d5910aae468a1edc53903ae1c047ec41d7aa2a05749568b1282d30fb47fd40fb8f0e0f6c07d816903ae4a345f3919315bd075e1dc8e1482d30f6c07d8e1a82c3108c44d40fb87b61e1c06280fb02c205a4712928d28d62f6a0b4cdd7232e30620b0c6e90dae0eac38d93f70d4a1ae436081611afa075c946816883af14f42d48d73080212e473795511fc6225c39088751116075c24e444b815205320b0cd611ad648146bc40fb87b61e1c45980fb0a7a112c6eb8e2502c1112e1c796bb25f105a67ed84b9181d03ee3c388b307b603ec6be41618776214c36e90c281f71c6c1d593f70d821ae4352853d082a27a44f28d73080212e4aa88fe3112e226c322864310ea225490d8b250b0e127439492ad02c205a4225844d01f659a24e7c54f0b7122ce1ed8787018a35846be8d6b116635e486a8bbc916754540ae946917790f6e3c386e303225a8c1c783db139e22cc29e83872cb6468c52185570e62225c3bf88750d4a1ae4ac88d44939b1c042ba856527fa0fb44e649cf8e121c6c6df85392336290a459c3db018a1e1c37196a303220ee4b2e85392346290c39b87351132226c45191b9112a215c4db89bb11652736309848287b71e1c371819107b614f44e689cf0e121ca446f91fd1486598a7f5c5910399290e2c185b8939f14f41c7838727ee598c35286b90b06468c69a85b90aae100425c954a939b1e1c0c883870e364fdc35286b9148614f43718583234616e42ab889710ea564458f87d9176d27262c18f88938f271c4e48d5f0a72160c8d185b90e6e1cd444c889b114646e444a885711650f6e1dc835d018a1e1c37196a303220e1c1c789cd07721c6c9fb86bf0d82273c1ed90b30e02528c7e48fed1fd60d8c2fb8257225a160c8d185b90ab61cdc39a88971136046c44a816d0e52076438780f302561924a858909120e4d52896cd77088e2c8a859c6e32a2a0574521858328d257d456643db9fd23f0c7f28fe30e020d8c2fb84d907c6095c7f0843b07b609e44308fa90ffa00ec1569084939f2c6c3ec8bb2939b350c699871b27ee273c4e68d690d4a1ae429c8583234635942dc85570e6e1cd444b88991136228c43a91b9112a215cac888b38eb21c9c39483c10bee1c3c432888f116622e42fb8649058e1a127c4c539291938a644a87269c4b0e3c69d46e7a53a2382223c16b2651064637183bb10a622540b695e50a9e46520b6c4fd27290316062816d1a521e1c0b6858d0dce2f3429c85b9112e226408d883d237206440dd838b0e72563c8db93c923ce57ec1b4836b088e11240c786d905ce2f0e8968288832305b4373819117851b9e2c685a9035e399471287391c5214e42dc889711321f848dc86e7039d38a63c3816d1a4d38960c8816d1a351b9e2c6855d08c21d720b6c16d018b03141dc90f70f2505b60c8878702da1b9c60c85390b0216e445188572d8a2f9a373c6e32d462eba0b6c7870322163c373816d251a386e1c58d4a9ba713c48b7920682db465c0d78df31bae0e2cb5183bb02da3f32373c7870322163c0d786e30dce596c29c85b911321f848dc81cf0eb211a47e84b3184ce3f4a066c681019a4fbcb5541919ba6031487b8b310322163470d8bcd0a7216e444b91cb2d322f4270dcdd3018a43dc59881910b1a06bc70d91d91a55386eb6c8db69ba72cc45d58b31032216340d791970f0e349c29c85b9112e226408d88750fc2073c05e80cb152e34641d5871b27ee1a9435c814901e6076428493cb1a4536ce93181ce9b4f07640e7969323092cc659883b91b4e36c62d987929b4f06443738b31018a43dcb334b3183221b8c2c68b310a7216e48d186e7112e226444d855b070e046c43a87e1237222543ac87290e12142c28393f703b21a9435c80f31b4e4f2c5db4da7839e02f40658469029248e25e5c0f7088a501c0e74b3183221e1c5214a4597160b3453546e78dc6598437383ba94872eec59187d9835e06242a092828dcf214c36ec4fd2d2d06466948191177a51a40b28b248b0f1c6c9fb8d610d4a1ae4ac88d728323031487b8d7c81f34ac41e040c5818a03e438090b31a49031606280f91bde36c41c581bb182a163c8cb96c72d463f346e9816d90a20cdc3f0928f1f9503e638080f90dc23f6207cc0c51a5214cc37496a121aa2f9a062c0c501f205b4b668d252d5a34da0b6cd7901f3031438080f90dc24d142c085390b72))) (q (ReplayFast.packedGroup 6 0x4814a72c15d29c95b462288296ad37113c9f954038b5a556c91753c7aab25a6a985c44f2ab616b42039379245e1a441f290aaa45f17cc86b922e83b307649e3854f10ea225c98540738fe2046c43b889700e5227620684ae884f2274213524385ee056a813c59d2485058625c81612aa93c5678a901104b6409a395c5852805138639584e0ad9f103429550cfa19e423a8f0d1cf23c15b360b384e0ad47059c9f650c78022008c0bc4da7a18e1e346d35271a8f242326d3d27116325a8c9388da71aad1a3605780ee8cab023c0eb464f8b3a023c90283e30dde10ec327868d0ca95b2690384f70a8a444ab63c3ef09ed5b162bf816b0dd257d2b5fc61522555a8e9388bb0ac234704943d611077549c6863878d24e1087e301821ea4e349c4b5196bf2cce2c8c0d79286ad7f2324451885707765a7c6d3c8c91136486c44c87e1112e046c2c281af0312369ab3ec59d2cf95abe3948ceb91aa33ac46f56ada8fe2b42b51d271218e5a8c3c68bbaad472efc70d8acca7874f0c45c511d85a6447411f56a1909a202ab4bc4f1265a481a9ffd3ff10a9500638692d50e5a1534a0052d58e1a4b52b49c04b046559f634a90acacc314e4b3056698e1214aab31c193071e077a954d2a9240d5986427885519d7472c8fe8ceaacbb0854108834eacb70eec38691c12c2321443f092a49de30e2c0dd8ef12d8957ee1c78d2cabcf1b5c8b355e586a6074aaeec7812ccd575637793d6ab5b097c72755a9842a084c1bd52718f02431a872c6f924e12276872889caa971a64162553fa7a2450aa53c70d28154b3e38892cea91b185430991fea8831b8c97c50c7a18e5102a35c04502f5431e06290c71ab151a644f93f9a3ea4ab2931c59124c54f8ea8a83272409431e9fc81af031203149f190f71aaa431c98c80bd28b301c40a653e3818a4f8c6ab52638d02241c931875ca7c74f8c0628d58a7c74fe429c8a4311321f840d7889b2436225c08d858327c551060628b18a80f1b5c27a53e3a4064f8a9f7c71b07564fba9fcc0c517614fbe8f093f6a7c706bc0c481a903b201c4b5753e1872a1fd29eed44128e14e8e9d188dea79723e444a8724a74747f470a53958d4a4dba9aac3ef09094d1637092f6a51f0f8c242527d8de64e023fac5830fe9496e2c195e6a473017401352218a7a56b2900c53d27b944c6299912d8dc24be207dc3bd2562073a062c0c501f51fae0c48193167d03163f5835301893fae06583d911d5108e0d788ea81f7108c07d8d3b0e1a064caee4ceba94e4b8a3f5cfeb084603ec59281890a824dfc3f595d50dae1f4c956815d173648f48b38cea9fd7108c3b78fdf87721e4a536d3e10909277e07d8b248847108c07d89c78f0e3602483c58f019e073a211c0fb084635f2391c0fb1af9108e39184231192225c08d909101f634ea391c0fb0846360407d8b250e36232444d921b112e046c0d780fb03124abc8db81d9230a0e1c07980710e464fdc35c814b1ae603dc553472381f6352a211c0fb1779063e37091e681f73fac07d818f035e465c2118b3d0312598c8ca4423831e03ec21191971629108e2c881af0a72290c44c87e1039e228c42b889b2436225c08d919703120f048c28a6d00e21c8c54c418f9fd62eec56680fb018a0c2429c8a431136225c08d8833175a14e40c4921b03524ab42d48711071e4c4489640fb831e03ec7ef89070a820624521889b243606a403892ad02ba225c43a811b018a0bac7f583b90f261d341d5871b0efe1b0435c86a5128225145db89df176a48045dc86e1268a108cb6d89c693bf12d4a7493c701e6052c53549079fd62eea07dc18f232615040c481af0b2203ec4838a43112e226444d88a302361f8490d885703b2073c0d483c1024601c43918a9a920f3fac1dc8189035e59748ca42e381e6584207dc189035e46541c3854101f6057c0b1815d248216448c9832d1fd6031418482eb13be290c44b88991136228c08d87e12436215c0ec81cf03520f04079809f024602f402a81491212241c3d0882905c63f2a4efc2eb07721e4c3a6871b0efe277c6bb89e30d7e1b0489892018b3245bc8f091ed8df647661f684f6a2df1bcc36a51319ad20bac1bd8fd11f7e3f547e9835308d232ac79482672a463e920c7d131065a3fac062830922de2b7456985391486228c42b88992372225c41e811b0b0606ec0c7516fa2de14e458b919b871655228b7cfeb164544c67f583b90f261d341d5871b0efe1a9435c86bf22de2b342c48533035e2c8c521934511320f5c3f081cf017a121c898516f9fd62b340d78591164614e45219469112e22640ae88750fc2073c05e913116422c7c2cc951509122c6c2219590a2632c7458f84b51fa144b6a19953e978717f4111465f8a6651620eec82505cd063e1c5873923ce563c8db836b03ba0ef41b4875d0db2197c0c780a505ce0a8c5e150d585d2172c1114febadb23faa861c2cb077942ce95083c09fdb03240e74feb8f0e43dc5938bbf031249046bd4fdfa3262eba7edc067022539be1a982509c5750d4074405187d645c4a1a871900a1389625993e282e305c489882e69b7f11149d1846e81f74ab48fa8dbe818b031407d8d289c3714e41c9870d03125754a5489cf912e273c8504e158a72290a07dd6d901f536fe0d78fea9167162492d40fb81f603146954723835e) (q (ReplayFast.packedGroup 6 0x85c1348f148eeb1c343ba57b18c8e1c3431257af805e3cbabd6c59907c6120abd5c5890dc2494296dd2db0b715ea637493b8af4f440433580f10531474e8e984eeae3b05748b3571b842a084c1c256e789aa0c12b65c0b5022d57ee79381211dbd218eafd8c410712310a040c8630f620202affcfa31f6e0a947935253a4a62a8aa5cd68f2d9635e2a4acd3f188a0e5469752538dc25252926c70d24a52a4e5498b049a0b0e4c0d787332382142c8ca4a939a0a2e7c3c38d0915264dd4aff4a9399ea4934a5c8c3503f633ec5498cf7242e57fe3c68d06952752e461a924d03f633ec5cf925719f21c340fc8a932856341c93f87330b22340c1a995fe9da3032c03c84c11da157fe64c96e700ee0f0442888532372486c97291a0a9731e1c68491bd2e3952de29f949aa49b493446e87910f0e145c2a1878d19f634246818d07018a1c3461a865f2e3657fa926c787249a34227fbcff7297252dc8144ff79ff2401c1518ff6af4b0434aa647db8dc24c6c3ed88b2af47427c6be560b804e450cb0557a18d664fca9bec1fb26f948d629d9234a13b1ce484e53598a724d629a7d34f0be544fe1a9913eaf3f01b4128579d8b0614ec9ff9232a3f714e48fd579b8e1a47028e8c53b23a20eeabccc7a110295e5e34885f282c314dc2008160ac6f164c8b89636af2b03740728026af2712d4236972f112d44feb95871b2af20d3a410d13f116d174e2e485d31042088abc8d61909ee481c23f8545276d5e3e3199126a61b134c26a856f0ae24c32bc6c60f07f533b63308cecaf17118c20e83dcaf13124c26357838a2e0d0cbc157879f9a0d9c7dc50d590221fec41290d4af0b1a642435783a28a094c035852aa207440c1114aa18256124c5505331a6620edabc0cdfd0976382abbfc015001a0252bbec2b51c75415e7d28fbf04b23ec27fecf931f16402c1878ffc9f27415c7c9830d1f39415e188830b20ad5dee0928f26aef300540068090aeef10d404c57758d8e0b9abb9c0a522da03fc3e188148513202c40b8243000a0a22bb8c9f52aba10e2bb7c19b2e5615e40fa576d8c1e196291fc53f247d5dae02e950caed306f40f6538782d64e1c9d74dbf8b1e459c7fd815d07ae36fc0e442ff866e0bfabb3c017003a045abb2c2bb2c4a0b12601c57f0b02161460157638e22532abb0c2bd0eda42b43a2829a8c4b14e4312575f8dc62722baec53926855d6e0fc90e282735cc46c98138a34346848b3575999560b1c6825757ac4e0b041195755a182227aba9c0412ea3184411c48318b1a032c4189470ac8b0ca4b224ccf8bee189c667574f81660a6aba6d27922cd5d2e02e80931e5b003408b42b185623cb2ba4c07b2e8f1304783574583821d34906936507010b5e16b954f033207d2028c54500a1576e6828cf72bb630d2ba1c67305315d0667391cd2b311fc62c487f0ae7f1b849bf573d8b221f848dc889f23ce5cee0ae95e6ae7319ac3338380ae6f12a4256840f0225551687d801504a13eb619296069f4f0184137809685630ac4aa282ab1e950ac615882ad1e753cb68038f2d2a893e0e7d68f8309b63e9aa06d18128195cd63898334ae6719cc14a57318b02130c2dd572f8b4a16049f5572d82a605e25e4cbc906b913fe1f38483090a1b0c01e843a892b13fc24a87b2ae571c6c3bf572985ee0ce4013822705014b4629d92d0ab4b0434ad281f90ac6159c25597278a4e07b2b92c60b0cb149163ba9245093d5c8e44b91cb2b32226c386818d072259aab90c36f214d5c7e15a960ca49b33fc3c6924d21ee340a926d24d2e3b1e4467d524d9a0e1b8429980c52b5e30d467c91c5249a33dab8dc387071a425c67c57198cd64592a65c53929955c560b391f2abb751fcb8a52c3871606ec29c90a525d2576c08d813325855c5e9e491df1c295c563c48d08ae27161446d57118f1e341ab19c5850b71573e37091a2a49b4be4926959c8fe3059c85144f98726573a039c7f100e621dc27c849c98a7314c1ae55a583f2569222cc57708b14f5e38b93d6a92f14c4a4b55b1827a56c2267c6752c65008e01184cea72f15049cb551b832a546a0d1c53503455c1e228867683b706ec8e5811b0e7e076ab6dc44f0e8e4e6c34a97072db61db430c9402ae13064cb844fdb81663f6ab87c4c52aa15c3636184868e0b186c3824f2d855e3cb28ecd4af23b208eab85c3d507a2122a7b8c7330eb9125e35284969e3b3c740968f708a9f1f4c90d811b1136543c2a792e8a95314ec0c4839b0e2650f4a54854f21415c2638990a0a4b714ec92d57078ea21acc39041df8312077aaf5c53b14851c862d6844f0e424caaae9c5392bd547468e885bc99d714e467549cfa952062429c870d2ba6273ab82c6350e3d5bfe32896fe81d7011c07557038a2e0d3ab80c58324c15bfe32585f2adfb03ccab056fb8d321224228963305815be63eb8d40a86f134ca1b55db8312576ab7bc6b92dc55bd634c8488ac93592444b56f3897a37e2b78d07d206e0a8c823470389aa1c0ab77c0f3028d5bb6350876cabd715fcaf556eb890e122427693baadd30624a9c50bfa17e1d72afdc38b2bf55b9e16582cd19315b9632b8436adc7113c25653c789a216b4227955b278d49b62d6926ca79b12f407b88750236156c2ab93ccadc30fbc27856db8b5a113caad90ab0d221a2491756d9aa2a) (ReplayFast.packedGroup 6 0x60a4384871b2126501c524491b927216bc38d95c3305206148db891a92f71f94438878710e21c6c0da893512f6151452091eb308925eec14919312f525961e8801307a6006c2a396e5308521c61e8801307a6006c4b285472dca21c4c214965a4ae293a438c3d107a6151c3c6843910e201c492b92d9214a29244c185932eb51f961e8801307a6006c4b289190a8e5b9421c8091232624ecbad85950f0e1f944ad5377a54248cc0ae8853287e13d28f3c3d107a64b9c0b392d90fc65224038939291d323a432f47738b22227c3f488f123cd14de43690bc89bf27144e985370ee6137c4a247e592d61f943c689668fcb566447b91b907a2004c0128021003656bc2c6918f2cea257a26fc7e50f0e137c9bb4871926e164443853778bda0d942f4878d0ea616ac1e895850b2a3fd4bf386c303f214fe7e78fd308363f4226fc7e50f0e4ddc29f84df24ae464c87b81f913054dde3c3878d0b1e21c61e88939126e0e343869377236259d449944dfa4ae29242c783d909bd1f963c38a370fca495c51f47e5946e242c2c781b507a24aec3ef87e5239621c4acc93612af655ac0ae89392b0f01e49795585a4ae35b251bc3d100260f5401098368ee714dc4e292570f0e28da29bc9cb138a274c4f18537308e25140da877313de14dcb07889710ea561c0798e250d4a6124bb795850a6e5522c24c9730a6e466a3b9d60f112e472c39f838d0ee61404bc9584793a6611c4f153e7a7ce1a12c23c4b9308e27442f485ed0bca1774a1789e6b08f1ce42c1953b11321f848dc875d0cf225141e89471017a121c4e8578581c65e12c22c7811499610e0488438b0831a64bd6583f83f21e3487b8a2924fe28923edc1670fb560f60fc90f6b07755aca588ffab07316cc100576f875e5dbac1bc595090660dc24256e587a20f4c2a396e4b06f1a64073494981922522488c4b912211ed639c859128e2227c3ae8031014203543da8520b06b1cfc39c8a50b0671f944389360b06347f43f392e7211e2592950c54124664a84a4d582f835e47dc956582d8e8e50dac15c2010189190e32f86e111ae46e432154378b620704a1b57bf8a725efaba9c27d2ea560a62d8819b2b8515ae2b8856b0a55609e070808d811a05329d2c1ad27494fe69fc81c8a28f1a4c8a35825909a205a07fc65d01fd452e2fc841f22954fc6277816527e1608e0f4964ab04309e47d64ec782463b1aa90c0a92a425432c0fcbb3176a0f645dc4f2d80163cb2c0ec87108dd23ae0b388eab037606c57c80791945606e03b807b163548760c69539243a10129bbd3350dc24ddac0cc73f25c6473420252358e2648d45665333948613ec99958178f1e3602c0ac7911a4d604e29e92ecb023082431488aeb01f3bb412f8ff0b01b20dcb9a580b8082025ac04c4ef160920ee1cb871310764b32c03c73f2f3549162009244abef57dc4295805887e10ec1f3914cb00705942c597a8acb70594b2d57c58de25f12c00c15d2dd15ffe2bb8482907720ec84a531d831a1c44acf931d26b542560c69094a183032cb9890c1039149c60c49270aa875d149b646db8dca1b6caa145558aaa1432bfec719295d50362d98a92a25344a4a0657fb89ae53cabc6c0e12f19217642e8384a8c31674a3057f98aca19da9cfc03f273d5fde0549082afeb0634bf9d2e723eb47d491e57f18e2a0c02bf7c7e125755fb619f8ec2ae2b06bc29a9714afd714eca3152ab8a76063495553c78b324f1abf4c24f1d2209342f2800b08815f9e0108025038e50da585c0cb16163b1abf2c5e30cb15f8e0b595d2afc301dc9794bcb8b1e2f2a8f2c38923c94a0e0d7818925055f7e0d791f2afbb4874a4d57dbae6e0462becc4ab0d7545860249160afaf075407e57d58c1e4eda87ac62721e95f4e89188a0a1eb1924abe90f481ff18a424980ff0d5e21343e2408180aa00bc300841d2f1604a4040489191221ababe8cfb905463efa8a5c03922955f3e2cc8e60af9b024cbe5c01501cd3a060a78e80af930cb41b057c781da3c96be38fbe9e475f24792829f1e455f2615582a11f415f1e79482a11f713ef62f386a281db0a740764fb79f7a0abc1548fb69f7b3ef41508fc6abef1c440d2966aa93f02f416240f981f207220d2c18d034951e60fc91c4a8930634a3c54158c120f7ca0a822080eb01d4a244e61809e398247dd3bf0af24e9a43bd3370a55155e22295f68a9714e425c854b2ac221d443b889711f616dc2a692e28a9714e438685570a96527a97dc6e10e1a4beabe2c7432701507ea0f8404a98b1644a6252bd82ce4af2be1c2011b4d5f061c992aeac93592427757bf8dc24d02b3bc7e50fd221c4478875d0eb2155cb3b56ab920e156cb5556138b220594b0956cd8b165b32bdec1652f7a07243f187e1243621440d0813307815ef6098812f07824a840d057b391ae237c47087e122f2215c0b281c92f660682bddc17700a15ee601e80932f6f0054074569d8b16059c0e547dd897610043ee81a0a6c3163c065969ca5cb4b949b057b58b3615ea99ec53d0dc24cf25e5c1af019612dc5e557b3825a0f02b3dd21b2cf51f263e488548dbb5ecc2bb85672a2a4a3c0a9972d01b61b7493c57b38aee159c1f380e109094eb62ce86a12759591630d96449fe707043a683ad070122de891911121ea173c45b4f15af663fcc1318f14af67))))) (q (q (q (ReplayFast.packedGroup 6 0xe8c23681f709e212f42de88971136486c08b927726da21c4497818512021e3c3c4891a9203100429c85a50e1a222c26589da897b12f4488487189e211b40fb8a3f1206258a278c46d03ee008400d89c9141211b40fb83a307a2008400d811726da145c4ad887123fe0c9c278487187a2009492e915b063613d22bfd1ff065213c22abc17909ed11b61d18021003653fc08b91c50aae314c238801b00260d5c04b85dd0bca19642ab878f238a0954913818507a21e242369785046e22ac49e898f28b62472236c5390b66274c518887108da1c3444d88950e5a261c32389ca8aaf489c28b91c507460f440128a091342256a238c9d319760e8c23886d70afe07dc9138517121a155c480490d874607dca7f92270a2e2434320853907a20f4c21c813d0f1e1e24b86891b0e1a1cb446f91fd2c1e28ec3708a3c921b0f441e98436920328242a2895a8aff15fc23886d7197614e44e983d100260094010801b148224042a2920509ea47fc0ae857d122616dc44d8895243624345178a49129d243629c949b1219244e25e84b51225240623889d3120212f425a8aa3122650bc3708914920311c400980250042006c480895f0dc21e3c4b34901997629042bf847109de226c90d890115464f04486490189de226c90d858514821e3c4808a112602362c4c749018dc24f0450a457f88e224042bf89330dc228ca2bfc6d707a2151490284f51232262c4984471997615fc504854512b6249c2a283a307a2009423891c51343155c19384f122b649722abc3d109ea47fc18d925c88e328242a283a30a72274c1e88013004a008400d81f7148242cc193951509e203a42be925d0b720c8444c889b10da2254984894f142a243450784bd088a032c2ab8471134219e416250b38a8a14e41e88013004a008400d920509ea47fc0ae857d0b72226c44a9309129e2434524d0c1141d256e1e88013004a05e4b2984f48aff32ec4e989270afe07dc4818a4112c525460b295f4920714e44a6908f1136290444a930912a115fe29c91c512c615fc4a6895b12a2240c38884bd1f11258e508919912c5256e9138517074653fc8e2853907a20f4c2bf894d12a21c447c484b5087210dc4ad813d2e1928fe48c858513a607dc48084bd148224a43888f8894671e3c49b494d82ce4d0224ec973197616cc24e894d0f2628262cd982c929b12746d889c507aa134cac5849d13a628244e8870d00260094010801b146626d451f894d12bd28fea15892713b6600c4d64a3393a614e4b0788a310ae4a6a504c3d509a6562c29c8a49147e25acb0788991136433490d929f141250ac50b93c112712536a1592691299255e4ab8a0d949229444b594471271255e2f485ed0bca17744f389c5242e26d22f8c20529fd12763a694370afa14e41e885b9112e226c43a8895243612742f88957141a2544517891892af1d34a1b857d0a7216e444b88750be2127444d88950f02004c01280210036259c4a8913112bd17c63c0874d286e16cc2d8819b0e36570c50685f10b3d12763a694370afa14e42dc889710ea1e042d985b112ae066c93b93a70e3617c407986a52b86167c2a2849c92af249c4ab874d286e15f429c85b91136486c44a889710ea0f444ed8a0d136a28be984911b293528363a694370b320eb40e085150a2e151490681f50d4a03cc24e49578e9a50dc2be85390b72226c90d8899219a1e042d984d90b3e17c44ab93c124b228522f8c3d10be2008400d927721fa5e1408b49578e9a50dc2be85390b72226c44a8781126e44b4494492f9466255c50693c1125d12764e98a3129d212742008a2ea14b1c3493288ca91d31b8438688e9119528e62d583d509a6165c51c4ea5a166526a65dc4df1379291e90f889883b3136c7cd4073831203dc25e807303b12906010801b1393045c93b498b82ba43024c1c585250925ee0ae86d70ee524d62f485ed0bca17744f344df926a278c26f89d3128a1e3c4c189370b0a06d429c83d1268a4bdc70a89330dae22643f0897b039a24c40ae952e930713bc44c85851392262c25a898293931f840da83d107aa073c05e8487090a19e42cc91b90fc206d40e6816729aa291a4c5c58511321f8493983d1147a4bdc9a2889f0dae28ec0ae84f50a8a28bc3eb80091315260e44b81b51d525cbc3c4983492f746e43f08585036a1ce4a3897930eba11ac75249358f22137a48dca490dc22942438ca51142e293c51f8a490e2212d437089c88fcb09ecb23446d88da32ec51d44df89be271448d90a50fca21c40da88c90b0a226445187e110ae0734919815d12f60f4427884f50b361b5c97b8a1490e3004c01280210036253c48c979d13061e044b347e58fca246c52089350f0e21c2520d0a507a221c489c8a410f0e4ddc5094a418f0e290289cc1b52fe647ac0c68a150f1a284a852c5470a8a25ec3f28a13126a5fd4520497b80260094010801b12f624644af894f2f3a15fc46d89670f0225aa4bdc8c91132228c3f08857246624a49738a10923725ec48d8545124e429446488990fc24b9c4ed50a58b66004c0128021003624644af857f306247ec477896b0f02063c4b3491b8b66246c48c89830e3660a4100893b2586369c48149838a720f441e9896b071a44e4a00491b87a206d44648585112e226444d91fb02361f8444a81cd02ba246c8f3919312e6) (q (ReplayFast.packedGroup 6 0x1e7c40388130a42332cab18eaf1d66173c35e824104c23ab21e1c3c31ccd0ec67418ea1054202841458ccb102220543cd87c32b5a38d4733804104f2292472383b10246016cbeb428b9d663a843be8902850b0a84050828b1cf20c9472b82851d690a2e15080a1061200cc145814f1cad174e31c95e5224d0a2e2e990d505150a16506879f10260a12528c04104f20242527c48927a5293689195ac94930504b0f4a4184f65d4251fc5190a1e10fa51ec4150fa128ee02196be947317f412e86270c9128d620a8098944f18b45134a33867e1e5a513c4d509a6182ca104a0980aa049c04149eb807a134c26b80a92471131e26884d728d50f76287961c86fb0f741be84c690f704a443d49e78b32122243dc46310f5278e3148cc713b75a8435749d1a0863cec1549028938b444cb2291fe937b3c5478349b58b5a1464251857a935b02cc0894973912a486c96b494589823c42485cdff07b2384247ec017003a044a1bac3752b0521ee508841d221221ecbc448e58e2e453a2f2cf232bfd17760e0941a8b6f16dc4f589c512c627bc1ea801307a612ac4e589e30bd217b42f285dd11fa279ca1789d10986242c493810d1c3625ca2dbc96313de272c4f189eb138a004c1e983d509521a9425580f30bd217b42f285dd144e279ca1789d10b0214e438685b7112e472c27c87752b321dc44b98391137a156c08689b5141250ac485894513b626b40b788e4944f258c4f789cb13c6004c1e983d509521a94511c5830a7252949b749eb80260f541e984ab13d604344b980f31396278c511892691fb272c4f1896313de004c1ea83d309521a9429c936f11fa47f4b19894493d7258c4f7801307a60f5425486a51396278c4858539144e130c4e8942f13d6290c518d1cd26dd289e4e589e312c627bc00983d307aa12a43528ce70f1e225c4f591cb26dd272e3c680130f0e27bc38683d307aa12a435285dd13d61ccc9b788f711f243348dc8895144e276c37085890eae19e47fa85330e4a27443208a252872272a513c0130f0e27bc1e983d509521a944f5936f11f2486c44a83d11ff655ac36b815d272e249a512c6e109b9288e29d8189268625121efc41f07bd288629497828a0b218ca4a44958a0a125250fc3ad2e890e9e0fb83a69063130c418494f8b3a253a50ec539280124e62c48938921f00ec487494d8a5e253250dc541293528660599822942f00eca0a4a158a6a4af2509c5432c6d2846300978a87c318241f04a0f854633b2506c30f1d01282e03897ae93a704f4b2749c98a6a5b324d0c4552f41263e13f9776931701047d3498784ea398a496c74f125903163aa80c488b315bc22c4967808260824b2c2b91d89258e80b801292bf449c2f091648c57142431549578e9a5ac2063c3cb018d25562cd96ea92a715048f9494fa85e5b6a270c53309c124f638695a6927314cca6d49378b32476249ac541247524ce2d98bf89263038caa5492f811e42e2496c7172ba924ae2cc928e9253164cb3f43e180760f8248ed455279104e626181389237032c2c687e123724aec0e4855b02ba468248cc03d27f5245659a816717a1244e3a793d6806f17f401b95090439244613d8fac921f1824a678220921b0f241b1404b80960c8c1194903878a0eca480c04907fa11fca4e94129117180c84248718b325b822dec5b10af614740f744f18426003401080b3088112f6acd84bc89bf180caba44bd83e206fc149449999061b8463f446da46214a4906434987460434a7f41fb896a111424c97928037038c34c97850d8a555c0a3401393a6004c0fd8945035e006c23688c9112e046c1a4449d858e4a4a1a4c1d53072369c062892d0692243a236c1fb0bd217b42f285dd13ce11b400d89c488db004c0fd8945003611b424e87871a0a283224ec013128a16440fd801b08da06bc1e8956b1ff6057436b81cd23521f8c44a921b272e1e1c49c446d83aa60ac513401b802607ec4a28791035e1e24236801b149a284c84f8a4e88db249c1a889350fb226b20fdc1fb0f1e27120fdc78d0f02278c00989ef1c36249a00dc9b528fe27ba009c4df002611b450d878d0026137c4a9892b143a006ca238a188037137c009846d14361e1c50f8953125615041e88ffb0dae4292009c49d12e6008400d8013238a13c493b40258dc25322009c1fb12e6004c3c38791125a2554ae3983e8027274c4b981c1097a145c01281fb11ba008400d89650026045c9be40138026006c049802101d224b45118955121e46cc51041fb92e612f428b8787038228e41e881fb2ad63fec193895a83f70ee44ab41e7aad60c9c7fd4025830a070451c81f903ce07ec012874d0b8250da012c025126e24a449c948b07225b52012c3d10b7a00945068a172ad63fec38894e4804b15041e88013004a008400d9217129e511c8529675142116f6009801b122a2854528839112ca024c71c8a3483f707ec0e08a3907a224b45148a0b12aa1c449208a252ad653947fd44bd92e6008400d84bd075a48c49b684f183f2045a25ec973038228e42d896510a5a151c2a184bd09e2489c84b8a29144a28b41c392fa89e307e40fd890f125a28a45058a251442255403c818d263112f64b985b12ca2150c1dc8973038228e44ab449d93c611b64b9849d09be11b44de44718e220634445446d88e214e44e980210036) (ReplayFast.packedGroup 6 0x1cc42b287e123720734252875a891706bc269428589160a143a68741189e352c0d7838b164a134e0b28952891b0ee41b1448b850a1d341dc874b0af2122c246819b075e07d426985b32e9e0814086813f0282004c48687410c0e1c6cb2e85cf04da0d3a303c2bb296a341a2e7c5850e921d043a685750aca42a4b1f8339001e173c30286ff0c0e085c11d88c9062e5bec44c96c90fc22d9c9398dee8c0f572414046058c2e4bf22e7c2c10912172c68388c12d9252e4b7845cd859a32b22e5c2bd1fee341a290c22905760af434f80e889a71d043c38d7c891b0a143a687410e6212341c385211a960b744208b25243620dca3184fb212912363a68749060212343a084d28a431d0469d44d3a3ca34ea246c7410e9a352a245c579277e0cbe1dc835c852320f442742858e822ef210ec2632081035626b96e681a3113c9c792fe80ff180c8818684806732bc1cd8c1e800f034403f8309000e00cc06a821d0ff2206c29082d2847f04c48b940fd86ca43a206ac0071cf101fe142800781aa03f40038e8b0a32146c03f8291053a08fc1d8429180fe03440038e8b19320ad475780071d16034403f8c99056a158406a80fd061215c418c83250eda395c75a8eb31d3a3ab4363814f041a19742ff84d10c460a44370898d115e20ac733977507925f22148c9970d0501fe197822b01a203f40038e8b0426134c26b82910166009c02e80bd0ade13442b08a4f00fd0a4619783b1044a08ac116856101aa03f40038e8b042615c426a84d309a2135c28c851b0a3a09e4192826d0eda18fc0378d070be6009c1488b9f1a062c143ed8cf887630abc757432f81aa03f40038e8b0a32146c197826d0c7d08fe30b832f046e216431f40d5817a158411f856f0762122c06884d1091a09f471d829d1d5e395c753846b01aa33840b38afc891b02f411f83b101a203f403f40d5972608945d2407f9d5e38d472b8eb31d4e0abc09680290c0211ac24688bd117e44243d687bb115a035406b800502ce01fa11fc0d1000e3a2c10980bd0ade135426985610cd60cbc15a977d0c9a5bfc88284851c6a3a9c755841d08ca336a068c0071d16095c068825f0b9a08fc15a85ca847f173406886c3047d173606882591cf2034410480fd017a395c7578eb306320c9432e862907623a7475a8ea70d8e17fc26d83cb111a218445645cba45a38d2068c0d11d05123632e846b0d090346068848d0c6639e41338eac891b034412b8c251cf2099471a40d181a20f0c71a8325000e3a2c068832f1cae095c1358031017a3abc75a8ead06325e3c1d88e9d1c8e3a9c106814f013e01541e584db0f2a216c45643b18ade13442b08a4e865f084c26a84d30cd6185c2f940d18c6603441358eac81a338d42eb8257000e3a2c0208237056a3abc0038e8b0082134c26b821300c2009c0598e470c663ab412b80071d16175c020823709a6135c1098061004e0a34461829d0c42395c07e85f7065a00c418484d106320c947598e9d1d6a1974106814f0d8e5dd4414882b0f7622bc06889bb124a4b644ec40fd9cae0cbc0038e8b017a03f49b286bf058908fe12c83b08447098446940fd865e00cc07e82231cf20a741848259043a1fe440d8e4702460b4a111c0fd065e00cc0038e8b017a0a743388213061213542698e791d060b1431c8a270be6173c75682230c2a0cac75a87fd1d4e0ce4430914b049e09cc71a40fd800e3a2c07e8e830c7243ec24680151cdd03f6197803301fa096473c40fd8612134473c8e4700b6048c04f82ab043a32643fb87fd1b16448c3df87bb19f608fc07e919701a10cbe0038e8b0ce2084c2e68319064a0cbc2e98e9d1d6a395c7568e83041a053c01882610c4e1814723809f00b630b440188230f3228344c283650b95181601882130ce2173475684d309a2135c059936508ba08bc1b28027141a014c02e88291c6a21843d7812d2296020c51e8ea68ba709b4bf6432f864a0c640038e8b042619c42e683090ae615c41bf845d0ba63a7475a8e571d5a3a84723832f1d05174e338821309aa134c31c85f30462251a197c14f065e0984469910f2ee9173626a84d30c5a18442f945cb844a251a145c1232ad10a161558e7884472f0c11186071d8100ce01980311ca5001e72b80070542028401882851d563abc098866108d203543de86c10f4e3ab42fb8684850b1afc003ce57000e0a84050830900623a7418c831d1d6639e475a8ccb0c0e23ca003ce57000e00cc15080a104160c240a782851996204440a87fb104a0874111825704ce09642e585cd05ce1e8419680531d0631e47564285800e0a142e9836706ca0a843028217050602f415d8c9906a60a2a302c2591d05174e14283671d42053c003803305420c2475987c32aee18143fe87af0f760a84050820b09a20cfcbf685d304e64c84718800b00a604b43d0808301aa0f2c20a845b07ee39223e1c2572fd9181609182a11c5e55da2e7c4d509a6508a1e1c26f184909060f48200800f0a8405082411cf20f0c3318ccb102220543dd82a10142082c18484d1064a09b472b8eb50062053c0038ea727a6116c06a852182623aaa003c6c7104a0f2c30287a11152188400343c3850a0d9c1368ea12fda3aca120c2411cf10ec61308e7e84830a141b383650542028418483251cae3a0c7508eb5029e0f0c1d8832d2eea))) (q (ReplayFast.packedGroup 6 0xf5470d4e9da05e0a7c81f4e979f4a3a4e7dc829f1f7d0f4e1e983d50952004a746c27b1d6d3a061798c529cff0bc489e4e6f8ce21aea731c7472e6533860568ce09ca712a4724d365233e12aa721d485046d38e632685f29c63404c14f90149c370f4c255801299d733aca124de3835e06248fa969c9b83007c84c4db3ac0a31326d0d0471e9e0a8481b4d9f9b3e098412f8ed29b3f3b241358f369b3b3b2c79982631e7d33b674c8e8d0542390a4e8c9d119da36441508f4a9b2340cc676c2af05463ce2673c01d001e03ba670c03d01dd336e6558caf15f2273c60f4ccb89a25ed2662c5ef0e2e009c17d86d49977178c38e95d8996333e467a8b9f160a0a145494c79821a12b262ed6d31a4930a605b81ec97f3113caad4bc38b3613da5d2d7fd23fd2e4e4e78ace82b3003c0ac915896f3528432c4b67803a003c0734b43807e05e2597c61b284d2bfe020823295fb05942a093f8949f04cc0938f1c947b175c9b34a27864a362250bc0791851283600e946e8963043c25849e78e8e265e2ce96ec932332d46198b030fb233ca48ecc9d193e0e5c65748098b3642b2019c03319392016184800901310b7e2ff880485bb0b7c60f429187120b7414883ba85bf0b7c64f47df8e224664acf815f26b601543ce87a10f3e202450688a106650b7e64e8997173216441ca82df21462bfa16fc99513221c442c8839503761ce40c9891d0db21b7c4f388d50fa61f7c473875d27921fb43f7883f106e42741b582df0cc22bfc9ad959f02c651c419a80a100ae27ee313931e93cf046c71e8afe932f5c5c64e498d8d325e14071893105821f4426789e6930b369c62247378e6e4f6c3ae49538ab6515a486c8992e6123ce2c896dc91871624399870d0dc24bd432f48c18dce1cb245fc297233e0a540e2857a916b49e4a8a48ad8b224cba454cffb2426459a2eec3ad0bb9223e0598116911b223409581331da9223676f81291eb9221e7e18ee3025a3caa430c1e9023921666b18393188d17f62fe82692109208e1318822908316742444823805259ba17ac2f50da9206e2cc926c902b450c87f924290270a8c0938a0f28e60b4a403c6fb240d200e2968dd329451ff60da85911b664c6a3fcc62710411f362a195288f875e1c7e547bfa7f6002ca8647bd80164e723a0c1652fc1063e3c4818e8d071a640718488894b05bc0b28b52892300349b54191a2520d3a0c7c49103221a0c0da8591031e1cc425287410f7e1ef40e64741894a12440c88683031e1d243a085650b224984ac988ef0fce49cc44f8b5302ba1e52252c78709491e2e8c0834e894b063c24881910d0606d459691eb1b3e27e44fd87770b221cc46d0878b113246e4252875d0a8a19e46ce87d71962572436247bf82ca49d45aa47bd8fd223c4930478b9c2a3682341c191092216440c7874d0e621a0c6c886e30eb623bc4769179110e225494f8de10f1649d46f1478b8e9a1d243a085650f2a05749cb8b428d071d3468d819109221a0c2c8874d0e621b8c3ad88ef11da45e444a878b02ca4e5a3c5c78b16911a0e39892748923124434147bb8a721b8c3d7d3a325f11e661aa8aca89232eac0c88491299a2eea341c74d175d12463c5818f176112360b58bf087c306ec9f041918e8206445de43db8c1e18348ff419187c20f6c24881910e821d342c2816509de432444c81890fc249cc63a43e18e820f843c58d7c87b7063c1ed818f03221244341878b09191a0e3a0874d0af21614a7b87e124e63794277889b24365fac6e083c9277d12463a08b24891b1d046be43e1831e0f6e3a08d58850b16143e64095801e0252124c53b071255220c8c7411a51063e3a08191031e34a2103c3892519063e19782070af2063c9df819b075e07d43a6819107721d2c3c382052e9e043409f85910e9a1cc43bb8249207e3a5c74990451a4e346c69188c9036a124466242498b22349c68d88c911321f848dc94710eba19e415782c119e9063e0c7820783222eaa0c7c249040e064414285912372063c1ed8ae718ba474cb9e8c5e87b716448dc818f077203148c982012e7a2cba142c191113223243c38d2684931d340c88d1a840f1d340c883db187d06463a083b9050a092439883bb10a246e492f858d0b221624371875910a622543bb81910e920d741b18257040e0ebc5b942078dc61c9c2fb906320c21bfcaf7865d0c4618647ff9059040e0f2c1f0885b10c2223c45a870b0c9214f491d4249850a15e41978249277e12343a680c516f25334341448d84920a1406282850b221d34246815d0af20cbc12493bf0e621e643d6c6e324be23bc4769179112a4e5a3cccaeb0dc61dca246c579065e09249df8f87091a05943a68ae507162c5a246c579065e09249df8285018a2dca124c387065e1c6c3cc819b2cba15e40fa848d04ae0a143a687490f5a58fc0be834f09b209cc124827504da1ddc3a6874b2e9e0ee43c38205027e258c36294b5241e184c30a86e3201641e483a8f0f20da108450b47ad870e0cbc38d87990336597424687490e8215943d68dd30a26258cae4877727561b14b0c920e8f5b0cbc3cc848d04ae0a143a087010eee066c1c3857903ea0ee43a5874d0f0e0814ba7811f027e1b8c83f90371e9e29dc823479987721e1c10047958a86374a341c7871709173e7f7905489a7019ca8f44a58b22) (q (ReplayFast.packedGroup 6 0x3146bc48ff964206dc6b388ff28561a543c084ef112e226444d91cb0fc234946bd81650e1a522495286411c8a1dc247fc9931642359c2ce86950f0242b436b84ef113622544cd88ff2f8235ea47fc8ff1921266e7098d552f82312a4c9c78f164206dc1a8895d9af21614692968f27e110666928c4b09de22643f081af11b235e20dbc41913362c844c98d471a6e06dc5dc41b981b64afa0dbcd7909de228c42b889b2436225444b91cb036e07040c6853b037225746aa81a9078235ec3a682d72b3e26e6038864104d632a44b0cebf050125761c383ad23a6384a0dcd59d1aa906de0c6853b061226e44ae8961182a2fc45c18a43071e153c44b92ad03521fd408d802b036e06e4b31817300aa4c4a4dcc4ef112e046c62590911aa9264e6a38d3717722c844c989b5874656a4277889b24362254acf935b1b1632a4955826b04c62a8c0fb97e91f5d264e59089930f1235ea1a4c1f70691267e1e48fbe8833359c3c7899b08322ee21dfc3910a760efa20cc99f083234da47fc70d2125106618484191bc227e447f49a58e76097cb328e4e8833167434a84192159267e59d8b4716a616742d986950f0242b4a518b690dae0e44675499b93362ee2482c3910a760eec48291be93372c8469b84ef1136486cbf58d249313264c4c48c6a932752a46254989a9264aba4a8c0c9039124fe6f78be5168e584c6ca48ff8f0237c21dfc8ff077e24162a693fe80eb4c7c03a818b230905c60a7817091ff46448e4489da6de4a7447f46058daa1812401c3a525691c661a5834d22511b56889857e8c0b1c644e296072d910d662ca926c84a301a428c857b136a5b2a123c20f0422544421d88ab120a26242628992803304341ea801903ee091c12886d510060d6444e924f0d7e181248fcf6906223d62302c10d028e0f54b719517095a546422a80df0c0a1a8c3b390f11ff918162ed86050c260cfc1818ffc913b177c10985eb134622740a182bb0d7e1d9cb7186a2913b0044a8881470d7a5b8cb2f869701dd0d6608683d5048e0944401801903ee569444e89fd123e050ca8886410d7a545c1ac8387143a281248fc213296a0aec4cf489d803207dc1ae8251021a0f5492782471006227419f86bf2a2d227636182809007083c6ec924f028d1b560bc8b43008a051a2e9c6b7113909461288018848f00641238250894b011cba8425183ee0d8a123c24704fe00640fb810d2b4a0944107821306b23fdc15e835d123e269449f9277137109460868147048e194c1ea825104e2385ca134251803207dc1288359821a1292128c251021a091c00c81f72b4a1b0425685630aea55fa128c10d028e00640fb835904a2129635c976f06b90d6614e8ff7233e460c2564251848e04341ea86d7028e190400c81f72b4a094406f86c12a31094667d8cf506b2345c5878ba704a2596a1accb0506b22ea42c2895086b32874128c391196249dc67b4247803207dc08683d52b4a094436286b90d6e1acc1ac84a514021b54a888147048e2f2406f9277052e3fdc67d8d0f1a222c1c5d092d11a1512961ac82510d8a1ae400c81f7021a0f5425285d30dab050c92782b1058a267a2e9c10d07aa00640fb82510d8a1ae425286b30d6e5694a8881470502091c005804904aa187c19c83450be61e4c3a186d4848f00640fb810d07aa091c1ae44a5821a5694107924f028e200c3c9435984a21b1435986b70d7200640fb810d07aa129462c899b041e0d6492781c1028e4f1c0238179004e174cb64499b821a0f5400c82510d8a1ae435b86b3094a31640fb899b028645444f94c5983ee0434ad28a011336050ca88926b0f25266e0a382b1058a266c92744a5821a0f5400c81f704a21b1435c86b7094a2804359835d24ee429cac08ff719612806086820f06b2186c92792770382435c0a3955f2c9a2cba252c10d07aa00640fb82510d8a1ae40be89a3249e051c4f98803094927ce7fe828106720d724d1c215041e3ff2401c359008e42b401385d38ac64f42252c0190d8a1ae40fb8f3686b30434107924f028e011ca8e82470765094600c810d07aa094436286b3094a083c1ac90a70582050c06f8e170ba654721acc01903ee043493b8358894b04341ea82c5057a56040a1821324ee3ce470b425183ee0434128814315fe0ac41ac9277196109462528f330d8a1adc8c1825118b222ac7fb8c98894b04340a3448d894a123456a46ff897e554200cc10d1f4e3c8c35c810d07aa569478a80190a4e066c25585630aea15dc0f8939b070e0ecc3c781790bbe17bc37f820f042a200c7fe89fd13e62814a7d8a00803304341ea8f151e461ae4ad281ed0aee05e490584ab0a2607b42b381f32b1217bc00c89a326621e3c6e98d8a9347084c107954d0f261afca558ff7123e267c4d189a5050a24fa00cc019012e052a7d3c14b007a052279fc3d5249e052a70bc10d028e037cae0951b1c2d3ce67619145095d3cdead287929e674f442278ec093f35c8c46449f78a764b6a4dcc9f7050a26e24fbc9f913fa27dc9698a049e47043425684af0aee5c9a78ac10d004e546cad193d09dc71c443124ed389a250d43464e9d9d3a400a765c6c90e3d3b262ed97e49d8b25941ab8dd891a7098489b88d29d83002c00a80ee9d67015c31394f89d5b144c28a863e9c370e0c2bb8e1b22853a863a3838287ab) (ReplayFast.packedGroup 6 0xa34147913185e20bcc92784e29c734a4427744e3ae3625843298e3887e75ad436086bf0d7249dc0e0874d0e3616bc268891327de08a4140861f07da0fa41f9958d09c64212896c68f21c90a460b28290a237464c6fb485da1ae21742f9511595ee0594631510f89664d5a884cc9502ca3fd427d48698d02033c93194c50ab221a2679cc41072231423a0cdf716de388c6798db9036a163c3a051038e260e44b0850f1aece1a6a86ac8ad0fa936fe0658dbea17701c485d429187124a1c1484249831a514412450c1a1ae4d3a2ddc4b50b7653aa4d2c3eb09e90efe277889b2436225c8e588330a761c4c1c8818d077e53c4b9a91c92c920cc40d4815f134942e62b381ad25510066ab68018a16705947f784fba50e13ea854c165252913ee8e083bb0a1613ec95145bba79e16ea851c04f0875427e6a5909d850a34a284cc851077542569879114a1230fa427a497baa2a25ec902508b8b324814a94880d0d3509261248d1aa10b004c2d88211266e44a24c9d785260e264a83fc15d039141e62ca96f49c2f503470b92b1218541b62d293eaa0c75da400c4a8f8ace15e454750619342556cb52505590e634e280bc87316293fd61c98c4c9a8f351c69e4fef872234e27f5c2cd195d3f2e1c88a989e2b118416f43bd872203ec78a83bc9f5f16dc0134fa7ad0e2aa2353c6a70d5222ba7ced43d1a593ce607193ac9e6f0614a2d4b29aa4a2ca2799c48709120f949c240d18b2a0342791c52b23025e7a78ac84f0ab6489275fc3912cf64f0229ac3910a69385e4a8940c9aef0e346a54d6f871a35226a3c3891a991eb61c88b148a6b059c29a87ac99d71ae485845318a623faa1c7c38f035e33aa69bc739106a0abc3ae4d2583360ebc38d831b069d27161d7819b138a49da687c58b247a46ac50a4d039f0e3f3c26d8fd8995348341d6852926d9312e1d681c1070930a60cc95b896433ebc7e282631dbd296e01e977f01d127ee853845d1851276615e84a5058127562b981ec93730b74677495d85ba30c2466ca5b21222952435c389162d1f2608691ee8f6b0db4154c2a90f691eb6435949a80eb2c843e4807508321eb41008def189603143c08d788f9337bc03a89fa8f5b37bc03a878713f501d659087c90f5a37bc03a8d770f02232445188571136486c44a83ad0e9a07044ae83c1283a34dc16b959f13724d6a3d6c7ad1bde1f2403a84191af635dc68788c9112e21d44668d37238a49dca1580f31a4a51442849327040a04346b748cd9136486c2a094632e451eb66f787c900ea10643c940758f0e1e342d989d513b235ec6bc8733242e4dd4bcd8d371a4a0e1c75f927705d62a8c07980751a06497462c88cd2dea359c06587ac919b02f43d6c35319520b343d647c98f922c8244ec6b9021a545a3e4cdef119a351c0da87871aee168c68785851192081c14288971132226c4518d371a4a1f848dc921b10ae1e040e783c11af21ce43ae846908c21574281850106a64614312826b19511eb603b83c10f9204d233ec6990d8906c62c881650f5901d62a090a50dbe1b6438685912bbe0324165885110a622743f091b9112a486c0e781c91ee257340d881b302c619f43118074906b06d40e745f1875a17c2170c2e10bf220d24fdcd7b237a312a466ce171af520d637697d311990286388818d0b2206d439c923307124a8441a884f10a2214c0b1815f05c220cc41e87e12372225490d833506d651c498d875d2b3e4d6c02b80a10dbe19844fd4ebfa8f235da70bd2571a8d37c60ea81fd018937be20c8d549bab19e490c4dd388aa19da609c26b25812d9684582bc8897112c0a549b58b6e4ad220cc7910831262620486ba927f002cbdb441988322ee209cc0cb027110663c78b211aee262420c893f136a34da4c4cb21182624fc20c8351131247140fb8aa31ace34940b290c093130d445b24419964210643c48d77131235ea20ccd7706a210626d7c15d219131662ba857706fd2cee8dc87e12d5524fe49f878f1af1275e0da8906927f2ee46bb875513ae316449f49d79a8e35dc6098d67294620c4551878906a2275c59d81f70e7206d42d18d670b1a13bc44c87e1237251c43ae84611cca1eca6aec15d28b9304e3c88d5c897b12f4be84b6598262d940be8701297a36bc0b28f9c9b2b0a0cb044d5d88b635dc687c1b71771342e112949e99d7032416580fa992315942ba848498d71174362416180f205825f2c03d01252e9e0da8fec96a70634ad049d796a631ac9658dd4836f2e9c0db81b50b0a359c5f28c9116420a1427788971132226c451811b107a1f848dc88952436215c6aa89d70b6e34948f88781039e312c6bc83c1017a1ce497b875d055e1b5c33c8d0306a632a496b8d5d25320ebcaca91cf23c25cac362874b2dfd32466aa92571af52f961a88c5896d30f247e64b3b96765c4c5b44ba7836e2f9469b8ba70f022c846aa979d1af12f965f281b698b32c841428d2497cb1e245d3cd37164252b46bd4b538b0a16e444b811b23964f24a7e4b478d521a9c36f86d928852c1e344979694030394afc49fd872234da4fcc6950b3a409cbc6848293e75e14890893093371f848dc81cf0eba02f4b0449938fa224c247fc5f30d3e5a220dbcbb91a8e264c59081b70b6623fc4cd819b24ee0ea44ae8793138b0bac3a6913e933716cc1008d551896)))) (q (q (ReplayFast.packedGroup 6 0xd1c3e68787009a07e40c8815d02d21b8c0d283870d363fec2e583e90a8654ac0e081f90b26150c011895b0ebe268462c94028b9705a437185930322150c02681f9092238ac2e5939f1a3e34847688a968b9705a43718b12834b0eec84c884f0fc2472c0e493351ada032c55641698b260d1c3e681950a8654ac7fd804d03f20704011895b0f0e16ac2688169070e06941f4832f09db244c3c543478322057436b88ad21320e1c46b84ed03f2150c3938641065e49dc2e581a58322057445688d70faa4e5c3c38b1b164e14f48524191838207e402685930f0e459c3ca86d70e9e1b340b4838706fd05a61dd8591109e21448e587e123724cd43ad8d6d0ab64aec53281b1155901363c38191009a05a40d2815d068e1c3492b9611072631d21a3cb6f2236325a0d2c1690f0e064402691672a2a1c6436b83bb109e214c08d889502da2d74a07870d192d05a602681910f0e06940ae91e502d21b8cadb8b351b36318c2a0946882d305a43b98c5515d645645a641a58f0e01340c891672a2a1b5c0b491cd10b214f485291152d3e4a0cb6b40f9a2b22b9a026c1910b261e1c26881f9034a057402683470f9a48149cf81bd0c0e1c64878905b07763c0c936884f0e62472c97180f9158d0d1e3c38191034a057402686d7068e1c666bb8d80868f0d1c1dd4607870e0eec427885123961f840e492a5017a4b8cb7d8e17158d0d1e427885110a6472c3f0889524364a949cb92e316dd05a63b988ad11ae1f549cb8b2b169a604c5a2404d8f0e150c0c881f9034a05741978347033612441dc85930046256c30386d71ff654ac3e68169009a43c4aeb836310ba0d3c38c826d0526039ca5a8cb090bb149438b937a8e331a642a185932a56066c870834f21163aea303c773115a235c3ea9397162d0d1e1c383468b9746943af40f9826604bc07c43478776213c42891cb2e7a22b499a86e31b3506960c885930a86008c4ad85ab09a255ac8b3879510e254544e686cd0d924c8c197819b21c206940f1857b2266133c23b96fb281a24dc15341a583360d3c0369129004e043c47a4191877206440fe91f1077206440fe8dd50a86256c2c9802306b20cbc0d283470b96164c2a185ab09a254ac3e6891302d2070c0cb878a8b9712442c985430046256ca02962109da5e1414b91b6868f1ef424881fd0a86256c2c9802306b216ac2688719023a0d1c7fd87cd122605a402681c3032e2174860823b0bc2528414b83630502050c30343478b26150c2d584d1280a588427689cd08265e141a382970706386c2bb91d8834b164c2a1802312b616ac268956b22ce1e5443883ed280a588438b91bd230a43fc8b490e100d2051c071847f165e0a5c2e541918772150c4ad859300460d640fc81912a2a47bc0c8951502ba48140e08dd50f0e421c0d291f4832307e41dc854312b6164c011835923ce0ea40c89276a3cf07040fc8dd50772150c4ad859300460d643c3908723ce05740d291f521e21f328fac9cd06fd06961c394bf077658446dc8b6f034a376a8f3d0871baa1e1ca5f81c10a86164c011895b0b5655ac8b3887126460fb436b94052c4258f48de9337004e438403481f5070e5aec5aed0930e5214f45ae4dd5877237548f381fd23e355041b151e78772150c4ad859300460d646ea951503f2479c8f7c3a90ebe49da8f3c3b90a86256c2c9802306b237548f3951486b34f1c2bc81c106b207f28f3c15d038207e484385430f0e164c2d584d123ce0e1c87887cd02f2588427689cd286a0e142438699117d479e2c883bb109e21448e587e123724cd4952925f1a5537566ea832e93c7124c4f151e58b220eec8e6884f10a21b8c8e587e1266a07340d78c62a3b350d424251cd8776213c42888530236472c4568895266a05b4a0791149bab164c2a1802312b637540fc81c1075249dc9e3819183221d7e24890f10ebe045a0c8c5930b5655ac8b3819107da5014b1091bc9bab164c2a1802312b60ee40fe8dd506b215e49e34dd5877207f42c885430b26008c4ad85ab09a2473424891d92a561f344898169002e070c0cb811d0f160e1c42e90c10bc21c74a50829721c20e0c31b8731077621446ea86c490bb038c4f9893104f2051a3c5c85d0e3a1e2a8ecc15d0a86164c011895b0b56134436b94052c4213b44e688ad2f0a214445f91b7070e0eea8dbd1b706f60be458351cd8b22150c2c9802312b616ac268956b22ce1e5443883ed280a58844e68717237a064487f9185070e43848b48069077621440a387e1017a038c8b081ad039d46f60e28453245d46de2c98543090e120ca1a8c5905ee05e20c8c5930a8616ac26891670f2a21c438b86cd21fe06428d9d4491b8536666cc8deb2dbe31d286acd4b2326313a62ac1b12a2a48144bd815d0dae315486a96e891e707043a692772b1a5ad20d8c6e3036205942ad88ad11e6235c0b651ab82ba5a0423751a98df605a28c8c2f12645462e0bb8870a30b1344a8a8871082658d28bcd07f10a145662c881af072646a439986d722ce05748c549078b22033cb3b8906a29f1b5cb8e81cca2973c8c1a743598b261344227835927a2070c0dc93552285451605e92fea0ff16443f091b920fe46826e9c6b3051e374a89fc5ad0e3a5b3a887c445221d44f648984e70a55028e051846127cd44e61d6874d03825c6c4b18ff30bba) (q (ReplayFast.packedGroup 6 0xc5c18a82db0f1a0c240be87011f25248e970912c923751f41c040238f1a008a48cc3bb21ce424a48bd39f1425241e03c807b16051abe31486ae87a70f4ca8c48f181b64432456c5f71d4521ee017887a87bf17ec1ef48698a3a288242ec263199d1f763a68c4a8bfb00b42fe47d5827a24623cfc3212c351dce0a08a188ebf162c50a4741805e284239ac41917e111662b484588c571ad435886b9002617ca283c5070c551c66a8897288dbb0634b35467f8a824c7233dc541145d03fe02d80fe88e3150423845d59ade35fa2e5c2112fd11696259933c82d705acbd443eb94c6031452a43d1a8da57ec0938ec68047008c87b43598b26150c16282bd068f02b4715416d8e3a21720b4d14d087d01360578e2a8047008c026816d24ae352a011c02302d205b43af804d189d008e0b4804d00460d1c2c98543139613f437d8ffb07d23584212835319590d1e0268d3b02da05a42c985432892214c94d416d809a271a0b4cb25009b008c3c3804d02d205b41a3915924ae310a1a3cd4d05cb464c628416d83f205b42a090a50dae459c0ae8ffb24ae485c38685911a5a2a6c17283e31a86246c06588d711ee0724396936f0b4a59da172c5930a863504212819186a6327a0b6c16d078206442e58aa882db2144429973d112a486c55a891b1ada05b436b9167240a0574a6f8de882db22b40b6815d247e54546f441918b26150c6a383bb10a2214cb9e91b282d301343c38b270e66181c97188f72e7a2c5a026c0230f0e0ee4026816903fa15042c885930a8606443999159242e4294bcd8c4112de272c36b83871ff6244c1eb8347189221a461a91e9051e0a341a982e5183d0d1e2c98543240a0d4c42c8425183d06462c98543068e34f417589ef06b235b40c883872b520fac68483d123d23fec489828f051a0d4c65782e5884a21641f482e50be50fae3408907035e31421e8c6f30df60e1cad485930a8647a4147828d0be61b74172c5430b561344b7f8409086e5ae41f590fe83230d942c88309077606444288853130225f43f091b91676225461e82e50dae459c0ae92a503921d7405e867906460b12172c5910eb21d6c849867f0cf6156c39a870f0baa073c3cf846905ca414a1acd1a90a860d1c69e82eb0b2616ac2688359070e56a438c86f307a20d4c2ba8579195e1e2c212819d032e21640dc892a8e33150c2c992050dbb21641a98425195d0f461c395a90a860bac2c98353195e109442c86dd06fd0d668d485910b26150c2d584d107760644428885312fe1f848dc921b06b2468483f875b0eba057405e86d70cf254e448990b9221a0614860974d0e3a4ed21acc3bb10a21f840c885930a864a940ae9515191610941a98c32868f465c62841698f0e008c026834706b2150485286d71ff60f4439981f90b26150c38c927709fa27d4a4683e90c3a05a454f842506a62a0a0b4c5b302d20b1454947198a82429436b916702ba1cccbcd92170e1a16446998fcb0196246c0e488d711ee59dcae6936f0b4b19e43208e4486b3150485286d722ce05747fd83d707a21cccbcd921703f246a490284fd077226c46988fcb06b201e43ee8d34868f07e43c38023009a0d1c6b685930a86169438c891709fa1bec7fd83e9158210941a98a908e33169448d88510782172e1a98fea8b4b34f42c9854328921f8c55480cb1236072446b815d2bce4c221a3c1f9004646a451b834709fb07042c985430b561344175819b075256a43c584ed8e9e49f21a3c1f9146e1e1c0118347070e2aa402683b92b520d6469e8541230e06346b18d75247e100425d85a50fa63aa423843478f0e008c02685930a860eec42994491a7906460d7859107764654428885309fa142c3f08895229e1ca2026c04d164e4564572404d83f201345938a590e661c348e08b1d0f5a246c42883c1059a03e61a98af8809b2c9c39991bf0e1a07e451b91a90b26150c2d584d123820e1c02686d701f105a6aef80c922f103e60e08923162a0bac0cd84ec809b07e42d988cb11ce23b447891cb112a215c9b787270d4a1904362869914b2577c54940238f0e013401180f902d20d1c6cc925703210d1e3c38023009a03e40fc85cb24ae2acc6f58719068d172e3c3804d004603e40b485431b722b1c6fb8d6d0b9605943a081b50b1e1b5cac392f30ee642ec70e416996de495c5a540f982d203e40d887d50e1a1cccadb91c08fab366c8c98c6281f303e437191cd0faa456492b8aea8fab2d341c58af682d305a40d88d2b0f9b495c68d416983f205a4303870d0b2242648d8973d0dc62caa303c38d162d05a65a68d6d166a299406586e30ff9008e026878702d2008c3038191189e1d7e2a081af26fe0e4c36b971d23e506466dc8c972dbe35b2011c169009a164c2a1802312b61e1c26881f903221b5c7fd91672a561f340ae84911c561d7c30347738f0e36e45638d6d1c4e5ef46df475f9b02065436b81c10b5613ec88183871a762a9c6b58d2912265ef4065878b1e8218741868f308c0f05a4592419183f205a43c381908b9736e45638d6d02ca5ecc9cb80cb12950d1e38683bb238221442ad97ee83232c942a08d81284a2a9cbd98d2882d31e1c0b481910dae1b8c8b3815d23ca0696b6b8c3e81f303e459a41918f0e05a48e681910a8206c485296d718c506463c38169239a5a7c57241698b26) (ReplayFast.packedGroup 6 0x29563a681c1145e0b5c1028fb0946f03e427188c91136486c9ad80712332150444a92c10c821b5c44b88330e220634a78815d065e0ee41b08225050208f419982db0655138e01184e31a7128be3a683ad03820b5c89c44e38f52286401183b9232e28846268d490b6e0eb47f981c10e9a1774146828f05ae0bcc2719139040a17c4236805d298d28861dc8360943303e40118d27142b06c46be4a139192226c90d80f90a822414a318d2a9423232444d8895113246e43f096ab0cbe06da4f7c7811a99207e40f82d293d35724329862b0efd279e31593f693cb1e0462749df8b3a1a54227946125fe42b4830938c9397008c6be49c780463132391c7231899260601187228fa734ec3e98cf692ff1a5c856497d802604341ea495b845e415a4a5cefb02423dba49ec1bf03e9249602b82438c52090cb5086ac92433efc14e829f05423e94a148f2891c30b2c55248cda8260b12435c7811a751f4e4f38d328dbb03cc09c4607801a252a2a6c0231afd105e1de8d7e87d75adc55243bd8f0235f218ad209222503ee34a86c481f30ee401180f9040224f407d40f9862a008c07c895b164503e618a85b101f603e401181c1077a0ea493b80f3021a2c8c29c88c9112e226444d8b1f10ea433444a83eb16264bb494f9425164a01d436b874709a2166c2bd8443233e55841c28b1b0a8a54aa1f5c76f07720f2ea158792877b0c543d6886b2cc2238218acb270f020c5401184171646232444c91b90fc216141de8b171a6e2c921dec02325262c8a1c7c3af119222643f0858503365dbc0fa8947035a073c05e86bf13a10c5607c83150752066c593871b2cba43f218ac7d30046105c5918b271192226c44a8899093a14e458a8963075a07043a682d70e224be439686d715f219043c081c12e3603ec01183cb164a52044b08b3b0cbe022c0428b1d00ea4ad49048517262d03ee1c780fb077a296446488990fc2161436e40fb877a008c07c8b0f14c22bcc06482cb035e0e4c07d90c30a9a0c521dec0f9077a161446491fb1146215c1f58b0914ba181c86143eb877a2324451885712410ef601183b9040a03e45878a6101920b2cae88b49238a2cf48df854d07790e3e1c78023077208144668a650f020faa466c86b119222643f08585071e1b7620b8fed035e2b9220bc0f916090e3e1c780230772081407c91c5082e161446488990fc21b745328a5d14ae23ec41a89470d7e3eda36ec023077208148e280f90dba4efc0d68fd1039e04c47df46dd96222e9c5a64417877208145878a6105963efa1c7c41710d6232444b811b119a21ac2c280f9162a2c141c78ae4882f21ac46488a310ae1b7401183b9040a03e45938a59160a17c423686b9059603243df8f2681f303e4492841712b716148fd8b16924b03e420b802324ae2d2207cc0230772249410080f9127b369c57240f990d6232445188571136225429c892512b6105c5728a59127a0e4c58996c301f1256e20b886b1192225c5729247162924960e084170ede008c1dc886b0a72232444d8895124a0ea449e9215162524f620b870d25da49343948b25125701d436b88098d2e2022492c86b082e1eb4946492180460ee410291c511c31eb41dd4417882e238401183b903aa08044ef4417882e23863c08b26882f105c470892b164e21ac57283af0e36066c58b8b25036a232444d8895113246e43f08897107a161429c85a300060a7439c92f7268a51c43ae86d900ea02f449089250cf21344aca834f06a62be479185451636191c396870f8a021c3c39b8f150f6524ae4358b25162e533458948f3a99a2cd2474c19b11f64efc4fd86bf035a480c16048e1882e1f4e3e9886b80462c8a3e9c8c91146215c36e46e582ee1664b6346dd877621ac58a4417882e1b7437287a980463f7a36ec4170dba2c9c572874d077217360e083ad05ae44e41b044178dba105c2e6802307721e4c3a683ab2e561b044b1820124ee0424082814106c61c642ee43f3a4ee04143a683ab03825c6c0cd96bd0e3616bc4b184d107e61ea447984e509d2530489447a989a25e14aa084e707de421236ec02307721b743c946e5938a2b9236ec023077208145728ff30db717c4918846d03321ae444745cda38a2b9229ac7bb15d1105e01183cb962a2c4c59187bb16490c5e2c5858f1acd05be38693c1031a1f4c6878833079650cc0b74315ac5a213a011c78d0045031e2c5892a80470c5c063839300465c546828b248047008c18b8315018d100ec08880a82df059c2c586e524ae14cc38683911d7e4f040c686dd0fa61ea449e8d0f11f220cc47091c90eea5cd4396873d0c46098420b40c7818e008c03a858b0a6623a418b870d02de313c4f289e9164a56940fc816724ae35cc9dc8d4b238a34ec1c88ebf2782063436e87d30f5224f447c883311c2100420192e32e6a567c39e82610db5031e011807511d205bc29a8aa713ca34a459280c706a6173220bc4170db514d6011807511d20c5c59285351a7523a618b802311d201d24a5c45314d924ae0b386e4862f1e1c18b46e7960e120a0d0c71103411b968d6850b277106863738728818f059c2c5853325720f0428581870316214442993b90fc2433490d92b30dca07243af81a1083e031a18bc3171b02511c59343178f0e008c6bd43159a0a35e20b7c02300ea14cc2c5816f0dd2))) (q (ReplayFast.packedGroup 6 0xda607c82831192226c44a80730e1a573492b805102de1a5c42392dd11321f8444b91cb0b0a028ca15819b00460ee410281ef070e4924971855b0e62439403a81672d3a27dc05e812d04d659b4543407380a205bc34b8283108e4b7446488990fc216140518781033603e42a0802307720da4aa491f9106a4b9c2db89ed070e057405e807503de07d41768bc329760814082810900e50da6028816f014650ac4f7428380a2028c0b7942b0f02008c2ea828324ae3522141c0510d2e03e40118df5036a0eec4278851107a1f84973807521ca1cc41b4836b05060fcc16080bd01c620d42c78d6c87e7014403a86f906121d5414e8023077208145628fd51fb24aec2ff86870d8e22f446786ec82df0144051878103360a7401183b902de0fcc2a68723023e061e07c88c91136225438695cd24ae228c42b88990fc216141e08d1b136e26eca288165030e062c4fb81c9039a09ac01481b3103d1c8e01183b9040a03e492b88c911321f842c291d3070e07bc8548d1a8a9b03e4280cd4d050a34aa1f9c3b90046028c028816f0f020a4601185d51afe03e401192572cb6365a0b7c7470752070493b91c52b520dfc1c0820505f20bdc453897d027e0424a5d8027044e0d8a039c04f004d01461f980f900a2435401180f90772014410083f30f520a4405196bd2d6a1a946278d731b4e01cc55340518a9a0ee401180f901461ea40b789c503360fcc14888c911321f842c292e723f220d403a815d017a014435f850113f60b02280c6b5075e08141a985012af230940a340518b6e1c6c1d7819b2cba4e9c47d976f0aca15e4102810502120bb41a98027195a01443eb8d608a9b028c3d4816f138a0fcc6a5416f87e60a440b780f91a52513c627416f85220fcc2a6816f1a95153684e80f882df1ea4051818f274e1ae400986c107e60a444648899219a226c2c280f900460ee48e2816f06c6081403a97e302ce4acc3af89f707ae107ca7043f3852203e48e983871192228c42b83c1288e01d43d4889b2436225444c91b90fc2225c41e85850b46028c14e802307720fcc2a68201018a1c8c39b81b50e7251c498d875d12e225b405e83350cf25654ae6835309a21c6c2d78541183e1f5c1358c47035215140c2914a8e6f008c1dc8201018a310a391c7a90a9a258c01180f9077208041f9829123a60e1ca2380752c26028c38d88c9113246e43f088970b0a168c14e82eb2d6a50743a6916f0d7e06b4ad48fd51cca3f449f781cd039e1cdc234823102c601fc7d2454d87e603e4a2380750522474c46480a30f5216bc44c91b90b0a008c1dc89c50e961c8c4b1835326361b5c2a6474b8146232444c87e10b0a23a2391c3b9033613441c3871b0b5e0d4c2808f230a8a5be464f470fa74e1cc49a5875c8a03258c0cd871b0b5e0d3c18e854c87e70a4407c961300460ee41f98201018a30fa1f9c7a901461c6c14880f923a60e1c0c7877f0d72004c36086b11192511c03a88990b0a008c1dc819b02de0fcc0da873913360a6c22e893c87e703e41d5d6131a350b866a492571afd0a461708a190522272c07c91930046313407c87db00ea028c1b2802307560d4c2db83b91856153447d8fbf0d7e0fac28083f28a9b081428083f30d7e1a2cbb7974f027e0aea280c71b03360ebcb2e84d104620c64191834f23c23c8c9d385450aca2634b6443f3857a560433986b1274d0eae051871b075e066c1dc802301f259743ed80750e7216440da83650a821b5c37d86f30ffa4c6c31580bd11ce23b49d388fb2ede22543a582052e9e043439482c11ae2140434c906d1ad10b8614892570a990a4601183b90f26008c1dc829104021c8a148c023014628644e28d4882df0eac38d819b24ee47141b18205021204140a083f30e320d3a051c16f24ae0a441038d3d10d605bc14880f925ee1b7c46488992372161439c875d0fc247e40af81b5039e00c444d921b112a150410389b3135e225c2d1829d066a573417081a90a06062c39b80a30f650cd636c91b90e1e1d72170c16f0522081c07c88c91146215c1e08585036a22643f081cf017a0a1468c8739112e20f48dc875d0cf2565497b86d723f205741358c9d044a0caa148c023125634e43aa816f01f215043888291031a5fd491983891232213c4298833112a486c198833525820b849ad492b82de008c69c80f90a821c44148818d24660e2442788531066225490d833528664b049ad823d04c61904038892b136203e40118995014233ba4d8c225050124ae07c80231b6a27fc050484781f21b5c37c894d00e91f4e0c695f707750e7e07c8517030a36bc903416f873e1e041cf884702de24ac696829d0eaa03e4464889b112a150469e94250dae1f4c38695cd0c821d1c44c90cd0b0a1a5c872807502ce1d7c99d89f707ae34c4038843a9257232444d921b061203e41df9199278224ac6a6416f86120e7c07c80231afe352469c816f00ea202637c8808908f0e7c3c080f9073e150427188c9113622545098d3d1a3234b4a1296c51255138e07c80231afe42cc693439f946e0cbc27188c9113622543d480f90046474c69d8a21073e0ee410080c518810e7e1128d2d136216dc1c383090ede0a741dc81d50bba28bc52a839f05e608144238a5d1f4a3f4c3fd93bc94c301c4045808503524ad40c2931694bb19044f487092b99) (q (ReplayFast.packedGroup 6 0x369c8ca83930732345c56280c90596378c57e92b900ea36dc0ae859b0df242b4bc88f288147028401183b903aa080406281af00a2341c0518585119222646d387e11fda2a9a051c02301420ee40ea8201130102860b788c91146215c06380a1014601441e08c35058e0d4c60f40c783221e04063419182de232444c80c70142028c02880f923a60e1c4318c3512de3104627871129e246645088b3b02ba1b5c62495970b32482427b851507da279a0b7c0a1138d031e05080f9018e33cc8e940c781420ee41db802304020da47e640a1814602840b78781018e05bc0d081c91192127444c858500a20e3cacd91b90fc2064441a80bd13a21b0c35f83530e1e32b20e4c7811192228c42b83c1113246e43f08585039234b469b8d3a8393232407c889b2436225444c88970b46081c9e0959f26b6352c03a8b3b1a86461c6a081a58cfe108475441a182de1e0402880c702de33e407c8d0725ee1ce41038cf703361c6c46488990fc216144518857078220d40da899d1332226c44a88970b460cd4ae681a106a632620d0c73901f2232444c87e125ce01d40da889b2436161402885410fae09ac67e81a912f658042818cff2f2634020b7c0c7061203e40b7849d23a606841a98c9f24ae32ba0d0c0f91a8e495c1df8d2c82df031c0288cf924ae3422063c1a10f0206843a680f9018e474c1c381c1138a0b5cb8d88c91146215c1e085b70596127444d921b112a15040d28a99193a34ec530944712c205bc03a41a583421d3407c80c723a60e1c0e089c505ae5c6c46485b7093a226c90d8895112e21d444c8c2b23324f04acf935b0dae01d4320807109a225846568b3b194a16648c393c7073e15ec6518ca726da110cb7e41a1818e070401183b907962324451885701f20f0416591d3070e127444d921b113243342c28c2b00a21ea43a38381233e332c03a816727821d7c95989f7153232741eb841f298234c2063c1c11192226c90d889500a203e406383ad0e9a271416b8cf72b3e4d6c71c80710c8209ac4b08c9882df297438a82f322dd031e1b2830900a203e401183b91a120efc1e58cf68143028c0b78781004605bc0d080c7014234e46a481b500a203e46be94470e7201d49318d6912f6357c0d283532eb106961e0885306a6225490d92d7195502860118d4913ba278407c80a1077906860b7876f0046105c011816f138a34e42db80c703820eb43a6971b05ae30ac02880f9288e01d426881a12eb223840d287e311da5aac6b485990af6467c228845322621f720d2c1c12e36150444a921b258229843208960834303e4a23807509a21c443a681c10a82008c1e08ea511820684427885110a6057436b88751676486c6b4935b0b32461c93692090af6357c6b885150886100421084972419061e28e851b2a8505be0b7802305c105be01183b907960d9407c80231a7235fc7f787d2818f014454940a3818e028c0b78c3f01f2031c051816f036227920b7c16f031e232444c87e10b0a014407c818723a609241c38d192e56251c10b8d1b0d7e20d405e89d0830f01441d681c1030e0cba0b7c18f00a203e401183b928a24a340b78185070e06b40f78205065e061cb9586a50505061e0c7971b21f9028e06380f9014607248e98187034907260e487cd0a99072602888c91146215c44c87e1112e472c44d858501f251449468165050a05bc1e081850a160e1c4fb9489254a07240d6826b0a9a07d40968771017a566c53b8cf9296a3e34b218d908147031c0518c3f030f008c07c83b904022324451885711321f842c28165078227dc0e48071025a02f40a68a7c814703e44648051030e0a4401183b9238a081467a849d075207042d8889b112a1ea43a38c9b1a561c34ae680a311922264866858501f201d462e875f13ee0f5c20f94c11a3d0a465098d18842f014467a4187838216c446488a310ae226441687e11136161402880f92d8a4a340b283c100ea0e1c4fb9489039201c4320832f0f521d1c665919f070a0b6c18982171cfa0ce414040c7818e1e0450c40c781f2008c063910918bd031e07c8023018e138c1488a190e8e0ea40e080510b62028ea168cca80e7488c2a296b912450146028878101f20fac039919d00ea15048cd97c1030e01444048d4c80e70fcc03980a31886495c62840a38046061c02883eb108e2a3c464889b0b0a01cc05180f910120d4c9538075070e059c959924913ee09ac66d43eb89f6014401195dd09f60ee401180f900e608046d38189035e061c05187f306a60faa27dc073138d127e87f9600830f061c1f9c78100a1061e1dc802300e6080424f8da7187e0fcc1dc802301f201cc100849f1b4e047c2c28051053a5b140b282852bea01d436b859b12fe061c63b449f87e6127c1f98073034a4a3224fc8c91146215c44c87e10b0a01cc02880f92d8a513c0b282852bea0f0403a89f703921b5c2cd812d12fe29fa1f9c02300e60da407c85411a4e0594bef84fb19290da6b338ff519290a0e464889710ea03e4a28828502de14240d6855903ea03cc086849f1a8905be46488990fc2161491580f8818f01d406386e91a4d01ce02886970146066c07c816f28560a0c464889b108e225496e80730e1a5734320836907e60e1c0f781f5020a04fc36290a705810fce07c88c91136225438695cd0c82225c8e58e450ee9) (ReplayFast.packedGroup 6 0x2b5a2acc8850ab2607256bc1b50ab91f766bb87dd00f62b5a6bbc0770fb927be26c802302ce27ba6bac0231aa135c66d58b630fb2323a374c6e10dd22f3a6b7cc0f00463832641cc8300462e1a60ac0751829358e9d493689a8f018c85a4c5d8b12317269bcd3701250dae39f836a9a874bfc35f932a9a6f017c03190e09a6b008c6514d27a0da21fa67fc6e119fd347e3718baa9a2f008c5d74d0f80462eaa63fc02317712ac663f8023170529c6558802314e1342646184189a0b06e424343f181ca0fc2134cedf1f8a09a47d14d01a6ca53fa24fd5f3093d33fe77b925899fb06240d7858b02ce47dc91e4cf98e224a5a615c3b918551cde011873699eb008c5da4cf388a6037483c4ccf8736523a65cce85035e4282658c4c12451328e4618bb898ef031463ac02316e5317e7f48fc902663b9a62ec58d1acd31560118c51a4ae2eba625c78d186930f60118bbe825f04bc78c4c3580462ef21c9c39316e530ae0118adf1be22b2260fcb3b1b892b6e57097ab15b52fc60118acc96d312bc25685130ac617123fec4690ff9241e4838cde96bb008c5c54b4f80462eca5a5c421197217f25a4c4691d452cf60c4853b26852b1e4ee8ac6906b175c59e4343868620d25a2c61705721a8a59ec5e10d452c7e0ba9134854b0a9476648bd917a12fc25a8df886fb124c1be43df805e0f7a588c13d2ed52c3e5b381c695f740b47c684db206d2b1e8378f07083e4192152cef9054a3bb2092cafb158e0492584c04104712c161508f4695fb0654bb44afb95f63c6a092cf6f024a40fa560c66b158222ea57dcf3b02563d1a577c01528a52b1e09881231ef10a561d08294855739e474a82ab1c812b063a388be800f001c74a4ab39e3e3d1426d8f4e925724ac77d8f3b025e40fa45ecdfd0966382a182c3650609096e12d88bd20292a1e36495ee950b0acc75c4a7f89265dca460c8c11ff23bec1349040945f21e45178efa94f7008c55c4a778c725512534c2011fa92996c128e749297002cbe54297853a0a5a491c9231295090e32e824294c33df41518f6c94bf050ca764a5da26e56b242ec5f710ba19849b84a55815a0acca2642ff86de0bfa522c0791dc128de30084630d0920b681e841d105928be4e3903e919f233c7df4a21953a28660118a6a942f025c50ac05f22c5284e0a18fd481cf0a740734a11957a01ec6ff49ff8ace5ffa12dc8bd04b63fe249ec057127923462b288d093df123459649ed8ace4f924f3cd5713cb008c5dd49e390ee45aa4f0c44f2ae51bb6c0d86ed14b127764ee906708423c124eec41b083a3c22302c5430c09276e2ca90aa84b7096c77d494b92963cea4e5c6cf0e3d271e0948f6e937700540068096932b29145d8492b932a24aa27dc4fb17e926de14e8294933b414c801830b1f3121de2d8887693374cdc0fa49998c6a1aea49bcd8b06ae24da4cac133025a3d1a4c0c62d0c2219624b8c6cf0ad525be22e8671099e5f624b6cf691ee60c2c7ac487990f23c1c0958ed6919f233c7af40f781ee2dca4a9c2dd173524f60148082800f001c720492b9d9a04c47834923949e3b340918ed6923719744f1491984c23bd2487c1331fa123a675a8ea709b6395a470d11f2b59233e0938ee091832304776826b2009230613382651e1122f6c07826504b23bd2459cfa5055a3f52445c41b1059137e301957109bd222620a83f890f304cc0938f7890d7047c08948638c52276c72742d3a24a0b4a3fdc2b323050a2633094670511000612c82ad0c063a8c45c88bd22461fec54280011115214e450957d10b9211e033888e906b0d14295482d88c6243a40fc6270c92224c14446afab5a5a8435742d3824e0b4a3dcc3452c71035e04f87b8806b00d409884652832035a3dcc12508361ee23fec0d722163a8a3dcc4650bf61ee23f9c615276d1ede3db88788fd3095cbc747dd94d22b2c03c8b908fa71634399870d293224d23e6c08f2982195ca8947b3807a587a3d4c7a92b562fa41c88bd28f532f7c5fb839717a90e265d88baf07122eb23a5cbb10e6f2ebc1c68bbe8e4719ccba7470f94be2d3c03d8afa8d0f1a1c577807b15c51bb654f807d15051a1e03b8a1681ef29ac07b8bb68bab19ac26780f1053515368bf857a89f71b8439a44e38b1a3dc20ddc1bb2cf11276267913a892f19cc3a944178046163c2c88e0487e7369c64143eb94f631ea0e8c58b1166222444187e911da254c0e843cb9bc21b846f243c1853a42b43b697431fed0efe0bc972d2c510ef6be88fd4873f0aac7d24399807a5f3201fc045007e05321c7cd89212a08ca1c2c1f723890da62ed8fbc866b1ccca2b432f889e54fc9364313835e5e8c69c430f878a2da2170c30f06610a46071814885070e6cb84404d89a20132063d5151bb90286050878f018e0282124c249151201f455b424980f201dc668416f804634fa050c16f0f2202846934217a1ae246a103c0bd1b290286050816f0f2228520e4c1512a5106860118d5882df028407c816f004636940d88e188323512447c416f80464dd46ac40c78f1a031a07cc0231a3902860508b22818f008c6ab40a38dc6164492840a18f22014658c802381461e0407c80a1018e2324451885707820ee401181d50402369cbe080511f4d031e06387810145031e051802301f20ee405081d5040206240d780510a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d44eb88f7039e1be42cd80bd1aa21a543b6973313a11b760538db0830f0eb40c3467b89de226c90d862380464f0469745cb814e0142281c9d71c09029e1ab80a6827716dc93c40a78f1e04ec053844885bf176411882878d26560209dc78f014e161409d83a306a20664592853b080a226c44a921b195a062c69d413b850e04ec0538b251a961c34277889b2436225444b91cb0a7616142d181b50e7e1dc45538cad0d4a56843eb85030e5a35842ae86410cfa110c6b593f32f2635ca143c13b014e1e3c143892716490a1e1a8878f014e0b7a09dc13b014e0a1a224c7891b0104ee05397110f1e0d44053858505be2c94202889b24361124553813b255632b209dc585197e1f5c164807728ba372c09d815d02ce373ca8a841888931614202889b2436225429d81f71536489c79b841885bf34ec2c288db1a950a1e3c49816827742246c9813a836703243ab88ad0e49032636f86d90d4d03068d182df1b21029e1ab85cb07460d440cc891d0a76161470a8899113621b486688952436496420c80a70182249c3c48d3d2b3e4d6c0c5864100e22a4448391870a8a339433d91bb0986032c1eb90bd19d1030644c90cd24b2106444d921b112a225c43a83a306a206643c480c1019232bc0c5d35b00e2567c32088af07922c82064c89b2436330455780c91a2503061d18351033256a40e081f7069225f491394ff256a145c079810502ee21c4a43831d134a188c6748cdf221e3392053c91d1c2a226486692590832226c90d8895112e472c41985cb06a214ec1d195a903821614011870d26de22c414e8927014e0634a0f959f26b6286c36b86ed02ba16dc8c389a50a8a512492e952705b60a34945833313362a0c65288e10db9029e70a889723964dbc9ac8899219a496420c889b074614ec90d889506ca07540118a99073a32744d789b328ba211442489732b42058c0af880f284a34c40c2818b050e1b5c902936d0f3a34cc07981b30892030405348b1923a385444c90cd24b2106444d921b112a21b42e583a306a2066429d858515362be4a0f959f26b6286c36b864100e21bb40ae9187134a35ec2a282370cf646ec45883d7194e2a0c9b08ca495f3226c90d8a99193a33dc064c0772b4206140644a9b8e1a0e8c1a881992b5207040fb897d244e53fc95a8517030a04140bb872d284a06a4a4386410dae01c418c88ab240e13d464c9527009206ac15849278a7646341d195a903ee25f495a922701be0614a2c81a8923b1e241ab8b270a72172c1a883a30e66385444d88a3112a1f2c48e95cf08322c5457c8a5925f2480436b8b1b240a2c7449380f3079253fa493c0cb098614e409c8c13026d24762e583512916249c70a889b112a008c0fb891d0cbe37ba48ed2270a2e0e8c1a881992b524ad48c5817715f2188c19290568c47269427a911320ad032645187cb11321f840648de305924e9409a45cb8f120d4418480090b96188c6a6853b288e1064277889b243622542c293590e1a247439689730c82134429d85b11a5a2d4c6a0935b115e2a6c2a2807103ee58e4590462389de226c90d8895113246e429d8351061200242c2873927ba1d744cf830f055e24743118d3d115f304c9ad462389de22648dc931b0db2161439c875d0bfe14ec6fe815f0b46225c1e7889b112a1f848e5883d061252b4386936f0e5a26bc67b865d0c46081c4578e1c8b972c5c1a8830900121ce471385390b9607dc52c45cb878a172c5938e2b25aa40ec80c826115f12d4e64f8b531a5904ee261813a9c4f06d408f8b27162a389c05f4207836a51c439c875d040e0db2751c72305813a16907972b0ce2199415e4d0188da34047f948858b2222126c8c5831b21350e2ca8d4291c3097c4704b0f81562c3a6e9c4532da118162c986049563050ca1d48698ea2374a3f9c41915611ece09e87b28a47148c43447df88fe1fca283c7df14350f361e685069cfb007c8de4df1ae163cca6cfc085262d056600e815884c7098c75945bb8b0216ea4c9d0f7132533161dc8df08bdb17b466242518a3e09426cecd9f1b3938c67188ff08f2b164c3ca4de38b223fb2039c4d12f8a01ca54dca9b246e2a620ccce91049a06649b648f793ae378a465cb8702ce2bd241fc5412cad0dae34c80e313d902fe0da8591072e1ccc96688f70fc220fc8dc92bb28e20dac465875d017e43e273acb890046321272bc7332b9d393e06f808c857f08bc06f82be85bf1b6416f4e458d761b1271cd60f2aaa3024c138c00897b0a7425e4e2b872e2c52433c4c500f2219a713c94914b138462978e10990332040118b849c3b20acbba4e1b9c32008c60e4e17ac062e1a401c1f7100538460b38dfdaeaa290a6fcc53b159937debce8acc9beb2fc4bce8bac9bd7084ca2588f4836f13bc4a688991c222cec0db4de3836e260e0da89829bc316dc9074dd58efa1b126dfc4d10b06330c79187d70a8a3772266c09d0d890f3e1e784cd110936d62bc81bf2172429cb0b4daf97e603145c2490d967624326bacb3b1ae93666464889b243622543a683ad0382567c9ad864100e225841b04d9783aa5f0a4a4c59112923852372c6d70dc21b9420c4d9582ee26962a289a48f9304343e4852703e5364685f8e149af715148484d798b3247b26bbce1525ee131403c889b10cf219c90d92e495af175ca5948858e72) (ReplayFast.packedGroup 6 0x427c0d24073834a006402c81cb00e60306b0984ef113246e43f0853b0b0a366ca2288311bfa2e9ca38931b083236ac0ae8d11017a1b5c2cc897b09ee1a6497f8da907ae05846d64073ac26511420c8d1b0e6613bc44c91b90fc2225c8e5853b0b0a168c41883cf174e51c405e8f710cf2269c690936f0b32197497f80c10d5201ca0e5c1cb156a0a1455641cb8e6649d454b41b789a2206a0d2c7890349061686784188033061402c835d036e061402c8019031e16c40cd83af0e364e9cb2e81cb238a49dc086813f06c601440e68781002603cc352802303e21afc2dd82bf2c26381215fc4d10e36121caa083ed101a44f49f741cd830a06dc02884ef113243340b295d300e9072e00c81b7030a008c0e582852c261e046f241cb830a01420dbc05901f206163c480198396006401181b7030a14ec27781879136486c0c341cb8336006402c85b10b0a008c0c284ef112e226443a90cd0396070493b83a912fa03cc08680f902ca07343a382bf1c1e5144bf195f50a12384c36b93271996381c22192052ac2380215fc74709de226c44a889710ea14ec15f956f00ea332c22195610b3624b426887472e3605942c280231a9e57d491185450dae54ac3c542bf8e8e008ca12924d0dae38242cd8ccb12fe50b20f8c0232c2638320e6c0232c2635620e5c019030a008c05381b7803206b602c80f8830b008c58c801980b207dc0d281ad0032489c0c29450803313bc44d921b0a76518c14280191a5906b602c81a51792006627788990fc207dc3c7838523ba06b400c828511b2352a00cc1f723ba06b4aa680f3074a476c1c284ef113246e444b88750a760064009878f036e36e46cd8dad140a4f747088dfd2636200c05e841902ba1b5c04684f71b520fbc8878daa836f13bc44b91cb10ea226403985851a3626ac4d38d290e7e36449b784bd0cba12543549327018106960d28b270f1e2c9429c92ec803306dc2938195003106de08691b520c5069602c8b12830f518c69740a7850a34fa039cd45050a348a02cc07300b2061ca1585cb09de226c90d80a71012188c03a418780e6029c2d986dd1fe6061c10286da830f1b74053807300b21d344e285cc80e7029c01180731a7d05beb45832a80e705bc3c080a700e6172c02c80231ab213bc44c91b90b0a1ce49ee80bd0eba19e4b15836082df1b740398059014e16cc1d9816f0d2e061c10281a529ce01d437c90e5151e1d0c3a281f1060e5d3c3e1418783961b720b7c0a700e616140118b3711b62d62039c0a702de01cc3c0818680e7061c02c86970336029c2d885b30046172c277889b11461f2c0e68205034a01d437c8a8f03de07b41c380f3036e28ac5168abf00e638044b984c500f233646858136836f1614c0c41a589de226486687e1112e06d42c285a30046132c4a681672d3a1d7c36b80bd07ae4eb40db81a51ad907360c381cb8b96016434b80a7039601d437c859b21ca07343a2958103f70c8cb6441cb89de226486687e11136225c34b81b50b0a168c01184cb129a059cb4e875f0dae02f41eb82c51e7208940db8d6d19b2119423592b313ee09ac82741b78e7e157422f8d50834b49bc55f4187814e008c69f81b50b9613bc44b8875113214ec0cd8059014e16cc0118db1075e1c6cb2e81a5036e061c10288fb13f60b7c3e182ef0c55061e514871b03360ebcb2e82df039a38140c386f30c564e9cbb7873101e604340fd8e0c830f061c38d819b075e597416f81cb057e1ddc9c0862a857f4e9cbb7813f1d45072e0e681870e36066c1d7965d0d7e5dbc0828109027e49e40e541cdaf0a0f8c4c641cb8d161afc9d3976f0aca5d3cb6482ba830f1c6c0cd83af2cba23ec35f8186836f1f844c18074834b13bc44c91b90fc2225c41e853b00b2161439c93dd1c2237f498d80bd0eba01d40ae86d70cf21c6c1d781b50336258c16282c12b2a08bc6da9323069e07d40338dea830f0ebc0cd91b511f64ad485382be819f050410240c7a226233202cc0cf014e008c2e5853b09de225c44d8833112a486c02c81c1075a27143a685dd0f020b6c16b80c71b8e1c44acf935b0c824a2c038896119ad031e02c81c1019e1d342d881871fe6029c01183ad0f02467c2bd89c505ae172c277889919f6031c6cc8770818f13bc44c90cd0b32496403a4059819e1e04053802319f6172c277889900b2031c3f080231aea0732063c02319f606dc2cc81a1018e440475c88bb0911031e0118cfb036e13bc44d921b112a22643f088970b46072c6dd959f26b6461c0d28ddc80b3029c2e580cf0662008c67d84ef11321f8402c80c7039b140c6f240c78fc2008c67d8b3b0396377a02cc331004633ec0db84ef11321f842c280c706a6379466b81b50fae073402c8dfe86635ccc4a393a6818f008c67d81b70e36066c27788990fc216c42c281cb06a636fc6618d250fae031a0e5d4710e7202f46c8867913a106de27788990fc2008c47b83cb036d033e37681c10046029c67d85b10b0a1c942e584ef112e226441991cb0fc221b46d887470cf601d426886f90b364394665967d0cf22b042218ea107020b6c1c380cf1b920634ae38330819f0b6c37c80cf031a1c4c19840cf8046371497180cf08e6156c1eb81cb02ba2f0a3b8c023183e371a392c3a926e51bb636e85cb014e008c2778d3f11321f840118cfb0b0a)) (q (ReplayFast.packedGroup 6 0x1f6465a41b38f1206cc1a882d117760c4e62683131afd0b463c481b306a211241a885391192226c90d82d115ca29f49558c4085a316140d682d088932ef45b9858308920f3ea3f8bac83670f3c22f88c91136486c23084bd15022bd46308165036512f60d88495a4f630fa0d8caf70362318a230c46108e72c94a278d2888d736e4a278b6e88c3232444d921b03e249ec58995ed152d117e22f8b8916ea49ec5c3445f977a14e42c18e15113622542248d1f28491126570833114f10e1670a889b112a14e420c8701070a1b84bdf8fc904d6509448a938715c10fc66788c2f197a2e644398cee87db2e746718b8e879f02845dd43ab86460c9418c925d240d00860108015001a00740ee439d84d2099c1328ee4870b10640c2908f11362254374872686db2dc46188c2115c6584c617433180ee073218fc25f1f690c567ff830b20a10b563c8878f05a90c3e18a8539061e0c7c5ed927b17b90c7ea5487bb18390c5660d8bd915ba524460c430f95c22b446678ade85ab0b54004835517762eb43dd8bbc85cf4f1450d42dd87923ec216ac78905aa0d5c05042d58f1e00241aa82a90f1e00241aa944f05ba14e416a42dd8dc62c9216ad44f2c66226c44a92f916290aa600c82a90a7600642c285b911362254154816528a253c4285893518dd0aa629a8af4850b038c15995272d91083627995731c7d07c60d78b27066234aa0d6c1f106a21e240d641f186a20d5c0d780190b0a1fd40e6820d0f1207c4019420d8b0a07340388b3d01e60f240a5420783161514b1c41f180ee2aa44398a9883bb56a4b0541cd8a760624897950e83970c7c18a84f4835b405c593417189064d2424240318062072c0b8803103e105c66a58031835a05c40188e1511321f84a3885a3112e1ce46c880c108c222141e48e64835b00646218171839a39540b88789299a06b20e6c1710f120e120b8c78902e106962ec85e11d0905c618480310b0a008c0b887391caa0d444cf830f072a14e470a92f71b221b646e88b411bfa20c444b88990d02057c16a883d0fc246e4689881d03ba081a0b8c58506a205c2060c019189100c63c480c11a9603040e68031030a16640d2927b035e161446492751292225c44c93cd1a2a1f846f68699228a073a0d2c0c1034a346a060c789018207349658d80818307340d280311caa1e2406088f2839b00646218019189e069401881850b3200644bd94cd18ae35dc57341a5834a07340f88d4a839b072c0d2c031034a08341a887890a7216140e6420d830a16644bd92cb0f120d4446492f72e2e226c5a088671b99069600c8031030a069457584ef11321f841068c732a2a48140ae832912a230e434c984108a25602106c4ef1136486c00c94d306a231920d2c5b30032047c0ff818512f60d5c40286871dc105c629c81cc806300c46a58171006208340d287892c26061400c85850b660b741428dc3230e37a2142c18928fe1c34b6c8dbc841b00c40b88351075505c658b8031806207c40e5803182e213bc44d921b113246e43f08897107a046c14281b50a72116c2c285a30e724bdc9ee8dfd079e364436c803102be0e74b8b8189268e0aa404f836d041a0b9c41487a100aa06a21cec1850a7205c46fe859925ee1ce46c8867927ba02f497f815f0db21b7c2d184ef112e16141e7897b1136486c44a828508b600642d9839d07da0fc416ec7d700120b721f8cc5718ce4d6cacf8357133e09ac4ae43ed841a0cb4173882b06a2315c62d87890972318c3538a2282e32c9429c845b030a136439c83ed2c665c5ca6692f71bfa364444c86d90fc205c4a3843ed8a7200642c283ed15d248dc3c48af687db0064a66835115cd05c60188739113246e43f08897107a06d4154817106d90e760da8585119222643f081cf2372225c41e87390f6a36421c2c3ab169a49ec5954335855e40fa198ca4709dd025600b809485a334eca1e8d8083e34b2c22441cd9f3a35320d9d45d15e906160c2878f083207340d9878903e22454bdf8db883e3423c44c919d03e22cca15fc0df01b22054ae0423d96de549459f41cd836606140e641b38f1206cc3c78419211e226c90d8899219a0d4411e8b2702ce496450d8dda847b423c44c90cd0a5e549469d9259162906ce3c7841900320d440d986e1129a2b920d9c019036507c68dc85850669073600c8c3e8397006462741b391962bd4a788c6e835b140459a41a58032310a039d14710d201ca0c3c1b7081e4b120b0c69f27220fc209cc3a92b51029e25f953a80b32d9416240518b6e554a00cc02300b204e402884ef003214ec0c340198b66006402c8205238a04e40288023014d014602c8050827306b402cc78900b104de02380e880b31e3c02c40c9847a33e2039c2290be501660648073034a13bc44d921b00b20594a2e84ef1136486c29d94631a760d54656405980b234a2064c07300322a9a039c1a52c2601cc02c8d2a80e70694b09807302c206942778899219a016492c8419179213bc44b91cb26de4d6438689a9134e16dc4d5873303820d9444d8895113246e429d81d50b0a008c1969277073a03cc422884b1086229440c80c9026e34849e381b31a4504de27788a30f96008c06584c3027204dc03b82d0819326a44d385b713561614486918f1a4203249e38d2282c30694b09801900b22a5a039c07300b2) (q (ReplayFast.packedGroup 6 0x5c443c780190b6607fc0e6858500320d5411e83131f7e0b2416a431395562ccc1988c6085ab2a04a278a62847b00646598c31289e2c020e6c351039a10640c28312839b0d443aa8003039a08f40188ba3299a2e8211ec3550f120734280800319320b54987838f15fe08ccb498d8909ee1514023859908e612f424f83c9000608cc02391a715fe4c3c1d08755028a08f4770895f164209ac18f449f8b6607fc585849e8a03000c00c847285ab07340018c990f1211cc1e481cd0f12000cc04889b112a22643f0899f20ae3e94281833904ce0574a808d110a724b7a0e6c1cd0eaa0b520e6c1cd07924712142c0b3233e43742bd41cd86aa073211ec37b2a4e0bdc28041cd8f1214d41e48509047a14ec521889b112a000c0e6838f15fe1514770807d178e0a1460041cd839a155e459899e839b1b0c2c18509047a09a429d80711486073444d8b7517122254b4145358792267c2c180030a6a0e3c1198d890a5a011c7308a430b3222648dc8b3b1ae23dc42a7c2af1e5114d64cf8fa5055a3f5429a86c3166114d63aa89910e663642297c2b122ee3fda285c3e30871072e19081ca8a031e7c280423d847a2b82284cb9d24f62e32281d3ed254a49d461b45019cc2155a27ad30f174912f661d8d0d0fb22c3224fca572c262a52239cba124f62ea210bc21708e51276b568ac883bf077ca87449596d62cfc5b78af50a725492239cb75179a2e4c5e842a9a89e0aa2235cbd1003236da00fc01f002203a4b17446196da0064570445f94f2061456244498a82523a0efd1df03bd06962f481a487c33634a548c60879f00645de430386062f9a1d5c49d053506ee2d481bb1c790e967c5900109b6402a1cac7d109060ae4536438598b205c41bd421797820e6c5ba408981125852013d0d72286009c1bf82fd042d0d7e5ee8be92ec62f42189d08f113243345d593af15990b8e4dc803112a50b46126818507e10a1e85794ec83b71c3437093cb266903262c08f88817f1604c0c40138bb208a414340038006004c12b835506ae00243c780bf0f1e1e441d585410f120b4418181db06260322168cbd305a22f9a0edc7910b062eea064d47517b1004e3c8878f0006004c0188cab0f12000c009803101920d446a48b231afe34e448183848193000c00980bf8f1200c40504013802602fc06481f7000625f41f083c50317250495a40c980260d440018953079e076c56f8c1917b62e1c2a093c9072a1fbc2a78895106e03240c541db97760d4456682e31759004e1e780bf06be076c0fb83a52f4a1e245dd8bbd1756160c29c801303365c04a6588ef0e121c348fe965d182238e495a41db879e1e242248c19179a306c56e8b85050a076c46a444988922b7c70b8c1c8893160ca668bd111c62dd21f0c00d045e037cbb243cf80062eba168cbe905a2523a1d5c3ab06ae2b2a1d5c79915be2b745678ad32ec62b4205fc78f017d0e5e00c80a0870b0e5c966818d28ee0e1481d439d803e004410782132c5e03a434c82bc817f1e4405f438591f20984c06436d85a22eb2189d4dd29950c0e60e8bdb179e20ec56f40bf800602fc1b6831306a20c0a1b6c003017e2eec189c35105ab00c45d78bbd299a2eaa05fc00305aa2eec14e87891a9235f45528d39017e35fa181c78901410b8e1f08b7285ab000c0188789175a0b445de9235177d0b465d78397177d09a6134839d1dba09ac7d540038f1e000a126c3ed173100962998024840f16cc05040038f22000a0ccc24f049a178c00b830280070b44103878900060d440504003840e35f41038d3905aa081c655800305c60b44103871305aa2c8c1d1819906be56a42db927f08320c4c0fb895b25690c4e2db818d2b52070455292f100ee357c8bd93630a8a190436b83ab11563654bbc961f13350b8e10387891afd0b465dd8207800600645de820705aa000c00c82d106a20b8c29d8a431136486c44a83a303322e2c0c58bac85c7006456642d180322ef400c82d0850b1c3449a423d8b062b3c29c95fd0809081e00180190f122efa0d8c70d0e6606c20f8ca31119106ce60e8b8715be52a45ed41b18dc2572c32f416b97ba1eec5e840038f12000c5dd80a106a20c4a019caf718e253d4631400382d61e2416a80330f1205ac0c281b307920f1416a81f10362000c1a8823d030a14e4464870d1136225490d872d0c8e14e42688ae51882081c623423d89a2161457b8c710a7223243eb889b1916225490d820683631e241e283c9036605ac0f8858505aa06c424a8af518c213bc3eb8165113632244fb948900e21904135843b224209a20d8c1b1192d07c62c2818503e20d440d687eb0a7252fc464975d047a226c07981cd21922254038815d0e521cb40a286d70c8209ac142826883e307c423985850e6649d45898b3d05c607320f8c1f108d50afe1cd8bac82d70b545c58789177a05ac1a88b73079e2efa0b5c78905aa06cc4f9835f078a56a41e48583057e2e245648b7512762dfc29c870d0e6605ac371975f1de6106425f84b50d4a2df45c093f31c9e127c19e8c58857f160c1688ae10fae0afc60042d1a4f62eaa15fc58312d62b845e8925b2a1e0734371838502ba226c0388545112a052c0a68727057e1904034843e83670b540d98cab03660b543c48b8b00670b441a8803319b50b461b68cad05a249ec64d42d19606) (ReplayFast.packedGroup 6 0xa6614e8298858b0b142ab42298452155a2dbc6930aad08c6118855685770aec2ab40d981b2155a06fc0df0aad0a3614685568aa7265c2ab450d8d42155a27ac19b2d71038e071855687430e848f444d98efa3dd21efce8b1d2a0a7c73c43cd8afe13d216ec27b04f209b41ab8d8b053a4c3c1e48fd307923b841e484d91f9e0f7c42d912311420b721cdcda12b762acc1508f8d09b640b2141c0e11369030e8389003055a40fa046cfd51f4a0ab47df403f8ce205aa019c0c1011a030c1a8879100661c34141803f079a2bcc636839b29a210642868c2f031a461c643450d86ae030a1e6c283073600cc3c890548737030c3c88add00660a0c01f8b8506ae2e640c4870d25e22ff4b6c8d08807f030c1ab8283018600cc1a88791078a230c20c93e3007e35245918cab1a72357c3239476807f56a401f42838f2235f20afd603035e06242a0870d0b4e0e6c1419247211a20e4bef85530e7a1cec46a815f0a1a1ca439685f9079911ce2db8472804f16dc01340738b6e01ca0c3c5b7030d203e2db9794900716dc47f443d8b6e10f20eec5b703b91fd62db8dea8fd716dc4f147d78b6e21da3e5c5b713351f262db89e88f7716dc4ef416d8b6e05b2373c5b70dcd1ed62db8e7c89fb16dc27e41b98b6e06e23d7c5b723c11e862db8b068f3f16dc6cf479d8b6e22d23ccc5b711c91e2e2db91468ee316dc927475f8b6e5a9238cc5b7266d0e9e2db83a68dcb16dc38c468f8b6e5d32327c5b72dfd17ce2db930a8b5316dc917449d8b6e500a230c5b7278d11062db864e87db16dcae443e18b6e57021d1c5b721fd0db62db939886bf16dc8a143498b6e1102197c5b725c10c3e2db924a855316dc86b42178b6e436a0f8c5b711e906b62db90d8831716dc347416b8b6e17ca01fc5b703ee0e8c91392b50a2e00fa061c79101422f343c886dd1775023604680c1018600645de8033039a49ec5e440c38b6e02340fb80c100660f1400c8539177a030c99a88f9112a5094372818a818716dc0608033011a00640e683c503ee2ef41b68941244e4ad428b8e5723161062046c539018200cc3c8808d039a05ac06181f1092a06b457241f1818200cc04681cd093905ae0b5830f159105ae93d849481872b9c5948ace811b030404680330f220734061873302d6085c27781f11b22226c3528679112a1b14320959f1a3105ae0608033018605ac1548b7300661ccc27781f11b22226c3528679112a567c15fc6410d890aa62db85830e6607341dc8b7712ee25e44ba8031030a0d94268859926b207c46c891a30d4a19e436b86e5240a319c36287d71846193432990d7065e2d1c634416b8182030c01981cd139e06b415f40c3839a023401981b307c2232444d88950b0a061429c870d0e521b5c90280c319121f5c1ab8c3081870614464889b112a14e438687290dae481490d94a90312372c41f8357197d0236019927b039a0aa40d940339b021e440198d7e807f00fc43840338f2200cc5708461039a2bdc5a081ad0f762cd2019c1cd018600cc046818509de006444d8c71112a461cacf8c8b0c8e0d5c619408d80662e241e285b703ee0734a6e89690b064ad43e486e501c230447c484b9011a3002019c5b7039a160c29c85ef00662e245ee8bd106be07dca2083a30692237c95a8c1123fa38e2019c0190065030e0e685830006155c0c4950f112e226444d88330fc2225490d83ed02d600c4b098b3d035e4fb41b28a03140e030c6c743ed8b06543c44d921b03aa07340d68bdd14364c440ae84192a2a30043eb835707d903063c880c116c638846048e232c2600646d581ad191d03063c887710182387c60380190ebd030606087911ad103063b8870d0e6616a43cc80c10f162dfa060c70d0e6616a40608799839a52a45eb81ad1b0d1e2e00c8bb48ee31e445af8b6115b2073400c8b3910e62bc23afce1f180e32340e694651b9d1d0e4ee8f068e7f1624b4a47138b6e3412376ce3f0d89157e0a5855f0f4620d436246e9a6be38c236ec30901411b6e63d802316fd1a6e34d92772abd15362cc953509ed035606a854c8db321646a746978d2e155a354c53b2a8d1a9e38d8211042a0ebc0cd834e8bdf17bc34fc023128117be2f789c08d3b084c107962f296a155a15ec2bd1fee155a2f7c213041e000c2ab8ff70f1e26a42f79535218e268a061c163039e030c28346879bb215dc2b3930f1d3d19ee2b295068cbf16dc109944a81f303e45d54623a6de46bc51245e993a20b0616085568b9b0adc98a42c3afa23f544908fb8854f0b0c15385568b97114433484828b6b14e43d745a98dc643b22abcb9f0aae2e7c2d4940d0046576c67d45a9973e008c67d81cd152515762c18ef08ab71ae43c9455780322a4a29ad69926fe23e436b921b3002459a0c8c1912b39142621584310a55140e7018023180914062cd869c897b0d0419e837a893f01b41a14473842651f21eac381066e3a8207fc0a501fd0e3e4f3835580322eaa198cebd004603da18fc0db08a62102189cb5d19410b2600c89e6847b05041ea924e84330f242ab41cd8f1e0d540e682c90006341c1a8823d04322bfc11985b5234e011c1e489d1028a257c5908d9d055e3f5210cc1cd06a208f40018d07079234a410c8fa4847b08f45cd42c986a21e3c16442d59a061062164c2c9039a2ef2164c1cd0006)))) (q (q (ReplayFast.packedGroup 6 0x6540828996882704fc24385e90e521f4441896728653075c2ce859508b6104a0cac2fd03ae159c4588487115e176430881950d890bf60eb85990b3a16540828109041e000c45a80e3009e18743e88faf06520894b39817d26461e4c107862b0d620bf4ba785e886530414084820f116a013c7d789912241075e0eb8441001e110c23580030d0622d4071857508a244842f4974f1cfe46441d681e9065224d4abf446b83ae11040078443037a135c086820f0b621ca411b84870b96175c308813f0d8a26944da44438c2e08dc34c444183ae083c08481b9020a3ebc0278041116a121c34a86bf092e11444cf814d03f207dc0f4879309361dfa0ebc1050212083c05d81d71f5e013c38941d7841e02ec22086c50c9a1844221827d020a0424007823b01c6075c0f4884a8887042408280bb044a08ac1078faf037a16c426b8285044a17a409f83bc88830414084820f132619b435280bb021a041408480f3041e19bc2b784430aee065400182270e323ebc4d3864d0c6e18e435a86350fae1954a73879f03f21e4c1ae834f0dca0e5c3a5846b178a2fcc56a89a92d8a11046f7446b872e1d2c08680f30776213c43a91cb0a9611043ba8c1718362b84b62846a8a97152c60d8c012b22304232ac8b5000602ec3378443021a03cc1c381e9126a19543c987d109ce24ec1cb89a90a96306c5708c01182212e48e8454b8a962ff4606870d2489152e4d5854b300e2f824d5d80717c526a65f98beb17de152c5fb49a7817619b43378577032a08a4113820f0cda043435d81050212038c3be884b804e212a0cac10d0212083c45884870e2622bc09f81950bae07bc4d2c77d0d7519be34188b1090519b608281090cde19b44b8499b85921d2c23d40bb8176145434c8695133637644228041133e05340fc81f703d21e4c4d1c6bf0efd266e0828109132f083c4c9c22b13251c565fa873f17ed11ee81d8f43054240aa05dc2790175104e01987928177042410780bb020a11ec34c8689052e04342d8871512e215bc2bb8479029a07e42094715841e02ec082847b0d321a2414b810d0b6215842b3859509020534209c1e503ee07a41c089971f5e08ac209918119760d72209c6950f42104c29587150f25265e34c8617001e264411d49718b625fec24bc20f1f5e06e44cd447b8b62530432b892f300a11ec23a851929e502ee34a8617041e159405d975b011e5304497847f081205346f081f70f2502ee4cf85750d32083c05d86bd107a193463c89710e32036c08281468177267c2ba820f0b6202ec29385290e32036c08281472196262c24b86bf0c7d125e34c86170af215d42b28689041e16a44db40bb8d32185c2ba8695041e02ec4b886bf18f102ee4cf85790aea15c42b285b10bc6265c06d8105017607d41ba8779092d267e2ba8565008e266e0278484932f083c11d89939f5e26461918319264525c63d0841312e126362fd841f04c5260ea468692834706240d1497f8e3a43821e6c70d0a725aba14ec29d079925f614e8a268d0f0a74731455f853a157a1b4c29d06d1155e14e8686850b0a7414245018a02155a239c4730aad14be14e852e803f007c2ab497badea155a013c0270aad004e0098556872b0e542ab439d873a155a4bcd4c30aad06960d2855680e701cc2ab416182c2155a407c80f0aad25de50085569007200c2ab46838d06155a02cc0590aad0086010855683bb07742ab40038006155a0b7c16f0aad031e06385568e4b0a743924835853a20d24bac29d27610b7e16f855692d758ac2ab4969853a34021b5c36b0aad0e6614e8398904f0a74413496399e6155a4b0c29d14ed257e14e8ce092bb0a74774494b853a252a4adc29d15810a5614e829492af0a7471b4953853a2c3a4a6c29d1ba51f3614e87cc926f0a7449b4949853a4e224a3c29d1da521a6434855685230a442ab49419362155a0ebc1d70aad19f633e8556927725fc2ab48099012155a1acc3590aad24d64c9855683570a740d54931853a390a493d0790aad24864ec85568d1b0a74346491d853a4d3248ac29d19cd243614e8dc0920f0a747604903853a3a3247fc29d1c9123de14e8e5291eb0a744f848f3853a60ea472c29d165d238e14e944c917f0a7445f47d5853a1f52470c98d0aad236e14e8b6682b30a740ac48d9853a5e9a466c29d1d71148629085568f7f0a743df48cb853a257a025c29d0095006e00d85568f171e2c2ab48c9b082155a45dc29d2e3122d6bc2855691670a748b048b1853a4c3a457c29d284d22b614e8a1e914f0a74ba14885853a5cca372c6e50aad21debb0855690e70a748cf48719262155a433c29d295d216e14e948690b30a744ab484badf6155a32ac6550aad2126b428556908b0a74b064843853a590a41fc29d11750f861f08556907b0a7471d4839853a3ada41bc29d128d20c614e936490570a7487d449b853a126a414c29d27f5207614e959a90370a74a584815853a43f239ec29d22c91cee14e91828e530a7488246a3914e155a350c29d21b9062e0c5855685730ae42ab4227844e155a117c22f0aad08ee14e823a85670acc2ab42b7856e155a072c0e50aad0ad615a8556851f0a3c2ab40dd81ba155a112c2250aad08d614e8234846f0a7411b4233853a08ca149c29d05251a2e34585568d331a642ab4693853a1a8a077c29d01dd) (q (ReplayFast.packedGroup 6 0x45bc403816a830f103420785270a86164c01f90f709a216ac109818707ee07041ba857b03ea0aa4253948d07b61b121fbc29b214e19cc9c584ac830f101c2078527007e05c42c9854309a216ac109800d003a02ccb4b87f507a612441ba86bf106e1b5402c4171a1ee164c109844f02e25564aad83ef07ee061c33982a9136e258c14d43f7889e556c10990b526f223dc05981112e9e07a4013403f8f221c943c680251ab200fc2ca844f02e20f5c01287871aaa13646ad40eb80ba197a01fc60b004a1e440fe90f70f1a00fc54e86bd0d0207f487b8def153a02ccaf18fdb22ba592caf083f701d61b844438c5f10961c0419288aa8d7b1a040598fdb2c96250438095c518bd1a0646794ef0827104c3408f1702623d72340c12b2ef5182e3c881fd0f1a009443980ed012a23dc00a800d0166101c0498b690d7e248c55c8abd0d023f5204ac87310565cda01fc7910f1a00fc04a860b2bc61b0c02c460b8d82182a317ce1917ee384ca048da48c1707f45b444d98e1a24e2075cdff1c0a242c55e8cd71422251204ac60b0e6900fe3c6802501d600fc439883d11ee103c203911311e626b425689230d7a2ae455e84d90d0241a201fc03f01d600943c385b3042618bc3e980410d8242c404a83d28fa703ac0128923153918be32b827d044a02845f68beb14e60484ba3403f84f602cc089806926f25d3caf188fd2c961844075878d004a16ac10987d3018e1814764803f08e65f6c3178a3d0ade1fac2e18def02f6340a3e9c5472b6a1c960fe90f68c5b1b04b4d4555831215042aa92e8804b1e343c380250a6b008c1c28acc8727008c1c98bbe8a67089c162438580462dcc5df8bbd0a6a0e12230cfc31f8e118c7e0438580462ef45df8bb92e7e2dca012c78d0f0e008c0128c51177d009661a8787004a0e140118bb9177e2eb41c897aa870b008c2c98543177e2b340c8c191175900960e08787042649dc0598111004a1184097816180460ee45df8acd176a1f4c07c412f8d1e1bec27e40258752008c1dc8c7f0b1214cc097870d1102009449c80f90d4a0f5c175925d18b20e149f9981e825f1b8493b811107520704011821315c2111c9948bd102ba1c94175919106a60a3c92e8c590cbe2e7424e955b045e0584893832b1ada18b4306861924aa46946004121824204ba457d15f06c5216e7858efb055a3bb2425ccd10982334a1cfcfbf073e3ca239ac2b10a5e03b402489da8c1719ac30586928e2b1c5439a424b8c2e092a420c0b310b6207241dc50d090d1c4e05480671f5d1b9602b88012b591a0e1af83828c5b1454b81403f8c5a00fa336c3ad12d1195655d801914e5172e41881488aaf22ec0a4454b8a96358c049454b80ba351a284c30f2d8113d620a809689b32a8c55b83d91571126e6f0877e892f16c427a4035883617ec01a446b8d7e04a69d38792824304a4090412f9e3a04cc097419986720662220c71b069d104e7e18f2b02463d8a1d3c5f721e90dae2c08ef0863f19a430a869285fb008c570429182ce272486289508507000c1894121949e3c740908f3c8373417c81582a32075042600c8bae81f71c640f640bb8bc211441b6401b841e02ec08480030d320dac14880e3065207e40a380fb0036104c13e87cb0cfa1df43c9401b81f602ec08480e3028e0a440fc832906d6000c107801b13761f2c3c983ad11c1006e08488b5224203ec05d829103f21874194800307c6006c7d6820f0f260c643d740fb82121a6407188d10176051c19488b5041e16c42ce831f10821c642b7845101f64484872876d00361f443af86350a1103ee084836b041e02ec1948699063e1f2c0718147052222d411e808f04fa1f440dc80fa83af2f545fb8ad5178a20ec5ef41b992aa17a4b909322821302ec08486950372051c24388d111621ca487282fc837304241078695063e02ec194878f03720a0c458878103ae15e43a387cb06a60eca0ebc1090d2a16740eb428382121a542ce867b03af1db419288e48373167439482370cf657a2084c0bb041e04240fb8afd0292052c0dc81d682130a0c1d381088827083c00a801d01b623c438981470b320bf21d3c1f911ba145c1d341d781760ca410781d703da1ca422189fe874f02ec0fc983d260e16540f686bf0fa25ffa0dcc05f03710a0e05d820f06520a0c0eb81f703f20426084879283af052406d81d68653011c02081468507110c11b824b8c221b120ebcafd1e7d042610780bb021203841d381d72ede32a43c382c913ce2ebc5de8df51761075e08481d7041e02ec07083a701b61ac414b8ff30efa1e1c1a487cb0286159c2bb855709061ca412b82c906a60e2482f84d91e0640ac409903a83af038406d848108f21afc10786170d120c3c22187190176075c12587790176083c4b88017010a01bc9ea8f3e849702ec10785b104de052c0f1877912e215ec12584d50f41075e99f87ca821302ec0a385b10212075c14184870e520bf604787d0850720fc35f8ca883af21cc268859909121a2441f874d117d042605d8147008217a413c8442817704140eb85650ace165408486990d1212040d5828303ee07a41c080bb1336126c4d140bb81760422141c10903ae1204141827902990a0e0eb810909021a6430b819592ae0532084c1d70b32083c17e8413065204243948487050620e46ea41098212) (ReplayFast.packedGroup 6 0x7940f080110d32258c087839d042e002c2a38657011259cc7d784d72ece1adc85591c324da0f940b689ca8017004434c810f042e012c0f481e103ca047c9d0800b06a6170c09a86c103a62502005c04b03ca07840f48011021e047c34c821727420e744b18251058a0af40b884a70502193432985c30015094602587910f0e07940f081e90022043c1ae8699042e08a452086c50b862034068897f04a103462ca85ab01a20e542b78451133214aa128c787023e0e742ca85ab09a2150c09a90d1101a1aec0b690e0842f039429941358d321b14329864d023e0e744b1800b0bd20af407282251481002e025811f0b2a16ac09a8117001601a4128848307f6134487082170af619cc3cc42518ade114426787d702d61b4462c4135825e0342087c5950f22004434c878d054a0a4408782490b8602f407982c1026a1f1c1898251176625cc56642c1823e2654128c02306262c646a78385084a37ba087c5c3023e012c008839d0f1a1e1c3c88699054a0a442c581e903c216542d5810f0582094421c850b08ee15ec2a5874b132a3a6a160c04b0b8615c408f8011073a1e343c88699054a0a44160880f118e1c240f081e90aea5eb42c5810f0772152e1c2807487732ee45de8643175d0e160118b19288e3562160c11f05822684bb342c180221a643c6811f009607840f487870b160a941ce810f0ae2170c0f287530d9e470cbb3410f92c616542f982c10e9e1d44bb3810e8583258c1c0837f1cfe0a3c1c242a5a7222922148c011124e114434c88d10096162c4b181e90522083c15282c118b239fc1c2c2f3021d0b060088699124e11444b1829b05810a96008804b0b1607a41488231124e15bc34c848703ca16ac3e8854303962de462c8c6b05810a4634c82c4821f151c32798048023012c0f08791023e1654087801110520a445248385054a52d41dc844d842617842f3866b1be10ee6414873d29690a9608f882914da181c22882a50493047c12480230fb90a9614b82a4870b1ca422184868523047c0088829052214bc45d94b485ef0bc417b835c8523047c008882904f224aa008c04b03c2004410dc11f1e5906de2f488e30579043e008811f1e5a134408f85950b5620a4087857b08a206dca5a88f3226617a20dbc4d10b5622fa087c11f105216542ba848507c64e8449540118f1a012c08f8595089e044400881b7021e20a424283e3275224aa087c543001e462c4e695328023012c087844f2ab61e4408f85950436004414888e31292012437384d524da1b4c365832b058f3ff407c4291889e165497f848503560f9c3e894b48437113c2ca882914da101c6a1404b8096047c2ca879104360a4497f421b8f22086c85a851303fa237210dc0a90f220b1c22785952fb6578c35f803f03fa20a410d82bc858f151c85b84070c5a10fc4e98d4285231afc0fe844c843743dc1ca409f889e16542a5407797fe008c6ff404b80ee1e3402587911ab101de3c68c350097047c3c887870f1a07f487b88dd260e012c03b809f1bde2c6437082911761027e6628c74809707f498387870f1a027c615804b1879027e04c81191d7a092476a40778d32047c0fe811904ae104c46780e501264ecc13c898f057a1b1433886bb0bae28f41fd8c771bde3af47c18f651ece3d8c4458f608097034c04f804b00ed027e025809e80ef2d741dc8a2100ee0b3477d409f80461654c1e975b013e086c4618b968437008c16388c317f601f477d40d38f1a0e12025c04b013e1a649c8809100be587c39980232f360e1c1c6936d175d027e00d887080970ee4189858b058e012c163802308b616cc81f8ff9043618bc15894b51e761afc82288bb024a3dbc04f849301a61edc264462fa07e1e1c011858b0f663dbc31786bf08fe4114b7181e7092630444618c0a8c5f00f4297860b82860232025c0230772165402089570e52259c02584432352121c241845311c6006c0a195bb1b4e2e0a2c5c79106c513660018362840f1e1c10344a7aece1c4a124c2490e1d0fde73c8eaf055a3a521acc125144105c63c681708677359c2608dfa830f38142608dfe82e300fc3c881710a26145c2e1937928220a6c8e2835c82e316cc3c380250f220fdc09795c50e0205f41ac812f0e0200943c895c50b661e1c1fb817d0c5e37bc0c385ab269229540b8848d1ffa39747cf8f9106ba0cec099852b23863b6c2078be482e31c340b841878b661e1c012879107ee04bcae28701042605f40c38a5506b30d642468f9f1e4204c47c841878f0e061c0b6835c830f16cc2eb85db0e3e061c1acc0a11789061e19e8ffc82e32f146d18b2d13de162c27092590c8221fc8e593950d8904be01f85ab042613442c985430f1a05c40c39379025e129c0cd852b02da1c5ca46879509220a5c1ac8a870c3a3fea253c791025e0d721fbc0a114e50d1e25484af03d23162097c18726f2150c2c9803f02e20d1c87b821307ee129c059811126725d3c0f4813b0d1e12740978c592322456a253c787095e1adc4b79277094d0fde2a185930426201c37d817502ee3fec21e861d07ee12ba253c7910f0e084c25388ff07ee12c61128360894f43dc2a184d10b5612bc25881e50a563b2c088868e87ef23fc35f82c4830f150c2c9803f0f22084c2938525081e10340c385750cea128c22b84cf26da49dc1b7835d0276))) (q (ReplayFast.packedGroup 6 0x7341264385942a02421b3c3690e5d0a4e33586170d2503c6439888501e20a4a1aacd0f178905de3358176835706ac006971e86830e8c9638fae861714ecbee95ea85bb002c07640f981f2605416e8355187d0b7616e87891a550b76a3f81cd1a310b1e1d694fe858b022c3cf89b4819f49dc06791c4848b100c12242c18422129a05dc5d901750aee3a383d481ef047c07b42b187262ec2152c93700050a56bab806285230d4cb2c4289aa620af2128c02f1319092616e8002836316240d8423d929a000a10ac6a71029074609f97f6839f084438941bf852a000a0d3c68b10d106461398ab082ef0a5c0014161842a1b340b54159808e0ae423f80ee826b164c3f9410f85460a22069c261103d03461e08876813f135c0ac407987ea4f4c9f4807785620b12031d4b50575012e011878d177a012c3b7800b02c1012e5f88c55009601e4c1e8077004604e41d4806280f31dbc06940778096312c2a1859300460642031c5430b2613f493b91e9100e0f6c059835302ee05d4b0f8169171610945d9404b8046328c625401180462ed4005c00b0022012c3c88a9c80231e443c6804b1ab2004403b818900c61c342ca879100961e34399807919722f548e384fb0a8649c203cc0630096004403c8def29a21e440258bb080f31e440258bb100c600443c8804b26ea347403180770022062438685950f221ccc0d790a10a860754025878700f20d4c6504079884a5b6436c4077809601dc6f78791307a012c62240778f22012c3c68d591186018e03187870f1a1e4470d40638096004400587870b2a018c0018bf7157e24d445a887103f239d40c487d91b4a089466c92411bde150c1f1807880c7012c00887870b2a018c03b879117ee33642c8809f190a5d6cc1e8e01034e37ba04fcbf70a821654c178cfd02ba37bca8a854300f3109470040778096002c3c3807680c7012c005878700c601de3c88abe80c71e1c025879117ee1644008854100ee39d4c178cfd00c60574af38dee80ef012c008983d003637bc0b38cff03a219e405e82b080c716cc3c385950f22012c10b8bf70022369c67e8def0a86018ca2483531b91018e0d7859114561fbc3f188ed268e535c0e7931b0eb21d6c0798387017a379c33c8731028e23c473f823c80971e1c61e878d0f0e14d43c68023177a012cc1e8d348097008c0058a6a80231e4458c80230f0e1e340088adf15c214d40fc983d11ba018c28b8387071a425c56940118f222c640118a5300171e440088b190022002c98390f70f1a1e1c3c88def009601dc5f594d11c01012e87b8def260e047c03c8fd11dc212ec04f8bef1ade534470740118016012c008406380462b6a025c023260e047c5a7804b148a2b32025c09f2e950046025800b11ba145c0f685772b124c1c87b87910b2a233c092810f007a1a6424183fb00260342005c063037e04d4008800b00961e4408f8125056628bc049801704920c249cf8291054a04ac7fc8f8f06220c2c823825120710a9618490031f320c44185907504a2414a148c30912da247c7c08251a20e43cc34d42498f0e1e440088135023e002c517809300c2027c0688257037e018c09282b30d32116c2d5825105223dac7b48f7d1c8e00047bf867104910a4609590712006407410f87f70ffe448c3d395651859094603086990f0e116c2d58f6f1ff23a5482190150c06087c3fb87ff22461e9c6638685208a196c124c5c313322852068c11f01a1018e0df86990022002c3c8811f057a018c11280d18132092443c8efa80c706fc34c800b09b203440318879138e3bea031c1bf0d32136409a8963023e148403182bc81a3095c15e903f1ef241c481788790cc209bc13e901d0ff241ba031c1bf044a170c08f804b073a04d44b187190d3200443c68787012609f4031939f0d8a034469b8a8722cd085e0508bf6837f002c008810e826b004409a800b021d04d634c8977042e1362087c11f024a0e6451740118016049408786890d2204d400885470016012c3c687870f22047c2ca85ab1296236c4ae847f08f210ec21b84ff256e209c2938519081206fc0f891570f421ed4b1186d3076648140bd827906a60b1a087c1350022002c85b804b0f0e047c2ca85ab021e1b14244848309fe1cec073852f037e1ca40f190d10d76102413c94e283c73a2c74a82a31d5d04d6008811f0b2a1b0c32b810f091213fc41c852e821f114c43981b68023012c3c880110016043c93b8360821f16ac3c6859500961e1c3c8800b0a8e1a644b180110b16047c1ce8977021e19f432581350ca21c641d981e311921e74b1884510f31078e2d585950a8e25dc09a83b303c60d0419b8251053619cc33a9417089a15ec15984c70655094615e930d1322231c7d741358e321f2c0f885730aee120c2198c29093e093a087c11f00960e744b1878d0f0e1e44008858b0d3225dc38c800b216e151c360810f26da1f2c0f890a70ae615dc15e88c72f5a2664a0b8319026a40a481c903b208e0d9c39b83ca826b047c09a410f8e3242dc2a3811f0b2a16ac0f1810f229a10dc1f182910d7609448684291823e16ac31a852b04a33a5409ac54b1329043e00b84d7012243444c4843e8023258c34c800b216e151c0258787023e16542d5865701120e7410b96731f5e1c6426b81bd21a21aec4cc93028017012c3c3811f0b2a) (q (ReplayFast.packedGroup 6 0x57e0048003077a3a4c7628fa48013000c79280031cce39a40ca81ab00120e7c30b815f0cf219ac11e81b3039a1e243c881f70aca49742cc9505070e05dc0df84190166104c533845f030a1cfc56141f7890a013c0ff41cd80061dac4ad41b3800620fc0d54195800606ac2ab8003073e06ac30b819500060d5c16141ab9faa153c7df409fa7a64c1c3e84009813e3b14004409f813e0c64004409f82be0024001809f108a5f3c42188b1039a06ac001409f90361b3419087670e0a22c42a64009801208643b3831d2a6d01168ba837922ad002610c815f0006027c2688599049a0f1c00485b103ee06cc031847f2f22011447a91ff105215e49a841b3849a00241e3821902be027c2cc80030a6606cc8ff85170a95002604f8219001209740d9c0030a66057c2cc84d108fe11d4735857b06f206ca12ec009000614d404f821902be16648ff85110006002433584d1117d093610c815f013e000c126847f073d09362cc84f702aa0c6c8a8839e813f08640af824d08fe11e424083c90832000c12e800922ea0de42998e69013e15eca35838c84bb0f1410c815f049a11e424083c90006539c12e853322ea0de42de454b917607d2126c3c9049914d61bc88848a6715e42b685730ace0ddc46c42198432000a298c5cb0d89148601582628a1f0a6c853882e8a1721cc47b888e89ff103c1af44fb908e0a02272cad500322d5226dcd5709b300645d844c784ca45ca253d17f0535110608988cf144106061d7844082a7054c0c0449f861e1dfa24ac77f2e565fc2220c19b0881122606f8532889b012c53c444388ba074c8e28fda85af5cac16b4433816602a4153440391ca17a21f8c0b721d50d3e1d1834e87ab032c2c78531292e0f642ac430d9dda3c041868f0e8797083c10982bc8783010485143b99efa118c7bb43b3808e25d21d8c747114d0e9628a85250872475a1cdc39b0ca90e862b197f887375e0426296f2873302b40774395808e07fa1b4c28906cf19c433282bc86a33e5c7cc84651e3d073e02e8fae800f001c0e7872904f209ec51f41cf86ce0c94003804f0c3a07fc26893d308b6083c2b784d70ac20894221897b1d2a0acc7458eaf0cc23ad42ff8685117244445078e4713d6073c1a88e3486cf001c0279121148209e451f43519d06097c18942e38bee189c08742a183fa5364100400785420c8c003420b9c820ec474a400785420c9400340a58416029450780552f31001e74a800711d20d4410784d70a32143c21c8437107a0b8a1a8c20f09a214642878aa308723aac4f5812b1c8d0b8e04383e0800f001c150c5190a1e0a84287851908710a86ba98436853f3a2c72082a11d29094e2688702836720fc001415f8792057c00181b30cd61e3c3498617049b0e7c00142498eca332a0d9c1b30006092430b895702be0534be38002848f40bc582903e8477130c25f8a74836706cc00141ff800608ec1ab8236839b0e6c20c41b38bca057e9a480031d8a0f2474b4115863658fa060c32b00673ff407c4031995222ec7f9400980060af412687670f1200c4004883508b600cc0188009057a018c1268767000620d423c955b08fe50143618e9d0f121e4406083a103fe000c4a58357256e09a408a83f1256e10ec4468a8d09722a2a060c063106a178c2f083df1cf61d4c4a9915680630af43c4824d0c261d9c00183df00c639ec37e83670d961b348ab83b3078a0dec4a9400980060af43c4824d0ece0f7c0318e7b0012091c12983b3057a000c73d806307be09343b387910012091c3c486130dae19e434986690afa030401881b302be2db460d8e2d192a2cec3f694d682bf0c249778a4b18322dac649870d2502057c6f983a11bad06ce1c397391b6500c615e824d0ece1e443c480031cf6018c1ef80090c261a4c0608915120e19a427484e50afa1b5c33c81cd1d96067c29583ff0a720a7c01887330eae23b444a942480631c3429c81cd0b4615f40d985b90062125444b889b2a4e507c08d83870aaa31ba14fc003057a3a7425a84bf0d861e241268767053e00c41e29526853f30048d28c1084a7000c07686f3000625743d042478c2654d49fe915706d1002600182bd1d3a1b0c3c8824d07be018c73d85670af2002447a825308fe091c0ff82c2848f545437987a1100a091a129c06301da000a004c003057a3a743618789049a184c35f876700c639ec14f86932c42030417184bf096a0c2405585790aee159c00180ef120e251c0e6803d2f76144c00484a904a622ac66e42e3857a09343b380030c261a4cb10830900c602ac36187890f2203bc4838915007a071c00483a104a622ac1f8429f8f120af4126876707650976031946b053d093600183c905860f241e282bd00c6097400180ed0902252c361878f0f121e441ab8351256e09a412682e307e20dec0c2831b2f210b460438549142909761dc8063057a0974240839884bb000c15e86c327b21e3c3c483a507720d441ca800907920f14195879100c620d41b48907122a0c1c12995271c625e441fe82d1083209747c143b9878a018c02283a507920c6c1bd835106ae1e4415e80030f121afc3c786c305c64f641d98063123a157c37443b388b600ca1d2c39501f10e660319791053f018c001841907fa56ec57d829f07490e56001830907920b0a1c6ce6d1ca2136c73b424d9732) (ReplayFast.packedGroup 6 0x2b412b8309043e073c22d952129da0de210fc0031ff2400c550839b1ed22c447768205121e28620e7c6032ae2087a0d3c1190263080c1988f5e808b0af439d88cd2d6a1e24022836e80031e1c03b800102620af435c84af0d7202b40d387891952103c1018440834f1ae426784ac82630af405696f729d9000603b80a90262000c1e582bd00025af40d3964b039e1774178835c834f5af40e681a7050107363a6954f075a3f6a0d3c1a701521ae4329830f241a578c19080e880030af403b80a90d72133cbed8131057a5d3c32d85e10e461ae403b848f02224e9c12a8221009200f40ea80030d72095c3c3800500020734099822394321952110c65b0d720f2c247807704ae1dbc002843d00b206f422d872108fa1b1413f81d50002076626f8ff1124a40220eacf0720e64074357903e839b20b47fc40019e1a3bd47768efb1e0a118c000413180ee01b440e82bc80db02a4b5e80452bc6039a022c5af1fe617740e083c50f120112002c009000a01b2094c04701ca20c415e4005800a410c83881311e9604ac7be81331e16002caae40059faa0024002820481af0024510409d90e64fca041c049105101b60028a20805f20e4159402d8c1a0582002c005005a035c04e86ec800b00bc0168067028e410c8388f7d00da014c0418f0b01ae047c002800302521b0483d84af092607640ea41299e1641a4838841d20ee10ec13583a4800b00bc0168067028e00144834083825200b406b86ed005e04a4041802d000a047c029806d00d63c2c83b904304d63ac48388221200e0af418e81cc8443444c9e981c3229104a61288429085e00b406b812883b30994803890305665dcc81941299d5e3ac41a18e86810700bc01680d7010641dcbc781468107190401680d701063df4abc86c481075bbc017c02f005a018406b84cc805f00b403080d71c7d00b6810802d1e16284c0029021005a3c2c01790692a5a41dc82182610c4e035c08f80770e524b24242402fa04200bc83b802d1e16035c002904304c2020c7be813d02823d2c2f4853120e200d423280030046334a041c2610bf6189c111880b1126192420d9070805f40840168f0b000a047c017900720860af403b825912be38bc110402fa04200b478580d7000a00bc5098f4a805f20f4001975320e20f5c23286c112ce0c8c0178d6703ce13dc5e183c906c21594094402f92ce0c8c0ec907c805b00b412f9042805b035c0168083082a00bc834825120ee10848384251800a444cbea8076805f1074838402d805e00b40159069200e3e6c30e96468107015c06b811f01061ec4449828b20ee094451c826320d2401c2fc9121064a41f2145c11f20861b9423c40d7800a095c82180d7200e01dc14590770ca6195c9db907120d200ec1698f0b083a3f5409f8f7d14121eac8918275204256b423c42d381ae117a145c0d700ee284c32080d700ee0af4785831d05163df406b9007005a410c12b82d326490a2e06b841900ed035e002811f0516035c785846701ae3c2c14584810bd23d2c8218257000a047c32b8271222640848349071028e1074418893d20f629343d540d7851612042f48f4b2086001408f808f04de09f4889902120ee41a406b88d31efa20c436240d780463f540a08f7d01ae41c2145c4811e96410c23a8f0b04de09f48109077051612167be81411fa911d62408f4b04521224002811f04f609b483b902108ea208a240d043023e12045098f0b04ae09ec13690772042189c02b9566890312045098f0a89031204002811f08cf119c83b82570c4e094445090691016444c4588893082a0c9432485f920f912068218257000a047c32b883d04e25f54785902120d2015c01786c120f641c4ad6841d100111e6360907a88eb105420f83f920d1119e1369020800b002c00283c8883304fc7ea41d599aa008c5ca4005883201dc00481d50832401c2338f0b10e241c422d811f1d5e410c15e847504ca04fc7be831d0d8241ecb718493000a1f043e2879b10fa331c2649021003209d45ca447590e2002c15e814b103a21ccac5866d0f25119e20c845f942601da20cc01b00160f260048a68878f0d9441b404591b603b4022915b07190f161d6851d0a3622b49b643a59722008c668439f8bea332a1caca611edd0e3614c80ed0016295410283bc86f328bc510429985320af21b7c20301190a6603b80ed015a1a8494482970bb2252406088cd06ee1cec46d829901ce0124413800b00120dbc3628793074a21621b7c07701da02b43509289052e179c4a480c1119a0ddc39d88db0532002c4a5895d00121b143c987c90a52149428581f506af0804046433785f23a02190d7db089e0462004c3c900110c7639d86c4860f084c25483d3081e197a14cc33706de0c1c2f3829885ab1c64ac442c38c6a58ea0e7c03d0152073a152ca6522d909762338a0e849b09e4584423d816e129a10cc05b223907fe100801b040907de2f185db065e154a0e6c02d1695070e28a93f4837f386c0258d588367244c0b54195803a21cc07886a1038615ea0c2c439028e013c32f41778a0a06e2081c8bd004624ca080c27912ad001608080050205057e37786f502d50026004815f269200240af8003011a05dc00180ad11c6548c191817d0b3208f433741778012057c001808d2a46011c15283950e5208cc4be8d7905a9))))) (q (q (q (ReplayFast.packedGroup 6 0x438d83af03360d9446080611b060ce499182f10b9d07660c7823b0d4e06040ec82b7ab7a3b24319861102d50766004828305a6262c784807d17e213920c0c3190301063e004823b00021e041b2838f031e4e9c160846b0d8200141b4906f0036444c833846303b2140ca668c348477002416980010f021a9c1d7819b06ca1904323828306a6063c9d382c108d60b141b48ac70036444a000c781024a008c0008bbc824b1e1c1314119801204645f7400180020426004878713cd00c60048d171a7d000600c8baf0002002426c400180620004022c6bf008900061d680008063160c00c85a305a6042401884b92aaa2b3444b889b112a486c09286a52d6a2eb4754867e824b21d420084b90032168cac887070aa203cc2389277175900c600c83ad113a2eda000cd171fe632a40008009042600c433582b70b6e08ec28480b3024a29c2180c00900462ebc5d68df713cd0bc63fa800d0a1d0b4e5a780091a9d0b269e8835e858300249d3846b00890816004820485170024145429182ce0f52145c8af0bb90a0e004831284df40fc77d841d2079098e00484da84b300f402080768487094480a82671fe100c6018883e844300243a687470f25087e36986cb01810876004879283af00240eb83030f520eec427885110aa472c8dc91fd043a30142718c1a843b57ac9998ae08413002469741d580ee07542f441d980122fb400c850283ab053441e8530830f00240c386e10675073e0048d58839b00244f341b78012080479241a780122ec20c8c965077905fe15780048263001419a8f468233008c00c8e0a82271a5415e40958e6e3a22036c3151f29014e208852b00d618fa014c7910f0e2a74011844c80070cbc6f08792800300043c48190800301140bf80b300020464af1964b00da04c400180050ede123c0229045202a088446288a51e7600047d68095208e069c2ff8b48800701140bf80b32c9604c4089805300020464036848f2bc61dbc00280031e1a3bd412182611e125d447d68319036d000e022817f016604c4089805300020464036800500521dbc0e6824300063cd20e6cf4d00071e2409680028053097c08c80b3022601a4a2f800100da123cb2595e3008a05fc00290231e6a3bd43c482af025a00a40988fad204a17fc0d3846914f61ff20dbc2090cba18a411086af118a3c3c78085ff0d8e24ac4848864832300040228131043e4e9c0c885dd06320d6a0c8c21f008a4e9c0988787021e136c0118995207607a47df417f843e019c7ed93a7039a09542f0974e8263000413d813080db0acc0368a8482630114362410f85920e22022c001041e1ac435c81910f120114087811910625d3c11482250bba18ac17c835c821f00043c480450ff60d62022c6c10f12064435c80010f0e00142f48047021e410481f85f702620b04022901510a63bea098d029207e095c7b78a21145e09bc80a90f509761314b53410f8f1200140bf810f05460e54098902e821f05fc3608191000209b408790311eda404c817812b2ad1043e2f4804704ae001408781b710263daa0dbc2791de9043e087906f1ef604ac45b9118821f001433085f70c4e034c0878821082a116c7bc8849077105fe00085e9008e1b040c882570d720014160804502fe3bd40ea8ef90bee189c151866101a6043c20a91410e8505fe35c85e92a1a01a43608001008e0b040c880a92ece04643be877b0f121e043c381b700a63fcc0238257041e08a4112862b01f213543eb835d065a0a440bf8205121d05fe0bf8545223a407c80e8421153d05fe52c8aa324a605fcb3841918f121ae418981912af201140e781d904d624620ecc1d504be1b0480f41d58d823c220e7d0151df61b0410e419186261ad400087870d8206441028fbe8323073c5108261145e06441e18f6a832309840958125145e3f440c8901c839f3dec837813182562882022c05d1622223c2f440018f0e07643c481310001000e5448023132900063c3800100061e2403b8045057a073c4608312839f02b4141825b1d0e261c38d96b50a1d000e000800300c238fc0e7400383aa000c0ec8ff11ed64054133901f0d82098c8118aa12039073e3cb917d2d6a0a22001c0010f0e000c0e7807682631ae409883688007094436082510f0e01dc02281d90ede001413182591ff2411481f86030006116c231952d2079096612c8f6920122a8480142638f0e01dc022803d03b25bdc02c4251a6be410412c900483b3075400081d90d7255e403b8b1104b507660ea800100ee0af421981d904b65e3c46042238aea4e9a110c65d0c521aaa10fc74d0e4507661e58b112c9656c436289a10ca208ea0eac07700021e1c0e7c0450505069e839865d03a9000e32e862927861a12000c0770f0e000415e80450006069c1b481310d82073a098c5f10261069e0d386c4839f2c4427d41a7857a1e1c03b8045079602b432980010006069c11d828f0cb6179c1f693a70cae088412b876f000a088c22d81cf01f20c0413f827503b20c320e7c003034e095c0028309043e073c804423b85360c3c9064223834e5484a768a2f044508863c38077008a0004362864d0cae194c3c082bd015a000c0d382510536196c12b800504420c2410f907320120e6c01181cf047656fc5fe4251851e00b42ee4221ac42445c2ee829a843f001432e8003057a) (q (ReplayFast.packedGroup 6 0x67e20684af0aea15bc3c382c105d600fc62c814d0b8604ba0c3c8ab05020a0a029c40d095e16ac295805303ca067a097c009081a07a41db871d227e0d2c31f4121847e158c2d5856f0662018c2ba85d508ae002c02295e106b60a5c34e878d0d7e1e1c3c582f318b209a42e282d9028e00a4097812107ea061c09642d980120b62134c5130b8612bc134828106a64f7a0c3c0090ac61e1c2d585c5030e0b660f482d90e2e0eda0c3c00900c60094af082d30016051c2578029007e103c93b8def030e09541ec89bd0502334a16cc0090ade128c16c81e90a560a0c1db834b050108fe198869d008a5784169800b2ab60dbc2db878b047e1b2c45483f5158d08fe02295e105a6002c1ab823e86e30bcc341423f80121afc256836f0b6e12a428c85270a26556c19880452bc20b4c3c3800b0b5616cc03190e905b20a0c14084d306720cfc1a9837f01f207041b8812d242601b436e82b0825b018c01295e105a604b411f437187ae2b1a16cc257224e22aa11fcf2f1e263b3c77e8f111dde191c322823e825b018c01295e105a6282c1b882d90c8e191421090491ea24034096917285b357841698063004a282c1b8848f1ea6403c8259081025a099416c91731032171c2e4889086e3107420f904d1eaa40440968609098d0dbe00580452bc20cc41ad878d0d261854189435b85a619ac0318357a2262b1a1a8c0f902fa3ff419c8c5284d309a41414331808a578416987df158d01160058045007a1afc07883312aba28341ce83d286630b74078c13d02862da204cc0ef0a2655b2022c0f10132010435f85b7008a002c198943901264e8420784ae8663002c2c9854306621b5448b4331a1620174528409981e216dc34b804500521e1c0058063004a026487b943905a628ec33c8def196206c204cc00900c6009434e86bf01e216dc3458697008a19e43c3800b0b861704198804322e246940b882d301320d4c6f795c7036248846ac41b18012381c0d88e04830f002416984c1030e2d449b18dc486630cc402e8773267243a432f849d0aea39fc0b84331a16212bc207809281e31afc34e831501e252d218ac617020102e60808062808b011430b8101008a185c35f87870172072e0258c3c81730024020878d0b5602e46d381410b8642c425785250a3209e450b40b9801256943c3800b0b6639d45bd870d0142089414180b921ee18140a090b0817300246418c7b0b1a50e43f983eb09325aa4169404580121a7435f95a50cf2018c01280f10b6e01140a08984808b002403180250d3a1e34ad280710f0e052485885d3095e12b42e185c105a60ffc05c84cf0a7a0c540459171050637bc32384cb008a169c38681b103961e9218ac009095e103c28c85250f0e16ac2d98a17004e0e1c1db835301f2085c05182f51905028e00480a308922b5217ac00917ea122c5ab41cb990606245ab40458012011473a40f18cd60a5c45d800d003a0f4a037c00906a22d42022c0091c362fdc5ac81892631000e00480030d2a011400587928007000c4f680030ada15cc2b3800b02ee0af4078806e83731cec15e40f1838203c20bbc0090e5222c40018049008a15e42bb800b02ee06e43fd81ff077906e6004800b0d8a1e4cb3990e513f105de05580e6808b0024001856d0ae6159c0058177008a1ca40dc82bd01e207041ab41b982ee0114394800308fe1a2418a806282ef0f2c23f869c808b000c2bc85770ada15cc2b380450d121ac433b80f10012011434486b10006002c0e0806f040206ac48186c480df00241ab4045800615e42b685730ace0114348861d117e0af2022c003062a1e04005804508fe0af4458806f0d8218ac3be81b906a605dc179837a82ef0024087817680df00240018315008a11fc15e88b10156012418785790d8a59cc3bf827d04e219343e8816b0de645bc93e82f503963ebc289851706e201ba18ac5790ada15cc2b388be808b17a403186c30d7e22c40018567064604041368319064a473c3d08ead03aa481c3e840038012002c0018331008a1a5418a88b106de1e4c3a6877906b611ec1a9810f0a090d6e3a6883e862b000c022800b06b60c54a5a436f80120c842fa913283ab3ab48aa404580120dbc001800b008a006c10081d4808b0024001800b008a080c0d54045800623441b788b1008a0c94944404580120cc40058793008a59cc000436f800601da198c72900060cc41adce6b00ee0aac89943318e52000c03188d100160c56110883e800711f423f8315066223c4001872906b50c76108963907463c8a001c47f00061874307831d0579000e198847d08fe23c418a800306b71a8415e4003801211fc198847d11e20c54005801b00061b143bb87930e8e0ec41acc3b5012a06e2001c3cb00050cee1978de104390cc6004847f066222c4192838c800700243268002866b00246a9433188fe0124297431588fe0c541fb832189a2001c3e84315801211dc23e85f50af50c467ec8fa506223e1a189cac7060710ec169417780121b143c9877d02ed0c061d183b685e3089414142c599d60002160c1c10752478a0c7c0091b4d00063c3818f0f02000411dc36503b3098c01183011779063e0c783530506000438d83af03360d940ec823b04b602644dd850f00c604f40a181f2847707640008365047656f43199725051108ee0ec82830476) (ReplayFast.packedGroup 6 0x24e005804701d202a400880290b82233a008c00b0022041c0d88137008a1b140838011008a042c08885e90016004422c86b70d66041c04985ab08ba043c0b8410b808a05ba083c093002204dc10780450f0e002c2d5810b0d8a1e3435286b30d6e116404c8141027e57842f4802508ba043c0ca8229044e041a087c20f046208bc083c35f0b510266ad290f721c6063c16983bb07360e3431187f2812b46bc9b740938022002c0498107033e004409b804500dd024e0088137008a002c1d9806f8d8a20c42f44011802201bc16e806f0052004409b80450d8a024c10785ab0bd2248c10588ff10e60dd40208527081e07c401f406f812a004409b80450d8a1acc3c68093041e002c04c85e9028e0524012829710e6023c2e181c5093a444c14e822d00dd026619480992bc2043a04cc14301321712087d113158e0b4a04ac011026e011436280930f0e002c2d58729021e569419483d50ff606140f182d3012a15d425585130b8a050c56343d58d6601142f4814711fe0a5c20389ba821f004409b80450d8a1acc014810f0bd2248c47f8297080e5dfa087c2dd0023024c008927700e6024c00881c12b4a04dc02286c50d6e1acc107800b0b5608a411282270b5205c422b80e90bd10026004810e85ef002417b41ff801207fa1cfc009073d040e00481028793002438a41bf801206fa1e2c00909c9068600481a08543002415040cf8012033a1aac00906a90f0e0048e1a842f002410b43bb80121b6a1dcc00919010ede004899a876b002472d43a58012140a1cec0090ab50ac600482b08737002473a4395801236ba1c7c0091b2d0e360048c82871300244854241801209021c1c0091d1d0e0600483f286f3002420b437180121d2a1b7c00907d50d8e004849886c30024282435d80125712101c00904050d6e00489c286b300244df435780122702100c00904010d460048e068697002463e43318012382a183c0091c090c060048b5085e700245ab42ed80122d6216cc00917a90b260048bec856f00245fa429180122fda142c00906c509a60048d1c847f00246a8423380122c62115c00916f507f60048c4482db0024576407380120d82029c0091ab5004609b80450d8a1acc049820f002208a41138053095613fc24e405380a6024c09b80450d8a1adc107801100e608a411382250d661e343c3800b08ae12840b6870112260796004835c82db002410788a9150e0584870830118b1014e0048011026e578404781fd21c500460048137008a1b1435b86b30126083c3c3800b0022101c2a3935d086e4f4c30e912102d613b417983b718b1004609b80450d8a024c0f280090f1a1e1c169800b0c0a0a0c008822b0d6e1acc10785ab032a602c11893d1055205ac2b7857705e6014c62c87fb076e05240b685c3142908ae00483290d6e1acc1078787028e1fec0ca8231055205ac71983710aee4f42008c0090f1a008c02580111c365acc60b41e585a604dc0f2822b0c8e0a0a115c02905a6002c03d828283cb011400580412efe03a40b7c03f0bd101ee004807b1dfe5d241668d50812b002410782370466176445f8e330aee0b22049c137008a1e1c00585ab0d8a1e3435986b7012a17a44b7829b099e20dc28c840f080e003405b857b2c465904454816f2b4a00a4049892282df002c88980450bd2009401f8147012e08940374095801201143c3800b150a025407695a506b1025600481370f0e002c0b7818505a6444c1418647158e296cad28143076a02547ee4185808e578487190af028603a20b7c009044a1e1c2d980a11762012c5df4137801605bc0c281dd08ae0794014822b04fa04dc491422b8c2219644c08631095d0796004818503ba11542bb8575001605bc88982d30c22083c02287872b4a174c32c825704fa051ca91816b00a60ed404a826f000a3c0c81588131ee9077636084ac830b1b04004818503ca02cc0ee85c50a264de414b974f007e05c48e284b083bb07940c2816f0b5600fc0b881e1022207a4115857510e6133c1178e7f03b908ae308955b0952196428c8285044907960f280450bd107960c2800b0363011c3c24185801205bc3208787001656943c68185027e43dc6d386db1cea31d45bd84990fe60fac2c794a6833f011c0774185808a1e340b787870b5617a4012818504f60652037c00901f21e1c00581bf1bde12340be844700dd065600485b3042e1c3407c800b0c0a06fc6f7848d28f506160858611030a1964ade89312ab608bc2bb800f0cbd06164b5822b041621cc0ca830682df1844022800b0cae101c2a390e30d8212a4257857708ae05bc2f48873033e0504085800f0309067e36084070952011400589a1041e193c87184af08ae05bc2f484cf007e05c4179834682df011c09f80e8825f09c415b40458d860112096c211041e061a090c4c10521014e004838307020be41db404580160114af082d306ae014a007c0092c8e003c11c8fad06320bb40b74053847e115c2ba856f0ac6002c02295e106620d6c3c687870b56018c14b85d50b6e061c0298171029a051c2e181212a6a501488b82d918b1048600588a906a1014e0228187047e158c2d5856f0662018c2ba85d508ae002caf0835b052e00943c686bf05a619e43c381210c76067c029854307ea37bc09683d90361014e20684af0f0e17140978e7f00a5))) (q (ReplayFast.packedGroup 6 0x230412d8633026e00141698e592eda00ec132807d20063da40409000807700147768f0710b63c347878f050cba118c01d807f06120c348a990ee82df04d409f8283028604dc12d88c10d8218cc29180051d323a5481f8efb1ede411443d903d2eda437c21787b8826f259436188c0826b0a0c7df813512ca1b0c08341359f7e0a0c09a8ee1026e1b147e982611c963ec209bc1351dc20a0c3608fd7026e00bc1679056826f001432e8fd1027a3d7c1de8fb901c645b4a9688171f9e1e9c51b41359f7e0a0c038826b04be3f4c7d88633224e052a092c3990579048612f9022823304f457e803d0b6203641f0871913aa2852088c2510486407a087ce7b07be1d8c057410b84b60a0a083cb311f4903c681f9041083640f2074c1670345027e87b809e8147018c73582ab12b50286039822503c9026620382d2812b151c16940938696008c5c0407ba05a40bc20e841b1df240c441e86c305790116022800080f3583c25a85371131011602283ad0f0e1e040ec4045808a04943c389e4808b227420a811f0b660064022811905b20f14388818d0f020adc2c18e152622487444b889b1bde20cc44a921b0a8a4c24acf935b28921b7c290833300f20b6c92e40798b660f1400c82d900124c446f7918700f60b22022c0450f020f3a022c0790bba0b6c00c8df9082a047c5d68045159901e600c8df9113a1e0403c8587181e2f6c56f807b180e461c8ea8c1480f712d482d40798b660022022c18d0e2238542da830b112e226c36f8833112a486c19992c10a4206a201fc3330bf21482014ccf5047d009613f80728023002c3c38045002200fc03c8029057a009403b813d01e2050c352878d00f612ac2b1809880f743dcad2840705a60e040c783bb07361fcc1b1809509b901e603c82d3023e00fc0088045001601dc2a384072ee20a1a03cc03f002201140058415023e5ee403b406b86ca0a2201fc10705a6024c03d8025002201143c3800b00d614b46f7878d00ee02f401f8641014200a4ad280a300f20e3415b830705e60e240d788ea814337bc0748079021500fe050807b00d6144c3c386b712de1e3428b86a50022002c0c385bf0b86026401f84432b1101e662e807881470a441768d6d0736059c1ec842280f31b8438680a280d70284035840f0a321494293810705a61a94049807b004a00443c385ab0b661e3436081870a7a547c7918353042e0d74a6481be80d701140088077014201ec47f810f01be569403c87870d6e25bc3c6828d0d66024c10985ab0d82061c03581110e02187c0d9411186a60bac106856f18b20d3418e406b984e074c12a84ab00d615bc62c82c30a55043e022801100ee028435b807b001605c449f86c1030e09541a98e3e80f3041c049800b00f1041e0498011008a002c20385472d1a56d402480768143024c03d8213014200fc083810f05a626842038547237642c4871864f2e9e0cdc1a3410f80f61e340498025014237bc01480450f0e002c074870d0216317437082bf0145041e03d80a1007e00a40498025008a1e1c00585630ace165c25493f30a4e0b4c2e081ef070e37bc083810b856e0c1c09082f2820f14f46f780e9057e076a074c29105da04846b640a3a81613841ec830102ce0b22050c0a10b8202842b193f30b2e15f4ad2809300f6009402287870016063c1cd813506de0d8c38682bf28150286022807b0d8a1904ad28093004a1e1c005878d0142438c0c783811bde0e6c1b7836318ba529a050c0450f1a01ec00880a110e601dc06f86c50c82133cad28093004a084c3c3800b0b8604fcaf88def16b612bc1e983ff05ee31641c380a307860a4417687f10735028e26585a70e1a5eac3d2838d03120bca050c4a9095a144c2e2813f00ed024e0088045001643dc2a180932d1a46ec36090b100ee04fc4fa40938022011403b85930f1a150c87b807b004a084c3c3800b0b6602b4a1a892901de074484185d32b4a024c36083db03ba12bc1e984cf081e05d401380f9042e0e1c05182f50719024e1698593001614f403d80ad1252420c2a194350f1a13440128213002201143c385ab0b661b140c386a5214e024c1ba93d1027603e41df82170e623bcc37181ce812702b4853800b21ee24a484195a503a2174c2a18593286a03bc3c385750942024c7fd80a10de61bec23940a18a86164ca1a9151077e0544613834d21c1024e2508575015a429c0058929210656942a18593286a084c3c383f9265a176c0498383077d024e2a184d10b561a3c03590e106865c1203dc011008a0af2008c0e9012600442e0814d0022170407480a105a6024c2b1955b008a002c01485e902e206ac112823105061964323807a81d3024c00885670ac6011407484ab0a4e17040f685e9029200fa074c041012600442b1955b0b26165c10780450f0e0174074827d0d8a01bc2f486b304520894059845d02d605c438080272b4a244c61340e98082025c050c00b0022164c9e98563080e151c9f986c1086d024e00580110b264f4c2b1809326ba5574b464093801600442b185970f0e0b4c049955d095a1a9405095a50286063c1dd839b071a188c09a40a18016024c13c8a5a81270b4c008800b008e165c2be87870b66024cad280e9123a04fc0c783bb07360e3409a83d900961c34370822b2816028432382f081d3024c00885c10295) (q (ReplayFast.packedGroup 6 0x1dc1c786c50106038caae82bd015a297c08f809b1f523d8c7f18fc32ad2099c7d9828300c20d4c990409b8772020c03b80e307760d9c15e80ad079612fc25a82d30126174c9ae839d0ac61d7c068408380ee0af4041885b015a182c413408380e2001a03ec415020612cc03f405580063242028cfbf1dc209ac7e94049976e008c19a40459cce256a003c05100aa01f4024847f0fbe18541fe84d10a8a03b4486890701de02ac041851f081210a409088b30b2613a42758007008a09b4060833904a9020e028805500fa11fc07687df07fa1514497800680ff0cc40118c0c80fb0154361831280ab015406b8051145e01f4076882902525a6c3df407d80a2015406b8a2f01520b4c03e88e3018501f602a807d01ae014451780a90266238c42d407d81ae28bc028808304dd01ee1e2816c800b001481f80c30546548c817405580f6000c02880072982015203dc05100f601f43628657000d01f602881b900f6014403e872904ae195c136801a80fb0c4ca60883880f7014402a80492226049202ac2d300a2001402a800b04de0ab4151807b00fe01f4a91900080ff548c776405585a601440038257000a0c4c13786c1055a015400282ad05a601fc20e8903018501fe1698257023e419483590010cba09c480d8a5d10c6008c25c8bba80fb014420e952301850156776827100aa04fc770405180fe0b4c04d8051000a01f4098826f083a0abc7a2407f80a201dc04d83130c2201fc2f48147013a195c0a68235046e17a403b943103c207a418c8840813b20c404e409b8136014403b872900fe051c32b806e8137014403b80032225020632582d280a31b0c03f81470102018c30b829f19da1a74189804f116203fc88993d3038615148aa809b024204bc89a8051027602d41cf412f8d3a0204031861701fe0c4c9e991130a8a45540908729053e33b403f81470386026c8dd8257029a1a4c332801b025e19a42c9820104820b5c10e412f8162078408e41218aca199c197898281ff000c18940d38ed6028a040c6c3010201fa04fc59d07621db203fc92b01ad01f677d82af1d99015e10281aa80370c4c02b807d008a1a740a68147003601fc03786bf0c2a0204031804f22264f4c39488b1038607542a280890632090419d81b70d061dfc1db4081828e22ec037407f8626015c03e80450036051c0a6869d05060a0430e804f22264f4ca9e854522aa022403f86c50bd202cc22e8861004d01fe189805700fa011400d82830502444c9e9854501124554a9e81c3044a013c30e8147029a1a7433c86bf0d2e5c7c3c5807f010204141004081a2aa05a408e81e9004e07a499186d305f612541cb81d680ff434c028817902aa12441008241035a473c1cb834f03ad006e0018871003608040a640458626011400180e2808b001c140831322264f4c03f8dd902b20c8c1a9913508960804022821c80ff0c4c003828127a6444c30e95110d8a02043e680d900fd02061928323063244d43d7821c80ff001c140807f02961b14189911327a6151421f852701124554a9e9511009205a4077822501021aec3be81f104010206140831322264f4c2a2843f0a4e1ac40e680290b02073410081bd03ea098c1cb83870d522b3203fc6c5000a001c140831322264f4c2a2808922aa54f420a9511009204fc054952301de04744da877d0d76196c7df8fd31f623ee42fb80d280fb0c4c06b8a2f125601240548187041e01f488993d32a7a1514bb3816880fb0c4c4958a2f01520564002845b00060acc03e807f2082405481f885d205101fe099901d20de0b8c817407d9df63bd478482e31df1015e189800b00ae444c0c340578f1a002c2d58313082a151c21f851900fa047c1418187009e027c9e985c100fe04fca918081000a02943e681e5065a015c77d8ef51e1255a476b405781fe015c88e904120520e9c7b740ffa02a3dac4099012814b0c940fd4081968a0ae4333868c80ff0c4c03e8187013e17040fc800b27a61874141812d0a8e10fc205851922aa1e1c3c680110b56051c03f85e9023a007405880b5063e15ec33482250552588ca94407f8022332203ec31301ae28bc495800b13e9015677a8f0d1e0e246c76b40478292104c06b403b828a0f4406b403983223a5a015c029097e0732003c03b008e0a0c09a8143026e0f2c7d6800706261ca4890861d01c60c8c18c86c522264f4c3d79167226a0872003c03b008e3eb41418135028604dc09f811f0c22129441c802f2c8e0c6407180390d820c241e58005050600ac0038f0d02424112003c611000a01f402a911327a610bc3259167240e001c19d83a10a5245bc0b5407d9dae3be407f8ef480730c6418486112c8e0f2c0028633025e148c36084150056001c01c8f0d20d640d4330807e807301547828ed71db21804231803906f9015632e807d00fe3ddc02a8a7e80ff1804231885f0e8101f6816887b1ed9001e0038e5f0c224f4c86f842f22ce481c89a83a1061e0872015d03f1ef240bc8398f0720ea3e648298661141e09742ff86c70056053c40888170046029441287cf0f4e21342e8895905d205cc84d95af0d5900ee1418135028605bc537813f026e096c46086c10c66148c002803b21623a1c1a2807d1c6a3b5c783885b1e1a437c07184931e0a118c6b2407d84ca400c7b48e792012437c43d90008077) (ReplayFast.packedGroup 6 0x4fe09f80d68117022c06b414583f2035a09ec13d01ad043608680d6820b041406b40d981b2035a06fc0df01ad050e0a180d68283050406b405781f6015a01cc0391e4904ee025821c801300241b040bb8bd602ea03dc01900f504de1bb823c826b0a4c15a4133800a07da097c005107504a6002893a824b18443f24121800a143208cc41507f5045621f82d2821f10dc169410388720b4a07fc3e305a503d61f382d281df195c169408f811e0b4a076c3e905a5039e1f282d281c310b416940db886a0b4a06ac43105a5021e04382d281a7151416940c788160b4a058c40905a502be2f7816a812f025c0b640ad86a2008c60440a785fa0bb2051c69f06ad027e1ad80231285024e07d87ba8113001410e40858f02030a03dc02300f607f41ad835904120d9411985b309de226c90d8895112e20cc59e81930b0a48741c7816301ae03d4283407b810a030c70a889b243601e42d9802300f609a4119838f0312035cad08353050501ee011807a810b01e40118005101203e403dd44f046501e601181fc80df0694144404d8f1a030a022c005065e0212012c04f27a6187477580a51482444c2a2820f003e00140508025125a011425e82bb0ada07141af83a32c610116002915508e500969e9804f0c3a3bac0528a412226151400f80250a3e10fa012d3d3009e187477580a52242290488985450112007c107804f06424f4c889861d1dd60294520800501421e34012832f00de5b240af86ef031615141eb949d080e011405e80af009a3ebc1c7809f077201ec1dd80930a76160403c409f837a434436240458bd201141f886750cbe0354991811c804b4f4c027861d1dd601bcb6480a52242290488985450642083c00f84092756125cb5c82a1074606740cb809f0076009422c80b10491027e027861d1dd60c843b080ae80df4f4c027861d1dd6029488985450642083c00290d309221ef403796b9065e17b4042c18b0ed901164918043828e035a019c257003500962f4865f0075007e0218005008a020c00f80252256176c30c817d010a05f415e86a3006502160428a5f00ed021618880f880b3020c03b4025804a007c1424025810601140218005004a0162026c04d141a1d84a9440258b36007c04180450086001404783f9265a031c2ed90ad028603e4a4181150621007e04180450086001472f801f07f24cb49a985df0a024b74268859b0e8e027c05182bd12d60214056868f0049028ebdc8aef07560a9a04fc04307f217644dd829b0579007e72f8083008a010c00284310856007c2b0859b0b2e3bac37b809f00e6028c19593b3004a024200fc083008a010c002801f013e01ca00fc043008a020c218842b003e44ac37b876d0ae2397c1a980a30656029c9d99304814f01dc0a190e30049028e19e9690803f020c8728b1f244613442188e5f008a010c002809f003e021c15e821307c201da00fc043000a007c1c280730e3a0cba04fc08f00b1020e0028696808b001434b804480df0724b644045a22610ac021861d1dd64f4ca9689670a8a083c3b696c9065e02940bc81510ad618d43624005808a001403b80070202011400280770c36011406d800580de02b40038005104d01be003804504b2001415e80ed01ce05dc2298182808b001c18a80d30d2a03b4002c04501fe020c00280a300dd020e03786170202001a037c08300ee038430d809f014e01bc1e08147011e08da053c083020601da04fc08300ee027c16991130252029c081812481c3020c06dc1190bd1029e20d8130813f020c0018486810703fc022c0a7077a029c02280832a460232041c0ef014e0114070808301b60c9404f40ef814e0ef2070c04501c2029c06d810f01de027a087c0a7000a0af420188b10cf61db2077c8670119029e34a8045000e00f407785cd014e001408740458356001472f80451e49046600286870ed903ee10782130225015e2f184d506d900163b5859b0b3a03ec9e980050232048402b82d3024a106c094cf4502fe40f2092d04102fe3d2202bc0fb0ed6046400380570ac604840d58141011e255c2eb85d926ba1e0472241218ed6167407d800700ae548c0a183bc823303ec081c83d000d015e3b5859d0b2e03b402b40fb8ed61da414c80fb00ee03fe0a1800681f71dac04640058b3a00143b58130800b1dac00240c383422ef2000c0010d72088c90840b58d6a0b7c3158de10d7e4e0419283688157089414440a784f2259204ec27900e5026e1398a32804f56a4013407b80f6025e0118ac8804b026c360808300ee038c04d952d2aba0af40568a5f023e0f2c1c7802504ae542c3b8827705a62bf41dd83b908c212fc7f38f6325d63eca012c077071e020c071809b2a5a1904aae82bd015a297c03880df0796397c01286d70c1a025c00b808707a6475c04e876121ca152416881191cda39cc73884630775025e1c7807701c6557415e80ad14be037c1e583e1012e2bf485883bb0772024c29c960f1c52226a012c283071e1904071955d14be037c72f80a707c2025c26b8afd085a42c421a83bb0772024c0128581096a18941d19668814f0e3c0388017010e0f4c169809d25ba03ec1dd83b90b021e041cd807d2f610276169853d043a00041dd83b901260e34053807d084d026e03b808301c6557415e80ad14be037c1e586c501361c6416a89fa8137)))) (q (q (ReplayFast.packedGroup 6 0x8841bf401b845201da00bc0170036008c32680708047006c0978121204e038400b8ad709ce0fbc22985690ade1e042f785e90d8a429c31a86370fae14ac01183a3184e316200dc01717f21674090800501ba00b404080b10d8a18e4022848301fe2b5c068912104ae006c13c81148037035400d4045802e2fe401680b101020484070847715ae034c087402d80160014071804d00d1005e2ce81210bde005c099967d251201143a2867b0c3a0a2200bc1210bde005c016812f204e11440af8155009e01da016c019002e002c3c08121000a038c01686c500ae176422883670d66094c026806d017601ecac5837120b6259c0f58a2e80db00642d88ccd01ee393202bc121005a1b1400280e5002e1e042f7815f02aa518435d404d897601fa016c00b002e001407186410dae1c9c46f91fd2e1e073200bc00b024200142f7801701de01d4016815f124201c4159804d01c5005e2ce8781024200142f786c500ea057c35d85ad28c24bfc227811f01ea039c0b080af01ba015c0a9807901c601b400b4079a64603b200bc1c7002e21aa036c12100ea1b142ce87810d7601b497f40758b3a048403a950280db0484362806d2caa095c00280e50bde253c08f835f13c2017400d406d80321e0407c81210bde044c03b83671cde057c4a7813706e6054c0e082b100d901d607f938280e30484097912100ed01a60a58fd0809b00641aa817d02965402023c019034d008e2f781570746557a00cc023040e0062011c01900160064008804701d2008c11f8bcb0091011e0118101047e00643c3807100320134081804700321e34061858f00d223b47b840698032013408380da808f013400c8593020201a433c80470286029403b40478cf21c3406d854101d6011c09186a50d8a190439688d511ae046c43684450b1e01d405e846f09264d1c03c4123803201343c680c301b64dbc47c810782c603a203ac023008603cc9a381fc80e3008c029404d80ea011c01181fd046606bc026807123d6030a026c01900ea008c119804703fa06bc080823f062e03ac029804d099649643998d2682070f5c0f340eb8092004400c40e9808e01e2038c783003101a60238019004643dc080831703fa37bc07580c300d201c401186e101d208ca034c023008e040411f80eb0186006487b8def01ae02f400380d901be004402481470b4a047404a80690205032e047802e808f032c08380190f1a030c0118046820f00640a290f700e90406005801881db10f408f40cb8032002c00880ed0046040406591671ff605741eb8233047e082402484b705cd032e00c800b0f1a0de407686d70032164c2a1800b0022008c119823f041201240c684b701961114388944924ce21bc8d5410181da00640118075046608240c69241009903b60808591004608cc0768def02ce1f6c92c86e1006221fc44189c50582472c47680530e624dbc3ab870d0d4a19e415f84e081db040401180190a86164c005823f01da1b5c37d84fd006206d498d88ef0fce4aec0a285c481db008c00c800b047e004402485930a8608cc0768353084a0a0a076c0191ff60f5c8b3815d0b26150c07685c509fa05140189833113d0406026801881d71e3400c40e18ac64eea00cc01901b7008c119407b829a3f4200cc1cd00f60a0c00c80b38402003a03dc1cd09de22643f0853b0032008c0fe92af0e565a8c0b28def01f201ec1a98360813f185c4ab407f898a01fa048c5170a4e043a046c08f01ad022e26281cc8077222406f803a80bf04340a3405b857a11fc031403b81ae023c0458888807303bc362402f8506003e7df800f0076097c7d8400f9dc2095c0178039001e1b0c36083cb057a24842f482590c22397c04687b300b6053c04880db01c2020400a805f261a14ac65b83cb06765c1c401830f0d9204cc10e405b805e00ec2f482570072003c32080e32a5a00a404f81cd0b02016c01584b502b2012202dc5390b72226c44a92c11f763ecc7f08fe71fca3d8c33186290c02016c312870b04890286b5a8030811b1e1c3c690f70186023404dc02302762efa046c1a71bde011ea238232805f00bc770803b1f62097c7df402f805e00ec82b402f801e20f4050800f2ea60c64092804112225df412b802f0426011c02e80eb016613d40cb815b01b603842b392dd02d2171410e403b807601843f4800e80c3233c0a340518d86023201dc257059e003e7df810704ae05cc0b8800f12ca185c02880391196040401d405184ae0ad40b7833f024d003e0ba817102e6014400782b3013605ba007c05102ea05c47df82570bd230942eb80610082083c091801d02ee0d7c0074177a2fa0a6a091cf29008203ac0918f5e82eb05c412b803912c21b120b8c1711f7d05ce18c8fbf04ae06640b8cfb104c23f4a093ce911ebe3efc0b88ee1024e051a0b8c7a31fa6099c3d18ec3007205c40b98fd7054a3f420b9cfa112ca1b120b8cf290247048c0a4416f8f860dec018416d92f2010a02ac8d100aa1a620b4c71b0b5e0d0208fc44f023d058e2a0889524365094b9d92ac816b0ebc05a972a82b3026425741558c3204620a8c0b1021d040e08a95b30205047e04c84aa8123047c0484117823e045a0a7c11f1469053608f82028297047c10240d7829a035a0a4c14901ad051e0a580d6811f023c06b4087810e035a071c0e301ad) (q (ReplayFast.packedGroup 6 0x540a180770d7e000c0098015028601dc0318163001a16dc00c85e3002e22240478283184a044200bc0150032004c0a18063024a0504256807702c6007400685b70d16016400f8017092205ec18d81e7239e087200bc013002a050c03b868b0b6e018c0928141095a006400b801f09aa178c0b18059043e03040138e5f05de0fc42e0823b0401009e03b806302c6007434e82ff022203fc1418079006a023a00fc5e3028601dc0318163003a01640b080271686007a013c0030d96135472f86f307e217042cf401f8006030c07c82850e0253344ce808f2ad601f41d24019802600540a1807700c6058c00e80590d3a007c3c5830501f22d0ca028ffc802f178c1398c24802b004c01b85e70bc6176c0358165027e037c35f800300d6061c09683131202222429380c704aa0cfc07f81f1004e005a009c025062600941078143028201040098087011e024402680150d8a020cb13878b00321d243c3808d016a08ea00cc20f0286050402080870122005436280830032025410e4019811e010410781430282021c04880150d8a589c0418679043a072c00c40158d7e005402185e8809b004c0478041041e175c2f1801f0471010e33886bb0132052200ac7870efa07c404640138086050c12680410026092c14a84f5002a045a021c0410286083c00f82250bce259c18c84f5239e005408285e90106026a01bc12d06260094026868b0f1600dc09b8042809b055c3624037862600940c380630c7a240200fc01f028617a433c808301861ce4023803701861ce492b8d910396015a01bc7871b22073200cc00300a601e4061823f0b1a0064c0c857f0b26073200fc153024a01340a180510ce2045c315816b002a003405b80370186020c055878d09ea02341318003003e02c40a883dd0afa01b48fd81cc806f18dc08b800d002a1d5402a8225004a13d401b821c80ab1afc0ab4051800601340a081250d8a12b433c808301861ce40148049008e1634222875d11ce23bcac791fd005a051470a81cc809b013436280fd00874d24021404d822e04cc06c8042804f009c019c04b05ca029a013c23300a6580c0fe40178006005c1da823f00a602fc0e640178006495c6b6805706d60e6a005c003000a091c6c281350261000e00180510205000e005802700a21a641e58065002e03740728003009a00cc10e877d02960d2403f8f5e809b005c1ce8064804f019404980510116009434c806500b601540c381570c7216841b3847708fa01a41e580dd01ca000c35d804d0efa039c013812f00ce041c0304093802e0e72045c06900aa000c045830280d301a4001406580aa1b1434c805180a2002c001814b1f7d0146028800280ab01540058003029603bc00580e9000500de04a810e802f001409080eb01ba005c4bb83090b3a000c0058781017a02ec14182250226034437c86f100ca03ec362815701260554279862105020c9c5888069029604ac0268f651eb600dc7ab40bd800a002c00b80d50016000c002812101d6005c4bb80d301ba167406880bd01f7019400b86f90242167407d864d01de1d7c08c938281a7002c002812101d6037400b83090b3a03ec00186c500aa095c112836701a2055c37c80650ebe024c310832700d2052c7c2804d1f8a00dc7d140bd817a0a0a02ac0d3000500c602a803082cf0b1c01840b586ca02d2037c36500dd05961b2816c8047008c01840ab86ca02aa0b1c3652c490576145803080130d94004415b86ca143a0abc36506d1033e0678030825304a40184139827200c20aac4730061009e013803080270d940094021804200c20a9c36505bd053e336803082930d944b7407986ca01e2049c093006104ee6548030826f0d94ba7413386ca1172097c5a90061049e9cd8030824b0d94267412386ca20fa08fd2770061046e10a8030822f0d9485341158e9a00c2083c1c1006104161b2829a81e30be401840b985d600c2059c3a90061019637b801680ab48c41638065022d014616580468007000c028800b0112040a001c0510d3a01540818003090e1a4434480b30d7e127a059c0510206000c2438691020e0eb4059883f0171017602e8141020a539c7d7403581e23d0c82e905b006a4162083c0510016040c0018487040206dc45d814882071a6407540b3808607a406b408d81660804046828281c70a3c018405181c601440a1800680a3040c0718107028e20f4028410781c61f54003410381c6000c0038143020e040c00341078a7e023a075c0eb090d040e0a1802e80c305340304101811e010a07fc30f093503de30a860f0d8903d6236803081db471401840eb804a01da019c05d022d0096075802500664482075c0250c3a0932019c27b04da00ca074c08b1fa103860e682090a724b3c70a40db875a00c2052c5dd0061026e04d804680e71e1c027c1cb008d0096112828301b64f4c30e804f1f5a591c052807322ce159400782010582036c9e980a50aca013c1128fad0c3a591c8b38073004a083c10080b5816a087206dc00b01ab07fc112802e81a70a0c00580bd8296003a05dc2cd008d02c602a801f065e054406981cd00da011c60191fa815f020c10e401980320f2201ac019006901fe00c80f680f700641ca407980320dc203ac019175901c600c8acc80db00645df40578032306a022c019177100b600c8b728047) (ReplayFast.packedGroup 5 0x3e9471785fc802f001c00880090032003c141801b003a009400b8186803b00640048fce803700247e780030c1e035c06f8888802f000c00480250076005c0a380d70b6e074c35c81570152019c076811c803300247e88009083a3b8200bc00301ee00ea008c011009e0732008c0030052002400881470027003c7e88283097e023a008c0110b02011c079839300260e6c0ef80a68027011c008839301e616040048fd1097e101400c889709f2025a008c009002e004c00880090195005e00b8048803316cc004853b001e16e4141889723961dd435280af0071005e25a80091fa1004e25f8fd08023002402f400b8b3604a2004c047000600a400980110b66080400580090dfe225c43a8017221e389407986a5027601b200bc0110b66004c100806d0092043416240138022004c005870d002a12fc06486ff1136486c44b88330e1a01c403a94b7031a0e4417097228027000c0058009002216cc100811f01e6043401486ff112e21d488780488017000c00480110b66080408380130036007408f8139016603cc09f8019015a02242dd800b0d4a02bc00b401d800600a4008801b002614e42c084b52c1e225c44d8833112a486c00885b304020024038806d00ea0294388818d243a3b8c984935b05b600fa00dc011003601c4482807480371dbc009848f001200442d98201020e047c09c80cf016604fc044800b003601dc00b80250d760204181401b8ede16cc05740178d8a01dc3088081004603c40b54013802216cc10080090026005a00cc139014a0574050811b01e21afc00d862a802f012400885b304020024083810d01320b140ac937909561a9435b85630aea049c0368017018604a436b875f02be0f3407c87ad2d8a27f200bca311c29005600180288027047c08680488023011c006c1cd00960424036400b81c61a2c2f440098012001c0a1800b00ee048c031400b8006002400381430016050400280c3107a010400685e90c2e027c08080131112051400888f3002d004e001802a801b048c1e386c480130034320801500121e0403c81cd143a01b2004c003002a00343618013018600640048077028604fc0e68029008e01c400e979d203a40fc7bc825b0431007625f80ef021500260e6801d0186087429c94cd0b0e03e40c08008803b073432080c3043a5334070818101f1006600a8047018600b42ae81cc802b1e1c00a8046802f000c62e87390052011c024804500e200b422284cb071606ea00ac1450065004e039800d0d821b0c3198013049e00541c380790c660844b95806f0c220cea00ac0030052011c0e6858123f614e403685870109004e13a800d8026))) (q (ReplayFast.packedGroup 3 0x1406680c280031e1c004800702960044007800300121e1c003814b00220ebc0cd871b000223ec0f9918902b61afc10d8cb70bd1004600380f50d720042007c00f010900460a780db022a0084018400f8eaa1e1c11d8009808e001c3c387810186053463b40078006011c0048011000e003c3c38781018601ec06280130775003e00780110f0e1e0400b83af0475005e00180070012005caae803d01460d2200bc00f000e002434e8017008201741a44017801201dc031866b09e20412007c007002200240b380ed01ea04f435f809d00ed001e0048017000e03bc0174007800e005c0048303004a003c7df8ee11fa6) (q (ReplayFast.packedGroup 2 0x1d2000c007002a000426197311132228c43691b910ae001400780030012002c07c82250dd60a0a000c007002a130c000974100d9000e00186d7000e002401484c32e625d0444d921b001603e41a980b9050603046ae807080171b5c92686e3008a002c061400f8a720004a12806c801300040364005800e) (ReplayFast.packedGroup 1 0x8e0034003800111be47f4b9880148003000400380152e62228c42b80092536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38352 : (runProg 6 (evenMask 217) (s38352,get4 s38352 0) p38352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h76 h78 h87 h88 h92 h94 h104 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s38352 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R (R Z7454 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R (R Z826 u76 76) u78 78),Z4462,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u43 Z1789 43),(R Z5164 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),Z5760,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z163,Z3708,Z7824,Z163⟩,⟨(R Z1038 u88 88),Z4782,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1989,Z5272,Z1989,Z1989⟩,⟨Z2754,Z6332,Z2754,Z2754⟩⟩,⟨⟨(R Z324 u23 23),(R Z3976 u76 76),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1302,(R Z4950 u76 76),Z1302,Z1302⟩,⟨(R u43 Z2217 43),(R (R Z5424 u23 23) u87 87),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2995 u124 124),(R (R Z6830 u30 30) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4251,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1516 u94 94),(R Z5066 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z5586 u23 23) u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R (R Z7143 u30 30) u94 94),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R (R Z7535 u30 30) u94 94),(R u65 Z30 65)⟩,⟨Z906,Z4556,Z906,Z906⟩,⟨Z1856,Z5195,Z1856,Z1856⟩,⟨Z2575,Z5831,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,(R (R Z4819 u23 23) u87 87),Z1098,Z1098⟩,⟨Z2034,(R (R Z5330 u23 23) u87 87),Z2034,Z2034⟩,⟨Z2780,(R (R Z6570 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z354,(R (R (R Z4065 u23 23) u76 76) u87 87),Z354,Z354⟩,⟨Z1342,(R (R (R Z4973 u23 23) u76 76) u87 87),Z1342,Z1342⟩,⟨(R u107 Z2236 107),(R (R Z5513 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u60 Z3054 60),Z6915,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4324,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1599,(R Z5089 u78 78),Z1599,Z1599⟩,⟨Z2382,Z5612,Z2382,Z2382⟩,⟨Z3325,(R Z7294 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R (R (R Z7655 u30 30) u88 88) u94 94),(R u65 Z64 65)⟩,⟨(R Z958 u23 23),Z4676,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1889 u104 104),(R (R Z5223 u23 23) u87 87),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2628,(R (R Z6066 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z251,Z3817,Z251,Z251⟩,⟨(R (R Z1145 u88 88) u94 94),Z4875,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2062,Z5362,Z2062,Z2062⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6682,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z384,(R (R (R Z4134 u23 23) u78 78) u87 87),Z384,Z384⟩,⟨(R u92 Z1393 92),(R Z5001 u76 76),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z5533 u23 23) u87 87),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u109 Z3134 109),(R Z6986 u104 104),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4382 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5115 u78 78),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u128 Z2477 128),Z5661,(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3385,(R (R Z7336 u16 16) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R (R Z7773 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z996,(R Z4746 u76 76),Z996,Z996⟩,⟨Z1953,Z5245,Z1953,Z1953⟩,⟨(R u49 Z2688 49),(R (R Z6245 u16 16) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z286,Z3864,Z286,Z286⟩,⟨Z1267,(R (R Z4920 u76 76) u78 78),Z1267,Z1267⟩,⟨Z2178,Z5391,Z2178,Z2178⟩,⟨(R u60 Z2958 60),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z462,(R Z4167 u78 78),Z462,Z462⟩,⟨(R (R u92 (R Z1464 u76 76) 92) u124 124),(R Z5034 u76 76),(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R u92 (R Z1464 u76 76) 92) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z5557 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3185 128),(R Z7061 u16 16),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩,⟨⟨Z752,(R (R Z4403 u23 23) u87 87),Z752,Z752⟩,⟨Z1756,(R Z5139 u78 78),Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z5711,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,(R (R Z7377 u16 16) u104 104),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R (R Z7458 u30 30) u94 94),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4468,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5171 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2532 49),Z5768,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z3715,Z177,Z177⟩,⟨(R Z1065 u23 23),Z4789,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1993 u104 104),Z5283,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2763 120),Z6388,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z331,(R (R Z3995 u23 23) u87 87),Z331,Z331⟩,⟨Z1307,(R Z4955 u76 76),Z1307,Z1307⟩,⟨(R u43 Z2223 43),(R (R Z5430 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,(R (R Z6851 u30 30) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u43 Z519 43),Z4278,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1573,(R Z5072 u78 78),Z1573,Z1573⟩,⟨(R u45 Z2335 45),Z5591,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R Z7186 u16 16),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3560,(R (R (R Z7569 u30 30) u88 88) u94 94),(R u1 Z36 1)⟩,⟨Z922,Z4584,Z922,Z922⟩,⟨Z1866,Z5199,Z1866,Z1866⟩,⟨(R u49 Z2588 49),Z5855,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1105,(R (R Z4825 u23 23) u87 87),Z1105,Z1105⟩,⟨(R Z2043 u104 104),(R (R Z5334 u23 23) u87 87),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2804,(R (R (R Z6577 u30 30) u94 94) u104 104),Z2804,Z2804⟩⟩,⟨⟨Z360,(R Z4076 u76 76),Z360,Z360⟩,⟨Z1353,(R Z4979 u76 76),Z1353,Z1353⟩,⟨(R u107 Z2240 107),(R (R Z5519 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R (R Z6923 u16 16) u30 30) u94 94),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4370 u23 23) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1610,(R Z5101 u78 78),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5624,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3339,(R (R Z7301 u16 16) u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,(R (R Z7667 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z971,Z4692,Z971,Z971⟩,⟨(R u45 Z1899 45),(R (R Z5227 u23 23) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2651 u56 56),Z6142,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z261,Z3825,Z261,Z261⟩,⟨Z1213,(R (R Z4904 u76 76) u78 78),Z1213,Z1213⟩,⟨(R Z2073 u56 56),Z5367,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u113 Z2921 113),Z6717,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4138 u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1399,(R Z5007 u76 76),Z1399,Z1399⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z5537 u23 23) u87 87),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u109 Z3143 109),(R (R Z7004 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4387 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u128 (R u92 Z1670 92) 128),(R Z5119 u78 78),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u49 Z2491 49),Z5671,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3397,(R (R Z7341 u16 16) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R (R Z7778 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z1005,(R Z4752 u78 78),Z1005,Z1005⟩,⟨Z1959,Z5251,Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3874,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1279,(R Z4925 u76 76),Z1279,Z1279⟩,⟨Z2198,Z5402,Z2198,Z2198⟩,⟨(R u60 Z2962 60),Z6779,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z473,(R Z4186 u78 78),Z473,Z473⟩,⟨(R Z1489 u30 30),(R Z5046 u76 76),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2319 109),(R (R Z5561 u23 23) u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3196 128),(R (R Z7073 u30 30) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z758,(R (R Z4415 u23 23) u87 87),Z758,Z758⟩,⟨Z1771,(R Z5147 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z5724,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,(R (R Z7386 u16 16) u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R Z7474 u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4492,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R Z5177 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),Z5777,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3733,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1088,Z4798,Z1088,Z1088⟩,⟨Z1999,Z5302,Z1999,Z1999⟩,⟨(R u120 Z2772 120),Z6444,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z344,Z4016,Z344,Z344⟩,⟨Z1327,(R Z4965 u76 76),Z1327,Z1327⟩,⟨(R u107 Z2227 107),Z5442,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z6863 u104 104),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u43 Z530 43),Z4293,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1579,(R Z5079 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2339 45),Z5598,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R Z7236 u88 88),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,(R (R Z7600 u30 30) u94 94),(R u1 Z40 1)⟩,⟨Z927,Z4596,Z927,Z927⟩,⟨Z1878,Z5206,Z1878,Z1878⟩,⟨(R u113 Z2604 113),Z5958,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3793,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1114,Z4849,Z1114,Z1114⟩,⟨Z2048,Z5342,Z2048,Z2048⟩,⟨(R u120 Z2815 120),(R (R Z6588 u30 30) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z369,(R Z4092 u76 76),Z369,Z369⟩,⟨(R Z1383 u28 28),(R Z4986 u76 76),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2244 43),(R (R Z5523 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,(R Z6940 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4374 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1619 u87 87),(R (R (R Z5105 u23 23) u78 78) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5641,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3359,(R (R (R Z7311 u16 16) u30 30) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3615,(R (R Z7697 u30 30) u94 94),Z87⟩,⟨(R Z985 u87 87),Z4732,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z5234 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2666 120),(R Z6170 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z268,Z3848,Z268,Z268⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z4909 u76 76) u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5373,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),(R Z6725 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4144 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1440 92),(R Z5013 u76 76),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 Z2306 45),(R (R Z5543 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3151 109),(R Z7016 u104 104),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4392 u23 23) u87 87),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5126 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2497 49),Z5686,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3418,(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R (R (R Z7783 u30 30) u94 94) u104 104),Z141⟩,⟨Z1019,(R Z4757 u78 78),Z1019,Z1019⟩,⟨Z1967,Z5257,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R (R Z6270 u16 16) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3879,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1286,(R Z4929 u76 76),Z1286,Z1286⟩,⟨Z2203,Z5411,Z2203,Z2203⟩,⟨Z2979,Z6788,Z2979,Z2979⟩⟩,⟨⟨Z483,(R (R Z4199 u23 23) u87 87),Z483,Z483⟩,⟨Z1504,(R Z5057 u78 78),Z1504,Z1504⟩,⟨(R u109 Z2323 109),(R (R Z5567 u23 23) u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),(R (R Z7112 u88 88) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z774,Z4421,Z774,Z774⟩,⟨Z1776,(R Z5151 u78 78),Z1776,Z1776⟩,⟨(R u113 Z2520 113),Z5742,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3464,(R (R Z7402 u30 30) u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3545,(R (R Z7531 u30 30) u94 94),(R u65 Z26 65)⟩,⟨Z894,Z4532,Z894,Z894⟩,⟨Z1847,(R Z5185 u78 78),Z1847,Z1847⟩,⟨(R u113 Z2556 113),Z5788,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3759,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1093,(R (R Z4814 u23 23) u87 87),Z1093,Z1093⟩,⟨Z2018,(R (R Z5313 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u120 Z2776 120),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4052 u76 76) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 Z1335 92),(R (R (R Z4969 u23 23) u76 76) u87 87),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2232 107),(R (R Z5509 u23 23) u87 87),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3042 107),(R Z6889 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4313 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,(R Z5083 u78 78),Z1588,Z1588⟩,⟨(R u109 Z2360 109),Z5606,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3319,(R (R (R Z7259 u30 30) u94 94) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R (R (R Z7634 u30 30) u88 88) u94 94),(R u1 Z44 1)⟩,⟨Z933,Z4624,Z933,Z933⟩,⟨(R Z1885 u104 104),Z5211,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2614 113),Z5997,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,Z4860,Z1140,Z1140⟩,⟨Z2054,Z5356,Z2054,Z2054⟩,⟨(R u120 Z2821 120),Z6612,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4120 u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1388 92),(R Z4994 u76 76),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z5527 u23 23) u87 87),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u45 Z3115 45),(R (R Z6962 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4378 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1625,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),Z5652,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3375,(R (R (R Z7323 u16 16) u30 30) u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R Z7769 u30 30) u94 94),(R u1 Z92 1)⟩,⟨Z990,(R (R (R Z4737 u23 23) u76 76) u87 87),Z990,Z990⟩,⟨Z1939,Z5239,Z1939,Z1939⟩,⟨(R Z2678 u124 124),Z6204,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z276,Z3860,Z276,Z276⟩,⟨(R Z1227 u56 56),(R (R Z4913 u76 76) u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2155,Z5381,Z2155,Z2155⟩,⟨(R u60 Z2947 60),(R (R Z6755 u30 30) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4159 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 (R Z1460 u76 76) 92),(R Z5020 u76 76),(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u45 Z2310 45),(R (R Z5549 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7044 u30 30) u94 94),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4399 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1742,(R Z5133 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2507 113),Z5701,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3436,(R (R (R Z7368 u16 16) u30 30) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,Z3690,(R (R Z7789 u30 30) u94 94),Z159⟩,⟨(R u92 Z1029 92),(R Z4767 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1979,Z5268,Z1979,Z1979⟩,⟨Z2734,(R (R Z6314 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z315,Z3883,Z315,Z315⟩,⟨Z1293,(R (R (R Z4938 u23 23) u76 76) u87 87),Z1293,Z1293⟩,⟨(R u43 Z2212 43),(R (R Z5420 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2991,(R (R Z6809 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4207,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1510,(R Z5062 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R (R Z5575 u23 23) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 Z3241 128),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z812,Z4430,Z812,Z812⟩,⟨Z1780,(R Z5158 u78 78),Z1780,Z1780⟩,⟨(R u49 Z2524 49),Z5754,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,(R (R (R Z7425 u30 30) u88 88) u94 94),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R (R (R Z7455 u30 30) u94 94) u104 104),(R u1 Z4 1)⟩,⟨(R Z827 u78 78),Z4465,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1801 43),(R Z5166 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2529 49),Z5763,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z164,Z3710,Z164,Z164⟩,⟨Z1042,(R (R Z4785 u23 23) u87 87),Z1042,Z1042⟩,⟨(R Z1990 u104 104),Z5275,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R Z2756 u56 56),(R (R Z6366 u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z325 u23 23),(R Z3980 u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1304,(R Z4951 u76 76),Z1304,Z1304⟩,⟨(R u43 Z2218 43),(R (R Z5425 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2996 u124 124),(R (R Z6848 u30 30) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4252,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1517 u94 94),(R Z5067 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2332 45),Z5587,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3293 128),(R Z7173 u16 16),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,(R (R Z7536 u30 30) u94 94),(R u65 Z31 65)⟩,⟨Z908,Z4560,Z908,Z908⟩,⟨Z1859,Z5196,Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z5837,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1099,(R (R Z4820 u23 23) u87 87),Z1099,Z1099⟩,⟨Z2035,(R (R Z5331 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2785,(R (R Z6572 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z356,(R (R (R Z4066 u23 23) u76 76) u87 87),Z356,Z356⟩,⟨(R u92 Z1347 92),(R (R (R Z4974 u23 23) u76 76) u87 87),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2237 107),(R (R Z5514 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u60 Z3066 60),(R Z6917 u16 16),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4326,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1601,(R Z5091 u78 78),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5615,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3326,(R (R Z7295 u16 16) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3606,(R (R (R Z7656 u30 30) u88 88) u94 94),(R u65 Z65 65)⟩,⟨(R Z959 u23 23),Z4685,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1890,(R (R Z5224 u23 23) u87 87),Z1890,Z1890⟩,⟨(R u60 Z2636 60),(R (R Z6068 u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z255,Z3818,Z255,Z255⟩,⟨(R Z1146 u94 94),Z4896,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2064,Z5363,Z2064,Z2064⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6692,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z390,(R (R (R Z4135 u23 23) u78 78) u87 87),Z390,Z390⟩,⟨(R u92 Z1394 92),(R Z5002 u76 76),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2269 107),(R (R Z5534 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3137 109),(R (R Z7001 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4383 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u92 Z1657 92),(R Z5116 u78 78),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u128 Z2480 128),Z5662,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3388,(R (R (R Z7337 u16 16) u88 88) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R (R Z7774 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z999,(R Z4749 u76 76),Z999,Z999⟩,⟨Z1955,Z5246,Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R (R Z6248 u16 16) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨Z1275,(R Z4921 u76 76),Z1275,Z1275⟩,⟨Z2192,Z5392,Z2192,Z2192⟩,⟨(R u60 Z2959 60),(R (R Z6773 u16 16) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z470,(R Z4168 u78 78),Z470,Z470⟩,⟨(R (R u92 (R Z1465 u76 76) 92) u124 124),(R Z5035 u76 76),(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R u92 (R Z1465 u76 76) 92) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z5558 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3186 128),(R (R Z7062 u16 16) u104 104),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z753,(R (R Z4404 u23 23) u87 87),Z753,Z753⟩,⟨Z1768,(R Z5141 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2512 113),Z5712,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3454,(R (R Z7383 u16 16) u104 104),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R (R Z7459 u30 30) u94 94),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4476,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R Z5172 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),Z5769,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z179,Z3716,Z179,Z179⟩,⟨Z1067,Z4790,Z1067,Z1067⟩,⟨Z1994,Z5284,Z1994,Z1994⟩,⟨(R u120 Z2764 120),(R (R Z6414 u30 30) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z333,(R (R Z3996 u23 23) u87 87),Z333,Z333⟩,⟨Z1315,(R Z4957 u76 76),Z1315,Z1315⟩,⟨(R u43 Z2224 43),Z5432,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z6852 u30 30) u94 94),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u43 Z521 43),Z4284,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1575,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2336 45),Z5593,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3300 128),(R (R Z7193 u30 30) u94 94),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,(R (R Z7597 u30 30) u94 94),(R u1 Z37 1)⟩,⟨Z923,Z4586,Z923,Z923⟩,⟨Z1867,Z5200,Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z5862,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1107,Z4836,Z1107,Z1107⟩,⟨(R Z2044 u104 104),(R (R Z5335 u23 23) u87 87),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2808 u56 56),(R (R (R Z6578 u30 30) u94 94) u104 104),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z363,(R Z4080 u76 76),Z363,Z363⟩,⟨(R Z1358 u94 94),(R Z4980 u76 76),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2241 107),(R (R Z5520 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R (R Z6926 u16 16) u104 104),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4371 u23 23) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1611,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5631,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3351,(R Z7302 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3612,(R Z7668 u88 88),(R u65 Z69 65)⟩,⟨Z972,Z4701,Z972,Z972⟩,⟨(R u45 Z1904 45),(R (R Z5229 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2660 120),Z6144,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z262,Z3830,Z262,Z262⟩,⟨Z1215,(R (R Z4905 u76 76) u78 78),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5368,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z6719 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4139 u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1403,(R Z5010 u76 76),Z1403,Z1403⟩,⟨(R u45 Z2299 45),(R (R Z5540 u23 23) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3145 109),(R (R Z7005 u30 30) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4388 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5121 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2492 49),Z5678,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3399,(R (R (R Z7344 u16 16) u30 30) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,(R (R Z7779 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z1008,(R (R (R Z4754 u23 23) u78 78) u87 87),Z1008,Z1008⟩,⟨Z1962,Z5252,Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R Z6264 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨Z1281,(R Z4926 u76 76),Z1281,Z1281⟩,⟨Z2199,Z5406,Z2199,Z2199⟩,⟨Z2965,(R Z6781 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z475,(R Z4188 u78 78),Z475,Z475⟩,⟨(R Z1490 u30 30),(R Z5049 u76 76),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2320 109),(R (R Z5564 u23 23) u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3198 128),(R (R Z7086 u30 30) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z764,(R (R Z4416 u23 23) u87 87),Z764,Z764⟩,⟨Z1772,(R Z5148 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z5730,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7390 u16 16),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R (R Z7492 u30 30) u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4496,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1833,(R Z5178 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2553 113),Z5778,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3735,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1089 u87 87),(R (R Z4799 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2006,Z5305,Z2006,Z2006⟩,⟨(R u120 Z2773 120),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4020,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1328 u28 28) u30 30),(R (R (R Z4966 u23 23) u76 76) u87 87),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u107 Z2228 107),Z5453,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3018 43),Z6864,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4294,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1582,(R Z5080 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2356 109),Z5599,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R (R Z7239 u30 30) u94 94),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R (R Z7601 u30 30) u94 94),(R u1 Z41 1)⟩,⟨Z930,Z4600,Z930,Z930⟩,⟨Z1879,Z5207,Z1879,Z1879⟩,⟨(R u113 Z2605 113),Z5972,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3794,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,Z4857,Z1127,Z1127⟩,⟨Z2050,Z5350,Z2050,Z2050⟩,⟨(R u120 Z2816 120),(R (R Z6590 u30 30) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z372,(R Z4100 u76 76),Z372,Z372⟩,⟨(R Z1384 u28 28),(R Z4989 u76 76),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z5524 u23 23) u87 87),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u45 Z3108 45),(R Z6947 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4375 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1620 u87 87),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨Z2435,Z5642,Z2435,Z2435⟩,⟨Z3361,(R (R Z7314 u16 16) u104 104),Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R (R (R Z7699 u30 30) u94 94) u104 104),Z88⟩,⟨Z986,(R (R Z4733 u76 76) u78 78),Z986,Z986⟩,⟨(R u109 Z1925 109),Z5235,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2667 120),Z6174,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z269,Z3854,Z269,Z269⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z4910 u76 76) u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5374,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),Z6726,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4148 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1441 92),(R Z5015 u76 76),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2307 45),(R (R Z5544 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3153,Z7017,Z3153,Z3153⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4396 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5127 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z5696,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3432,(R (R (R Z7365 u16 16) u30 30) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z146,Z3677,(R (R (R Z7784 u30 30) u94 94) u104 104),Z146⟩,⟨(R u92 Z1023 92),(R Z4758 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1968,Z5259,Z1968,Z1968⟩,⟨(R u113 Z2725 113),(R Z6278 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨Z1287,(R Z4932 u76 76),Z1287,Z1287⟩,⟨Z2204,Z5417,Z2204,Z2204⟩,⟨Z2982,(R Z6794 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z484,(R (R Z4200 u23 23) u87 87),Z484,Z484⟩,⟨Z1506,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1506,Z1506⟩,⟨(R u109 Z2324 109),(R (R Z5570 u23 23) u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),(R (R Z7119 u30 30) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z775,Z4422,Z775,Z775⟩,⟨Z1777,(R Z5152 u78 78),Z1777,Z1777⟩,⟨(R u113 Z2521 113),Z5745,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,(R Z7405 u104 104),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,(R (R Z7532 u30 30) u94 94),(R u65 Z27 65)⟩,⟨Z895,Z4536,Z895,Z895⟩,⟨Z1849,(R Z5186 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2557 113),Z5805,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3760,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1094 u87 87),(R (R Z4815 u23 23) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2020,(R (R Z5327 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2777,(R Z6462 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z351 u87 87),(R Z4056 u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1336 92),(R (R (R Z4970 u23 23) u76 76) u87 87),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2233 107),(R (R Z5510 u23 23) u87 87),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3044 107),(R (R Z6892 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4314 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1591,(R Z5086 u78 78),Z1591,Z1591⟩,⟨(R u109 Z2361 109),Z5607,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3322,(R (R Z7261 u30 30) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R (R (R Z7652 u30 30) u88 88) u94 94),(R u1 Z45 1)⟩,⟨Z934,Z4628,Z934,Z934⟩,⟨(R Z1886 u104 104),Z5214,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2616 113),Z6000,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z244,Z3811,Z244,Z244⟩,⟨(R (R Z1142 u88 88) u94 94),Z4863,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2056,Z5357,Z2056,Z2056⟩,⟨(R Z2839 u87 87),Z6624,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4124 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u92 Z1389 92),(R Z4996 u76 76),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2249 43),(R (R Z5530 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3117 45),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4379 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5653,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3378,(R (R Z7326 u16 16) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R (R (R Z7770 u30 30) u94 94) u104 104),(R u1 Z100 1)⟩,⟨Z992,(R Z4739 u76 76),Z992,Z992⟩,⟨Z1943,Z5240,Z1943,Z1943⟩,⟨Z2681,Z6220,Z2681,Z2681⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨Z1254,(R (R Z4915 u76 76) u78 78),Z1254,Z1254⟩,⟨Z2175,Z5382,Z2175,Z2175⟩,⟨(R u60 Z2949 60),Z6762,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z455,(R Z4160 u78 78),Z455,Z455⟩,⟨(R (R u92 Z1461 92) u124 124),(R Z5023 u76 76),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u45 Z2311 45),(R (R Z5550 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7053 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4400 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1752,(R Z5136 u78 78),Z1752,Z1752⟩,⟨(R u113 Z2508 113),Z5707,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3437,(R (R Z7371 u16 16) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z160,Z3691,(R (R Z7791 u30 30) u94 94),Z160⟩,⟨(R u92 Z1030 92),Z4768,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1986,Z5269,Z1986,Z1986⟩,⟨Z2742,(R (R Z6316 u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨Z318,Z3884,Z318,Z318⟩,⟨Z1296,(R Z4942 u76 76),Z1296,Z1296⟩,⟨(R u43 Z2213 43),(R (R Z5421 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2992,(R (R (R Z6820 u30 30) u88 88) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4236,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1513 u94 94),(R Z5063 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),(R (R Z5576 u23 23) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3242 128),(R (R Z7140 u30 30) u94 94),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z813,Z4432,Z813,Z813⟩,⟨Z1781,(R Z5159 u78 78),Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z5755,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,(R Z7429 u88 88),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R (R Z7456 u30 30) u94 94),(R u1 Z8 1)⟩,⟨(R (R Z829 u76 76) u78 78),Z4466,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1807,(R Z5167 u78 78),Z1807,Z1807⟩,⟨(R u49 Z2530 49),Z5766,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z173,Z3712,Z173,Z173⟩,⟨(R Z1063 u23 23),Z4787,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1991 u104 104),Z5276,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨(R Z2757 u56 56),(R (R Z6368 u30 30) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z328,Z3986,Z328,Z328⟩,⟨Z1305,(R (R (R Z4952 u23 23) u76 76) u87 87),Z1305,Z1305⟩,⟨(R u43 Z2219 43),(R (R Z5426 u23 23) u87 87),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2997,(R (R Z6849 u30 30) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z512,(R (R Z4259 u23 23) u87 87),Z512,Z512⟩,⟨Z1518,(R Z5068 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2333 45),Z5589,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3294 128),(R (R Z7176 u16 16) u88 88),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,(R (R Z7537 u30 30) u94 94),(R u65 Z32 65)⟩,⟨Z920,Z4568,Z920,Z920⟩,⟨Z1861,Z5197,Z1861,Z1861⟩,⟨(R u49 Z2578 49),Z5841,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,(R (R Z4821 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2038,(R (R Z5332 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2787,(R (R Z6573 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z357,(R (R (R Z4067 u23 23) u76 76) u87 87),Z357,Z357⟩,⟨(R u92 Z1348 92),(R (R (R Z4977 u23 23) u76 76) u87 87),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2238 107),(R (R Z5515 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z6919 u16 16),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4350,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1604,(R Z5094 u78 78),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5616,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3327,(R (R (R Z7298 u16 16) u30 30) u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,(R (R (R Z7657 u30 30) u88 88) u94 94),(R u65 Z66 65)⟩,⟨(R Z962 u23 23),Z4687,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u45 Z1892 45),(R (R Z5225 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2642 60),(R Z6108 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z256,Z3820,Z256,Z256⟩,⟨(R (R Z1147 u88 88) u94 94),Z4897,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2067,Z5365,Z2067,Z2067⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6696,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4136 u23 23) u78 78) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 Z1395 92),(R Z5003 u76 76),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2270 107),(R (R Z5535 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3139 109),(R (R Z7002 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4384 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u128 (R u92 Z1658 92) 128),(R Z5117 u78 78),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R Z2483 u104 104),Z5664,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3390,(R (R Z7338 u16 16) u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R (R (R Z7776 u30 30) u94 94) u104 104),(R u65 Z125 65)⟩,⟨Z1001,(R Z4750 u76 76),Z1001,Z1001⟩,⟨Z1956,Z5247,Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z3868,Z292,Z292⟩,⟨Z1276,(R (R (R Z4923 u23 23) u76 76) u87 87),Z1276,Z1276⟩,⟨Z2193,Z5396,Z2193,Z2193⟩,⟨(R u60 Z2960 60),(R Z6774 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z471,(R Z4172 u78 78),Z471,Z471⟩,⟨Z1466,(R Z5042 u76 76),Z1466,Z1466⟩,⟨(R u109 Z2316 109),(R (R Z5559 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3189,(R Z7063 u16 16),Z3189,Z3189⟩⟩,⟨⟨Z755,(R (R Z4413 u23 23) u87 87),Z755,Z755⟩,⟨Z1769,(R Z5142 u78 78),Z1769,Z1769⟩,⟨(R u113 Z2513 113),Z5715,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3455,(R (R Z7384 u16 16) u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,(R Z7468 u104 104),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4480,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),(R Z5173 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),Z5772,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z180,Z3719,Z180,Z180⟩,⟨Z1076,Z4792,Z1076,Z1076⟩,⟨(R Z1995 u104 104),Z5290,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2768,(R (R Z6416 u30 30) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z335,Z4004,Z335,Z335⟩,⟨Z1316,(R Z4958 u76 76),Z1316,Z1316⟩,⟨(R u43 Z2225 43),Z5435,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z6853 u30 30) u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u43 Z522 43),Z4291,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1576,(R Z5075 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2337 45),Z5596,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R Z7218 u30 30) u94 94),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3564,(R (R Z7598 u30 30) u94 94),(R u1 Z38 1)⟩,⟨Z924,Z4588,Z924,Z924⟩,⟨Z1873,Z5201,Z1873,Z1873⟩,⟨(R u113 Z2602 113),Z5868,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1108,Z4837,Z1108,Z1108⟩,⟨(R Z2046 u104 104),(R (R Z5338 u23 23) u87 87),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z6582 u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z365,(R Z4084 u76 76),Z365,Z365⟩,⟨Z1360,(R Z4981 u76 76),Z1360,Z1360⟩,⟨Z2242,(R (R Z5521 u23 23) u87 87),Z2242,Z2242⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R Z6937 u30 30) u94 94),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4372 u23 23) u87 87),Z618,Z618⟩,⟨Z1614,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5637,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3353,(R Z7305 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R (R Z7673 u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R Z983 u87 87),Z4704,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u45 Z1905 45),(R (R Z5230 u23 23) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2661 120),(R Z6148 u104 104),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z263,Z3842,Z263,Z263⟩,⟨Z1218,(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87),Z1218,Z1218⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5371,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2928 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4140 u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1404,(R Z5011 u76 76),Z1404,Z1404⟩,⟨(R u45 Z2300 45),(R (R Z5541 u23 23) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3147 109),(R (R Z7006 u30 30) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4389 u23 23) u87 87),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5122 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2493 49),Z5679,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3412,(R (R (R Z7362 u16 16) u30 30) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R (R Z7780 u30 30) u94 94),(R u65 Z130 65)⟩,⟨(R u92 Z1017 92),(R Z4755 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1964,Z5253,Z1964,Z1964⟩,⟨(R u113 Z2718 113),(R Z6266 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3876,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1283,(R Z4927 u76 76),Z1283,Z1283⟩,⟨Z2201,Z5407,Z2201,Z2201⟩,⟨Z2971,(R (R Z6784 u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨Z476,(R (R Z4197 u23 23) u87 87),Z476,Z476⟩,⟨(R Z1491 u30 30),(R Z5050 u76 76),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2321 109),(R (R Z5565 u23 23) u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3209 u94 94),(R (R Z7098 u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z772,(R (R Z4418 u23 23) u87 87),Z772,Z772⟩,⟨Z1774,(R Z5149 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z5737,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R Z7393 u16 16),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R (R (R Z7503 u30 30) u88 88) u94 94),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4508,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1837,(R Z5181 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2554 113),Z5781,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z3756,Z190,Z190⟩,⟨(R Z1090 u87 87),Z4800,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2008,Z5306,Z2008,Z2008⟩,⟨(R u120 Z2774 120),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z348,Z4044,Z348,Z348⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R (R Z4967 u23 23) u76 76) u87 87),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2229 107),Z5463,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3037 107),(R Z6869 u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4295,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1584,(R Z5081 u78 78),Z1584,Z1584⟩,⟨(R u109 Z2357 109),Z5602,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3317,(R (R Z7257 u30 30) u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R (R Z7602 u30 30) u94 94),(R u1 Z42 1)⟩,⟨Z931,Z4616,Z931,Z931⟩,⟨Z1883,(R (R Z5208 u23 23) u87 87),Z1883,Z1883⟩,⟨(R u113 Z2612 113),(R (R Z5994 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3799,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,Z4858,Z1128,Z1128⟩,⟨Z2051,Z5351,Z2051,Z2051⟩,⟨(R u120 Z2818 120),(R (R Z6594 u30 30) u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4104 u76 76),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1385 u28 28),(R Z4990 u76 76),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2246 43),(R (R Z5525 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3111 45),(R (R Z6950 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4376 u23 23) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1622 u87 87),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R Z2456 u64 64),Z5645,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3372,(R Z7315 u16 16),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R (R Z7700 u30 30) u94 94),(R u1 Z89 1)⟩,⟨(R Z988 u87 87),(R Z4734 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1930 109),Z5236,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z6184,Z2670,Z2670⟩⟩,⟨⟨Z270,Z3858,Z270,Z270⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z4911 u76 76) u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5375,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R Z6732 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),(R Z4152 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1444 92),(R Z5016 u76 76),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2308 45),(R (R Z5545 u23 23) u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3158,(R Z7022 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z724,(R (R Z4397 u23 23) u87 87),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5128 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),Z5697,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3433,(R (R (R Z7366 u16 16) u30 30) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z152,Z3680,(R (R (R Z7785 u30 30) u94 94) u104 104),Z152⟩,⟨(R u92 Z1024 92),(R Z4759 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1975,Z5266,Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z6284 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z302,Z3881,Z302,Z302⟩,⟨Z1290,(R Z4935 u76 76),Z1290,Z1290⟩,⟨Z2205,(R (R Z5418 u23 23) u87 87),Z2205,Z2205⟩,⟨Z2989,(R (R Z6797 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨Z495,Z4205,Z495,Z495⟩,⟨Z1507,(R Z5060 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2325 109),(R (R Z5571 u23 23) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3236 u64 64),(R (R Z7137 u30 30) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z776,Z4423,Z776,Z776⟩,⟨Z1778,(R Z5155 u78 78),Z1778,Z1778⟩,⟨Z2522,Z5746,Z2522,Z2522⟩,⟨Z3467,Z7406,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R (R (R Z7533 u30 30) u94 94) u104 104),(R u65 Z28 65)⟩,⟨Z904,Z4548,Z904,Z904⟩,⟨Z1850,(R Z5192 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2558 113),Z5816,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3761,Z194,Z194⟩,⟨Z1095,(R (R Z4816 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2021,(R (R Z5328 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2778,(R (R Z6498 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z352 u87 87),(R Z4060 u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 Z1337 92),(R (R (R Z4971 u23 23) u76 76) u87 87),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2234 107),(R (R Z5511 u23 23) u87 87),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3045 107),(R Z6895 u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4315 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1593 u23 23),(R Z5087 u78 78),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2363 109),Z5608,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3323,(R (R Z7263 u30 30) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R (R (R Z7653 u30 30) u88 88) u94 94),(R u65 Z62 65)⟩,⟨Z936,Z4644,Z936,Z936⟩,⟨Z1887,Z5221,Z1887,Z1887⟩,⟨(R u113 Z2617 113),Z6012,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,⟨(R (R Z1143 u88 88) u94 94),Z4866,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2058,Z5358,Z2058,Z2058⟩,⟨(R u120 Z2867 120),Z6640,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z380,(R Z4128 u78 78),Z380,Z380⟩,⟨(R u92 Z1390 92),(R Z4997 u76 76),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z5531 u23 23) u87 87),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u45 Z3119 45),(R (R Z6976 u88 88) u104 104),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4380 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5113 u23 23) u78 78) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5654,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3380,(R Z7328 u16 16),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R (R Z7771 u30 30) u94 94),(R u65 Z115 65)⟩,⟨Z993,(R Z4740 u76 76),Z993,Z993⟩,⟨Z1946,Z5241,Z1946,Z1946⟩,⟨(R u49 Z2682 49),Z6226,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,Z3862,Z283,Z283⟩,⟨Z1255,(R (R Z4916 u76 76) u78 78),Z1255,Z1255⟩,⟨Z2176,Z5383,Z2176,Z2176⟩,⟨(R u60 Z2950 60),(R Z6764 u16 16),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z459,(R Z4165 u78 78),Z459,Z459⟩,⟨(R (R u92 (R Z1462 u76 76) 92) u124 124),(R Z5027 u76 76),(R (R u92 (R Z1462 u76 76) 92) u124 124),(R (R u92 (R Z1462 u76 76) 92) u124 124)⟩,⟨(R u45 Z2312 45),(R (R Z5553 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7056 u16 16) u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4401 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,(R Z5137 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z5708,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3439,(R Z7372 u16 16),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,Z3696,(R (R Z7792 u30 30) u94 94),Z161⟩,⟨Z1031,(R (R Z4770 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1987,Z5270,Z1987,Z1987⟩,⟨Z2743,Z6320,Z2743,Z2743⟩⟩,⟨⟨(R Z321 u23 23),Z3885,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1299,(R Z4944 u76 76),Z1299,Z1299⟩,⟨(R u43 Z2214 43),(R (R Z5422 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2993 u124 124),(R Z6822 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4249,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R Z1514 u94 94),(R Z5064 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(R (R Z5579 u23 23) u87 87),Z2329,Z2329⟩,⟨(R u128 Z3246 128),(R (R Z7141 u30 30) u94 94),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4450,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1782,(R Z5160 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2526 49),Z5756,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R (R Z7435 u30 30) u94 94),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R (R Z7457 u30 30) u94 94),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4467,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5170 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2531 49),Z5767,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z174,Z3713,Z174,Z174⟩,⟨(R Z1064 u23 23),Z4788,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z1992 u104 104),Z5280,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R Z2760 u56 56),Z6372,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z330,(R (R Z3993 u23 23) u87 87),Z330,Z330⟩,⟨Z1306,(R Z4953 u76 76),Z1306,Z1306⟩,⟨(R u43 Z2222 43),(R (R Z5429 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2998 u124 124),(R (R (R Z6850 u30 30) u94 94) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4260 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1572,(R Z5071 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2334 45),Z5590,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u120 Z3298 120) 128),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,(R Z7552 u104 104),(R u65 Z34 65)⟩,⟨Z921,Z4572,Z921,Z921⟩,⟨Z1862,Z5198,Z1862,Z1862⟩,⟨(R u49 Z2579 49),Z5852,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z218,Z3767,Z218,Z218⟩,⟨Z1102,(R (R Z4824 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2041,(R (R Z5333 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2801,(R (R Z6574 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z359,(R (R (R Z4068 u23 23) u76 76) u87 87),Z359,Z359⟩,⟨(R u92 Z1349 92),(R (R (R Z4978 u23 23) u76 76) u87 87),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2239 107),(R (R Z5516 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z6920 u16 16) u88 88),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4369 u23 23) u87 87),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1608,(R Z5097 u78 78),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5623,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3328,(R Z7300 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R (R (R Z7658 u30 30) u88 88) u94 94),(R u65 Z67 65)⟩,⟨Z970,Z4688,Z970,Z970⟩,⟨(R u45 Z1898 45),(R (R Z5226 u23 23) u87 87),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u60 Z2648 60),(R (R Z6134 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z258,Z3823,Z258,Z258⟩,⟨Z1212,Z4903,Z1212,Z1212⟩,⟨(R Z2072 u56 56),Z5366,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u49 Z2902 49),(R Z6715 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4137 u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1398,(R Z5006 u76 76),Z1398,Z1398⟩,⟨(R u107 Z2273 107),(R (R Z5536 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3141 109),(R (R (R Z7003 u30 30) u94 94) u104 104),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4385 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u128 Z1661 128),(R Z5118 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u49 Z2490 49),Z5670,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3394,(R (R Z7339 u16 16) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R (R Z7777 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z1002,(R Z4751 u78 78),Z1002,Z1002⟩,⟨Z1957,Z5249,Z1957,Z1957⟩,⟨(R u113 Z2712 113),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3873,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1278,(R Z4924 u76 76),Z1278,Z1278⟩,⟨Z2195,Z5401,Z2195,Z2195⟩,⟨(R u60 Z2961 60),(R Z6777 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z472,(R Z4184 u78 78),Z472,Z472⟩,⟨Z1477,(R Z5045 u76 76),Z1477,Z1477⟩,⟨(R u109 Z2317 109),(R (R Z5560 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3195 128),(R Z7064 u16 16),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z756,(R (R Z4414 u23 23) u87 87),Z756,Z756⟩,⟨Z1770,(R Z5146 u78 78),Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z5716,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,(R (R Z7385 u16 16) u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7469,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4484,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R Z5176 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),Z5773,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z186,Z3722,Z186,Z186⟩,⟨Z1077,Z4794,Z1077,Z1077⟩,⟨Z1996,Z5291,Z1996,Z1996⟩,⟨Z2769,Z6424,Z2769,Z2769⟩⟩,⟨⟨Z341,Z4012,Z341,Z341⟩,⟨Z1317,(R Z4961 u76 76),Z1317,Z1317⟩,⟨(R u107 Z2226 107),Z5438,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z6854 u30 30) u94 94),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u43 Z525 43),Z4292,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1578,(R Z5076 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2338 45),Z5597,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R (R (R Z7599 u30 30) u94 94) u104 104),(R u1 Z39 1)⟩,⟨Z926,Z4592,Z926,Z926⟩,⟨Z1877,Z5203,Z1877,Z1877⟩,⟨(R u113 Z2603 113),Z5882,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1111,Z4848,Z1111,Z1111⟩,⟨(R Z2047 u104 104),(R (R Z5339 u23 23) u87 87),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z6586 u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z366,(R Z4088 u76 76),Z366,Z366⟩,⟨Z1371,(R Z4985 u76 76),Z1371,Z1371⟩,⟨(R u43 Z2243 43),(R (R Z5522 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),Z6939,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4373 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1617,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5638,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3357,(R (R Z7308 u16 16) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R (R Z7674 u88 88) u104 104),(R u65 Z71 65)⟩,⟨(R Z984 u87 87),Z4708,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1918 109),(R (R Z5233 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2664,Z6156,Z2664,Z2664⟩⟩,⟨⟨Z267,Z3845,Z267,Z267⟩,⟨(R Z1222 u23 23),(R (R Z4908 u76 76) u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5372,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2930 113),Z6724,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4142 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1412,(R Z5012 u76 76),Z1412,Z1412⟩,⟨(R u45 Z2301 45),(R (R Z5542 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3150 109),(R (R Z7007 u30 30) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4391 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5125 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2495 49),Z5685,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3415,(R (R (R Z7363 u16 16) u30 30) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z139,Z3674,(R (R (R Z7782 u30 30) u94 94) u104 104),Z139⟩,⟨Z1018,(R Z4756 u78 78),Z1018,Z1018⟩,⟨Z1965,Z5256,Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R (R Z6269 u16 16) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3878,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1284,(R Z4928 u76 76),Z1284,Z1284⟩,⟨Z2202,Z5410,Z2202,Z2202⟩,⟨Z2978,Z6786,Z2978,Z2978⟩⟩,⟨⟨Z478,(R (R Z4198 u23 23) u87 87),Z478,Z478⟩,⟨Z1503,(R Z5056 u76 76),Z1503,Z1503⟩,⟨(R u109 Z2322 109),(R (R Z5566 u23 23) u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,(R (R (R Z7109 u30 30) u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z773,(R (R Z4420 u23 23) u87 87),Z773,Z773⟩,⟨Z1775,(R Z5150 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z5741,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,(R Z7399 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R Z7507 u88 88),(R u65 Z25 65)⟩,⟨Z883,Z4512,Z883,Z883⟩,⟨Z1840,(R Z5182 u78 78),Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z5782,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3758,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1091 u87 87),(R (R Z4813 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,Z5312,Z2017,Z2017⟩,⟨(R u120 Z2775 120),(R (R (R Z6459 u30 30) u88 88) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z349 u87 87),Z4048,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1333 u28 28) u30 30),(R (R (R Z4968 u23 23) u76 76) u87 87),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),Z5502,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3041 107),(R Z6885 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4307,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1585,(R Z5082 u78 78),Z1585,Z1585⟩,⟨(R u109 Z2358 109),Z5603,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3318,(R (R Z7258 u30 30) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R (R Z7603 u30 30) u94 94),(R u1 Z43 1)⟩,⟨Z932,Z4620,Z932,Z932⟩,⟨(R Z1884 u104 104),Z5209,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2613 113),(R (R Z5996 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1131,Z4859,Z1131,Z1131⟩,⟨Z2053,Z5355,Z2053,Z2053⟩,⟨(R u120 Z2819 120),Z6604,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4116 u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1387 92),(R Z4992 u76 76),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2247 43),(R (R Z5526 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3113 45),Z6954,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4377 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1623 u87 87),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2457 u16 16),Z5646,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,(R (R Z7320 u16 16) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7703 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z989,(R Z4736 u76 76),Z989,Z989⟩,⟨(R u109 Z1931 109),Z5238,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2673 120),(R (R Z6198 u30 30) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z273,Z3859,Z273,Z273⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z4912 u76 76) u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5380,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R (R Z6739 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),(R Z4156 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1450 92),(R Z5019 u76 76),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 Z2309 45),(R (R Z5546 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3179 u64 64),(R Z7037 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z741,(R (R Z4398 u23 23) u87 87),Z741,Z741⟩,⟨Z1731,(R Z5130 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z5700,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3434,(R (R (R Z7367 u16 16) u30 30) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3684,(R (R Z7787 u30 30) u94 94),Z158⟩,⟨Z1025,(R Z4763 u78 78),Z1025,Z1025⟩,⟨Z1976,Z5267,Z1976,Z1976⟩,⟨Z2731,(R Z6286 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z309,Z3882,Z309,Z309⟩,⟨Z1292,(R Z4936 u76 76),Z1292,Z1292⟩,⟨Z2206,(R (R Z5419 u23 23) u87 87),Z2206,Z2206⟩,⟨Z2990,Z6801,Z2990,Z2990⟩⟩,⟨⟨Z505,Z4206,Z505,Z505⟩,⟨Z1509,(R Z5061 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2326 109),(R (R Z5572 u23 23) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3239 128),(R (R Z7138 u30 30) u94 94),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z811,Z4426,Z811,Z811⟩,⟨Z1779,(R Z5156 u78 78),Z1779,Z1779⟩,⟨(R u49 Z2523 49),Z5752,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,(R (R Z7414 u30 30) u94 94),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3550,(R (R Z7534 u30 30) u94 94),(R u65 Z29 65)⟩,⟨Z905,Z4552,Z905,Z905⟩,⟨Z1853,(R (R Z5194 u23 23) u87 87),Z1853,Z1853⟩,⟨Z2574,Z5830,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1096,(R (R Z4817 u23 23) u87 87),Z1096,Z1096⟩,⟨Z2022,(R (R Z5329 u23 23) u87 87),Z2022,Z2022⟩,⟨Z2779,Z6504,Z2779,Z2779⟩⟩,⟨⟨Z353,(R Z4062 u76 76),Z353,Z353⟩,⟨Z1341,(R (R (R Z4972 u23 23) u76 76) u87 87),Z1341,Z1341⟩,⟨(R u107 Z2235 107),(R (R Z5512 u23 23) u87 87),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3047 u124 124),(R (R Z6908 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4318,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1598 u23 23),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R Z2381 u78 78),Z5611,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3324,(R Z7281 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),(R u65 Z63 65)⟩,⟨(R Z957 u23 23),Z4648,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1888 u104 104),(R (R Z5222 u23 23) u87 87),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2626,Z6016,Z2626,Z2626⟩⟩,⟨⟨Z249,Z3816,Z249,Z249⟩,⟨(R Z1144 u88 88),Z4867,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2060,Z5361,Z2060,Z2060⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6676,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z381,(R Z4130 u78 78),Z381,Z381⟩,⟨(R u92 Z1391 92),(R Z5000 u76 76),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2251 43),(R (R Z5532 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3121 45),(R Z6977 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4381 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z5114 u23 23) u78 78) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u128 Z2473 128),Z5658,(R u128 Z2473 128),(R u128 Z2473 128)⟩,⟨Z3382,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R (R Z7772 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z995,(R Z4741 u76 76),Z995,Z995⟩,⟨Z1950,Z5242,Z1950,Z1950⟩,⟨(R u49 Z2687 49),(R Z6244 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z285,Z3863,Z285,Z285⟩,⟨Z1266,(R (R Z4919 u76 76) u78 78),Z1266,Z1266⟩,⟨Z2177,Z5389,Z2177,Z2177⟩,⟨(R u60 Z2957 60),(R (R Z6767 u16 16) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z460,(R Z4166 u78 78),Z460,Z460⟩,⟨(R (R u92 (R Z1463 u76 76) 92) u124 124),(R Z5031 u76 76),(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R u92 (R Z1463 u76 76) 92) u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z5554 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7059 u16 16) u30 30) u94 94),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4402 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1755,(R Z5138 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2510 113),Z5709,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,(R Z7375 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z162,Z3707,(R (R Z7794 u30 30) u94 94),Z162⟩,⟨(R u92 Z1035 92),Z4773,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1988,Z5271,Z1988,Z1988⟩,⟨Z2751,Z6330,Z2751,Z2751⟩⟩,⟨⟨(R Z323 u23 23),Z3886,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1301,(R Z4947 u76 76),Z1301,Z1301⟩,⟨(R u43 Z2216 43),(R (R Z5423 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2994 u124 124),(R Z6824 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4250,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1515 u94 94),(R Z5065 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z5580 u23 23) u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,(R (R Z7142 u30 30) u94 94),Z3263,Z3263⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4451,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1784,(R Z5163 u78 78),Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z5759,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3496,(R (R Z7453 u30 30) u94 94),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38352 ok38352)
