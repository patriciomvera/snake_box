import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s22948 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822257240352062128152) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 14966161512) (lf 1368103) (lf 1368103)) (lf 40136939708425) (lf 974963)) (node (node (lf 7379382255801213173892) (lf 113263120072776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4362477613) (lf 747685508603494414) (lf 4362477613) (lf 4362477613)) (lf 1728659) (lf 3359007)) (node (node (lf 1812111379) (lf 1008908579568877626) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 6789203550022498926628) (lf 105015777091751) (lf 105015777091751)) (lf 1007691) (lf 3539297)) (node (node (lf 6789122479188201341064) (lf 14966587440) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823350956091) (lf 8929278100447367282850) (lf 14228676692))) (node (node (node (lf 1409359877) (lf 138549069316126) (lf 1409359877) (lf 1409359877)) (node (lf 12349374600) (lf 87970057928712) (lf 12349374600) (lf 12349374600)) (lf 13758980235) (lf 8389615723)) (node (node (lf 95117487743115) (lf 14228111444) (lf 95117487743115) (lf 95117487743115)) (node (lf 133603213631667) (lf 738678309751390228) (lf 133603213631667) (lf 133603213631667)) (lf 9003002017000365523092) (lf 3244337)) (node (node (lf 117108257235091) (lf 1004380791624548364) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558553) (lf 93465736970282) (lf 35737953558553) (lf 35737953558553)) (lf 1663131) (lf 3252619)) (node (node (lf 10551960965571011592206) (lf 950357388916310052) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8523341855) (lf 135255433986214) (lf 86871082516496))) (node (node (node (lf 13221798021) (lf 109963242962996) (lf 13221798021) (lf 13221798021)) (node (lf 3020251149) (lf 666609717912698892) (lf 3020251149) (lf 3020251149)) (lf 13758931085) (lf 16980549853)) (node (node (lf 87420906365067) (lf 1008893186406088734) (lf 87420906365067) (lf 87420906365067)) (node (lf 64325255864341) (lf 801730904363253796) (lf 64325255864341) (lf 64325255864341)) (lf 1728663) (lf 3375425)) (node (node (lf 10671562903) (lf 1004392886386851854) (lf 10671562903) (lf 10671562903)) (lf 12416622745) (lf 794719) (lf 3473791)) (node (node (lf 123705863954585) (lf 950357389318963242) (lf 123705863954585) (lf 123705863954585)) (lf 12953575585) (lf 13503584176538450182222) (lf 711647914417700880))) (node (node (node (lf 13745036271621) (lf 105565599039546) (lf 13745036271621) (lf 13745036271621)) (node (lf 11611177100) (lf 801717702841729036) (lf 11611177100) (lf 11611177100)) (lf 15101190289) (lf 3547567)) (node (node (lf 1224988445433233416) (lf 7822284277342989189172) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1098979476296319124) (lf 134151156957232) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 729161) (lf 3539279)) (node (node (lf 84628054252196339615170568) (lf 122606285127700) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 4362559541) (lf 876645) (lf 13087703092)) (node (node (lf 1351843) (lf 14966177840) (lf 1351843) (lf 1351843)) (lf 117111747289221) (lf 68727329169461) (lf 116558433779736)))) (node (node (node (node (lf 1138821) (lf 8265096191712208519192) (lf 1138821) (lf 1138821)) (node (lf 15503646887) (lf 134154579509358) (lf 15503646887) (lf 15503646887)) (lf 12101460469257547055112) (lf 8523800631)) (node (node (lf 9597722763) (lf 13422805064) (lf 9597722763) (lf 9597722763)) (node (lf 1369129474381414416) (lf 882793497424855054) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 102762089264516544363790356) (lf 3522847)) (node (node (lf 10403094675) (lf 9298167936022699835476) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 90167202086948) (lf 105015642742935) (lf 105015642742935)) (lf 1827037) (lf 3178857)) (node (node (lf 7969822190145161576584) (lf 122608298491966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362592287) (lf 7047258149) (lf 15033983072))) (node (node (node (lf 2483200005) (lf 102266124582956) (lf 2483200005) (lf 2483200005)) (node (lf 102815948431499) (lf 765686706665242632) (lf 102815948431499) (lf 102815948431499)) (lf 1679437) (lf 8523833403)) (node (node (lf 112711552835717) (lf 6715389548831227346974) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929061900174174208146) (lf 6567779561946705330196) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 778263) (lf 3359031)) (node (node (lf 117110136316053) (lf 950350790235832332) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543157) (lf 97863783039024) (lf 4362543157) (lf 4362543157)) (lf 6510321749) (lf 3449251)) (node (node (lf 88521357615255) (lf 116009483468836) (lf 88521357615255) (lf 88521357615255)) (lf 105015911309471) (lf 7449976939) (lf 102264245534736))) (node (node (node (lf 4764852231) (lf 123157382692916) (lf 4764852231) (lf 4764852231)) (node (lf 3288702989) (lf 801728703997820940) (lf 3288702989) (lf 3288702989)) (lf 61028197523471) (lf 14093884496544365527102)) (node (node (lf 113810124955783) (lf 819749698637578284) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716973740197) (lf 765703206855852070) (lf 101716973740197) (lf 101716973740197)) (lf 2023623) (lf 3547567)) (node (node (lf 12282159251) (lf 1004396184921784334) (lf 12282159251) (lf 12282159251)) (lf 4228341811) (lf 1843423) (lf 13087408144)) (node (node (lf 106113677861009) (lf 116009886089258) (lf 106113677861009) (lf 106113677861009)) (lf 581699) (lf 16577896691) (lf 9298077826646756917264))) (node (node (node (lf 84122371432583) (lf 116560715481146) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449485355) (lf 76972793659404) (lf 7449485355) (lf 7449485355)) (lf 13758963857) (lf 3375377)) (node (node (lf 79724190736521) (lf 9298113875234985246772) (lf 79724190736521) (lf 79724190736521)) (node (lf 34638441930803) (lf 882806692772347960) (lf 34638441930803) (lf 34638441930803)) (lf 14564368585) (lf 3539285)) (node (node (lf 84122774184073) (lf 116008409235476) (lf 84122774184073) (lf 84122774184073)) (lf 8389091381) (lf 1925349) (lf 12482723875)) (node (node (lf 1351717) (lf 1004407182856798264) (lf 1351717) (lf 1351717)) (lf 8412670172895966150788) (lf 134706483601589) (lf 7822194189957278826520)))) (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (node (lf 12416508069) (lf 720654014831771656) (lf 12416508069) (lf 12416508069)) (lf 13490512009) (lf 7986815033)) (node (node (lf 10403045515) (lf 138552156323916) (lf 10403045515) (lf 10403045515)) (node (lf 92487031319406406334308386) (lf 1098966279539032078) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 119311307415701) (lf 3260709)) (node (node (lf 7748434236364146507923) (lf 122606285029384) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 855777391849898026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810587) (lf 3178861)) (node (node (lf 2080595979) (lf 14966587500) (lf 2080595979) (lf 2080595979)) (lf 34638576148511) (lf 16443547845) (lf 1597566))) (node (node (node (lf 10000343173) (lf 113261241024556) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578930204834) (lf 855758703239348232) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12249052438445024641036) (lf 16846315707)) (node (node (lf 918828891648401546) (lf 6863008537417445982238) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638579237) (lf 828743699055116308) (lf 31339638579237) (lf 31339638579237)) (lf 103367511432038938879508502) (lf 3178809)) (node (node (lf 954862087250813074) (lf 122604942131212) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288719541) (lf 1098982770468175920) (lf 106115288719541) (lf 106115288719541)) (lf 8389369941) (lf 3187075)) (node (node (lf 105014032031887) (lf 950352991003951142) (lf 105014032031887) (lf 105014032031887)) (lf 105565935583390) (lf 68726792478797) (lf 113259361976336))) (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (node (lf 7315234853) (lf 87970326364172) (lf 7315234853) (lf 7315234853)) (lf 12322920488879339913230) (lf 2072769)) (node (node (lf 927828394321764486) (lf 7822239241346715402292) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 134702322573477) (lf 93469226663978) (lf 134702322573477) (lf 134702322573477)) (lf 1777753) (lf 3293511)) (node (node (lf 6715326495144419672198) (lf 1004407180038225934) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 138001528610987) (lf 1585320401457348696) (lf 107212585287704)) (node (node (lf 1008894837821472912) (lf 122607492284464) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1613893) (lf 9224480056519836713138) (lf 94568200896536))) (node (node (node (lf 13490004103) (lf 109964048269376) (lf 13490004103) (lf 13490004103)) (node (lf 7449600049) (lf 801717706734059532) (lf 7449600049) (lf 7449600049)) (lf 15101141137) (lf 3277077)) (node (node (lf 9731956873) (lf 837769594705231926) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 104464342958142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1008925627771322520) (lf 3391835)) (node (node (lf 88520954912905) (lf 116008409743380) (lf 88520954912905) (lf 88520954912905)) (lf 8389140525) (lf 1925351) (lf 13087801408)) (node (node (lf 88255274414894044026257412) (lf 1098994319904112696) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15503794375) (lf 134705544077493) (lf 7822230218754297856024)))) (node (node (node (node (lf 1597579) (lf 112160789856286) (lf 1597579) (lf 1597579)) (node (lf 101166211170440) (lf 87970057420808) (lf 101166211170440) (lf 101166211170440)) (lf 5302231115) (lf 1693418338057388088)) (node (node (lf 13624500363) (lf 138552290541646) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 78072573722638) (lf 133602945179827) (lf 133602945179827)) (lf 9003002018649834406084) (lf 3309863)) (node (node (lf 10182836929063844724740) (lf 1004407179635572744) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 1098971775351783466) (lf 1515577) (lf 1515577)) (lf 1728715) (lf 3162479)) (node (node (lf 12550660251) (lf 950352990869733412) (lf 12550660251) (lf 12550660251)) (lf 69823216705567) (lf 7047274567) (lf 113262784921678))) (node (node (node (lf 11074117765) (lf 11543756844) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 639588116121894924) (lf 1417261) (lf 1417261)) (lf 13758980293) (lf 8389566573)) (node (node (lf 2080514063) (lf 837756400565698590) (lf 2080514063) (lf 2080514063)) (node (lf 64324987412501) (lf 9002812830075578630164) (lf 64324987412501) (lf 64324987412501)) (lf 2023641) (lf 3277117)) (node (node (lf 2080579607) (lf 116007872856076) (lf 2080579607) (lf 2080579607)) (node (lf 106115288719513) (lf 134148204101680) (lf 106115288719513) (lf 106115288719513)) (lf 14832804045) (lf 3359103)) (node (node (lf 8191210140627843072142) (lf 116009617702950) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4362592313) (lf 13429788191944845590572) (lf 9664708624))) (node (node (node (lf 13356032135) (lf 116560447045686) (lf 13356032135) (lf 13356032135)) (node (lf 11611226276) (lf 747674507178983436) (lf 11611226276) (lf 11611226276)) (lf 1695949) (lf 3162371)) (node (node (lf 26939175854093) (lf 8264979113515059462196) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 107762877497392) (lf 134702591025301) (lf 134702591025301)) (lf 5973385241) (lf 3457357)) (node (node (lf 31337759285257) (lf 122605076840462) (lf 31337759285257) (lf 31337759285257)) (lf 1126004372998078634) (lf 193520556818520) (lf 13087637548)) (node (node (lf 303139) (lf 122608297689136) (lf 303139) (lf 303139)) (lf 97926681115943859833552900) (lf 8389566549) (lf 105563317338136))) (node (node (node (lf 10268844169) (lf 123158187999296) (lf 10268844169) (lf 10268844169)) (node (lf 7449436175) (lf 76973062553612) (lf 7449436175) (lf 7449436175)) (lf 696403) (lf 3408153)) (node (node (lf 10805715085) (lf 1135007170112225334) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091763) (lf 828752495148138532) (lf 105015777091763) (lf 105015777091763)) (lf 761883) (lf 3440993)) (node (node (lf 119307280490633) (lf 122606687879206) (lf 119307280490633) (lf 119307280490633)) (lf 1564735) (lf 1990891) (lf 13825761358)) (node (node (lf 12148056197) (lf 116011228315710) (lf 12148056197) (lf 12148056197)) (lf 15503777927) (lf 1103514964915290292) (lf 7084369463003828371480))))) (node (node (node (node (node (lf 155655) (lf 8264979098121896673304) (lf 155655) (lf 155655)) (node (lf 6912663591) (lf 134154579509352) (lf 6912663591) (lf 6912663591)) (lf 57729259986953) (lf 1040503)) (node (node (lf 1138699) (lf 116561655005256) (lf 1138699) (lf 1138699)) (node (lf 3288702993) (lf 87970460073998) (lf 3288702993) (lf 3288702993)) (lf 1744981) (lf 3440927)) (node (node (lf 3422724115) (lf 7822338327135587500096) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091735) (lf 9002812838871671652388) (lf 105015777091735) (lf 105015777091735)) (lf 614427) (lf 3162467)) (node (node (lf 7969714099905612644488) (lf 122607493185586) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362592311) (lf 7315726437) (lf 15033172003))) (node (node (node (lf 2483101701) (lf 10604232734) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1098966279136378888) (lf 1400875) (lf 1400875)) (lf 15772278987) (lf 8389615675)) (node (node (lf 112711552835723) (lf 138553498501216) (lf 112711552835723) (lf 112711552835723)) (node (lf 133603213598867) (lf 801728704534691860) (lf 133603213598867) (lf 133603213598867)) (lf 729159) (lf 3162419)) (node (node (lf 117110136283283) (lf 950340894631034892) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543159) (lf 1098971775352274986) (lf 4362543159) (lf 4362543159)) (lf 2056347) (lf 3375481)) (node (node (lf 10551960982613777399830) (lf 950360687451242532) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115691405495) (lf 7047274569) (lf 94567664025616))) (node (node (node (lf 1006706695) (lf 112162266251316) (lf 1006706695) (lf 1006706695)) (node (lf 7315234859) (lf 747685508469276684) (lf 7315234859) (lf 7315234859)) (lf 14832738445) (lf 139105000128732)) (node (node (lf 87420906365063) (lf 7379508371979579588652) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557072917) (lf 828752502127525924) (lf 3557072917) (lf 3557072917)) (lf 1827015) (lf 3440961)) (node (node (lf 10268893319) (lf 950350790370050062) (lf 10268893319) (lf 10268893319)) (lf 12953526425) (lf 778319) (lf 3506559)) (node (node (lf 106113677910161) (lf 950360687853895722) (lf 106113677910161) (lf 106113677910161)) (lf 12953526433) (lf 7852679219) (lf 819734305474789392))) (node (node (node (lf 40133852274697) (lf 109963645616186) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288686631) (lf 828739301008605196) (lf 3288686631) (lf 3288686631)) (lf 1695889) (lf 3293449)) (node (node (lf 1225005488064806924) (lf 9298023803242437673012) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1098977826827436180) (lf 828760198708920370) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 5973286937) (lf 3375445)) (node (node (lf 10330573028832560988168) (lf 950349691261059092) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 4362559533) (lf 942183) (lf 12214255651)) (node (node (lf 1368227) (lf 134154579509296) (lf 1368227) (lf 1368227)) (lf 7822338331541218279556) (lf 112434676543674628493180980) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 954846692342661144) (lf 1204357) (lf 1204357)) (node (lf 15503515783) (lf 720652915320127496) (lf 15503515783) (lf 15503515783)) (lf 12101532535098123534344) (lf 16577880247)) (node (node (lf 10403029131) (lf 113263388508236) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 87970460532750) (lf 1466419) (lf 1466419)) (lf 102762974726248130400632852) (lf 3178789)) (node (node (lf 12013707411) (lf 1135023662786642004) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 91266713255974) (lf 135802505322663) (lf 135802505322663)) (lf 1810643) (lf 3211625)) (node (node (lf 7969822190145161560200) (lf 116011631378500) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8523358271) (lf 7315693637) (lf 16912769148))) (node (node (node (lf 4630683653) (lf 105564659515436) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 765686710691774472) (lf 129205167038635) (lf 129205167038635)) (lf 59928551710789) (lf 16980599027)) (node (node (lf 774698310208405636) (lf 6862963501421172195358) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929061901273685835922) (lf 6789140490831622602772) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 974919) (lf 3424567)) (node (node (lf 117110136283269) (lf 1004393985764278284) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825639449) (lf 101162317971504) (lf 3825639449) (lf 3825639449)) (lf 6510321741) (lf 3473785)) (node (node (lf 88521357615247) (lf 122606553235492) (lf 88521357615247) (lf 88521357615247)) (lf 864796144299327646) (lf 16846250155) (lf 105562780467216))) (node (node (node (lf 9597689991) (lf 138550545711156) (lf 9597689991) (lf 9597689991)) (node (lf 7315267629) (lf 828750301762093068) (lf 7315267629) (lf 7315267629)) (lf 12322920488879339946054) (lf 14093884494345342271550)) (node (node (lf 711647915559436422) (lf 837764097147093036) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101716973740181) (lf 91270202916902) (lf 101716973740181) (lf 101716973740181)) (lf 1630359) (lf 3195205)) (node (node (lf 10671546503) (lf 122605076348942) (lf 10671546503) (lf 10671546503)) (lf 3959840811) (lf 1827023) (lf 837748699420712976)) (node (node (lf 123705863905425) (lf 116009886122026) (lf 123705863905425) (lf 123705863905425)) (lf 1614019) (lf 16846332147) (lf 9298086833846011674640))) (node (node (node (lf 9731907719) (lf 123157785346106) (lf 9731907719) (lf 9731907719)) (node (lf 3288653839) (lf 76973062094860) (lf 3288653839) (lf 3288653839)) (lf 1843405) (lf 3457297)) (node (node (lf 88520417992845) (lf 954862085505450036) (lf 88520417992845) (lf 88520417992845)) (node (lf 31339772796967) (lf 101165808025656) (lf 31339772796967) (lf 31339772796967)) (lf 14564368537) (lf 3359063)) (node (node (lf 101715094462613) (lf 950357387842568212) (lf 101715094462613) (lf 101715094462613)) (lf 8389091373) (lf 1990885) (lf 12482797626)) (node (node (lf 10773132750418740527108) (lf 116010825646136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5302198343) (lf 139104664461525) (lf 8264916047727113371672)))) (node (node (node (node (lf 1597575) (lf 102265185058846) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 738678308946083848) (lf 11208532105) (lf 11208532105)) (lf 14564270277) (lf 7852597305)) (node (node (lf 11476787339) (lf 13691240524) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319405306755432466) (lf 747675610717143054) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 134704738771093) (lf 3309861)) (node (node (lf 1220629) (lf 1004393985495842824) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 882798990016774186) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827019) (lf 3195245)) (node (node (lf 3959676955) (lf 14161281134) (lf 3959676955) (lf 3959676955)) (lf 69823216705591) (lf 16443547813) (lf 878307491057238046))) (node (node (node (lf 11074084997) (lf 116559775957036) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 855758703373565960) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 12249124496039062568972) (lf 16846250171)) (node (node (lf 918828891447050372) (lf 7084369466302363254814) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187621) (lf 81371108605972) (lf 3557187621) (lf 3557187621)) (lf 1777875) (lf 3211577)) (node (node (lf 954862087049461892) (lf 950360685840629772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12416639157) (lf 107759387836464) (lf 12416639157) (lf 12416639157)) (lf 8389369933) (lf 3219847)) (node (node (lf 8191075032088930599054) (lf 1004396186532397094) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 105565935550622) (lf 68726792429645) (lf 116557896908816))) (node (node (node (lf 11208351879) (lf 109963377180726) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 6272631652368769122316) (lf 7315234829) (lf 7315234829)) (lf 100949364644899552838074382) (lf 16980385985)) (node (node (lf 927828394254614662) (lf 9297978767246163886132) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573461) (lf 93469226680362) (lf 134702322573461) (lf 134702322573461)) (lf 6510288981) (lf 3424585)) (node (node (lf 1253401) (lf 950367283044712462) (lf 1253401) (lf 1253401)) (lf 102816351084699) (lf 1585320401457348696) (lf 10603487262)) (node (node (lf 1008911880453079192) (lf 116010825220144) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 46734412161093) (lf 2007157) (lf 98966247473176))) (node (node (node (lf 84122371432581) (lf 112163071557696) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449485327) (lf 828739304498331660) (lf 7449485327) (lf 7449485327)) (lf 1646737) (lf 3293461)) (node (node (lf 10805715087) (lf 7527136373262611120182) (lf 10805715087) (lf 10805715087)) (node (lf 93696104703966975552176150) (lf 765702099828031524) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 761939) (lf 3318163)) (node (node (lf 101715631349909) (lf 1098994317488193556) (lf 101715631349909) (lf 101715631349909)) (lf 8389042221) (lf 1990887) (lf 13423370312)) (node (node (lf 12148121765) (lf 950367286265937982) (lf 12148121765) (lf 12148121765)) (lf 13490512007) (lf 1135041812513980628) (lf 8264952076524132401176)))) (node (node (node (node (lf 1597587) (lf 113260301500446) (lf 1597587) (lf 1597587)) (node (lf 12349391012) (lf 801728703729385480) (lf 12349391012) (lf 12349391012)) (lf 7181279307) (lf 1693417238545760312)) (node (node (lf 1155085) (lf 13825458254) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 1098956382188994574) (lf 102816485367955) (lf 102816485367955)) (lf 8117540287063797563540) (lf 3326247)) (node (node (lf 83418980840614172431630340) (lf 116007604437000) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 828755797172748330) (lf 35737953558581) (lf 35737953558581)) (lf 2056403) (lf 3285391)) (node (node (lf 12550627475) (lf 1004396186398179364) (lf 12550627475) (lf 12550627475)) (lf 4228309023) (lf 7047274535) (lf 116561319805012))) (node (node (node (lf 13221601413) (lf 100067638165556) (lf 13221601413) (lf 13221601413)) (node (lf 3288703019) (lf 639588120148426764) (lf 3288703019) (lf 3288703019)) (lf 13758980237) (lf 8389501021)) (node (node (lf 43432789811215) (lf 7600923336363444011038) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639461) (lf 7010591491709087449108) (lf 3825639461) (lf 3825639461)) (lf 1777815) (lf 3309885)) (node (node (lf 3691192343) (lf 1098994316951322636) (lf 3691192343) (lf 3691192343)) (node (lf 12416639129) (lf 7010591508201761865778) (lf 12416639129) (lf 12416639129)) (lf 16980353237) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 122606687469606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362592305) (lf 13429720636300764741676) (lf 6715326490739862650896))) (node (node (node (lf 7305658333200028598407) (lf 123157516910646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119165653132) (lf 747674511339733004) (lf 95119165653132) (lf 95119165653132)) (lf 13893214353) (lf 3260675)) (node (node (lf 26939175854089) (lf 837768495193604148) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 10738270256) (lf 134702322458773) (lf 134702322458773)) (lf 6510288969) (lf 3359055)) (node (node (lf 10330428896601853558792) (lf 116008007090190) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1126004372998078618) (lf 15101305049) (lf 12080021539)) (node (node (lf 319523) (lf 116011630624816) (lf 319523) (lf 319523)) (lf 117111747322053) (lf 8389566517) (lf 109961363914776))) (node (node (node (lf 110511187435657) (lf 138551351017536) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449600039) (lf 76973196804108) (lf 7449600039) (lf 7449600039)) (lf 1745107) (lf 3424537)) (node (node (lf 10805715081) (lf 8265006138411358617658) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 882795691481890852) (lf 101717107957927) (lf 101717107957927)) (lf 680011) (lf 3473761)) (node (node (lf 101715631349897) (lf 116009886548010) (lf 101715631349897) (lf 101715631349897)) (lf 35738356244535) (lf 1925315) (lf 13825065027)) (node (node (lf 15369412773) (lf 122608298082366) (lf 15369412773) (lf 15369412773)) (lf 8486430125394151096454) (lf 9298262528114529304756) (lf 7822239225953552613400))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822284261949826400280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 14160871532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 57729259970569) (lf 974951)) (node (node (lf 1006739467) (lf 123158724870216) (lf 1006739467) (lf 1006739467)) (node (lf 4362477585) (lf 801728704132038670) (lf 4362477585) (lf 4362477585)) (lf 64327135043605) (lf 3473695)) (node (node (lf 3422740499) (lf 9298113881832055013440) (lf 3422740499) (lf 3422740499)) (node (lf 135802505339063) (lf 9002839860469435924516) (lf 135802505339063) (lf 135802505339063)) (lf 1007643) (lf 3309923)) (node (node (lf 7969822190145161576596) (lf 122607895838776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738356211743) (lf 7852597349) (lf 15033720928))) (node (node (node (lf 1409392645) (lf 98967589650476) (lf 1409392645) (lf 1409392645)) (node (lf 3959791659) (lf 738665108900970504) (lf 3959791659) (lf 3959791659)) (lf 13893197963) (lf 8523833459)) (node (node (lf 95117487743109) (lf 15033417824) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929061901273753084066) (lf 828750302298963988) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 974937) (lf 3309875)) (node (node (lf 99516071190661) (lf 122606285062156) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655833) (lf 828760191729549360) (lf 3825655833) (lf 3825655833)) (lf 9224371956932425629850) (lf 3408249)) (node (node (lf 10551960982613777399822) (lf 950363985986175012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 106115691405471) (lf 7047258185) (lf 98965710602256))) (node (node (node (lf 2617319431) (lf 113261777895476) (lf 2617319431) (lf 2617319431)) (node (lf 3288703013) (lf 765699906978791436) (lf 3288703013) (lf 3288703013)) (lf 990904631520952460) (lf 14093884496544902529118)) (node (node (lf 113810124972175) (lf 7822230229749414133804) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852171301) (lf 90170691780644) (lf 7852171301) (lf 7852171301)) (lf 2023647) (lf 3506497)) (node (node (lf 12282175639) (lf 1004393985898496014) (lf 12282175639) (lf 12282175639)) (lf 864792845495992472) (lf 1040479) (lf 3539327)) (node (node (lf 123705863954577) (lf 950363986388828202) (lf 123705863954577) (lf 123705863954577)) (lf 106115624272032) (lf 7986896947) (lf 7600923328666862616592))) (node (node (node (lf 9739988966106397196292) (lf 112162668904506) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259883) (lf 855760899175481356) (lf 4228259883) (lf 4228259883)) (lf 15101173961) (lf 3195149)) (node (node (lf 1225005488064806920) (lf 9298059832039456702516) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1098979476296204436) (lf 1098976176351641650) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 729113) (lf 3391829)) (node (node (lf 10330573028832560971784) (lf 950350790772703252) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 8389140539) (lf 106994141370981130044981282) (lf 12215148598)) (node (node (lf 1400995) (lf 116010422992946) (lf 1400995) (lf 1400995)) (lf 8412634141899923931268) (lf 139104664576213) (lf 138548666662936)))) (node (node (node (node (lf 1597573) (lf 94568603549726) (lf 1597573) (lf 1597573)) (node (lf 127005875298439) (lf 630578717843881992) (lf 127005875298439) (lf 127005875298439)) (lf 12101532535098123517960) (lf 16577781943)) (node (node (lf 11476770955) (lf 116561923440716) (lf 11476770955) (lf 11476770955)) (node (lf 32439284441139) (lf 87970460565518) (lf 32439284441139) (lf 32439284441139)) (lf 134705007239381) (lf 3195173)) (node (node (lf 12013723795) (lf 116009886015530) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 91266847965222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810635) (lf 3309929)) (node (node (lf 1269787) (lf 14966587496) (lf 1269787) (lf 1269787)) (lf 69823350956063) (lf 7315693605) (lf 16913031292))) (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (node (lf 129205167022219) (lf 74774038839304) (lf 129205167022219) (lf 129205167022219)) (lf 59928551661581) (lf 16980599019)) (node (node (lf 918813498284261508) (lf 774706005782396958) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 9002749779680795328532) (lf 1482805) (lf 1482805)) (lf 581655) (lf 3506487)) (node (node (lf 810731505810817156) (lf 950352989259120652) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543129) (lf 882809985133166640) (lf 4362543129) (lf 4362543129)) (lf 8389402717) (lf 3506553)) (node (node (lf 105014166282395) (lf 116009483485220) (lf 105014166282395) (lf 105014166282395)) (lf 105565935583414) (lf 15772246187) (lf 109960827043856))) (node (node (node (lf 11208302727) (lf 12080627764) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416781) (lf 855771899526365196) (lf 59926672416781) (lf 59926672416781)) (lf 12322848423038629232654) (lf 115457101795695841518534718)) (node (node (lf 927820697673220230) (lf 8265096202707324796972) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 134702591025331) (lf 91270203424806) (lf 134702591025331) (lf 134702591025331)) (lf 2023575) (lf 3260741)) (node (node (lf 12282224791) (lf 950360685974847502) (lf 12282224791) (lf 12282224791)) (lf 105015911276715) (lf 1826975) (lf 13087473688)) (node (node (lf 123708011454617) (lf 116009886138410) (lf 123708011454617) (lf 123708011454617)) (lf 1630403) (lf 16443662515) (lf 9298113855443775946768))) (node (node (node (lf 10268778631) (lf 138550948364346) (lf 10268778631) (lf 10268778631)) (node (lf 7449485351) (lf 76973196312588) (lf 7449485351) (lf 7449485351)) (lf 1679505) (lf 3522833)) (node (node (lf 9731956877) (lf 1008905281033994292) (lf 9731956877) (lf 9731956877)) (node (lf 93694038668630720082395158) (lf 104464342908990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101272217) (lf 3424599)) (node (node (lf 88520954929289) (lf 950360686377500692) (lf 88520954929289) (lf 88520954929289)) (lf 4362510381) (lf 1876163) (lf 13087752250)) (node (node (lf 10773348927599370608674) (lf 116010825662520) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 98531217785703672605851654) (lf 139104664461493) (lf 6715425574329711493144)))) (node (node (node (node (lf 1204363) (lf 105563719991326) (lf 1204363) (lf 1204363)) (node (lf 12416508041) (lf 747685508200841224) (lf 12416508041) (lf 12416508041)) (lf 13490495625) (lf 1693418338862825560)) (node (node (lf 13624270987) (lf 116562057658446) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 765690005200125966) (lf 102816619602099) (lf 102816619602099)) (lf 121510330671253) (lf 3326245)) (node (node (lf 46730922074117) (lf 950352988990685192) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651826838) (lf 93465468076074) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056415) (lf 3244397)) (node (node (lf 10671579283) (lf 14966587502) (lf 10671579283) (lf 10671579283)) (lf 4228341791) (lf 15369543845) (lf 819754091852234787))) (node (node (node (lf 13221568645) (lf 123156845821996) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 720654015100207116) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 12249124504285601153036) (lf 1135045111048913082)) (node (node (lf 918828891648401540) (lf 819742002056183838) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187605) (lf 6789203541226405904404) (lf 3557187605) (lf 3557187605)) (lf 1827033) (lf 3178813)) (node (node (lf 954862087250813060) (lf 950363984375562252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107974297) (lf 7248609328) (lf 101717107974297) (lf 101717107974297)) (lf 15101305045) (lf 3391869)) (node (node (lf 8191210140627843104918) (lf 122606686961702) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015844192414) (lf 68726792429613) (lf 123154966773776))) (node (node (node (lf 13355835527) (lf 112162400469046) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 738667307924226060) (lf 95119232770189) (lf 95119232770189)) (lf 13893197967) (lf 1843393)) (node (node (lf 1187857) (lf 819754096684089396) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 101165807632432) (lf 101716973625493) (lf 101716973625493)) (lf 5973385289) (lf 3457353)) (node (node (lf 31337759301653) (lf 122605076807694) (lf 31337759301653) (lf 31337759301653)) (lf 138001260109995) (lf 1585320401457348696) (lf 13087522846)) (node (node (lf 1008911880453079184) (lf 122607894986800) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 46734412128261) (lf 8389566579) (lf 100065759117336))) (node (node (node (lf 9731907717) (lf 113262583201856) (lf 9731907717) (lf 9731907717)) (node (lf 2886000655) (lf 855760902262603788) (lf 2886000655) (lf 2886000655)) (lf 1843345) (lf 3326229)) (node (node (lf 88520417976457) (lf 864791192469504054) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407757334) (lf 6789167521225479897124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 761931) (lf 3375457)) (node (node (lf 119307817394325) (lf 116009483894820) (lf 119307817394325) (lf 119307817394325)) (lf 1423172670513905708) (lf 1892547) (lf 13691805772)) (node (node (lf 11611185285) (lf 1004410481794383934) (lf 11611185285) (lf 11611185285)) (lf 15503843527) (lf 1135041812513980596) (lf 9297969744653746339864)))) (node (node (node (node (lf 7158066364012550996100) (lf 116558836432926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11141415048) (lf 828750301493657608) (lf 11141415048) (lf 11141415048)) (lf 13893214411) (lf 2056315)) (node (node (lf 42334217707533) (lf 123159530176596) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213615283) (lf 9002866869972572291086) (lf 133603213615283) (lf 133603213615283)) (lf 9003002018649834406036) (lf 3162411)) (node (node (lf 10182981059645083369476) (lf 122604674203656) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772813337) (lf 855777394937020458) (lf 31339772813337) (lf 31339772813337)) (lf 1728667) (lf 3482023)) (node (node (lf 12550627467) (lf 116009482977316) (lf 12550627467) (lf 12550627467)) (lf 8523341879) (lf 16577781927) (lf 138551552360572))) (node (node (node (lf 11074183301) (lf 102266661453876) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 639588120282644492) (lf 26941055131661) (lf 26941055131661)) (lf 112713566560397) (lf 14020088513050675347548)) (node (node (lf 5301739535) (lf 864777998329970718) (lf 5301739535) (lf 5301739535)) (node (lf 3825639445) (lf 9002839851673342902292) (lf 3825639445) (lf 3825639445)) (lf 1728711) (lf 3326269)) (node (node (lf 3691241495) (lf 122606285078542) (lf 3691241495) (lf 3691241495)) (node (lf 12953526453) (lf 9002839868166017318962) (lf 12953526453) (lf 12953526453)) (lf 16980353229) (lf 3408255)) (node (node (lf 88521357598865) (lf 1098994318696153126) (lf 88521357598865) (lf 88521357598865)) (lf 4362543153) (lf 8523735143) (lf 7084261372214724771856))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (node (lf 11611226252) (lf 765688905688498188) (lf 11611226252) (lf 11611226252)) (lf 1695945) (lf 3318163)) (node (node (lf 26939175837705) (lf 7379562419573154644020) (lf 26939175837705) (lf 26939175837705)) (node (lf 828761849185206420) (lf 10738303024) (lf 828761849185206420) (lf 828761849185206420)) (lf 794713) (lf 3440975)) (node (node (lf 10330573011789929414664) (lf 122605076856846) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1126004372998013082) (lf 1843417) (lf 12080930868)) (node (node (lf 352291) (lf 14160855088) (lf 352291) (lf 352291)) (lf 117111478853765) (lf 7852564565) (lf 112160387203096))) (node (node (node (lf 13490069641) (lf 12885934144) (lf 13490069641) (lf 13490069641)) (node (lf 7449403407) (lf 1098955282677858316) (lf 7449403407) (lf 7449403407)) (lf 1728707) (lf 3490073)) (node (node (lf 720655664502898824) (lf 864793391492759610) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 90166933192740) (lf 101717107957911) (lf 101717107957911)) (lf 1007699) (lf 3490145)) (node (node (lf 119307817394313) (lf 122606956314666) (lf 119307817394313) (lf 119307817394313)) (lf 4362592315) (lf 1925283) (lf 13826023502)) (node (node (lf 99517413499013) (lf 116011630952516) (lf 99517413499013) (lf 99517413499013)) (lf 1646665) (lf 1135041811574325428) (lf 9297978751853001097240))))) (node (node (node (node (node (lf 1106053) (lf 918817895323631640) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 134154579509356) (lf 12282290311) (lf 12282290311)) (lf 12101532535098123534404) (lf 974903)) (node (node (lf 2885787659) (lf 138551887888456) (lf 2885787659) (lf 2885787659)) (node (lf 35737416605713) (lf 855771899660582926) (lf 35737416605713) (lf 35737416605713)) (lf 102762974726248130400632900) (lf 3490079)) (node (node (lf 10134659219) (lf 1008911878103760960) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 882795694166409252) (lf 105015642841255) (lf 105015642841255)) (lf 104576584825608356753915930) (lf 3342691)) (node (node (lf 7969822186296669536392) (lf 116011228725310) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823350956087) (lf 7047258181) (lf 15033172035))) (node (node (node (lf 2483134469) (lf 100067101294636) (lf 2483134469) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 738665112927502344) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8634004080183119200394) (lf 8523833451)) (node (node (lf 112711552868493) (lf 16912466044) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 1098966279941685268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 729111) (lf 3326259)) (node (node (lf 117108257235077) (lf 1004392886252634124) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737953542169) (lf 855781789896425520) (lf 35737953542169) (lf 35737953542169)) (lf 1810525) (lf 3424633)) (node (node (lf 10551960982613777367054) (lf 1004407181514620964) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 106115691372703) (lf 1621353597059760200) (lf 100065222246416))) (node (node (node (lf 4764803079) (lf 116560312827956) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 87970325856268) (lf 26941055082509) (lf 26941055082509)) (lf 1695823) (lf 14093884496544902398014)) (node (node (lf 113810124955787) (lf 6863008545114027376684) (lf 113810124955787) (lf 113810124955787)) (node (lf 7852171285) (lf 1098968479770247204) (lf 7852171285) (lf 7852171285)) (lf 1826967) (lf 3522881)) (node (node (lf 10671546515) (lf 950352989393338382) (lf 10671546515) (lf 10671546515)) (lf 1531963) (lf 778271) (lf 10939924496)) (node (node (lf 123708011454623) (lf 950367284923760682) (lf 123708011454623) (lf 123708011454623)) (lf 565315) (lf 8255332403) (lf 9298059812248247402512))) (node (node (node (lf 9740205138888510980100) (lf 113262180548666) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288686607) (lf 882782497342357516) (lf 3288686607) (lf 3288686607)) (lf 1679561) (lf 3293453)) (node (node (lf 1225005488064790536) (lf 9298077846437966217268) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 1499191) (lf 855785095008075832) (lf 1499191) (lf 1499191)) (lf 15101272277) (lf 3473749)) (node (node (lf 88520954929301) (lf 950352989795991572) (lf 88520954929301) (lf 88520954929301)) (lf 3959857197) (lf 1892581) (lf 13087719478)) (node (node (lf 1466531) (lf 116010423009330) (lf 1466531) (lf 1466531)) (lf 8412670170696942895236) (lf 139104664576181) (lf 10201579544)))) (node (node (node (node (lf 1138823) (lf 98966650126366) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 630578721870413832) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 13490512069) (lf 135805928259766)) (node (node (lf 13624254603) (lf 123158993305676) (lf 13624254603) (lf 13624254603)) (node (lf 92484965266054652776169490) (lf 87970460581902) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 134704738771141) (lf 3227941)) (node (node (lf 12013756563) (lf 1004380791356112904) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 828755793683021866) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2056413) (lf 3342697)) (node (node (lf 2080595987) (lf 14161281132) (lf 2080595987) (lf 2080595987)) (lf 4228341815) (lf 6778560549) (lf 1335422))) (node (node (node (lf 9463472261) (lf 112161729380396) (lf 9463472261) (lf 9463472261)) (node (lf 837764100167843978) (lf 855758702970912776) (lf 837764100167843978) (lf 837764100167843978)) (lf 12249124504285601153092) (lf 16980598971)) (node (node (lf 7527046280383705464964) (lf 8264952079822667284510) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825639475) (lf 801722100888240148) (lf 3825639475) (lf 3825639475)) (lf 974871) (lf 3522871)) (node (node (lf 954846693886673028) (lf 116007872364556) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511056563710617616408) (lf 104460852903984) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 6241820749) (lf 3539321)) (node (node (lf 105014166282383) (lf 122606553251876) (lf 105014166282383) (lf 105014166282383)) (lf 864796144299327646) (lf 137454725709994) (lf 112159850332176))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (node (lf 3020201997) (lf 87970326347788) (lf 3020201997) (lf 3020201997)) (lf 12322920488879339945998) (lf 2072801)) (node (node (lf 927828394321764490) (lf 7084369478396991160372) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 99517816152213) (lf 93469226172458) (lf 99517816152213) (lf 99517816152213)) (lf 9076798002143725928598) (lf 3342661)) (node (node (lf 12282159239) (lf 1004403881503293454) (lf 12282159239) (lf 12282159239)) (lf 105015911211163) (lf 1843297) (lf 900827138058944536)) (node (node (lf 864779649745617040) (lf 1098994318964588586) (lf 864779649745617040) (lf 864779649745617040)) (lf 1663171) (lf 16846315699) (lf 86871619387416))) (node (node (node (lf 110511187370119) (lf 12483280954) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228259855) (lf 1098955282677366796) (lf 4228259855) (lf 4228259855)) (lf 1843401) (lf 3178773)) (node (node (lf 88520417992841) (lf 7084387493895012302902) (lf 88520417992841) (lf 88520417992841)) (node (lf 93696104730989123407855654) (lf 104464342941758) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 14564270233) (lf 3490135)) (node (node (lf 101715631349911) (lf 116008409726996) (lf 101715631349911) (lf 101715631349911)) (lf 8389140533) (lf 1876131) (lf 12886237248)) (node (node (lf 10773348923200854310916) (lf 122607895429176) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 13893181639) (lf 139104664330421) (lf 7084360455804573614104)))) (node (node (node (node (lf 1335435) (lf 109961766567966) (lf 1335435) (lf 1335435)) (node (lf 12416491657) (lf 765699906710355976) (lf 12416491657) (lf 12416491657)) (lf 972888033719779464) (lf 1693418338862694456)) (node (node (lf 11476885643) (lf 123159127523406) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 855761998687109134) (lf 100617462112403) (lf 100617462112403)) (lf 134704470204565) (lf 3162407)) (node (node (lf 46732801155093) (lf 122604673695752) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 93465736511530) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826971) (lf 3342701)) (node (node (lf 10671579275) (lf 1004393987374891044) (lf 10671579275) (lf 10671579275)) (lf 8523341883) (lf 7449944167) (lf 819754092724666420))) (node (node (node (lf 10000375941) (lf 138550008840236) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 6124958620587021942796) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 12249124504285601103884) (lf 2072701)) (node (node (lf 1171471) (lf 7084387480700872769566) (lf 1171471) (lf 1171471)) (node (lf 7852171315) (lf 7010564470111323176980) (lf 7852171315) (lf 7852171315)) (lf 1777863) (lf 3244349)) (node (node (lf 1237015) (lf 1004407179904008204) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 7382859824) (lf 12953526455) (lf 12953526455)) (lf 16980386013) (lf 3416479)) (node (node (lf 8191210140627843104910) (lf 950360687585460262) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1581121) (lf 68726792233005) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 113261912113206) (lf 11208417415) (lf 11208417415)) (node (lf 95119165653132) (lf 738667311950757900) (lf 95119165653132) (lf 95119165653132)) (lf 999912930287337614) (lf 16913268928)) (node (node (lf 9346855575561) (lf 7379535397975390371892) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 104464342564912) (lf 134702591025317) (lf 134702591025317)) (lf 729173) (lf 3391821)) (node (node (lf 31337759301641) (lf 116008007073806) (lf 31337759301641) (lf 31337759301641)) (lf 855786745484361882) (lf 193520556818524) (lf 11544059948)) (node (node (lf 1008911880453030032) (lf 116011227922480) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 97926681079912863791333380) (lf 7852679221) (lf 102264782405656))) (node (node (node (lf 10268778629) (lf 116561118134336) (lf 10268778629) (lf 10268778629)) (node (lf 7449436199) (lf 882782500026875916) (lf 7449436199) (lf 7449436199)) (lf 1008919579920498832) (lf 3375385)) (node (node (lf 9731940489) (lf 1008906380545622070) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 765702103854563364) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1007709) (lf 3408225)) (node (node (lf 101715094446217) (lf 122606553661476) (lf 101715094446217) (lf 101715094446217)) (lf 1423205655862738988) (lf 1892515) (lf 13825064995)) (node (node (lf 15369347237) (lf 116011228299326) (lf 15369347237) (lf 15369347237)) (lf 13893165191) (lf 1135041812513849524) (lf 810731504266543128)))) (node (node (node (node (lf 872488965) (lf 123155906297886) (lf 872488965) (lf 872488965)) (node (lf 12349390984) (lf 855771899257929736) (lf 12349390984) (lf 12349390984)) (lf 15772262603) (lf 8523849851)) (node (node (lf 9887652990688889487364) (lf 138552693194836) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 102816619585683) (lf 78072708431886) (lf 102816619585683) (lf 102816619585683)) (lf 9002984002601856041108) (lf 3211569)) (node (node (lf 99516071190675) (lf 950337596096102412) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 882798992701292586) (lf 3825655861) (lf 3825655861)) (lf 2056395) (lf 3309941)) (node (node (lf 1302559) (lf 122606552743972) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 15503777959) (lf 83572547584016))) (node (node (node (lf 13221666949) (lf 105565196386356) (lf 13221666949) (lf 13221666949)) (node (lf 3020251173) (lf 666609713886167052) (lf 3020251173) (lf 3020251173)) (lf 14832738501) (lf 16980599029)) (node (node (lf 5301854223) (lf 9298086841542593069086) (lf 5301854223) (lf 5301854223)) (node (lf 7852204085) (lf 90170691289124) (lf 7852204085) (lf 7852204085)) (lf 2023635) (lf 3350935)) (node (node (lf 10268893331) (lf 950349690858405902) (lf 10268893331) (lf 10268893331)) (node (lf 106115288703129) (lf 9002866893062316474424) (lf 106115288703129) (lf 106115288703129)) (lf 1135030266232471756) (lf 3441023)) (node (node (lf 106113677910169) (lf 116009885630506) (lf 106113677910169) (lf 106113677910169)) (lf 1441187619047669808) (lf 8523735119) (lf 9297870661063897497616))) (node (node (node (lf 13745036271623) (lf 12214845494) (lf 13745036271623) (lf 13745036271623)) (node (lf 95119165653132) (lf 765688909715030028) (lf 95119165653132) (lf 95119165653132)) (lf 1843407) (lf 3350935)) (node (node (lf 10035244958226898321416) (lf 7527136372163099492404) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098979476296319140) (lf 10738319408) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 6510288921) (lf 3457359)) (node (node (lf 10330573028832560988180) (lf 1098994317085540366) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1126002723126591642) (lf 1843361) (lf 12080144436)) (node (node (lf 417827) (lf 14966161456) (lf 417827) (lf 417827)) (lf 125908377247941) (lf 7852433461) (lf 113259898847256))) (node (node (node (lf 13490135177) (lf 112163608428616) (lf 13490135177) (lf 13490135177)) (node (lf 7449600015) (lf 738678309348737038) (lf 7449600015) (lf 7449600015)) (lf 1990867) (lf 3522841)) (node (node (lf 1204243) (lf 9298113878533520130106) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 90167201628196) (lf 135802102669491) (lf 135802102669491)) (lf 679963) (lf 3514795)) (node (node (lf 119309428072601) (lf 14161281072) (lf 119309428072601) (lf 119309428072601)) (lf 35738356244511) (lf 1990851) (lf 14228414548)) (node (node (lf 8412526040113556504708) (lf 14160855144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57729259987013) (lf 2023543) (lf 819738703521300504))))))
set_option maxRecDepth 524288 in
private def p22948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8da118c1e5046108d60f282348467079411944578a96115a154c1e705510aae0f382aa854f079c15342a583ce0a925a2c1e7168906e62a681b8836715340d941b58a9a06d20dbc54d036d30ce1d48c3296fb07945be4c77827e060a0ddc54d037531d61f884ce98e70684281844c98e3137c2a8c54102c62fe42a84c6f97b20072636cc110c2d31ae09d82f48cf3045c33c43ef8a960fbc2674c69873a155260bc1850312048460b4bd98a9a2f62633c3a9029a0c42632c48513c5030606080c30039318e14a8c1e987304e461c4c618b2217ca62fc1c1179931762a481c11771316e19a8129184931662a381390345315e5dd83be98ab044c5f64c5382260612628c62d0c561602627c5110a46190a369c7290da531361c183be8e77186439187398e76151439c864698972efc30c4c498c5215141c986090c8d2f1626e862907322f12623c6070c3130062758c00986318a42a28c30891311e424446798bbe19e260dc54718352ff62a38bfc980317bc6004c458272057a24ec47b0a761272621c29505bd2d362a3839f16991b2623c8113091519b6364866c8db71cec36d4c418c5e2f7a61fc02f015505961d48bde82b70594253815a987b1aa43604c03894e129417a449988f612625dbc47b176d300623d853b18011c1e2b28c030e0e1afc3534c3b8a7a190a61cc6230c0630d261bc47b180130d61cc83598a8a0d62187c4e5061d306660c8616824704ac091801c986715340a68199037530c61cb86468993132c2648310985f14ec3214c2d883a1492615c521088930a630b82c702bd309e26e8b4f0bbe2f022aac5410a5a187c2aa430f82be2ec430b430d861a1334187435986b2068a612c145184713ac0c24c2186620f1260fc50f0a220d6a60ec4790bb2122a5e6c54d1799306e0d18bbd977a0efa5edc5110a122f6a03dc07b16cd30665b18724982f01cc034801c982b0ca4609c5df0c2d1aa639d86a898232f5439146eb8e761bac2584c0f85160bc25e3cbc7077d30362828bce893b13ac24e46c78d921b1a605c285077d30263a086df8e3a1b7a603c06302c52f8e2a3839f17c52d56303831f16a930162a086070c520e4c2aac64717ae1552601c2ef05ea04141494c01825212725ffcb4700392fee30f8bce97ef15143048bfa8dfb153437e4be38c3e2fdc5a6455389b6154a5abc4c5099a1bf61d28b568d031b04362873b0dfe1a0437e8be303452e9623d8ba497fb154409c870103461a26364868897f70e7432346ab8e521aaa5fcc6f90cf71ca433d4bf783162f3a5fac6c10d8a1cec37f86810dfa068c27c855497e70adc39d86a905e12eee5dd873897bb2f743404bf18a82154a5f7c47b0a7212725f6c47b093912661ed849884ef2b7c567827715952fae57383bd15ad2fa623d849897cf1bfc37e4b5d96ba057a5f2c5470172069a5f1c4a70aa92f8614a835697bf0a541ad431d863a0bc25e2c54517892f7639d86f497b705340da4bc58aaa1bd439d86810e722f125ecc197018206ca33cc4d908f219e2357c6c90d5d2f1e37e86ff0d891b965e386e497af1bd45eac73b0e712f4e2a28609070e191a5e8c6f5169d2f3e2a28609073e191a5e6c3a9029a2d5a39ac7370e692f2e23c84d309162f265b28b4e978f1cdc39e46798916057c37287370cf12f160d184af0c8d2f0e0a281848d0f1bfc3434bc18c2e2efe37e86ff0e592ef63408bbb8e761b025dcc14116ad07be01681ee976f14e41ed849a976b0cb427281628b3f167c2ce84ce8afb15e42be810f05512ece01b80b297631cb433ec6ff0cf92ebe04680aa8e2f1c5c34640b5812e1492058c0b1001202d25d4c1e717512eb62c885f49757014426746b98e361ae25d4c10b05a61c82359c68d0e661aca5d3c1af07552e9629a849c9747024c1194ba183ce0b342e682a6973f079c2b88579041e00441554b9d83ce003c00a820f0ae60aaa5cdc5a90b71021604280d9013d2e6627484ce96d700fc5b54b97833a066c00e46598cb200125cac053046615c410746a38b56149233fc7310d451986330867e8e3f197438f4b938b52165c2dc85650e221cc438143e987960fa25c8c059099d2e3e21480ac8ccb199438bc7330d3d197e32f87168d2f1cc434b4b8d8aca197c3834b8b829e0c525c4c01504520aa25c3c1e10b2617340ff800b054d2e16081828e8d631a8c39886b097070f2c020859507c92e061e580410b2a0f9a339c11b0cbb1974339469d8e621a725bfc4bb0629199e37986668e43173415447158e2a1a3e390868e96fb16b404c823481a31cec34040cf819e003c0684b7b8b9a0b442fc4b79813214925bbc3bf0e4e1ca436146d58e3a1b525bac54908f6139c2674935926a24dc2674b738b5608ca5b8c6330c6216025accb5903762dbe0cb801c96db0ef4157832e96d70f2c24b859107d12da6277818696cf13bc0c44b658dee2d8e39b86e4886310642184425884a115a5b0c3410252061a254c4af0952191a5afc62f0c852d76340873b0ced2d6e2a381930c5206941acc64703171a1c37f87428303062c25d818086af0d64291835696b3051c0ca81ba96af06640da4b55851a0bc25a9c4e5064a185a5a8c38516992d3e2a084d30a5215525a6c13d03452d2e2958b498a82154626f8550968f022c0478524968b042c1534b4383b207ba5a0c0370159) (q (ReplayFast.packedGroup 6 0xadc6ad4d5d8276057a572cd5d15c935a63018d529acf177c2978ce289130f4c2444bcf8c3e176c5e74d658bb631b630f8c6d0c8d358e68a86168fff180c30387fe9ac3180c30388f69abf0d6c5b983569abb0acc5634d5b858a2b026acc4f909ee0d626abc22b0b01355635787449aa7135c2ec853119c5354609d830e96ab0e4c5aa4d4f96a630446244a35946a284406e8a829a9b01fc19d814516cd318e1d18c6297cb04f45f241358e721bd2098c135001604c26a5c5d90c2d352600480809a8f02e43824d458dc612226a1c03901553506049801c8e07024c3814d3f872e155269ec3a7174503864158655105619440704d3b8b9a17e269cc201043d32762e986ef16a5303660686f48fd30f3c29240e18fd21f444198835106e11e429485411072187c5a786f50dee1be43808b630e6a1bbc33685d9193a180c245863d0c2e18540aa81590dd60ffc416845d08ce11cc418882f0f4610b40704ce78bb6339a69bc5930be534d65df8b4e9a671bd42a94d318c3e180c65d4d2f8c1231a25fbc61f17ed2f961cd8be49a5b14941ae8d2b8b5a02641194d29872a0692693c6ad0d561a1c692c73f169931060cc8c409a4700e40ff4d218c06185a68fcbbf16a533ae05d8ceb089d233605d81a08fd71be433d86f50d5204ec0af816302260174170821f0516080417947e98fd61fa426f88cc8fd7136426987ea8d9f1b3c34a4d1d832e031c0d94c89827a322268dc0bb194d3466258873e9a2f15cc2fa44218842111268ac72d17ce2fc2689c5cb0be9344604480aa9a1f0c7c30b4d0d828a0622685cbd90e4d342603681430305341e28084349a0b065c2924d03897213340c14d0180760f8a67fc59107cd33f61f58b84992f14a426983d3192d1ca61f5872899f702f42264cd999b2190a67cc079030133de03c81888ba30a842e84cf5896e132c0c34c918c123242679c59507d133c63038c268df71b7c37d4cef82820622676c391032631f2675c503034133a6026821a99cf0cac30b4ce58a3e190a671cc1909153306660874099c319ec36e4cdf96c6122a66ec3eb01761b74369840a996314c408b85e10915103627185d309420f442068cb10811336e256816299b3147c2224cd7841218342d040e1817a0382644c1931911335602580808e5302ec3944cd3802204b2668cc510a491b262e986c8999f0cac0af8ccd895e185a665c0370155332636d8bd519910a6630582990ba133262258cc78a021912662c5050c8d30360688bd5169b30345a64cc38656177c08b830e9747066414a8c3306b60d5c3198ba28de31bc43854cc18dbe113a65fc61f0c06191265ec3550a4932ee05c83a1034e062c3234bcf979e30445a94cb9833206ea65bc39d0c8d32d600a812c996715cc2f946dd8d061b743944bb199522ec45a94ca1873e32845e74cb1895a184c0b14caf8c5232b6301864698ab174c62a4c47864a311a655c3d3193932a609d832502c5329e1f5844c994b00d41f14ca3883e1492398c14f0e6132863a18687034d327e30f863c993b14a42ec8b65969e2d942434c9b97ae2fc264cc4511812192264bc48916c61bdc5f84c95828e0072649c6031923187c3234c8f837232360d981990759322e2028ae88bfb16441f245f78bfa15ac2fb4c898c520e441ac44018c0e136423c85d90a622d4c39187250dd62d8c2008486990f2d0c38bc7170511321620c844c990714a42ec8bf116ca122a640c147022131ce2508b8305c930e62748bec9717081c5c54bc5978a185260bc6590cdd2fd62ec8b5297372e6c0b14bcb808216540ff4b9b8cf62e6a5e2c4ab080d2e6e37c8292972b1bd41494b8989ca0a4a5c2c41908952d8614a830c96b700fc1f24b59806200d424d47378ba6044c24f4733807a127a398c14900391ca62a18c728e4f13ac60b471d8a822fd2340c5410d011c6e2a68b588e33064c61c471383262f12387c52917951c161cc8b5a8aa715042a941ef8b1e07ba381c1e517291bfe2c18b9a802f005c5c446f383be2e122acc4eb16c106962a381a4852715042ac429183be0a42147c1df0525089e0ef828e83bb077411343d7878e0f5a1ecc3c707b107b60ec81ec83e307640f8444d8a861132245c4790915121e23c84868aaf15042ab46478a8a191a0d0c5470341069e2a381a68c93151432446458a8a1912326c5450c99114e2a1845288a3150c228444b8a86112a227c543089d07ae0ec81ea8cb71bfc32d46cb8e661b2a346c7330d191bc639987128db31c7436c466b8e3a19aa258c72909611bbe39487268a0f1cdc28346d78e6e1b5a35fc6bf0e1d1b3e35f86ce87db1bcc1f646638de6198a338c71b0ce1159639885648cb31cc432c46ed8e621c622b2c7030ac91b4638285648a0f1bc428344b18dda12c232dc6ef09610fb636883ec800b196c0024c358c52064c61a4c7f8b3608160ed820498fb04f40d1c547034531ee16685cd021a0bf4153449989d214e424c4c79828206d2325c5450c952d4e3038b5296a3151c5a84bb98a9a2ee25d1c1e517452dee2c98b7a8e43079c3904b8785a22e1a5b9c1e516e510962a5842483ff07840ff43e787960f9a2e8c47f0ba104462408110841f078c107422f83ca08ba250c47b0941126e23d849a893f11ec24f4427879e109a1f1c3cb07c50f961e583e487f70f341fd423783ca) (ReplayFast.packedGroup 6 0x4001898103aa074c06a80f502a6019448b40ff855a277c2c681ed0d1619fc34b89d90a96153435c83b707660ec41738347069a274414882270ac617142e38003020a063c10289b51b36252c1ac80bf0f3203fa35cc2ad13be16340f686910d7227642a68db11b5b0d1c6d64db1855a0dd26d7c2e701fd36b61d88da18782260207fc333011a079415684c5098e0d1c1a689d106260b741138207006e03fc00e49e18b8e04140c78358935f26bc4f0827b136a366c13f894a935f07cc12c499b866a074a4cbc335031125066d083b0924f07cc4cb899b124e152c2a689af1b5e25040678dac92830cfc26384b5039206244cf80e9128136be4cd85490a9a25dc0ea80eb1b5b267c4a0c267128126be2a4854d1b5a26ba6b9c54d1ae536b64bb85490a9a074419e8dab81ea08824d7c1d312ed265e0f98927133e265c6cd894104e626ba4cbc54b0a9a265c4a080cf01d625da4cbc99704d6267a6d4c5490cad369e0c381d29b4b155c14984f51b49368628b85151b413696251844c9b4713741494da1852a0d7a09ac52d0c3e04d42ab4d9f8b4e1afc34d4d9d804e07aa6cdc54b0a9a024c455c05301a50bde09e839f1a4e0bda177c397074222aa176c2ef095e0bb26ccc41517052ad66cc8ab505862c026ccc2b505662aaa6cbc5bf0c9136562e682a68b6300bc07485b099a314f46684d9389b62dba6c8c4db05252e4e2c18b929993136c1f585bf0526332437a4d59894612b45f88bdd034506e60a683a7038606e262ac6fb0895234e3a087430dbe2f9c22584a317e11fde2758073024e060a3fac231046e0234130475f84aa00e4059475d8a7614f41f4475b8b260b5c2fc4661801602b232cc2e502160aaa2f6c009002a04ba2eac019001a02ca279c1fb0bda0b7a24cc58903d9106e336870087bb1e9c04e885485e701b400e41b7802a04ca041c037026501460288343067a1fdc32887f50c3e1954330852d066e1fb430384dd073a35aa030c44f09ea2fc2028cc5507a20f2c1e186550cc2137c46983d709060cf419b831909e6203c3ae875f0eb61e9441d8c690c0e04ec5c488410dea1bdc37c84e903be0f7435486ef0cf612644218b53188e32a40af85110a4e14ec030805f1096175420d82f305ea040c1bc811d1b1a06dc0da866f00a21964041801c98ab195433084df07ae0cf419b831918aa20ec634813b1712210437c84e90dde19ec5a9873702bd354631f85249a0f14ac5f84cb78192031c00e4709807616c604480ac8acb0234056441b8dae15042c2859b0836169c21787090b621592634c4df00c60a4c5fc8ca898ab0cf427987a498970f242cc83ed0e1b1c342d34c17807a1282606c03d0082126a5facc4b17e113ce19e83371076195433084df067a0c645fa8c1709e630346544c178276137c4688c0d8cf63152279c60701aa137c18c8c550dde186430384df0632305c2798bf10dea2f546064c558df22fc429686511095305e01086070276137c2a086ef0962185c2cc8047080616146c44c118d7e169a606c4fd196d2fd619e884c976f1fdc473c13d0c0e13741cf8d5911ab30345f847f1804231640d384ff0322063c02184b1023a0f2460b47978a5a14ac47344998dde19ec3f841df89d212645db85d302261e5a0edc1db03be0bca469c6550cc2137419e833717ea194446988d50c060e842aa4bf58ca2212c26e852d17e21bd45ea8bfb10992dbe2968bf091d71a1436f86830a8e02ec1f584b109f61132468c4e502bd1fc62728b5318aa057a3cbc6071aa11c2e5f4870b17d91e560cc81d08e1700fc09646d18a1e14441ae46cb8c3e185c60886448cc30cf442446219432101456c461b806e00ec24d40c19b1a0304302cd8d037206dc0a58b6e87af198432a833d07ae2122300c0890199161e31e809d1a0d106e27d841908361bac368804707d90f5e19e866107ae194447487f1066e234430384df18d223aa1ebc7f109be0cf43308337063214a45a786f70df22d8c39a86ef1b2217645fa8617090e122c30d87950f2e12bc3008605022a0f5c2028c7087af161c2d387090e161594365862107ae16c431e4d918ca2198419e884a9a6b169c35f86948fe30cf432886610caa0d0c19b83190fe61fc43f687f51012181c2ec8d350c2d35ee3148d6a99870e940cc835a958306640db46e98b22105a330ccc3068619544048d911582177c294811709162d8c39286e90cc2333a560ccc31b220d0c19b831919e21f52551caa3056a35ea551caa305862b026c8c6511b212d566248d5516a936461a186551012330c19b8319113e176c2968bf10df21bbc30b860710b130a65f886f90dde19ec6144d8f8c1215526c6c195028e06d22f0c5e10e1d32060ca8c809b17051c37e4cc38caa0d0c3f18655066e2274661813b10b5330e6b08cc29b13169c03386630e19361e01780ac9b0b10642274d838c5e0d6a5f9cbf30ced36062e782a6992b052c64a4d7f8c0e180c42f4d7d8bb2306660c84869af70acc5504a9181b62a4247cc6070c0623e2529ca53048a08fc1278a5c94a7294c52a824115e5294e11d824914a535e62b985f89aef00f46bac59303fd35ce6b883a1072e22c26b8c39b071e0e7445c480989ba20225aec13916ba31626b7c4f717e1356e64d864a9013135c272880895cb356c5724d6d8c1235ae09a8bf09ab7))) (q (ReplayFast.packedGroup 6 0x1ace14a81fb03f21aca4a4c1bf0df9250623d8b98927b0fac2254937828a01fc2ac48ad915a0b92498c1990a9a18bc29e8524924b06640d9491d8832329a48ccbeb07720eec56a4917867e0f12487c73d0e6a18f2465c37907892326273853517d122fe1e5857f0ada13ac24d8be9025217d20b4c169099d22ae30f852d115313743018d6a8feb191c0d1c4af03451e660068019015611b4059434f869e1492394c7f504b11c5e0f982208e0b0cb446846b3861a081c1048b9716e20d6a24bc1f305bd0bbe29a849a81a7125c1f3404389ba320a000c0010a9a1c5440688a90932010c1e282ef00021c542a484c7106a20e4069882d00fe1564419852911ce1c4c359882681a7034c2a587150002010c41880bb0a9220d441c8d910dea034436d8bd50e522d3425788270e0a1ace4d788288087034c0218499078203542a5854d124a260406c891c85df256406942058a9215340e840d380861c5410282ef01a60ab44ec89a70d6624da102c20500861c5406982ad124a25dc4c086b38e2e367234fc4f70a0a2ff2021c8a90a9615340218003011222ac10c404380861a364c0893d04e62652021c043040b0f0424c40438e2a22a424c83c5040a00dc45f82ef01a6000415685490a9a276448c89a7004607ac349868d0cc61a7c3cc8d1103a225440a980db008508164548499078a36ac45482e505ba173424c83c500021c5406982ad0a2e14542a484c70a9a12d40e88153030e00bc0558015011a0d7415582e705de27a44d3832f0d66081245fc171136522b616e85cd0be522a619e84988e2b1c5412288ac8e2b22a44cf44998002034c41584990e2a267c456c25113bd1c5600080d31056126438a88a9849626aa38ac00101a6091441544998a92153424c89310e2a1262284c57b0465126600080d310562604125899085df00042a68509115a12644d782ee8a1300041d083950736232c4d788c889870b3c1ad44998a9a22b41ce88a881ff02e405e88be81a7142448b80ff098615ec06980010a2e145424c823306bd1266284894901a60edc2a689ba81ff14244a48499076e023407f44c3921e14244a480d312fa12641db8549098e153425a894101ea03ac261801d006e369a261c4c3098e153402d82070765243e06983b70a2e1524263854d0536243c088497d8a2e14540f381e506bd0bde30482f68ac7260449e826712f914261db85490a2a142432b8643076e153419980d30a2e145416685629227145c28a854d12260d6a4e8c3bf1776192a069c3b70a9a0ec4069498983ca08d42bd801c92830edc49340d393a2034c4a0898881a727441db80d3131127461db85490a9a24c44a440d38666034a49ac08d045d244e18083b2851f170c1474499876e152424c86568ac70ecc1ad4499922612641db85630002145c28a85490a9a14240e98335126a0d6c1668642926b130c26284c7096a034c49a89d1049227624e8c54d1052203441c899b104d158e2a4854d0ac5244e24c83b713a21c564938549098e153425a80fb0e2a244a4e8c3b7124e03ec11049bb852a0eca4a4c94913b20ef44f4471585b6369a24cc3b70a92245c32b89251302092415685150a1218dc4c88643132a263416b86ff12ee1c5424c49b59042228c45388e710b926ce2a4854d01ea074247ec85910d20e4c45048f5804a0212069c54d1ae235cc06988f48b8f26242a680d30b8e034c2a688b7074223f24d7c5170a2a2f7a144c0d9051101960f982608087010c032499b8c1232224aec509096a0b3c1688bec92b315242a6895581aa0742000c1f30002252e04d826092930eec1dc89d4928b15341a683b092830ee44c249318682074a495c52d0e2522c61c68387070222c2493c5490a9a0752490c54d07652476067893c922f26041de89849227145428486431b5108361068312921f047c0e948bd8a521c4a3c9c569046d171e1ca8397117904162a683b081a715341c5838906fa22e2000c001020a034c2a5854d0b8e035406d80cf12b91ae63018cc88b8f08e4000810501a60ab4493802303d61a3434f82890a9215341db83bb077a26544fd89ef0ac7266c1d940d383e6034c12c40038a961534001426f81aa033a069c1050002249c0f98239055a098404682050d1a1a7c48e80d312ba09ac13789bb13f6158c13789fb0a96153414480b9017a22ec1e089948ac715341db83bd07660c044f740d38a96153402580d2820b00044938239055a04142b185c70f260234156826d04e609c435c8913121e2564017858d0b520a240f680d50d2a197c5c785ba9227152c2a680cf1b3603a44894793855a158c11c854b0a9a09b413982710d721e4c067879981aa0a223c9c02303d61a5432f854b0a9225642c685a9051216ec06a842908ee0ff435089548d7315341db86b9128a25441de83b30602253a35cc54b0a9a033c0758d9b12f1171e00085c702091a862c485971a6a07b234bc5970b4d171e2a5854d04d209b413989b31292014c04480d28b8b0354056456384721a84347820583da16242c68a00820b00040f9825704da09cc4958d9b124103fe2a68941076500060f9800104b1000e07480ce800326bc498892703e608e415689df0b1a07b434986630d1619fc4ec854d01fe00046d68da10a9a22dc3c98daf0765000615685490a9a0edc1d983b105ce0d1c1a689d1044e) (q (ReplayFast.packedGroup 6 0x395e33f86f29cab13741c68603027235cc34f8e538dea39241ac4e37876e38dc32b4e4189ba2dba71bce411c6e11ac4214e518a623072727c3651079392e303813d05e21ab45f386871c95393670587230e5a03445f38e4b96a2392627c8bf098ab14041f58c549c8f14b46b1c4dd1ac538fe05d84e10c0e0e1409e88eb034d064609c8190999b129c6664e3b86de38fa5d6c49b175a2fb271bce411c6e14cc71d8e471c8238dc22f884d0f4a38744224e3b909213745f88e3b0de9391e1db84750cad315e303832318ad39061b78e379c6e3902722c3b70cad390e1c48c0a9c83212c451832908ea229c39287b69c7f0d844364e3d86de211a71dcbd51c2e213271cc32306520cb43f647fd86460cb43fe4e37876e38d262bc385027a315a71ac54f0cad38ce15b86169c630f4c7164e2f868223b2716c4d70a5e121a715c13d0e7131d63068c74815f09540574e2981720e846b346e989de01fc1a081f319ea22b437482e49c4f2d640c346d589c21b52712c1450676061a711c14500fe0cec5b44e21867633e270fc5d316ed101e270852f07a6121c30984068db31b642174bc5831632b2392c38d050a02e41df8d670d811b5624386e716c61b543928bc496ef2ddc30b4e1d817610641c68e170e821d0c36f8687089a12b40d34e1b8b5a109a70cc28501c52ef61428323027a2ef270bc38d1925385614a849693bf0a144ef490f8bb2243a68dc4191a350bf617e84ce974b139c5d24e0f852a383a709c38905020efa708c4030961233e1958325119d383e19982e09c1b139c30d8df29bf71b0c1df419180c602ec1f58ce11769063e19684e50c060e346fd40058092063c0c880050ce20462705c6070646185a47bc38d070a23da4ddc35f13760d72704c3a11925315e0d382f504d60efa397c38d0c061c8c39780d117aa1b1c3258cad077e09cc62b47f1865a04e427285470c060e3430f86471ae21cfc3a187230cee1a1c30b8bb502be17643f84e07850a2ef26b8c0d117aa35c2702c5eb0c85241e30384e50d821b0c35486ef0cf60bc45a982b902bd23ee48388fb071a2402483c37f0732241a68bc5671a2d380e1618b048beb15b42bf85f49c03083c1fa8456996315d42bf860f1961338e26b8ce29bff0e6c47b4cf3808233ca6fecd27073e0bc26fdc6170e4603445ea8cc518b123b60f982e48cb3196416f48d982160aa23f9c8d911da372c3f94df999d201c41104df7970623226fac5c90bea159c3074df389ce2e942fe82ee9be3026411b4def87e625026f6c207043110de0f081e504ad10ce21984f5086d37ae5ea8cac9a8f180c6a34c738bde31ca592c2b5164937a625c84bb0625379e08582cb054d3796085835a983b135c60e4de3897212ec1884c41864a0c3a386c4bb09720c4c620870c9bc30fcc03884169bbf02ec226490f8c3e243a6eec5690af217ca6edc307055536de10d8db70441243e4878c929bb312d42924dd78b9a36e26eac4190b7e234c3254dd3863e3592057c08d015d36a630183a11b513746114835c9acb180c6b24dcf81a22f92692c6831a49373619286070dde1aac5a982f10ba60a2c1704dcb8c0622e26e4c66b01bd1c36103801c87930f243864ce999d208826e3c4dd0a56177c5b24dc5872e35aa5bfc4b916fd370e4d781f319d333a40404b1b96362c826e0c399195d327e2ec85b7193d36fe19e83c49b7b159c1074ccf89ba2fc437c86ef0cf6333a687c61f1ad5141e3038d0e88571cd45b1853309ae1764243842b0a0d2d961e98b649b77180c6b14db98b2617d233cc32b0cf131ce6398bec885710ac31e4c7389d231ca6dbc04d041d161e39a86d70a6616dc2c34db597aa30c26d9c1e105b936c6303831f184d122e2ef848a9b5f13940b18dad80ba087a6d4c69f0c8d369e1cc8d7a9b432fe45a44d9d8ba6190a62bc505034930d65ac8182917304e461a48b1870a0dfc478437b91620dec45c49df8716315c649467993be12bc33c4bbd81720e245de81a6987b0efc61e82f0983704e43018c1b1ae703445ea8d729b3704e4196838d0e72324c39f87430cf61a1c6bbcbb501b6069a33cc52f0cf12dd630683f516e9306e19684e50e4619dc30b82c70e091ce6301838d077e306c36085050e7135ce1c68d71995a141462c4d6781a22f540d28505195934d6272832d0c31241657f823f162d238e47185db0bb22382471c8e30bbe2412591c33303e6086258dcb1b0c262c8a658c3cd08fa133a655c0a1014a007263bc4eb024231da654c29b191132865378485147d322609f811095f72bec1288b32988f050c02d4c4183ce078c1894c1987e6016a1bdc37f06f5304e26b8c12929f253c4a684ce8a0f11e4297850697d71dfc3c0801c8ecb1d9c3b2801c97bf04a45c74997828a265a5ddc64b176330246c24b99828a01e419d8188971f0d0467c4b4d85ca0b742e682aa9403050c037818293f7138429783d30bbe30624f7c07f068206024efc4e5022e359a45ac54517aa1bac27e8cac891314bc244437b86f60e0445a46cb8c061b2a4ecc4e51761275626d8caa936704f465049af867a1c5a4d5c4e5188d0fb62728ca887930f241f640d38b22034a4d3c61f17a51d7e046875e933f024c11744d9875231020f7c4d9196107660ec81ee929305044a442ef89ce0bba4bec2db1aed256631483811959) (ReplayFast.packedGroup 6 0x29c3ba45c1844e067c18c83b11231169603c80fd016e36446b386f48a8f352c3278227065a22f43f187e70c06332423187de86ff0a441a08d0100f22e6414a870d033a26ec049808d01f9089e1138d4b0c9e22f4270837f0a8e17042d288a51ac2212442d813d1a4a37f43778e328b4b352c113837f0a8e17040cf85a48b83193c5cc84eb114a180c2e08849113a1cbc60945479a960dfc3178227117a13840cf85470b4a39ac72f860311ce20ec61388590a76190c2e987cd8c2e1c4639189970e5916961d987cc8a8f01e427083fd17320cec71084eb143a044c2a38cdf07121cec202822115d200f42ca83e68a8f0cec1fe8d01052a13cc1f38c8b15d50dfe1138d4b0c9e151c1bf8bb710d50dfe1138547117a0dfc72f88e71b221bd45ea8959109d0dfe113833b033e0dfa2a3c19f06820dfa113cd4b0c9e22f42708547044e169445288f70fc6358409c8d7318b21c8c33b84ff0a0a34d45da8cad080634622d2c227117a169472f8e550fd9169638884e10fce39ac42f81390b4a3934725871d0226174c14583bf05c607cc14088388e2339542d1c8e70fa9089e6a5864f117a168c11388a50c06170473187e28b830e341a382e70c6e0ab4199829519522b52113c62f09c2089c2e08e550c061f4c613872f0fc2185c376c53b1b3917061c487e70b8202fc231889a8b8304e40d380d10dea36422d2cb5d188a13e46d04227868e0b9c31b82ad06660a5456a8ae307762bac2d285c10c0638dc70882268b830ab4140837710721adc0f9868f03da2b0a2d1cd4b0c9e168c2e087f30dda306c1b088028ddb0d8448045c19a96193c2d188fb033e0ccc57345a395da384c1c485a31caa1f5c1b087d28b4722f42d18d4b0c6e067c1d88ad71b2211b437a8af115de034436d85a911b61bfc38886ed0b8209cc48e81a70272201a709c19f06660dfe1bf8ae695db067c1bf83b115d9236e1b1836d11b50ebe0a283ae9a2b126c2fe8bec8e77180c39d861909ee345239dc6030e750dfe1bf838d10dd384633f86b51c260dda62cc32d027213842a386031ae60e341ac87230cee316427e8619176a38443414ae787622b9a45ecd4b0c9e22f2148c11f052122f623988bc9cbf213472f885e9cd70e141c6885e9c6f13747354cdf89ba38dc42688a10dee14a42ef8cde9cdb04f41c281a69c0f0c8c194883a917b22147038079117939ae36086c5132f2f545f389e0917b22f442988e7111122f645e8997110621044448e698652180c61349979b36381a45ece07028a22f46a58c01132e0cd414a84b906220de44418889169e1bd46b380bf08c6220245ec473117922c61c688b0917b39a47038d4b1802218c45e88849cd3218c1b08840917b222445e88829ccf09143504e079a96193c7034e658ba62e92731cc1b109139862f285d0976f0d8442447ed8fda397c3ea47ed976e1fb272fc32909ba0e1472682b71c9539461038c189c0f11cc7034e45909a045c4504e3f83ce07941ab4e37969e228261cc53b187138d62f78c2e98e714ec6394e079c0e221270ec53b0bde2d7a703c7db1caa22226cdc4eb173135f61d081a49a3707cc68d4d5387d61022344c037025d068637086890341352e71a8475000a21e25fecbfd0e59351639f86ef0c29307664986e51ca12ff65f38e40975701545d54b518bd20a624f7c52d17f91ff6025801c8e97135c6a540058e9600145a88e370ffa0edc4f783410e960e340cf83b315cd1ff63a580050ffa307472247cd868224623e3c86d133621723a5c9ef071a001471b83330e961f3462d8d011a9a391427687631732044c23583e3077a1f1c443889f11221f2405c84e10a5e359c6a247c78f8e2b623e6c74b065a00143f2474b9c6e0ccc3a58ad48f93227c44383d311211f1e3e687c707a61f22654cae3044e19fc35a8ca88e9738dc19989ef055a180c1c682e70e960d1c14a8ae3044e19fc35a800519530a041bb474b876e27bc71b8333071a1d2c57349e19ade32b2148c19b1951089e11389e10521346e03c82209a0301dc092818098af11046804c1d800a1f9409c8e07178711d43db4b51864621724f7c005114d23460f988368e97067c1d8467386ca21aa1ffc6f3020619ca1efc4dd16de1c0436381db8dea1aa40688c5683230f7c25040059c8a38dc15685470322054c27681db0c06385c39e873f16c61bbc235874b08f2135c29885d9183a121c00286150c2e044c18c8763030a04dc25883ff13de214a3a5c74b08de13b43018e170e7e1bbc29a812905de2fb47068df31706174c5ac81810632185c130837109c220b23a5c74b11191fc61b288688e9711d422f87b31c3a22520edc19102a638dc156874b000a217c235853109da1d8c4498113183a1b8c36d847508be11bc3dc889b1a362222002c5d90a62135c23c85470c0e0c8c1c2813d1c1635f46a98723078e00ac06886a90dd62d440d381db00091d8e19a8bc28e9722840c88e3718b611d4237888910be1ee422f8e3f11351c66114835e8ce719cc35241919c6e0ab40c8876311a21c643f88d9b08ea1d2a468c76306ca1f5a3b1c1911c2e1cfc355867b0c0638dc1568e5f065a04e40c787f111a2174c0ed81131c1e1d8a72fc46b032211d422f87dd0f3e38743ef4e5d83e61f420c8c47508be11bc3f387b9113606444444e5b80a6032a72cc61b0159)))) (q (q (ReplayFast.packedGroup 6 0x278626e8e83194e1b6c36f86f50e822782741c4dd0c06140427a8d6a927b180c49e4e81850a37ae1918d1f9c6e0efa2a3c547077d31b626b85d90c0631b2315c63913c50a663158298998f347c2ab493d8aa616fc37a86db17aa331c49e47f383a61fca6dac5571b6a1bd265ecdeb0de92e166048b84881b070c1e2415d86a632f20adc02f0102003c0564157881a044c0ad815d0c26055a73fc53b0a4939f619683be9cf705040de89249cf301dc0c34e77817235f220dc41b0aad333609b8ccd0632061273ac38b120139ce03180e68e7304e419687389bf719ec6fd49ef832627ba326c3970b7e18a43264cd98a7a3362738c4410e110c360f381e3061939be301864a9cd701fc5b34e65967a310a731c3a30789022e04580ac89f70fac27d4e5f88fe0aa26efc141036513ee2a18607027a141c39186db0dd613ec6ef4411948e035c50c404f8822013c1fd48e1827e2382701c60318252e6627681cb173106e606281b8832f065c0d94aab95560b1c7014b01858a2c0272dc2b71609394e00e8b971ba139360bf816f099d33062df80bd19821912725c6db17aa2e1425586449c67137c2aa4e2180ee07e41104e19874222aa709c3a1191534fe0e883c4998b13743018d3e9947328c2c04c9b889e1bd2340c4dd19362562254c6c109521a045ea84a51989057e09d832502bd2d665ac8d149c2314d45ac8df29abb028c054801c991b32341d94b03960609cc13e8aca96072a0c540c26d15012ae658182c3058a0acc55c4b039aba0ad41638b029abb2aa415b8aac980f0c846ae471f827a069a2f1c4e3180d170e0ca81b28187050c0de80c30365046e08184850b86046c38f85e28d9b046c36683d89bfb040c08c42d385a62d126f8c42308ad3756294852b1119373e0f281e104b136ce0f081e3068608626d8c2590c862d7c316823697eb13745fa4da98bb6391a20dc41b01c53686240847b026530d62758127186936762e682a494ab0a14626440b812608da127c24f14a9055e27184ad02ae102a61bc4eb186d17a61d18b3d052a0d5c18682dd05be082410381230be217a41168580967b0e8c35942358b5608d2582cb0516060aec59e4b05855e0acc5824d9b9b462f5e5eb8958889f1b6c5ea844e9ae71394196861694af044c732409f804a027a127c24504a2093c5354a5594ae092c1298a5494af2bfc1248a569ac3182417a4d598b5608c2561c52b0aad2af6084812c8bf711ec23f85fa93a301441a2444f88a2113c2558cc68e3b0ce403d45038b7e0e2c14289d0895f1bd45ea87010d8e1aa4196860302760e1c17a864b08a709b41df41a195861bd438e81a0834b069c0d284ad095e140c282845318121932555cabd058a2aaa6a5c1c9173133b66768bdd1c81306e60d82e09a6f0e346b34b9b834e06942538e4895871b6c0688ac280c31a1403086df094611420d0c557052613d40d048b187ae0d121bdc8b106f517460cd8b9a890f134c24344d58c161742244c4d5091128062778a00973f16b46f84b9d860e0d345ce8b9f046d30a626f8c288d6707843594401827610020efc32503bd34a620f85ae9a4b38a437a4d1984a6092c07348cf827a233a680c0931cb5068625381a08e3b13e42ab41a18176068422741a381a22f54324864b0a0a068a254c38d0d821b1438e8bd517ce35bc2544ceb8dea155a66fc03d03fd06466ba819103fd333e240847f054d113637d844c9953137c09c839f0c12235434f84f906b1233e30483588ff3137c5b7448b89ba122a3f7c8cf0fde0c7c3fc471189ba1c42645c69f027213743018d711ca52bc61a08af098b302e470c40af807202ba61cc1f305b930b61998220880f356420347e988fa1fa2577caef0e85309e0b8821e983734dc16e4bff80da38925dbc47f0bf12e6e14f8c8896d3079c6d9406f80de2da20edc4dd070a04f438e81db0525122e294848a971f04e438246cd8ce21b32243c529090d2d7630e864295e301fc5b44aef97ce0a4a576c32b0c0613742968c2895d7152c6164ae987c2126a3e5c0bf0f952b9e0318b9a958702ec67584ad08a123de0c988f69377018c07249038bbe38c247dcdcf0de9018634280d10dbe1bd403048f7817234a2113c46d044d23ce1a08d0091c313040a18bfe91bf0fd426742279a96089c46f864f10f1237e11389bb11be2b0c47088f31b62240a470cac3137623dc11388e091bf089c43982270fe6153c47d88f71376237c470cdc710ed237e46f88e1192e044c71049bb844e21cc4dd82270a56137443e88d510a12b0e113854f11f620fa4ddcd9b0fe5265e2e98506920314ac6ea48fb844e21e447b87f31a9630041138b8f022621cc64b887691ef089c239887091df0e5447748db8ba634823f9c46d0fe522f62e98c388fe7089c43e88730fe61f62403cbed094213a45c148038a52045c2ef8cce8fe7352c327887916961bd45ea8da88fdb174c70545c1807a04ca069c03f01a5016e103805a8a8f1b145f38d9086ff0c8c19687d4844f089c18c854719f2044c19483231a96193c45e837f107621245cc84eb108e325c2d2c46d10850dfe6a582270646151c327819f0b8218bc2d2878906fe216a2d2c2271a9617041dc862f0a8e300445e8323063233e4089819f0b4a0dfc42c8c970e1e21543ccc5d30e5f14f45af45a58f221e042d28c970f32) (q (ReplayFast.packedGroup 6 0xe342544ae9804a047239dc4dd0e752b9e2718ae682bf13940af4ad383923a12566c4e71c21163e2958b64805b163c016428f85720a3a564c0ed1ce122fe31888be80e3053c03840058c6e001204cc0991c352a7e22c808095270a14141882a94b704ec6e64a59865630a2483c31f120d295e2998c9e947b001c6fc48b58c0622d2359c3330d65064629c8190946f139467348bf8c163982038c0711ca11ffe29a8e0c87b314ec702402d805a0f62322c6450fef3024228479d82821fdc060479b805e344226ac63109a91e06017808d01ee02aa3bec53915d11d963b28b0d04e62a4a3b2c26d04d62a7a3a8c24d0ea209b41358a3c8ea3296c1398a3684fb2964536827d14711d3e5858b3704fa2a623a5c74b159a09a4564474b84da098c569473787fa0fea393c133003a050c39346b983e60d0410c457f867205142758cf68adb0cfc2bd857f003215b41d18c63052a22fc1ab85f3052a125c11944c38796174c2ed85d90ec23ab43c0408189861e3435c87890102390437a8bd51c121e4235cc6550ee21ae42618ee5010200342bf801b003215b4009878d0f121cdc3ac87910c06385c1b7873f0ec21d2c18c832d06461d343b28ebd052a07cc2f982de8e971e34377867b0e961e0475e8a570e991cde1b8878c8d73130c26e80810f1a1dc45b786f517aa385c3c844c3898619443b844c38c9e02043c484dd0f22180c1c684c309f214146b544c38efa02043c886031dae062c77040818102130c32a87708987130c23a877d0e9a1e44301832d0a061d22261c7550a9a0504772808109da317c65840818f121d543ce80811dbd03c618c8c52810302044a4876c81031e743b680f10efa020426187730d7219443cd44c3998e020639b81c30032004c76887e90e6e070c1d2819901e21df41e580190026033465c84bb0bea130c0408be90936174c620874f0ffe33243a840818796006c60f808117420b2c24f408180260034040822089870b6c2878c1f09860b4424f42db97d20b6c24d48b1825a128239bc3a5179a1cdc76988b107893b4e1d28dbe8e6f1bf425d8bcd074a0f2c00d87e91dd617d2078cee50e6e0e940e18ac10dfa12ec1e583cd01e2105a39bc74d1dce174c77284dd0796003400d801900263b5476984e917d2149c5f886f90dde19ec39b87649da73b9c006801b0032004c5f585d91da53b9e7728ee70fd213a42fa874d09d20e941e5801b1dd22f34775ceeb1dda126c60f8ba107893bb616c83c49dd70f2c24f8be9183e0b2c1e24ee989d213741e5800d0036006400981c31daa3104774849a9883044c3b38c410f213ba62938bf10df21bbc5a987648beb0f2c006801b025a17d424f4ee79dca331e3a68cc703861e045a786f91daa1bbc5a98766998f2f343c08529198e1d9a772c79d0ed93b7e3aa879d1dbe1db23f4c53b0fd13b8e1c588aa9dbf153c76f86569dc316fc1c5864a9dbf1dc41e7847d12621e443ba86031cea1df276ec6031ce91cde5a9873702bd3b6e14a833118353b6674b8adc9c97113c6754b059b22068c37a48d389b633f436d8b04894b14ac20c88d31c96191437a84a517e1018605f85bf074201840d24ed7817e35f276ac01900263b460668c329d8f1bd46d1479d8f3a1e247638ed10a5a3b4e328878c9da33aec3c84ecf86723b361d383c48f3b1954763479b8f3617643ce4ecb86460efa764c1f3043901ee0de814100f53b1e3b88ec706ca193c3c64ec78ee21e246cd879099f710641f58cfa9d8b0bbc4be88c88baf175c5c94b6589a62d92582c6f51a0d2c065828b01057e2c123f4c62f0fd13b0e30f8ec1871632b275fc4eb09351fa62a681990fd1320e26e811319053af629a88be9d77180c6da4ead89d63ab275cc5b714d53ade29d8be899bb04e466e4eb581f202c254dc27104fe2a6a06cc0d91415285e50b834b1435308e0948c22915318a44544c41827618246204eb3904e2f341cb88289b8b11b46e24eb18ca220aa757c0c510610a361c98609051a3122480c609073a24026e2cb8f1d5e20d44138839105e13745e686030a5620a43148dc49d5f2e3c3038835107220bc1ce89011bf7118c41846778e821b7c67e41638276058a2f1c3870276178c45a867682c7018c27183211bf6058a14cc5e7053131160c58e76971f193c41b4a5789ca311452b8616863b044c5c7428d9aaa04ec146831c9d5b04a424f4bd183462f42755c6551055349e09e8d271ac13aa609d84df05261bd437c86a90cf60bc415a8c069c070ca47014ea786ca20a20dac141075a06d2752c46f105923ae304864a919b0cc473144ff91d612c427f88cc99c302ec1f5813919c2178a751c325104d3a866068d7499bb138c0318cdc85a717341694e9f87a620ba08bc483022d33de0e48cf697f301e40ea4117904a045c41946cd97f2301a2c5c61315b5046e242858b0206046c2db86cc9d3b13ac5f44e9784863a5a74dc04518fd3a6629c8c169d2f092c5674e95801e02aa147c103051d3a46748888c9d271f7404e879e9d2302743d94a459d1e3a44124823b14893a467478acf0482291a747c23901613a361fe80809d17072c11349078276241a744c28516ed1b3e0948ba483470e340d141d98d9e076260bc041182d3a1e64a84ce9d0b01e407e445187d6114264cc5bf1931326e2df8c9b169d3a0e294852d11d1) (ReplayFast.packedGroup 6 0x1204260858d0206027c4158c8707ae035410d82dd05ca08840268b9d078a038403b8af1003a33fc0498445193d040e47a827312e1027e1db858d077a0eec04f895b132627b408189f8813f11fc23d85a9013e16e431b8639023a254c630895e823b079423e848101260774025801d006a01dc4c5811d13e5077610e822106661c0a0bdc17b0052252a0bdc029135a021c011801f08fe11ec139893f133e05ec1eb86511db61c0c10d417b90560ef41dd89a312ea2694081c33306821c0c08e821c810f00a412340858a52358a014c029066609240f981f90046007c0f2851b08fa120425f84c10a16021441b864305a20c4c103801d012605ec12483bd1d6102160148333049207cc0fd847f08f618dc2f981031c1e021c31c863b13e20ef430888291056195441c8db5106900a612481f303f2142c011801f03ca0ab428d847d08f6120401480930e060074025821f05920b5c1eb8643105620dc0ee83bb06ca07b44fb896f13ca021450341ed8c7209b44de41dd940a18e45044029805205ec10881dd137209ac4ad41dd84da09cc4a14029849207cc0fc81fb0046007c0f2847f08fa120425e84bf098212cc18c81dd030e01b4109801d0b4200a42c08827045a0bac155826d13cd077612481f31d4639720bdc9ed04e62532081c9ff140e184c4f5409f8b5210b42dd408793fe18e45014085804a092423d8103051e1a9433f865d0d6a37f4574837506ee054c24283b70c72263c4fe81af19e62e0423481ce805325944a183bd004a02143328288804f009c01289628047008c134817a804707b4014802307760ef4100823d0446026c13489f913da264c18382c904ae209c17682670d5a256c34381af1cda2032014c1ed0052099404383470429021e012823d010e0ab41ba86b70d6a1aec134868f0d3a199c0ee809f0ac203740f8891b042626b210ac47f090209a44f38ddb13f107b61a5851d0a36088c145835f047a088c04d882903e6095a08ec1af023905ee13189b8823b03bc0e740678abe195a014c26912e1008e13489e6803f007c4df8023133200a403383bd13860b5c0f6406780ce007c4df8023133207cc08e882a8053019c00f89bf004626644e5824b005226fc4e5824b0046266400f851b0a160b5c32188d080cf008c4cc801f00ce05ec16889c318c6273a0f6c9cf0c72272a0bdc067003e008c4cc81f30802146c28e835f1382270c4df84bf0982271418882e90692231c08ec24b1395019e23d83d68053270c1de81f31055007e011899908f612042e0848108fe146c28e801f06be0a9c1ae82f9074626fc4e183bd12ce0af441f401f8902008c4cc847b0b8211fc24082a91382007c4e2834912ce0ad441e401f88fe1204154806705ce04740bd89c3060226c449689bf0046266410b89c9122a037400f802882f727040118999097e130418c82af062607b41098914823b270408e891502f6270c15789bf077a096a0bdc9cb05ce0c044e489b10b060b64022859b1b3e31fa033c47f09020aa44e08023133211ec03382af056e05ec4e1406788fe019c496811d122a008c4cc851b08f6142c2c489c31392085416c88d704b60d94472875b0c8516264df83bd023a096a200c3c112f5096e48a89bf004626644e5824b13920b6410a88dd118619440fb85fb11ca18e44e7421588f612f42598417088233ca08ec9bf004626640f087fd128e084c13589b080cf11fc24082a91382008c4cc8067122a084c10b89b113860bac157883a80cf11fc24082a91382019c4d8811d0046266410881ed80ba008c4cc84c10966270c0f48967030e05643e941e988f612042e0411d8046266415782111385019e00f89bf01ba11fc24082a91382019c175811d138505ee3ad89ce823b11ec1eb89bf174e25ea033c9c900530114011899908f631fc34c866300ce0ff42028b81138d008e011825b12cd008e65089c3004600a44a389bf04d608544d8402980522724011811d1942270c0f4858912f605ec20086950d7e095c01787fd19aa078c1fe81ed13611626074825683db16240f6425b804600c46204023922a008c12d89c8804724544e4802308021a5435f85890d2e273212dc11d03d20b6412d4401823a08e46298b4285b311ec62b42cd9d4e2e3a0f6c59b0b4d04764df89cd13921624122847b1942270c1eb882b0776271465881ed0d2a197c34886710d1619fc4868e67118a331c2e982d9059a259c4e080290dfe040c41b83651bfa0474379840113b1331e23d89cf198e20dc2ec8832998f146c2858642918b146c23d850b118a331c4e785d90c8620da663c47b0bee1bfe31b86ff139532c665089c309020ab415982c51382273c17c8d94974f09ac5d34ca1937e09141de81e904b220ac4bd83c1138a09c44e64c5787fa101462b89c6993f146425e855f08ae11da631c6131391317e01b8da0974f2e9c4a3412f88f61204018812e98a716344e54c41988225ea3fec02f08fa120404487fc988311ec240812f82e204ba58bc4b31bb1297658b82530486297258bca6b04822c5a123c247049a26a2614c329077d3026009801901952f766928b4e97432f7447b4b0187a62102556c011002a032a555ce5b16010d4655582bd05760afc556434f86a20d3a5b2c10b025d2c366508a668f9702e43e54b0b8bb238c2378c5830b2e1bfc37885a68953))) (q (ReplayFast.packedGroup 6 0x38822f4c3330bd11b0e19e8dc28d5b0e2c7404411898e238206cca350822036c06c467d8a6a139c13082590cb7023472c44fd968e39621e4c6c30e7e011e5e984fd0c060e1c325832d077e04ec2a284e51dc216f41368d610d5a1aa433e865b0e460fb40238d351ae6100c2c283c891e318c45a845c1871617022f1c4e50bc500a60a2802891df1bbc46d48e597963b1233bc5bf0cee3b822e8c1210ba1237e14a8c66884716fc211433984560ce246ec54b0c1a237a3ccc5bf1c950ffe2df8798804b00941ff4601879a0f3c30048c7829e081c18941a3834634da3bec1270ef920165b88ca28f33361437d85568e672f2c399471980da37b2364c34100f233ba353c3331c29086610c82de841b08ac1148581003a1834106462397f23892092c12503fa0b722e0c38306fa23c20d1c273034516ee0628e7a85eb07cc24b82198d920b720f1c1e303c20862147c14f0e622e5c38c42698ace36da12bc12504ad080e21d84430a49058e14284e5065a0e0c09d860702c60efc1348b770d821b0c35486ef0cf60bd469a8c07040616142dd828e88a316fc22845bb98221a9a228cbb1197d108e05e84508697067c0e78004839b231c2dd81cd103a252443485c1111a14cc311834b10b2181c32a889d09ba20121a5c5bb039a1a6440e41cd8ca2073219cc4230b5d07363cc87b3113e073442c834b1141073646e85bb06720e8c1e288a1113e0e840e648dd90d2227c45083990caa23723ccc655113a227c2398799110621a46c986f517aa239442c8bfb1141239617585ba8f33227c47288590f322282472c89f0c4616ec2e0888d0a66047445088830732180c27086551ad622720e6c5bb039a2376455889c91af0e8c14a8edb0c160c4235dc6bb16bd15962b28258916f050c0c44073824a01ca34cc1bf1d9d19fe6928ac28b771954328889f0fc2227426f88b70b76228433f8d2f10b119fe26f85c10d32211c46b867e8b7722842dd889c91af1be4377889f146e180c45048d1915609c465f4699979a070c69e8295066207cc34c82dc9187147c290835a916f22dc461865111fd231e328889e9187230c45b86510b8222342958ebb121523160e1880a918722dc3288908916f21a444e85c1111a14cc75d88a08c9b19343fbc5bf017a1fda459ce77031638222e0c6550b81202e1d38c208b8310a444e85c1101621dc6cd88a0901722843288cc5113d201645088fd1ad51e660c98be28e3b037456a45c1911a1704434871d10ee1e6423687b3050a201440e88a1071638dc45583bf113e0ca426c8846900b1ecc2a7819f03aa228471486f51b2235344414801837a2f323ccc71d10ee21643cc88a08ff7076c40e479987063a0423687b28e3b2524328881d113e38644504703977e382a37fc2bd058e3482300c4570101170644685c110d21f84300887711420cb426f838b0e2222ac6908799113d18063f084df0ca2227c37f8b6f0df21bbc4508bcd038630cc1d18603146e211c1988d3d16c2019410384590c011bfe45085bb8b76207235dcb7b04b117062e088590fc2227c26f8d2f11411ade09d83251b5d1ad622082608d43070c6df45c1911a194435085c08d4b0e0c17845c18ff62004402853d0a9e2d7c404880b0ba60c8c1c385c08d4321dc4348859114214f430483870d3b2d7c2e987111ae51a6669e83a317c208a45a080648d2b0c8c715469381320d3a16dc935049d07665c182da805b0764016469183c2079432f82590ead1a3e41f868b9c9e212a33fcdd517e119c63038bf48ccf13ac0bb8b588ccb1724307459b83920d0c67c40b3800e003c0594045808a166c6c44663896e12e42d046618c5e0d7a32fc65f0cc208ec1258af68cc32bfc1218af28cbf091412889048cbb1974531824b14e519761298249165518ee4358367106917ee3178d58847f08fc587824515e908fe11f823b15f117c623180808b831c4469045bb9c261f822dcc5bb0b722ac22ddcb250b730af41578aae8b53297411d824b0492297a0bcc47b1cfd05a60bc8da102d104ce0088007026506e618681b901020302112c225072e2c422c4c4eb0b11163674b8ad08b1314ec5e58ea11d6d15867508be889c7322c3e9447d802a002c05541b7801206da204c24d13a510062c98d228777159c659437b84ca1cfa1bac0150cc10d2e304861f060f04f465d430386ae36041ae4073839201cc0c0406f828601ba180c0bd19310bb61ce88aa85d70e8c19c81c907890b6637c86ef0dee2d8c26d8487080a1852155c3871ad90a260c3818102820752134c285070630f2132c67b14b6044c0af426382622d9416f4231846634ac118819d0a49096e1bd825b071e0e6c45b425b91de22ca12bc3411cf1091e27186d30cf6336c204423d81260332116c53915d5088e18184ce842b17c45f641f1800e334a0f6c209062907ae0048cb483bb36e46fb40c3818631ba0d7c4dd0bb62ff4283417b9742390208ec1c9028a1c72081c3691025027e2758bac810f120472f404d857e0af43874029866a061a013c1af01e60752011c0870052026c130850b055a009c0bd81eb0d26199c011801f03ca146423e847b090201344b78a0513fe23d435089571066024c0ee804b003a00d42228e9f13f9013604380290136098428582ad004e05ec0f586950cbe1a4c3338023003e079428c847d08f6) (q (ReplayFast.packedGroup 6 0x1ee25fac92b037e1e7a5f9c8210206203a5f4c7b50f3e17d43d24be3823e0a5c16e48ad822622b25e7cebb0fad2efe296871310c638a46994bbb83be07325d8c8a710be33b4437492b8f521e843db87b512561ee2460c39d1bfe23025d6c86f10d622ac4364ba790421edc6a388a69743180c2ec8d4519252da62958d628e5315a40fb872886070c0c19b833d00a20d0c328831916d213945d0836905192e864278ba110d92e8e3b683690f192e86437838f1ac92da619e83430fca1f4c5b2c3690fad2d6640f885b133622925abc86f10d6213c473881296ab0e641c98810894f0e4c5aa84a71ac92d461cb87b896870e3c1cb885e96831f5c43785f510790a36453885d10960a343f24b3d90761f4c42684df18092c96436884f035e20f257fc3691d7621321c7c38f073a21ba57cc85b071e21aa57bc8a310d60da44244af585aa201a579c84b18da2132576c3a11bfd1eee1d087ba95d70bb43ea4ae98c0628da56cc8a710421f94654885c95ab217c0d7884c8adb229c2b6882095a313746b24ab190be21343038da8919f34bc40845f58c0617d22b6ce130fc90f5e26e8bf11c8213e427b885d119e229a181c65507ae2b440cc83a5060614ec317856c86070d0c028833706320c0c452885b0fc6228c385c4e515610c0e1a18051066e35fc181885d0faa17d65fe8a3686070cdc19e805106862b441eb83c30e1635fc1d28e3f033211ec37e8b571b162b0425d84cb02960c0c04985f5137a07d456a823d08b206bc52cc8910a5604ec52c4ad599560982568c6510686014419b831914e61f3c408881f1042208c26f8ab1873a3592539caaf09ba29cc09c8ab110ba2bb442f4ab1995206bc4534aaf914a216c3f18bcf114529ce3f387d5139a1f92385c1af0fc915b61ad83c306860cf438583d6861f04ec0af8bf3061d0a3e71f81f703ea23f44e28d13051e0c42115ce3f04ba0984114822b03ea160439881ec867f0cfc0948b690ada17a252fce3f1ca5154626f81390aa1246e167891b093d29361d18e3f0be217a24d7c07f1a71232e0e888cc8a130cc414a821907462f8449f88ff00321422018c03300620b923f7c07f135d0bce19c8a4c84af13ac2ac825705e5030e0a081bd01851e6605e87988acb159413041b5837a06d23a5c8cb115519663f785f30cb109de3a582768e4f001c0088726877715cc1dd865894bb06fc40546b78d6e080434b4a4d83ee16024adce3f121611640fb895b04c108b623d822c949727441e24a3583e60b8a077c0ef03ad287e5c1826093a70ea45d1495d83e60964032808d08ce361c4d747ef8ae636da3f5c5d302260b9227fc3250fd50ae627584fe80570ae40154697864a274a319ce390fdd160e2c1869680b7053c02d43398c660ce20dcc1c303711626600858880032574000420d83ca0832393c7270259178e19185e287ff14ac1ff4169806205a2228c0bd08a10d2e1db834a83730e9c0dc4247848e1be23fac323104d12a61c684a88893112407245118a2230aa254c6c1095203445ea84f909ee1fd250ec7e51b962082504c1c918b528162698d2e9407050461149ff95662ccc2428b38816711b405949fd90f2001440f47f3833e1fca4fcc9bb10c526b62b38d788dbb177c43b4611804226b22a1c61f0c5221b227fc17116b1058e3f2816310b902ee1f5854309ca04e405d8ce119ba1b7430884fe8c9b180c32645338a6214ca4fbc145067606122c5c58b15c127ce407831f102127b6426832b0fcd279e425831f10b9279656b8a4d01ba287a38eca1d0e3a292a4ecc399073e213a4e9c60718d527261db89c8939f1e940f787b284470c1411149cd873e374a4e5ca1915b2101456d45338a6622324e4c7e506961f3a2e1c1470b85271e0078d4888ab115404c49c58b9236e24e1c0071d29270611c8232832300e423e812d032126fe04682551a8505f611c80aa82db05f40b684ce937b153474341bb992a06ea4c5c98b044126e601c8041088926c61fe83e48197035406549ad82b237f24d2c0530479264e44580bf103122ee05e88748b831704430838f10a11f164c9837d86fa0e2c437440b8b56102a3dec7bd017202fc3e247bd8f7a02f445d49a398da22424cccdcb0fc515f62be8524932721841cb887c8d472e7c351423584722d7c32182350cbd263e0968abd1bc9262e0178ce8881b0e9c206497b83862f324bac4eb039925c62758bcb1d423a724b3c10b010525963288836812b02540bc495b9b0e08824abcb97003a2dc46e848cf873e233a27ec47b09f91c2e37e8d8b097631ec385490b96e2242a4a9c3a5078925361d2840c820f041c38542a18c160a84633494b8b7e02f45dd409f89d6051404f8bed0c16173418841ed8c1a07b2352c60702761a924a3c207043909a60fb82689287181c1918618927f0a5417a462383ee09822f3c33b09d6188c612429d8bce0a72383c2731acd165e100821a8237165c3138706805700ac08d492d82e6309a48dcbef17051c1e13686250e0d125e6228cac853b0a7424b49158ba6044c671490d8e7e3b82485cd5706b9237620e88dd19a11e760de879c92130e7c69349058666399247fc33316791b260de86c88d1738ec345479b8a7a1112039c33f00e503a6074879a91fb0b446eb4877839a21da3bec4eb0ef9055e270815691eb0c9c75448e18682) (ReplayFast.packedGroup 6 0x1a7c42580650ca2072404f83790d3e11b43cb86c3909a1374351c6031a1d1a7e03286510d960724181807908e636cc236869f0d4621b444388910f1a1374301852b1b8e07346d386c310411a8e03286510d961a7c2cd81130d461a646a584eb039a0da440983a118391a8e32886cb0d3e2e8c385838f00ca19440e4830300f236cc2cd81130d46307436181cc8e171a7c30f852d13b21c2a365c6cb00ca1944175846d10ba229c448890108c62262365c52d00ca0724175809f06f21b2c38bc61f0e1713746bf8d6a8d97217c18f8ab08d87050468546b780ca1384239888485e7194445182f311490e3e5a1838f109d1a8e410880f13e6208a34fc5f7114d13561d0839710250e56411839510dd0f361e684d48d070194181894c8453067411486608cb304e434f83588b47168c3e746238a723a720f7c80f03de1f3a2d8c7e703de21322cbc32510bd138e43787e713de208a1cdc39b04cb137413286830df2392463e44d5901e2124271884c85772ad415d82bd055e2aa2253cab7055e2aea147c0b9017a206a138c28f04e10c36606861b04c10a862cb869680cb1944032423d81720e8454b418d865635920c2ce310fd6325a095c1f30b2d027e18183c480cb195403288a3030a1954032818d0fca1edc04f8303114608f4095885c847b139463484ff110e2d2c5a78bbb1121063632a809f00ca228c09584a6813f195403288a300ca027c0c2c86d114e180c618874317ce368a04fc185013e0c0c731879503a20a841d1830d029a07b4032878d121607dc619818d04b2088451e823d08b216c204fc18500ca027c45144259c521b8a04fc3a30606252473180650f1a1edc453884b1042027c1facbdd039906160c283f500ca1edc42e88a71146212c3f2860918d2221c0ef8a58830b0fd40328303094e13ac3c5878d0f6e2174453886d136a31240df814119de1d041bd8e6b030a01dc36f8425110d129e0328949136910960908423003a347444c43f580ca0734425885d1146279c678428d851a21b21e7c6a3046d0f3641d839f101d0a8e5b88b97003a0d6c151890a80cb1954032437b80da22da147c39d0f7509c63e1839b0f8108ae1fa842483430f341e780811812115a0c6c6230455027e27585d1028a07b404f8957040e24b45ff417b99221cfc33d86ab0d6d01960c681f306060dec0bd88a50c0606346e781a10f121ed4032886b18621d0c3438a5d11ee207a032c1f306060a542f48c39039a044c29884d705ea307437186e717aa19ac6168065197e017404d827104fe037a0bdc1a1031a14b40bd812b051e2f3c2728b6f0e0219b437a8bd5025614b445584a71d7632fc455827f11a225744fc44a796a21ea21c9c1d10e950a3e0c681a1025605ec296815314ba1fbc301828f17ea155c37a8bd5177e30c4409428f83e60c0c48b8c5b06f2073439488ad183904ae6e78303052a1a9c61c85d302261c3c0e681290bd204ac040845d0d8505ee6e781f306061ee43c8828f10de05ec4118a5d06f701944ae898a851f0c0c14a85e91872320c0e641a1831a07cc181828f03420dec452886b10b61f8c6bf8393189204ec1928d4f0e7e174c3558c0f05bd0dee25381a1851e06341dd8b5716b20a3c0c683bb0a5a0dec0d043bb83e60c0c0df8a030e5219621bdcb5716aa22a20d0c28f031a0c0c1bd81a114060eea1bdc1bf03410a3e0c6828f09aa229442d861f0fc60c0c1bd44d5851e129e0c6852d06062ff438b805d060e22ac2ab86f50e022f543368cbf04fe09c4072430790be2fe43f3428f851e1ed4452885b0c3e180c4a48307103d0a3e4a48c11051e0f5e26e88ab0742233a147c82310be23ec1eb418d831a0a3c3da88a510922bdc179885b074e0c0c0a681ed0bb6180c3c28789054230cc0cc8949121602dc3f181f709ca0cac51b826104423594365872b013601741388dc885e70c7c253886b12921c2c3f1428f831a14b4179828f037e2bfc5a0428f86060a3c766818c85e70c0c147818d074e0c340a681ed0a5a0a846198199129202dc5f482f31c82135437a87010fa62f54336879911a221144dd845d108113564a481990a5a0c0c72086f90dde2ba43a687990fbe031c4ad42f386061e4448581f704b228f4114895b04790a3e0c68303051e0bcc0df874b0bed0bce2968b2506d22cf2147c94915aa22ac147839d10750a3e72081af0df21f543778ae883432ec4411418d83422bdc0d08849114a1e143da8789103e27341818e63074607440a2809f03da07dc14784d51216063445941a183420bca2fbc86f06d22132179c92b175a2fca0d0c9cd0606398c0e883031cc6373c1d1852d155e06840a281ed0eaa203c4118799013e206c14784d505e506861818e6307463864557814503da373c3c8884d0172176c04f828f09aa0bcc44d80cf03422a6c54e409f95a217dc2e8822100ee01b40b88a5f0a1e027a568c35102e20882557c7a11c321ee24e6c303184226be42d881f114a21245fd839f139a2abc18f873f09c21aac44289af180527ce4f98ad0984330844088e1910bd308629681af09ba213446a880e98231e843d388e70f71301e172810b05bd2ff63d3879f17f3139472084ff8c0e1be464e84fe975b05ec43783a11759273e4e7879e92af38fc0fb81f512ad0eee0f98303077636da1bdc39d06f632b25f4c7b717d2))))) (q (q (q (ReplayFast.packedGroup 6 0x287445340df8d32027c024882110da229c5d38dc1023a15fc3a18887039a2f9c2948552819f0f0c058c0b1048a094456e40b1957e092c562409f8ca2012404f897b0ada0bac04fc0650a9e027c69e80b1119630040e684d30a520642058c09f00ca34f42a788cb00ca027c69e804907462f841988b611a020a5426488c308ae0cfc0e688a70f6e22642948798813f194402480650a9e20dc453884b066e033c3f2809f0f2a07442a68c3310060cac0e680df0162197206fc47b066e019411f829f049d027e024809e819f01243db8065106e0e8c4a488210cfe0a0c11e889108b2033a04fcbcd0ad901ee275809e809301240aa812b01be0cc4206807b00ca0edc17580e081bf01940aa882501be0da441440df82aa01940958825039a037c3e881170bc10556024812b039a05545a786f70e6a0dac4378a5708da21920aac155009204ac0ac812b039a134c2968191969e1bdc5b1850882b307342ec8159039a2d3c37b83730e6a295c2d241598fce39143874155809204ac0e68c830b35037e1758049809204ac0328191076e1a6407040498372064434c812b039a07bc024836b10dd012602185d9169e1c0433686f90dde1bdc39a86f517aa134c23c852d0a82187c5e78603197e348431e81550c2a05642da825304961bac06f8e730892012462541ef83720dac3d441b983221a6409581cd09a614b40328d3d186602dc5a786f70df21c045b187350dde19b44e785b10c3e1764387863d06e6094c12587d301be0564690419180ca064440687a3107204ac1fa41918a9e06e40e88191119a0cc417941b9828a04ac0e685d9025607340c886370a9e1c3c08981ef037224aa0f7c33111ad064609581cd03222d3c37a86f716c607bc4e78e290b61064609581cd0a5a2d3c37b87010bb21cd4336870f0226388c1b987a5109a210430f86030c7a0b6468c412b82560cc40c882db081a293403dc0650a5a01ea16dc191025614b403282db1a7a20e475d882885b70644095852d0c6e01942a7807b06620e8c19f8d3e832304ac1988191081a06440958a5d00ca34f42968e410dea1c045ea866d06d621bc3d487d7115632fc468879904fe26ec433845d10c5064609582db032228242fb430389aa0e5216dc12b03220cc416d82f38a9e07441c983c506f2138a16dc12b03220cc431b854f02a605146118bf503730dac5d6881283230e8c71f85e90be20682095c06502560644414836910490646095819100ca203470c8838832301944a48825107217d43e8412b82560632058c191016106361b9836b107904ae31b80650a9e0e8c0dc897b129230cc5f482db17960cdc095818d09a22dfc4df89a516de116432e86f705e616dc04e85870c2629e2179c37310850b6e0dc8c33033225ec2a6847b00ca093c32f829f816214e40498d2b16e61492095cbcb0206143c095418d86ae1b4414f818c83730dcc0dc884c8543093c5d7865e84cb0b4448d419385b6197a0c6c8fd182e22c2095cc1f11fa127c399898e82072f2c2b0407b905201ec406409f824e389a03dc7131071019603d86510caa228c03d86550206229430f8065013e231440f812b10d6266403d865502062294032809f118a207c30f812b10d60e64657873d16c607242398c5b110a11b40e68b0b111d04ae03d8655114a180c03286b7013e231440f82eb0fc629341d081391ae20d640e686e309f21422081c07b013e1954181885b02061a0c4528af919221cfc355818d02561f8a0c6c1030d0619441dd809e8207195403d881f10b6027c0328303114a0e7c648873f0d5607cc1508d1b0fc501ee04f80650ca2040c0e1880b0d060e3c03d88a710da1374657874317ce11b4683889080f7040c34180650386027c405838f0a5a1c5c08180650606027c34181c3101614b403d818d03260e3c42f88891b261bd4354812b82561a5a0c9cbcf0fcd0636239806480f7040c34180650606070c04f880b071e01ec501846d07ae0732081c18d00ca1944081886d1042064c04f8265114e180c6e083990e8619645f387e50392316c5a781cc84cb06343288103104221b404f830310ba0e4417982650fc90bce032839b020706340818550831b0bcc0c685f78bee135445545f7872a138a0c6c18d00ca027c0e4847318b6245c23681cd06f20f5e269852d0bb21a8c444858f11250e6e04f81c9076a245a179c52d013e19540328303031a0bac14a8a4d039a20245a786f716c60bd20c6c10307ae0632151c3a1073a20420c6c09f0606208c42f839b0fcd040e04f83031a36019204fc1030caa212408186550ca2228c0328303013e103404f81030caa0bcc42d409f8caa040c452809f0d6e207c1d0818c813f027c08186550fc5027e03281c90606166c08981030caa194404f88a5135e0de460e89751a95040e3288103109614b4081884d054620f41cb86c28547040c426868303733864407410380ca19441518103114e150c231889908da16fc25288908207019415183030d96040c2fb81b900ea07d411045f78d3e0a8c2fb838f09ba0da46b2832b0fad1b2e151869f0bee0e846458b6485471a7c15185518d0619442b642a38d061a7c15187cf0bea208a151ce190606194432a852d0d3e1f9c4f6878f0f2229cc5a4855107461be402e86ef146e17fc5c58221043e07d40fb8209054600544ab469f8ca2) (q (ReplayFast.packedGroup 6 0x19402f81e503c2197a0d0c00d03ca350200cc34300f2078c009c1c900ca0d0c2cd80790026087c00c822081032ea446c85cf0c8500666de8cde802700340078726801b17c40068013010215ec00c82370fd20682006c00d00322a7c05681ec81030204112865681032a7c04080650baa1e2400983cb1d8a07ba040c78d00921d9c54f87750a5a1374032805f010211742318bf10ee61d2437b8c690b0e130c3a640138026089622f808080371b9458540138f12006c00987710f1a3b8c3c8401b80361e220c8c6131671006e00d8049039a1e44502876680371e34009c64f0322003400d801900261e445f587550f1219445ee8749044e03cc30041918ca2064432787888323003400d801900261e445f5852909ba1dc40408b4f0d021be4380876d0dde1b1c0c8876109b21d9c1918387095e0efc3a685bb050a1d2210aca2d080a2cca0f7c57b003208cc0ef41ed8b52097402f41df84be06e6529805e835f13743818e4082af137c0318d910df21bbc369867b02ae34820c8c603182904f62698529095e2fc209ac5d31875038622b84631a0101866ee85ed0465017e02f882b03da018202fc06100be038440681c310723acc41c839d00c1038641c83a100c101ee52d8697022608046d6816080c3018432a88350ca201ec41b406180be018423a883480f722ac41c4061907220ac02f80e100c2203409a87d1115601ea09ac4df05261bd438086a917aa1b1c09e8135104e274c6578828827b1924325861f0c52182441b882909b2209a09ac13b0642114c6b0406180be01846fd40e1905620940708827026a203426e84a905261bd40d18c28826b180c09a805f00f61f4426f829306c21bd44148bd518663b8475740e1904a182447a831b0fa20384416847300bd0386304805f09b6155403d880d160a2424136854680f706f46e2405f827a20d402f80e1104e01240ea807b106620ac0c8883706ca20a40d78838832320e43d1813d106a0384413804910560a1402f81d500f620cc5a787010d8e14a475d838b10520efc02684d91049038602f813d106a13743d180e1101a07545f280d10dea2dbc4b240e1827a20d402f807b10662d3c38086c70f4603840c7c32314a9017e09e883509ba064422387a3031e20bc68386f50df22f54377867b037220ac0248827107231244738829101a252437e87d1026e31a45a989ab07da161402f839d189622d20dcc13d106a1e8c0c7882f09ba341c37a88391b3620a40dc8e29101906e609e88350f462f343568826831f11640c8413d9d5620e4166813d101a2e3c0c781af86de20941c589d30fea31b209ecb8f0c6e1e8c05c838906ca20a441c87251c52187c4d9836f06321b8c4138825052a22cc09e818f09ae0d2c60e84f9043213b40a28113030e306c109860b0625038641581bf01c106460c8883881c301ec070419190621e8c05e85bf032220d42278ec6834b062c0d24191971e187c75287a30b7e02f4301864482bf137c2278b9481870e2c3cc84f709ea0c042558cc0818306f406181b10181055603182471b2101ee41a87a300f6055441581d7180220dc0af836513a620a20afc83500f61e8c0aa81d7180220dc72086f517aa20ac41389a71071055615684dd037e01240dc87d1104e20bc5a5805109fd01ee41a84dd0f4620940aa882f15861be4377867b00f606fc02487d1104e057c0d78c690a0e044c41b88bd105901ee41a87a302aa20bc56187010d8e209441581df00f620ac0c8836f106d06461d481990a9a11ec29d819083bf20944158329104e2a4c6264155904a1e8c41a81b91056075c03d877d0f4606e441583290eae1d640ef88271866174405b8cb710622a4c0aa83bf03db0e2c41c41df89ba11ec0d7883712620a4c37c86ef0a0e174c21c8622837306fc02487d1104e31a40ef882c832318bc696418f906611d409e87a282b3385c0c7873f0ba619ec18e8ba4827b04f440681911d56070475283fd0a6a050461a8b8f09ce11ac68a812902b1064641c87d1171e1954415832d13bd04f6755813d107105661b78824827b2e3c7538b8f1c2e1cfc33d87430d0e05643a086df06de067c0c88137027a03545c7863709ce14d42a4847b0eae27243ac8825104e0a4409489370ab223c412b8215159a20b4211819d100a2dd441841919a622e3a0acc38d027235dc39c41558d821b1436d8be71b4904ae18282ff06ad04760f28d5681bf0d7417c866080f70d8441440038006162419d82090435000e3068573028a13ac600853b08f6000c5af849d0c86236428a859f06760c4a001c33b0c1a051400182090625000e104860d028a0c5408e807b00ca15344a2821f000601e406f8562823b01ec032860d028a097410481ed128a0c4a03dc47b09d6051430684cf07f2167c2bb85750ae6300429d833b0626087c03c811d00f6048446c8d5d0c5e13f203dc14508f613ac30684cf07f231d42bb857500f614ec24d8d15087a35740878d50823b13ac0a2847b0b3e0cec306831303da15cc2b88c0104ba0d3400b823681bf193c0ea407b8a76051419d807a813f21f41d0881480930124032809f01be0cc4328883710960d9c43640df8ca2037a08bced90476163206fc09f0092019443680df074e10343db854d106e229c14183971d7608944eb852716fa08bc6ac8d0481bf037c024809f10da) (ReplayFast.packedGroup 6 0x13840a08c351a2a04a442183291aca0de41c08bb910c900a6235887f09c2193c44884e70a6a056415c81c11032385c1b7873f10861bbc09486cf0052174c705885482b311ac3ee832d02b220640e289df0f5d174660e83b91ad1128e25182810e71173e1b2886910de1f5c1968c6c8b6b007c2d8c23b048627722c6c0a90b1906961d085bf034a192a2d4c01d066a07cc38c45a38f4a20fc42589df10990946128899d049626a2128c24504a227722cdc3d310ed006e00d8c928947128c411458d83ea09822c4c3890716208a078cc6d01e230722c3c9a311250f5e1eb824b04a228921ebca2d048a289a1d3c09307ae0e9a1afc2db06bd16062068524881324cc20489ea8aff0dbc3e9405f852a017a2bec28b0aa1128e301832d10420e2c719881f08ea277c3d040d181a21bd434286df1a0e128c64242b192ee261415889828af713ac74e8b5b17d915de0b881d68aeb12d426381828adb048400e431386262cbc11d8b1c8627092c1894565914619cc43c42eb8ae2107c1754487890e21841b5887a890f0dc41b1886c84732f2424340ab8c0613743e64073847202aa02fc07300bd158e11c85fa845308a402f430d861a017a006c00d00bd040e11c8102854308e4150426984d2017a1c9c39300bd15862b2805e8aa71ad402f436786ce017a032c06500bd154651a805e8a87287c02f45418472274a298c239187d143e11c8cde8a1308e44b845078472162227fc23919950ce619c805e89eb08e447244e39d92017a092c12500bd135649f805e853b0a7402f44c99c5e017a261c67d00bd0836106805e893f1a9c02f44858d76017a200c239080111f611c8d42846308e411840e9847203a2234c23908f9116e476805e88af08e449a445384721e02227c6b900bd112611c8eb4887b08e45e544378472348a211c2391ab110466d8805e881b08e469543f5847235d21ebc2391abd0f2e374805e87772c8c02f42f985f2017a1dac23913110e9e11c899e874b08e44be43a384722eca00bc01700bd0e7e11c8b86873708e45b941f583ea017a0fec1fd00bd07fe11c81fe84ab095402f40a98152017a051c0a300bd07ce0f9805e845f08e4117426184c2017a0fbc1f700bd0286050805e814b029402f42f585ea017a053c0a700bd0066214801882f7019402f849f02f502ae4e180ab05b602341ae439987063b2a180c94b09560c020cbc19700390e5e29b8642872b092c53c433780ca017c124825315ba2ca45168ab307822cbc19b8610865f0ba437986b1065d0d26523824b149d0cde17483491cae19ba189c243162102ce18980b316690c4e11d824b16410bb6032805f0c5e2d7c61d875f022e0f04368417b839a047608e8249049629dc53e8485148104764ff8253161903060c8824316322c3c3098b148167090c58a407383e60ccc16e406195da22ba021c0650162017a00cc019008602cc03980c10caa207c32a878500261f8c3018065067a22e4435811d10b60e8c14a8be1066e0bb4189806105b904761cf817a808703040e18042801b003408e4393801a35721c8c00d196d0d9e0068a5e86b300344de41bb801a06ea1a5c00d10090d0e00688dc841b0034106433f801a1e7219bc00d12090cc60068c94863b00342084315801a23fa189c00d0bd10c1e006870c85f3003465542f3801a1cc2176c00d0d650bae0068cd085b700345cb42d9801a1812166c00d18a1048e0068122853f00345b8428d801a1c6a12fc00d0b010076006801c81831954424807300ca0dcc02f40738caa228a00cc0c10032004c032805f009201cc12f83a5031a0a3212fc06500be004c059804904be070c22d829f051a226456080b7073a27842348886853f070c032805f002601241b98a4a84bf21741b9883a80e7030405980730d4107266498d550d2d01ce0e4804909ba180c1bc83a50a86191c39f825f10ba0cf4039425f874a072402481c300ca017c14f836b109d072600987e50026012457540c1802602cc06080490b45030605980c103920bb412f429f89ba0cf46df8379192601cc39f425f809220420e4ce1301650306009804915b102ce453865501662292021c33d008502ce0248ad50026012419e83068033224c44880190caa223a00cc0b300ca017c1b988430092019402f837309ca215409d839d17ee1cfc02880188167004c3ee407b8a62243a021c3c506f2004c32886550fc6228c45284e519261cfc021881f074e216c039c13b0031010e00987e3078a0de4032805f0272006442d83a306d621aa00cc6ab0cf60c9403d4013801a07241a180791b66166c03283c50086006402483b500260504039811f17b2030400e80b315a500661a181c9078a0de432886550032166c089884904be2f7c0e6404383920d0c03c8db30b36044c3288655078a0de41d1801317be073412f852909a6010c45388f908c6356c2df889884bf228c60e88a48033097c1a181c91cc6097c00c8049055a01945cc805f031a228a00cc2ad00320d0c0e483c50ca60e8c03280490c75097e156801884bb08ec58d4191966a0644595425984b209141288b3484b32c241258afc84af2cd41298a68848f090c589419380ca064c02f423f904216dc40c423d93b631944b44233810e15f2113c0651269078e0f1876e844b096402f41b983ca078421b81b883df096432f805e83c7))) (q (ReplayFast.packedGroup 6 0x108c05a822e800f076432a826105d6001c127823503b201940f781ed087a100417683c10da2014418981dd00c1098600381d9041f045c032418d81aa05f2028c1d900a20f1412789550319077674e81dc800f076402881d900ca0bbc21e82b9046a0634141800707ea07fc2b385691382003c046820f043e0bc40b8826085e3019408e897502f5001e0ec8065057208d4003800900ee27042b8820f043d0bbe15c824f03b201940c680d50ca221240ee80311d1e1df415042eb849e08d441e880f1076266c42641dd846a07640e68e8309a6077215cc24f031a03540e881d900ca0ae404689c10ad210dc05842b983b201940c6828304c30194523825315b9093e11a884910760764328884d10961374127852d0fa630144a4883c849f08d441d84df03b21944697884a846b076432a81d9009221220afc5bf02bd072e1d081ca831b06340ecc0b9107d06363d281d903190776407884d11aa20ea0ecc1c30caa21240098049079a21320c6c7a50caa1944009818d1092213402489d112a60f320c6c065031a212a0e5ce290dea155c27c84f7092d07261c383bf0d821b145ea8be71ade2f4a0d3c4df0d9a1fe20acc09903dd034620c8389017e03440d38b9b095a113205cc84d03b221340ac880f039202e43d280bf08c621120e4c159101e0e3469b86f50aae13e427b8bc51af905660e4883b039621244268609070e05640ee87d309be38cc425862f095e1c445f88e0b0a5608d20eec159039220ec4268609039621240ee85bb108a39d42d24159849e05643e9424f909a072441d883d18921d0c5f381cb1092077426f8bf10a5616920acc84d039220ec41e8c4903ba0564291874317ce1cfc37781cb1092072441d83b709ba382c32b8d07046b174c61d884283bb1e940e4883b03962124356884c839321340e481d9805221220e4c1dd108a030c3d281c9107a30cc05b83ff0b490726314838103ba21140e487d309be06d20e4c1dd108a07640e4869110020cfc41e837d108e14a445441dd909a00a4424838b08c61e9422e88410392364414286f517aa077405b8c3312b220f20eec8411b221c0433680e3013611644218b2f006210b45c18b2c8393072442081dd08ba21120eec84d075220f431481c91082072c42485bf094a119c42141d981861e920e5c0291099072642680291092364442683a917ae20f20dacaef1b2d03be61980ef1799058e2b482ea81bf18bc06f409f8b12027a0b0c2e71181056600981b4822b019449041018a960d0a078c33309a9035e11a841080f7223444a8cfd110500c61278260805303c408a8475006203c406b82910c9e01ec301878b00521edc0808821071607040a089251296226408cc8f307210406327807b0f6e035c44f80f1005210943db84d70a5e1c945de8e2906322174334829505ea027462c40d78c9e01ec44f84d7005221b44ac873d0e7e1d0436b86d30dbe11d43db889f0a5e11ac22f846f1132221c3e48419194e354c06b843080f703c401884ed0052193c08081c102820e2c03d877f02320a4449286c911e61ecc1c8845111290466014803101e20e2c327807b0fe104062c480f1006200a432783b708d60dc403d881d1d1607cc470856080f7187c649873d06e21d04335873f0dde2d8c30182ad09da054c2a2847909ae17442ec8c6d00f62e842158b0b1c5a044c18c83bd0b6604041ea842d023219d435f85a70b3212c409b8ccd030e072c02e80e707961eb2078c03109da00a432781590392058471e85d90ba20dbc089883d01e2203c1c68e1715e61cf47038b631c4a01fc5808e2c81e313b40e0814118ba0de4078416182c203540ac803109da193c235854908f614d42af800508be11bc15c812705de058c26188c903ba271468b85cb03b213f40a084cf009e0fec02a80d885df13d415042b98a6a0bbc3ff8df31706093c18641d986de203a0e4c36502b1058e235846f170615820b0c15906de11d43d241598c9e2f0c327838b0c0600a44a581608063193c01881590c0611d43db832d0a06058622f889880630564018864f076e0cb41b784750b450566018864f0afe1f92018c031022b139c29a846b08ea11bc0ec81ef0986196c12740318052193c08a81590a5e05843f2860302c621b44ac873f0dde35cc2e983630061058e196860302c61504251416380be245424f41618052056408a838b0ba201ec08985b700be173a0acc1150716193c44f87e10c06324c39f86ef06e235cc2e9803183e60ccc61682e50062098a08ac38b0c9e045444f87e110b2180c1bf8c9309ca04ec0e4873f04021bbc33d86ab06e235cc17885d305161544089816100ba138a08ac38b0c9e0edc0ac87e511f221741bf813b022a21b44ac8d4f0e7e121c2e9867b0d561c1417881130af9045632787e510ba23e41a3811502c61eda08ac11508c2226208ac0d50a8a243409d84d708f21bbc33d86ab096235cc69a8705176a1a5c1f585dd022a01120acc38b06fe31b2014c64f08d600a444688910a6605643ee832d0716161a0acc89109ae0dbc42184ed02b2070440c8371071a385c2c3873d06ca0c641918b6310ca135442a41598ba2044c0028763103221540a0838701e100a623784e70a6a193c235889110fe180c014800508be11d440c888b0f5e0fac0ac87dd0bc60d9442a8bcd10c90566002881910fe) (q (ReplayFast.packedGroup 6 0x19429183a71186307c0fc8cb9013a02d4070c213044d0276021800106ae01940308523074e32e4024833d0cba07ec0f0829f0a2a146c1e283150026074423b80e115e2167c49640138ca2004c04e40e1869e074205ac46d088a119c0e8855907cd0186024833d078a0194021800106b60d5c026865d183e147428b82310af215c40fc81e105b6330c46183150ca2183c030809d00da050c2ac8c1b02ea133c02c821e813b0d4417585bf054622ac44b406187ee37c407081348003194402482c9008607b41aa835300ca1974011836b00320a54081800100c2027405a81c3081a149429c80ff037e01941a8839d0f4e21541418eb881ff3a4c19283dc816b040c04e80490592010c032865d06d60a54032835105460c4a04ec0490592010c032865d03da0dac16882cf052a0a6c00989491d5a13ac61b804104ca2fbc293845d00de068405a809d04a60924608828f153102d603281bf04e20584147841b049602d2030c10303da012416882c9059e010c14d806502f6004c4a48ead09d601041328bef08ba01bc03080ff0342073651c824b147505ee02482c90086019432e829505d5040e02482cf048601042ca8cf308ce0f9a026c065009a29b41258a7a809b094c1248b3680931944003804906920192024c007009207340328343009a1972024c10300ca0d0c32e8651087a0ebc1d08049073e05ec00384eb06e50ebe032850f0ad62d141d1c04907430d24003410380ca0d0c32e836b0ca2010c60f85090206378c003837386e60baa121c065039a2dec08e41938486064c51642438486092c5144391839228b2189c1bf04a6092459741bf94ca092c53a40438ca2010c024839080870194021836b071e0c4a021c06508ae01941a1865d0ca2006402183a1114e06fc3e388208743194402182ea873701940e181bf137e0d4432e43918086228a1c3ca9904862a521b5c3c1003109d62b3857304e90da61bc835704b50b7632a82dd0f550d3e2778476815f0a44057428185021eaa120c2410f6906c604981b1069e0f3a069c3fd01a50d4645287e70092165a0ecc36103b1073e347868b039d08f6555823c86930dcc45143438786006219fc4eb0c360c72195c17303ad0c7e37d8d9084fb0cc449242638b9217e212ec873120621da0e7c1cf10f509462b9856b059a30ea028c015081a01441cd819b0a4905de0b9817713c9089e113875104a609f2113c7650e9d083e2f285eb04bd05860b0885a83cf092450741c98496094c50641b78ab61234320853e832708ec51541639bd227da021c04300c90306060824b04b9010e1b5831e80331944021806502c6083c046847d00321d7a0b1c06502bf057c56e8249149d057e1298348826b012c10f40cf8062010c03283c3019e36ac74740cf819e17340f3806503de1c54128808d02be0d541a989c1083e04d20afc22703dd04d62b4852502c614e42f940cf80ca033c0f7819306a60d54018808d00ca094438a824f006e13fc1d1801304c614e42c0404583d6188c0db402180420112093c0bd02bd046e357812710ca14ac18f886110de0b9c2e087690ed6182426e83230e761c442ab8e0b0392161437a8bd50c8e046c3254127863e2184437860905ce1704093886909a62d3c6c786f50df221b45ea86ef0c8e187409a8e0a824f14e418f886110de0b9c2e084dd11561c444368e0b024e174c5ae431f8caa21ac328886f0092213c26e886d071e363a17ac4dd1b220ca45e0415788da1ea4235853909d213ac43187d710d621bc6348157109e0cb40248860824f2f4c3a18be71b22119c4314109824e15b2041c10901050bc60a083ae85df0ca419587d885bf0ca418f885085bb00a43dc42c1812e2de215fc5eb0bca000c12f42bd856e2c9a15dca330de228c2040cb5f01010ace15d82dd000d09d600185f884cf18fc31a424d87f2311a120c7b71dc61ee211ec2df000d0216301808483d307a44b582c3134107a615a82b312c5073e1b48860825f0e2c6f540af80da007200fc47b003e119c679403d839e11c40e9401f83d2007c0f94023825e24e4125892e803f12cc01184bd082e02bc120801f007a12046f0821303420bbc097c24904a62772057c02308ce12f42598417025e03dc0578a448047008c11e89dd0b6a094c126892e804707a4011801f0b6207ca011c1e90046093449c81e9049607ca126c4670ebd08f60f981e9896608f40f482bd006609d41fa8217049a05ec0ec424d8812099c1268923058224ea13ac47f08f609d42c985f884eb07a403282bd042e09d40ec42bd896612f420b427584ea25cc15e89f084eb0afc163896c84cf10244b782c1140d0936126840912d20b044f1423d98be119c25e84b3047a019420b807d1d1d08f625e84b3082e119c0f0847f08f61ff407b80af003e3a3c0fb8217042617e428d847b097a12fc260850b0966190c11e826711c602e4194894f04ea26da11ec51b0a16190c23d896913ba18ac11e82f084cf099c4af42f193c60b1c47442ef925e24a4135891e8483090411d892e85db11ec5db42eb90ba0c943f2409d911e02743da406180c22242171c24f180e042c555800685970b2c46c42b995ca001a130c2e31572001a127c2e506a2001a039c62f00e508d66c6839105b103fe07f87cb0f7d077603f83e6816b29e43098a7c80c302743db4051881a) (ReplayFast.packedGroup 6 0x299c1258a76805714ec0158473009a14f4121402b8172013429b824102a614ec29e803119e61904009802b050629aa015c0310496299c534861314c600ac36e8006809b14dc29d853d009a02e4747828706da1904003803114d609045378cf302a6299c534861314c600ae16482d514c200ac51f404d809a01ee29e807b0ebe070a03dc0f9022d013629b85270a7602bc0268bf10dea1b6c29d853d0a4e11cc2318167062a0b74450807b0b7e225218ac893127a222a16ecc970b1e044c2e982dc809b14dc02642dd8a7614f40188cf302390b0e2a78102823f229c08f8029020504e626f83831c6e2bbc02340bb8272054c18a80b915ce02ec19681cc80e30fcc0388c4705850b5e55f8a1301b629fa12cca2315222b82122c4ef02cd08ee07b8030838700c40f781c307ae023412285308387070c138823b048e101412c41c3838600c2122c0f5016108ee57d824b15f6091458341a5880a069411d824b163d02be26e84d7113901de03b80ae842b085459a42bb967e0adc59d42a3882e059a140c1d502bd091e2338166848304d40af423185ae2bd207ec0fd01b202e20ecc00f011205ea0d2c2471665065e239816682f7170c0cb4165857628ba097c51b079d04660f982c28043177401040cf978e2e2205cc2dd04820a8c3da84dd06a21ee405c838b019e1e7c09a8e5502f61e842938bcd17e212bc3d340cf85461ee41c587b509ba0d443a380cf0f4e076c19187a106aa1ec408c812f0e220a04705834103e6174c0ec411982820a4408c8924819f0a8c3da8c010f6614a43dc838b06a218bc0b287a103aa2d3c5e886f50dee1be42df8bd503462d8c36987b11a9a32b4067845902ce141420387ae81730d4415187b90f6a02e4118879f10061ecc29d81a484630a8c05c832906aa1ec43dc860306a218bc3da845908ba1ebc0b389fb16d21ecc2e9853b04610d5615187b90c061ed426e83510c5e3b7477087af0e7e23bc61d435185460d4405c83610f510d463d482a30f6a0d443d985290d021ee21a8c2a318021e7c3dc8629070232f45c487b4820b11b44d240018002041212ec00104b90a06000828086570004195434f80020da2144c00105110bc600082f0869300042e342ef80020bba16fc00105bd00f6000803c81df00040774345800222ea1a1c0010aed0cf60008486866f00042b2432f8002249a192c00113f90c5600087f284b7000412d4313800218ca175c0010f790ba600087c485c300042f341cf8002073a013c001004d019e0008066859f000464642c780021262162c0011225075600081d483a700040e942c380020d1215ec00110c10ab60008878854f000442842a380021eaa150c00107610a7e000881481d700041d940ad81d602b214dc0010fb1090600082410f5509c600082710a4611ac220803108ce0a6c21e4271800211042358271087a007c24c843f087214940f680010ac6195a14dcb811c6a195a138c441006109961668102803f11ec00f8b80849b093456382c71541093616282c3154d090e05a859b02cd08c61ec857a8457000443e42278002323a0fec07f02cd06d626d81b518aa0a4a0b2c19902c907ee5088a89080a2a2a0fcc1f30441075e000837f03ad07661108171049d075e42883250fb1074619686a4839b000443a41c783fa00c20e1c4490161059e0b38888837f00041d64167837e00a40b381bf800221c20b3c001037e059c431888703b2218c4ac874317ce22140e381c30fb5071e4ac874317ce2e2444241c398022d3c44141bf82ce2214296868110c506961c5817a833f0e2c1428d1e82cf059c0cf81a482cf205c442816711121eb41c586ad050a38dc45583bf10a6221c19484d9017106960b388851112205c0e587ac82cf118c0b3417b8c061a720b3c885110222242368edd10fd02fe05f81a482c31764455815189ba14b41dc8dba826b00040eb402f805e00cc018411f800221ea081c0010cad03fe4b082c312ed033e1c684a9077d02d60008872813f11ac0148892813b000404f407382862e42032c13f023e061a030c00103b101362398001114a180c43c888508da118c4478677112d01262068444804b0af45984019875600061b58000802729f41258a6e8003000432a80130049000600080f90031009600c800101f200c2000c06500020d0c0678024808726b41268108804b0acc0188037054100061b580010caa010a000c065000226fc1ab8025062a0e7c032834301810096000803903c2019432a84370ad626fc234835700e60e8c15340018caa01240fd804300c218c400082ad068e1944026801900ca02741d285f3090607440a9834300ca0edc32e80b501fe040c1298b29004a2aca081ca61065e28fa012c2e9004903fe032824b00ca09245208a7105d22db435886f2813b01240fd804303c2018414f80010a2a146c026801906860b840e8805182ea24b40b3859e809b00640e38013809207ec02181e100c20a7c000835700ca148c1d385ab138208ac02481fb00860784030829f067a0134032865d062a027426584cd0b42084c02886a100250146024833d078a02d4032865d008600041ab80610b5627040078515183e146c0288523074e0c5415680ff07360e742df885681ff01940a8816704e20cdc14781cc816b0c4c032409d809207ec0218061067a0f14026800106ae)))) (q (q (ReplayFast.packedGroup 6 0x174c2a8828b03a1065e435811f039e065c1ef8812832f05ac1a08a02823721bc4d3874506de046a032c2e706320c6c41e807103e604a40328b4c832706fc63c40d581aa3a32066c0d50199061e06a81d4826b035409a40b9832e02e2053c0a70171060623680b881db03b405c40f381e602e207cc0f9017105f623a80b881ef03dc05c407580ea02e20b7c1c5017101ae03580b8818b031405c40a1814202e2052c0a5017101a603480b882d706f405c41678b7e06d20b1c33b02c501de1ce807682cb09d468b415b8b96099a0a7c009047d0526004829c825f002422d412b80020d22083c00904490406004833c81eb002411440df87fa13c206dc3fd07cd03661fe83e2818311740b340bf882a059a059c3db02cd02c62078166815b104c0b3409789d2059a04ac69104bd0246303830e81171a44080407f8012121203ec51f0a4202641ae407b8006002431788bf07b20ce412f407988de059a03bc5bf11d501c603c80b880df187c327811e809318dc081403d88ca059a017c22b0032072c015c4630171006611581cd002f180c05f4013808200bc679859500322e0c0f080090232004c45f80170256037c28b819d05b60bcc6f740178012012400640138c9e00bc004801902320b9c1088b8307fa005c009854d03a625e44c689111d361a6c4c889950d7e160a009c64f005e002400c811919e601042ca875d04222e0c00f81e1002e01bc166803d002630646f78ac9060a11cc05c813505d22792009c01703c2010400f8cf3170616543ae8019005e002408c864f00de0b34009840f09d200ac23980b909fa04d406c802319022ab201ec14f007901be5c1804987e2335a012c02515bd004e67980410b2a1d74017823100322e0c274801f03c22dac0098c75006b0b34321402f802e00bc10f863f19e617bc0f0859500821d745c184e90032007c004840f006a01241898209040e083c01e84cf07de144c2d7847304aa269405c820501b100f626382f3029205345a3803d0045012631f84e90c9e11cc09a8985017204d427e871c806b087c262863f0c9e13a422e8473026a13f407e89a503d900be0f0859500821d7400b802f0c860b342ce821e805f33cc02085950eba2e0c00c81e109d200243218515059a0fc44a081f30025006600b8041003e33cc5c185950eba006440384e903c200d40c3806f098e04fc00e8049005e07b201ac035170601c4239832e80e3005c0f080410b2a007c6798b830eba00644038035042201c40b784e91c4a103c72686650ae207b431f82c10abe1174239842702f2075407d81ab183101c60388089015901c60b78211100e078460c807101f20dd2038c009003a0be4045808f065e18fc0bc4035802e01046798b830b2a1d7400c84e9100e07845008c770306008c017c63f067d008e0f681a101f9006600c8b6b008216543ae801f03c2190c28a8051059900666798b6b180201042ca875d170613a400b801906f608440388ac90046190a012ca2101ba2942011c4e906f63004038862f081607b200cccf3180201042ca875d170635345b583fd03c2005c00486370212008c0b5802f01421c240ec808116be02e412c801904b605940038025056e036c542402f81fa024c0f6402383c233cc0848b8309d2005c5b384c7004600bc07e8091012900be5b38cef0c5e0bc4181847313ca02e2011ccf3170613a400b8cef16ce078408480410b2a1d746a68b6b00120284384808f16be0bc41818919043e38041758a86802f005c011807f1705008e00b8035004601fc2fe4023802e00d40118c0100fe0f8a011c01700fe005c652853b0cce1274040823c802f00d40048d99004600bc1f483e30ad616440988077026207bc00b826080ef01f46c381df00ee04d4126800680ef313c2a48537072e2d7c097402f9b3200d4004802f0ac1012631f82c0805f14ec01186911b3200d4004807d00d60f942fe854305f215ac5af80f5000e0b8c57282cb0499008e6cc8035058e008c1f285fd194a0f64627847b0a7618bc11d815b138e0f3c0ef402b85fe0bf2011cd99006a002403e85608027041c40340098162025c01180970062004c2ca8009005e141c0ee4013812e07b401580490025008e32782408027025c01880090166085c32e802f03fe0b1c0c8802303da1a44058802b0c9e0904283806d0c26004c31f83a503ce0b0403b83b519020a02009c07b002502ce04b80310b26072404bc097011a00240588530812f002401780b1005607bc2da809702fa2d1c31f82170181025e0158515058e100432140098386002404b819301623a3c059844108ce06940b34097801202c44df40098056008c01881ed081a158c321864f0b260604004809703fe0b1c2924181806200ac0f685630c860e9420680b1138208bc2bc82410a0e1d6c0c0828903aa066458b40fb83520852058c473048600c423680b102ce2e0c02680fb032107260e481ec81f7101407d811c848703e4058c11702be11b43af80b0842b06ac0d6828c83cf0b441fa41c98056158c321419184ae09241ca411d872207240f3404d809a09241298b32805700ac04d80310056026c29b86410a7614f467982430492094c0c8821502ce11cc748811d06562b72121c2530492085c0c8407b81363a4408e834302bd00ae015853d00f63a3a015c53b0a7a00c4679802b009b) (q (ReplayFast.packedGroup 6 0x21627083190109010e0f780150b26174c34889ad059a005412384b50966002c34881ed0406001c041800903da12cc25a82030876028c2ae80df097612e40f781f508b2010c18c82df060e0c44640819b0541010e26884b9096e12d425980630086021619d80539afe185c3918bd500a624c404082f5112e216c27d881e81030ab443b80850455014e032838f06c232bc11540438012018c0f781f500fe05b40c3821f126206b407d8207071e129c15a8b3a802b00540218007048e002c34884eb09260bbc27381ef00c604d403f821700a501fe57182b51549014e275800900c618fc0f781f5003e34a4032820f06be082c3314043802a13ac12381ef001614f43978e9900ca001c0c081ed088212840f880d5003d005600a807f1d6d005629e800b001200540f680a30882126c0218691021214f40aa800703de179423d80090422082c10382df0c1e01640398359069e04544f4404380a6005400486910a7a07b4051844109360424036863f0086022a029c53d002a1a440f680090146110424d810900a624b413b40158a7a018c00a849b00ff11040f640638012029c0f64015801614f40aa8abd0cc201940038247002a007e235813500c6285a00ac00903da029c0f880d48017002c12340118a7a146400f84448017004400a810f0e420d4c0f7852300162dec0f684410101004600a80110c5e18b40ad4011802a11ac03f84410872034c043822d07c205e42a68181030e07b404b8d9d0e420b8400880d50049025e2a6834d051e09bc04e8950810f00542c88d3a80ff002c00a846b0a7a00243488181012e120423d8519199e021c5bd879b00fe0d344b3839317fe081c10e813501de02744c340978302001c00a846b01022dec018820312ce15340c380fe8103173429e80090d2217ac24d830d1752042c169812d02ca0afc0068d28801700542e6846b096612d431f80810bf213ac08680110016043c1018181026a035404b410d802a173404084b7096a12cc29e86910e4236540868cd70695043600a8d950e42173404085f9091e18fc29e80090d2214841a984450726081c331808b9a52083a040c0150c7e12d4259859303de020408783530e4102061018030802b14f434882510e5e0aa41528081002a00d425b8cd68103091c29e808117da001c34882510e5e0aa4086800b054a021c0328c4f0012005404580db19b2029c1b081cd0c9a08aa00ac015001207dc61d862d0e5e08dc0f7406380c60d8414d4155981a186c0ef415399ea0a8a0a3c34103fa07e2097c0a5038d04662868ce481bb05cc09a4055804a060405c803102be272c0fb81f5136100960a980310196009406e8add159625fc4c0815f03ea07dc0f980fd03da024c04b821f15b609ec56b811901821bc406686370c7201545d58ae1044637d208cc97f130218844d8843f087211640d8826e812f00c40af81f503ee00940658153012e091427580db1396037606e826d1485025e018815f03e607dc2ae80fd03da032c10f8663037209940818007096a12cc08c8097028e037c12380c108aa04ba0a3c53b0c861794107800d0b5a06c415040978062057c0f981f70aba032c10f811901fa07b433181b904ca040c25d84b9096a0c5c04b80df0a76190c2f2820f001a16b411940978182025c5bd864317b609ba097c26f179a06c4032852706c20ab4088cebb0455032e07e8053006208440a981b903da057c04981f703ea007406680cb08b203046c68147032a26c44e58b9d025e04420a9c03103da2864505824903ea07cc0038153004a09b450a415381fa024c0dc821100a61c7406680cb055e08d45ce8a1a825f1c7407e803103e6037410f80530342001c08582af1491049e0cf8892819f02342e240c391a62474139827f019d01960cb886b00ca20f4061886f0c060af41938127033e33240c940658186065c43584df00ca047c5b786f517aa0af4761886e80cb030c15e832d032e0194427833310d6137c0a9800903e600c40aa8bf10dee1be45b186ef02ae21a410c82970d1204bc46d886e82af00240f9803103de02342f7853b01ad055600481f30062049c0cb886b018614ac294886510d2055c05385ef1d6e0f440aa4127832e21ac06180b90182219c093886e832f21bc01482bc8187030c43741618fee01da061c7d7018621ac0cb82e908d6117c03788650602219a061c7d710de030c0808197057a067c18c832903f220f2061c86f018621a40cb82bd05d2067c4558329023e300441e40c3832e0af40ce8b4f0dee1be45b186ef10de380c0b0883d023e0cd400480c310ce07f40f98459030a21920cec54f109e019415e419782fa0af4032884f032e0cd4038810103f1065e15e817d00ca213c19d883d02fa0af4032884f00e221ac0ce8869030221940d2816b032e204a0d2c1450312371c122419d833a0604432419d80e205f415e8065109e13ac686816b102621ac0cbc0d1032700ac433411b89d60424712406590d60194356886e80cb21ac032811b023d0196435806510d2064c3eb813d10dd064e435819700ca21a44358b4f0df21bbc26987ed02d60b9c0c9419783b6204a0c9cc4f032501960cb819d0fae0404275806505ce21ac0ed881302d621ac1c7886f032602ac2e98c4e833b21ac09c886e832f0404435811f039e065c3eb87f9034e1bd408986a9035e) (ReplayFast.packedGroup 6 0x2bc2978c130bbe1c8c001870716ed008600c816b0fc60cb42728011114a151430181030716008c42d813b004a001c025889d08f20f24377867b0d5612c45a989430e0a0fb46b08403004100961c5832d120e011c39f80910dde1bfa011c001002200f40b587e300721534447803f00820094062800700ca19e40bc889c8033008c14f801905590046039802b017205f40088007006a00041b080b5039a234c1564035800e0d840e685bf0455008e0b782ac802307cc01a40038e461cb45ea8be71cde2fc4452400188d6040c23584590006004400081f30046110c051818101ae17bc142807c8007193c01180110002028c0f9844301ae17bc2e98691013602a40c08459048e000c1998c2d0436081c00e8be301a9000e03e80af1afe000c6c886f90e021bbc33686151c16039c202823910b101f61a282ad10ee073464d822a80cb01f4032408591be019203dc07b00c9020e13e80648103310c032405f80be019203fcb5f00c901ce1a3810080db0d1c19b406781ea0192006c00d00c9018e1b3806480b70d1c1be4059868e0ba202bc0f100c9014e0a4806480a30834032404f8d260192026ccb900c9012e70e8064808b0a440324043924a0192020c4d900c900fe6198064807b18bc032403983320192019c29500c900961d48064804711640118039030209bc1478031004a2a0c54782131501008e22c80390022009c0c082470a2200c40f68025004600cc6ef81b30296035201cc0110062019c0f98000802300440e18039008200f40218246802300fc01e8181048e09c40088043823a01342028190807f07b40048181023e0a0c0c6837101120e1c22c8344807b06041418009023e00f40f680e908b20e1c1b88344807b060401e845308b2008c070403d83de114c018402d80120dc408f4027804e00b201dcbcd00c900b605c8013005a009c01ac0f9006100b60098553002600b401d8030805b00f401f8035005a004c01389b10b220984145824f01b211ec0f283d1005600c404d8ac901ee087410082fb173a0b6402184eb0aea340c63b80730039010e021885b103e0bdc45240438086368c37b86d7008a076c05d87d4808b206440d852b0861010e156829f01760a6a01ec01303dd00d601e8035007f004c01380a1006100f601f843f092a036201ac027007e010c4d8856b006a00b4009802b00622b2407b8221043a00f416282fb1bcd00f600982210632087401f89b10ade09f40f780310136056406c849108f6034c5af811f07a2057401e805900ae133c2ff84e1064a2dbc72386f70dae18e454684331325010e0098552804f004c2a98026806b00fc0098035088226c43c981ee807b048c15c4035802600c2016c17d08d6004c013c03103de00ec06740238126012c06640138b2a0104009802300f2004a011c46b1361007e00c829e802707cc08180010025006622f8018802b006414f4011811a0632007cdd50d01002e04c81ec8007229444b816110b50006003800b0a7a0024007846b0302154c00f80011d7e0042000c01f0016003c004858d002a000c31f8553006211640c0824708d60004348802303e204d455e80d50406088410e82c50255008e2498483001200c4051858d0a7a11ac214831d021201b4110821d128e0374082820b00b2199416b8227059e133c016809d13e9007e005800f0012163400a80030c7e00c421d846b08b2060412380070ba6014c00f833b0566088404181710562080a00fc0070262004200ac0071b4207a2008c1351545003e0c08003001e085c000800904aa14f400f8445083a1484289842103ea164c00580150c9e004412340158d2201b400e8c89024226b42fc804f0b9205a2008c00701aa0bbc09a81f100fd003e123853d0002002412a801f088a10743278007001e107c29085130842004400185930ba6002c3488025030e0504011802700a205d400a402784aa00940c381f503760de42708c891d7e007401384b702fe016c2dc82df050a020200ac20f012a04cc00a40279c4a0b7c6bf8e890101008e29080271b062e7a007c00f0abe009200fc00903ea000412a80110006164c003800b0d2210e400f803501b6123c235800903ea095400885d30046085c01e813505de01fa01ec009042e084c0fa8255002201b401e816305be01fa01ec53d030e153407d8d50804713840078e2500460b7c0c3893100ca00f46bf8616807b1cb45f3829306c20ab201ac03d015a02cc05880bf001e008c0c3854d0282098c26740239a12060c09f8022803f000c0698246802b172439b84ce800711ac0018246801f04d401240038302001c61d85150a36313c3978001001614f4004800315720f3c2a980448007046439786910002002c29e800904aa26e40fb8cd9006a036c00a800f00062fb424e8663026a0354065400385d2001c0f5800305be06fc0bb82ba802b14f40008c3b0a2a146c627872f079d000600a80010e5e0194003846b06c20ab443b822b0a523aea000c46b03de091c2c98015001207d406d81ed08761a444d682cd0bf21724176804300c6002c0038001026204d4177807f042e116400f80650cc20d7c498851717560a3c0fd4001800e1a440f78593002a26b416685f90b920bb40218063001207d42e98247001614f421d831d08b2021402988c706220d7c39b8001099d014e27082df00a5))) (q (ReplayFast.packedGroup 6 0x14452838b111e000c00880c1112e16fc4a584ab001500460028003001a22941c582850c061384008889d00262564649811f009614ec003807f0652387a009c7450d8e00b4009800d000a22941c58003050a0efc1cc832910b6001c600812900da017a009c00d000a22941c58003050a0052008c00d000a22941c58003050a004c3a280110d8e005673e87e2802700040068005114a223c1c5801b023e00241e9852f0f0e1e0c4ac8ec11cde140431386250b7a004c71886d50dce2e4c36c4013801217742ef8b8d0d7a0dda008c001001a0014452888f0716006c08f80090e7a1cfc5b186ef1c621224701800f8ba6044c2648006800b193c014811f001e208c2af8004801f000c22f8029113602f404f828500f233ec370866d1376039407187e700ba026c0e08054801b00040068319065a0ca40038011001e224c3f38ac30dee2d8c01681f3028e06144508c010252047c1b2805e801f0004008800d0652001c18c8003071622ac08f800903e600c40f7808d0b8a00dc639800f00bd0046000800d0652001c191831903ae215442f8ac30dee2d8c01681f3028e061442c8c010252047c17288ab0ba60542006c00d0e5a2f9c5618014801b0034001854f0022005c00a8ac30e021b1c01680130032067c2e980031c86208c01d8135003a22847568e9d000e14ec2ed811e803b17642ef811f0082001a00cc003002a2b0c38086c700b2302a008c00d0022005e00a8ac30e021b1c00b8003031e217a00bc19f00050056000812700050046001819f0002174c001854f11262b0c14287010d8e390c1df882300b6153401c803b026a004400385db0bbe047c4508119007a05e2008c3350101003600084dd0006153c6908617112617fc2558d7f15861c04363800d000e0a1472183bf1046016c01d8085066a04d2006c003001a047c14280010006224c56187010d8e1bdc5b186f50db61e3c2a783bf06c20de42c4814d009a00ec05b8135190a226c03d88a11c620302006c54f0091000e001800d02fa2292006c0030c0600040068029111e02e433b802b112d002e5c28e6e80070004001802b1116224c006838b02ce02e2001c02b00160044295800d1036226c00180b71a6e33aa001c001000600341c6852b0e2602e46c88b0511ce1bd442b8d370d1a2c0c0d182790412081c4bf854715ae2b3c39b830b0612013c26781b70b15002e01580b90022226c005852b01da005400080110016226c0768d910dea2f54006838b0ef2000c42b8019189202640478083022e0292005c0110a56000c00b80c51136002c75d803a801700040088017018a226c006838b0016215c05c80198c121ddc3bd854d0a56136c6c882ab1af6356c2aa86f70df2140430e86250072047c36b86ef02f2002444a83d312862e4c2174017802214ac006800301fa00ac02e889b002e215c113813702821f7c1908c70802f14ac00acebb007d00460068003002a004405b8017037203f405c805d1b221be433d801d003201d4035817b026e2ed200ec01d0019005e0068017003b3b740104017883214ac04d8003001a005400880b70172364437b86d70d2210c41f586f50db6112c37c867b01ee006400e803b0086005c09b8321176a1014338401d800600342e18363014a028416c8331003a0b3c10383bb00c1005600a80b70023004405c40158832111c295800d000602e426d8d9107d61bd437b86f90db62f5436b86ef0896007c2188435078e0f4c00a80f7004a008c0a0804306ca047c4ac88a1180200d2012c0d10019008e0008691001a000c3a98823103a053c63b84eb014a028400e81430312060c18c8129000e0dbc30186190bae348200fc0030136005603880fc801b000400680b5054e05f4156802b039a24041154011863e2472006c003001a00ec115801102fa0ab2008c001016a14ac75d400d853e007c01782ac800702e40018d910dea2f540158011001a08ac153807703990046008800d005603cc01f8014801b000c008802302d6027401288ab023e002401e803301d6011c022812f00c601a41a081f3089e09a41058053001a041a023c03300060094011816b013a22ac08f87110022001c7038e030156174c03f853b0ff62162019c00100060094011816b013a22ac08f8011007a1c4401980070652380c02380ab0dda2232019c023000600940b5809d1156047c348800900220114019812f00ce16a2023c02302d6027401280031156047c008803d065239a405585d3005630bc40e80d111290096000802302d6000c26e801100421e3c44d8893104614ac0ed8bf110be1bdc5b1807106760b0c004807b1142015c00385df0916371c11c8113048a0f440a940238002008c4498023000600940eb80b91b221bd436d804701861f9a023c0230056226a011c003004a075c05c860300462da42e980470716000c00888ab023e01fc29d802b112a1f7c09e8856808f364437a86db19fa00642578016804b0044001854f03a603cc01f402380021f7409c88548043000441180d11125006676e87e6802f16fc42f400382fa0064010881f0006216c452838506461a54484826b04da1c7c0c58e6e8007040c01081d30022000c19a8033008a0514004829909e6049402880f903d9000e000802103a6207c3c2888f00320044003832907120dbc08f88a50c06005c44b807b113a) (q (ReplayFast.packedGroup 3 0x8ac001834507fe002c156400780020014115845f0c0600240018007026a030405a82ad1b221bd45ea867f186200ec14f400988be000c0038005053603041568c69054d001e00080c1000a02d422f82ad1b221be437786f716c61bd45ea84db045600341538bf7023e0024013800710ee09742c7800f192d001e2758c011d6e265c003400d80020014001822b08be0ab405a867f053e03040088d910e0219b437a8bd503c600fc00680b70192031c08f89d511a221dc072805d023500460008005016a117c156852b02210036000800508be0ab46c886f716c6078c03d804104ba001a005c06f0c063302002c001001a) (ReplayFast.packedGroup 0 0x1000a02d400381cd0832))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22948 : (runProg 6 (evenMask 217) (s22948,get4 s22948 0) p22948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h64 h78 h84 h87 h88 h104 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u104 Z2874 104) 120) 128)
  have u118 := (R u128 (R u120 (R u104 Z2880 104) 120) 128)
  have u116 := (R u128 (R u120 (R u104 Z2883 104) 120) 128)
  have good : Claims4 f s22948 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5006,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z936,(R (R Z6676 u116 116) u118 118),Z936,Z936⟩,Z1841,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z189,(R (R Z5158 u14 14) u78 78),Z189,Z189⟩,⟨(R u23 Z1203 23),(R Z7054 u16 16),(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u109 (R u107 Z2141 107) 109),Z3460⟩,⟨⟨(R u1 Z411 1),(R Z5746 u127 127),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1391,Z7434,Z1391,Z1391⟩,(R u45 Z2309 45),Z3764⟩,⟨⟨Z612,(R (R Z6248 u16 16) u88 88),Z612,Z612⟩,Z1576,(R u113 Z2521 113),(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5071 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R Z6776 u16 16) u119 119),(R (R (R u84 Z1041 84) u88 88) u116 116),(R (R (R u84 Z1041 84) u88 88) u116 116)⟩,(R u109 Z1925 109),(R u45 Z3113 45)⟩,⟨⟨Z276,(R (R (R Z5182 u14 14) u78 78) u127 127),Z276,Z276⟩,⟨Z1293,(R Z7173 u16 16),Z1293,Z1293⟩,Z2206,Z3547⟩,⟨⟨Z489,Z6032,Z489,Z489⟩,⟨Z1419,(R (R Z7623 u116 116) u118 118),Z1419,Z1419⟩,(R u109 Z2326 109),Z3854⟩,⟨⟨(R Z746 u16 16),Z6306,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u23 Z1592 23),(R (R Z2626 u116 116) u119 119),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5118 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1103 30),(R Z6913 u118 118),(R u30 Z1103 30),(R u30 Z1103 30)⟩,(R u104 Z1982 104),(R u128 Z3196 128)⟩,⟨⟨Z328,(R Z5306 u127 127),Z328,Z328⟩,⟨Z1323,(R Z7296 u16 16),Z1323,Z1323⟩,(R u107 Z2234 107),Z3614⟩,⟨⟨(R u107 Z545 107),Z6112,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u84 Z1453 84),(R u45 (R u43 Z2383 43) 45),Z3884⟩,⟨⟨Z810,Z6406,Z810,Z810⟩,(R u128 Z1661 128),(R Z2808 u56 56),(R Z4783 u127 127)⟩⟩,⟨⟨⟨Z152,(R (R Z5138 u14 14) u78 78),Z152,Z152⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R Z6971 u88 88),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,(R u104 Z2084 104),Z3339⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5611,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1356 u94 94),(R (R Z7341 u16 16) u88 88),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u60 (R u43 Z2250 43) 60),Z3688⟩,⟨⟨Z589,(R Z6172 u16 16),Z589,Z589⟩,(R u30 Z1520 30),(R u49 Z2491 49),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6484 u88 88) u119 119),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1775,Z2965,(R (R Z4915 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5042,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z971 84),(R Z6702 u119 119),(R u84 Z971 84),(R u84 Z971 84)⟩,(R Z1859 u40 40),(R u43 Z3018 43)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5164 u14 14) u78 78) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z7061 u16 16),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,Z2177,Z3467⟩,⟨⟨(R u65 Z437 65),Z5855,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R Z7479 u116 116) u118 118),Z1403,Z1403⟩,(R u109 Z2313 109),Z3793⟩,⟨⟨Z616,(R Z6264 u16 16),Z616,Z616⟩,(R u23 Z1580 23),(R u49 Z2526 49),(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5091 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R Z6806 u88 88),Z1076,Z1076⟩,Z1943,(R u45 Z3121 45)⟩,⟨⟨Z292,Z5210,Z292,Z292⟩,⟨Z1305,Z7191,Z1305,Z1305⟩,(R u43 Z2221 43),Z3572⟩,⟨⟨Z501,Z6046,Z501,Z501⟩,⟨(R u60 Z1426 60),(R (R Z7639 u88 88) u118 118),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2330 45),Z3861⟩,⟨⟨Z751,(R Z6334 u118 118),Z751,Z751⟩,Z1610,(R u49 Z2682 49),(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5122 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u30 Z1109 30),(R Z6921 u16 16),(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2015,(R Z3235 u64 64)⟩,⟨⟨Z344,(R Z5453 u127 127),Z344,Z344⟩,⟨Z1335,(R Z7307 u16 16),Z1335,Z1335⟩,(R u107 Z2238 107),Z3620⟩,⟨⟨(R u107 Z554 107),Z6120,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u30 Z1467 30),(R u109 (R u107 Z2409 107) 109),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z820,(R Z6430 u116 116),Z820,Z820⟩,(R u49 (R u1 Z1694 1) 49),(R u113 Z2921 113),Z4881⟩⟩,⟨⟨⟨Z172,(R (R Z5142 u14 14) u78 78),Z172,Z172⟩,⟨(R u23 Z1152 23),(R (R Z6977 u88 88) u116 116),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u104 Z2088 104),Z3392⟩,⟨⟨Z380,Z5641,Z380,Z380⟩,⟨Z1361,(R Z7355 u16 16),Z1361,Z1361⟩,(R u107 Z2270 107),Z3715⟩,⟨⟨Z593,(R Z6186 u88 88),Z593,Z593⟩,(R u30 Z1526 30),(R u113 Z2507 113),(R (R Z4145 u14 14) u78 78)⟩,⟨⟨Z883,Z6540,Z883,Z883⟩,Z1782,Z2982,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5061 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1017 84),(R Z6732 u16 16),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u104 Z1870 104),(R u60 Z3061 60)⟩,⟨⟨(R u65 Z231 65),(R (R Z5170 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1276,(R Z7066 u16 16),Z1276,Z1276⟩,Z2196,Z3493⟩,⟨⟨Z455,(R Z5968 u16 16),Z455,Z455⟩,⟨Z1409,(R Z7570 u88 88),Z1409,Z1409⟩,(R u109 Z2317 109),Z3810⟩,⟨⟨(R u45 Z633 45),(R (R Z6280 u16 16) u118 118),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1584,(R u113 Z2556 113),(R (R (R Z4188 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5095 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1090 u87 87),(R Z6859 u118 118),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R Z1965 u40 40),(R u109 Z3150 109)⟩,⟨⟨(R Z297 u78 78),Z5247,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1309,(R Z7228 u88 88),Z1309,Z1309⟩,(R u43 Z2225 43),Z3581⟩,⟨⟨(R Z508 u78 78),(R Z6056 u88 88),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1440,(R Z7665 u88 88),Z1440,Z1440⟩,(R u45 Z2335 45),Z3866⟩,⟨⟨Z764,Z6350,Z764,Z764⟩,(R (R Z1622 u87 87) u127 127),Z2742,(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5128 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1113 30),(R (R Z6929 u16 16) u119 119),(R u30 Z1113 30),(R u30 Z1113 30)⟩,(R Z2021 u40 40),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R Z351 u87 87),Z5592,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1342,(R (R Z7328 u16 16) u118 118),Z1342,Z1342⟩,Z2242,Z3649⟩,⟨⟨Z559,Z6140,Z559,Z559⟩,Z1507,(R (R Z2456 u40 40) u64 64),(R Z4120 u127 127)⟩,⟨⟨(R Z825 u78 78),(R Z6452 u88 88),(R Z825 u78 78),(R Z825 u78 78)⟩,Z1731,Z2942,(R (R Z4906 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5148 u14 14) u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u23 Z1157 23),(R Z6988 u118 118),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u104 Z2093 104),Z3417⟩,⟨⟨(R u104 Z386 104),(R Z5662 u127 127),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1383,(R (R Z7374 u16 16) u119 119),Z1383,Z1383⟩,(R Z2294 u124 124),Z3735⟩,⟨⟨Z602,(R Z6222 u119 119),Z602,Z602⟩,(R u30 Z1534 30),(R u113 Z2511 113),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z908,Z6562,Z908,Z908⟩,(R u107 Z1818 107),Z2992,Z4985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5065 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z6767 u16 16) u88 88),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,(R u45 Z1892 45),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z239 65),(R (R Z5176 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1284,(R (R Z7114 u88 88) u118 118),Z1284,Z1284⟩,Z2202,Z3505⟩,⟨⟨(R Z480 u14 14),Z6000,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1413,(R Z7576 u88 88),Z1413,Z1413⟩,(R u109 Z2322 109),Z3818⟩,⟨⟨(R u109 Z660 109),Z6298,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1588,(R u49 Z2578 49),(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5101 u14 14) u78 78) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R Z6889 u88 88),Z1095,Z1095⟩,(R u104 Z1970 104),(R u30 Z3176 30)⟩,⟨⟨(R u23 Z308 23),(R Z5267 u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1317,Z7246,Z1317,Z1317⟩,(R u107 Z2229 107),Z3602⟩,⟨⟨(R u43 Z519 43),(R Z6086 u118 118),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1445,(R (R Z7683 u88 88) u118 118),Z1445,Z1445⟩,(R u109 Z2360 109),Z3880⟩,⟨⟨Z775,(R Z6390 u119 119),Z775,Z775⟩,(R u30 Z1626 30),(R Z2756 u56 56),(R (R (R Z4767 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5132 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R Z6947 u88 88),(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,(R u120 (R u104 Z2078 104) 120),Z3317⟩,⟨⟨Z356,Z5603,Z356,Z356⟩,⟨Z1349,(R (R Z7336 u16 16) u88 88),Z1349,Z1349⟩,(R u43 Z2246 43),Z3675⟩,⟨⟨Z579,(R Z6156 u118 118),Z579,Z579⟩,(R Z1514 u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6464 u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1756,(R u60 Z2958 60),(R (R Z4911 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5152 u14 14) u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u23 Z1164 23),(R (R Z7027 u116 116) u118 118),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3433⟩,⟨⟨(R u104 Z394 104),(R Z5707 u127 127),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1387,(R Z7424 u88 88),Z1387,Z1387⟩,(R u45 Z2301 45),Z3760⟩,⟨⟨Z606,(R Z6240 u16 16),Z606,Z606⟩,Z1572,(R u113 Z2515 113),(R (R Z4162 u14 14) u78 78)⟩,⟨⟨(R u84 Z923 84),(R Z6618 u119 119),(R u84 Z923 84),(R u84 Z923 84)⟩,(R u107 Z1830 107),(R Z2996 u124 124),Z4992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5007,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u23 Z954 23),(R Z6682 u116 116),(R u23 Z954 23),(R u23 Z954 23)⟩,Z1847,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z194,(R (R Z5159 u14 14) u78 78),Z194,Z194⟩,⟨(R u23 Z1204 23),(R (R Z7056 u16 16) u88 88),(R u23 Z1204 23),(R u23 Z1204 23)⟩,Z2155,Z3463⟩,⟨⟨(R u1 Z414 1),Z5762,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,Z7442,Z1392,Z1392⟩,(R u45 Z2310 45),Z3765⟩,⟨⟨Z613,(R Z6252 u16 16),Z613,Z613⟩,(R u23 Z1577 23),(R u49 Z2523 49),(R (R Z4169 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5072 u14 14) u78 78) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z6777 u16 16),Z1042,Z1042⟩,(R u109 Z1930 109),(R u45 Z3115 45)⟩,⟨⟨Z283,(R (R Z5185 u14 14) u78 78),Z283,Z283⟩,⟨Z1299,(R Z7177 u16 16),Z1299,Z1299⟩,(R u43 Z2212 43),Z3553⟩,⟨⟨Z495,Z6034,Z495,Z495⟩,⟨(R u60 Z1420 60),(R Z7628 u118 118),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2327 109),Z3858⟩,⟨⟨(R Z747 u16 16),Z6310,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1599,(R u60 Z2636 60),(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5119 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1104 30),(R Z6918 u16 16),(R u30 Z1104 30),(R u30 Z1104 30)⟩,(R u104 Z1984 104),(R (R Z3209 u94 94) u118 118)⟩,⟨⟨Z331,Z5434,Z331,Z331⟩,⟨(R u30 Z1324 30),(R Z7297 u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u107 Z2235 107),Z3616⟩,⟨⟨(R u107 Z547 107),Z6114,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u84 Z1456 84),(R u45 (R u43 Z2393 43) 45),Z3885⟩,⟨⟨Z811,Z6410,Z811,Z811⟩,(R u128 Z1670 128),(R u49 Z2902 49),(R Z4848 u127 127)⟩⟩,⟨⟨⟨Z159,(R (R Z5139 u14 14) u78 78),Z159,Z159⟩,⟨(R u23 Z1149 23),(R Z6972 u88 88),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u120 (R u104 Z2085 104) 120),Z3357⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5615,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1358 u94 94),(R Z7343 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u43 Z2251 43),Z3707⟩,⟨⟨(R Z590 u16 16),Z6174,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u30 Z1521 30),(R u49 Z2496 49),(R (R Z4141 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6486 u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1779,Z2971,(R (R Z4916 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5046 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z972 84),(R Z6715 u16 16),(R u84 Z972 84),(R u84 Z972 84)⟩,(R Z1862 u40 40),(R u107 Z3041 107)⟩,⟨⟨(R u65 Z225 65),(R (R Z5165 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,(R (R Z7063 u16 16) u116 116),Z1254,Z1254⟩,Z2178,Z3488⟩,⟨⟨(R u65 Z440 65),(R Z5862 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z7508 u88 88) u118 118),Z1404,Z1404⟩,(R u109 Z2314 109),Z3794⟩,⟨⟨Z617,(R Z6266 u16 16),Z617,Z617⟩,(R u23 Z1581 23),(R u49 Z2528 49),(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5092 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z6814 u118 118),Z1077,Z1077⟩,Z1949,(R u109 Z3137 109)⟩,⟨⟨(R Z294 u78 78),Z5211,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1306,Z7192,Z1306,Z1306⟩,(R u43 Z2222 43),Z3575⟩,⟨⟨Z505,Z6048,Z505,Z505⟩,⟨(R u60 Z1429 60),(R (R Z7648 u88 88) u118 118),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2331 45),Z3862⟩,⟨⟨Z752,(R Z6336 u118 118),Z752,Z752⟩,(R Z1619 u87 87),(R u113 Z2725 113),(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5125 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u30 Z1110 30),(R Z6922 u16 16),(R u30 Z1110 30),(R u30 Z1110 30)⟩,(R Z2017 u40 40),(R Z3236 u64 64)⟩,⟨⟨(R Z347 u87 87),(R Z5463 u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1336,(R (R Z7308 u16 16) u88 88),Z1336,Z1336⟩,(R u107 Z2239 107),Z3633⟩,⟨⟨(R u107 Z556 107),(R Z6124 u88 88),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u30 Z1471 30),(R u109 (R u107 Z2419 107) 109),Z4005⟩,⟨⟨Z821,(R Z6434 u118 118),Z821,Z821⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2924 113),Z4887⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5143 u14 14) u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u23 Z1154 23),(R (R Z6978 u88 88) u118 118),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u120 (R u104 Z2089 104) 120),Z3395⟩,⟨⟨Z381,(R Z5642 u127 127),Z381,Z381⟩,⟨Z1362,(R (R Z7357 u16 16) u116 116),Z1362,Z1362⟩,(R u107 Z2272 107),Z3716⟩,⟨⟨Z594,Z6190,Z594,Z594⟩,(R u30 Z1528 30),(R u113 Z2508 113),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨(R Z904 u20 20),(R Z6554 u118 118),(R Z904 u20 20),(R Z904 u20 20)⟩,(R u43 Z1789 43),Z2989,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5062 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),(R Z6764 u16 16),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u104 Z1874 104),(R u60 Z3067 60)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5171 u14 14) u78 78) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1279,(R Z7091 u118 118),Z1279,Z1279⟩,Z2197,Z3495⟩,⟨⟨Z459,Z5976,Z459,Z459⟩,⟨Z1410,(R Z7571 u88 88),Z1410,Z1410⟩,(R u109 Z2319 109),Z3811⟩,⟨⟨(R u45 Z634 45),(R (R Z6282 u16 16) u119 119),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1585,(R u113 Z2557 113),Z4216⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5096 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u87 87),(R Z6860 u119 119),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R Z1966 u40 40),(R u109 Z3151 109)⟩,⟨⟨(R Z298 u78 78),Z5248,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1312 30),(R (R Z7234 u88 88) u118 118),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2226 107),Z3582⟩,⟨⟨(R Z510 u78 78),Z6062,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u84 Z1441 84),(R (R Z7669 u88 88) u118 118),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u45 Z2337 45),Z3868⟩,⟨⟨Z772,Z6352,Z772,Z772⟩,(R (R Z1623 u87 87) u127 127),Z2751,(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5129 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1115 30),Z6933,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z2022,(R u128 Z3306 128)⟩,⟨⟨(R Z352 u87 87),Z5596,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1343,(R (R Z7329 u16 16) u119 119),Z1343,Z1343⟩,(R u43 Z2243 43),Z3654⟩,⟨⟨Z565,Z6142,Z565,Z565⟩,Z1509,(R (R Z2457 u16 16) u40 40),(R (R Z4121 u14 14) u78 78)⟩,⟨⟨(R Z826 u78 78),(R Z6454 u88 88),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1742,Z2946,(R (R Z4908 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z5149 u14 14) u78 78),Z178,Z178⟩,⟨(R u23 Z1158 23),(R Z6997 u118 118),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u120 (R u104 Z2094 104) 120),Z3418⟩,⟨⟨(R u104 Z388 104),Z5664,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1384,(R Z7411 u88 88),Z1384,Z1384⟩,(R u45 Z2298 45),Z3756⟩,⟨⟨Z603,Z6226,Z603,Z603⟩,(R u30 Z1537 30),(R u113 Z2512 113),(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u84 Z920 84),Z6602,(R u84 Z920 84),(R u84 Z920 84)⟩,(R u107 Z1819 107),(R Z2993 u124 124),Z4986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5066 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u116 116),(R Z6768 u16 16),(R (R (R u84 Z1037 84) u88 88) u116 116),(R (R (R u84 Z1037 84) u88 88) u116 116)⟩,(R u45 Z1898 45),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z247,(R (R (R Z5177 u14 14) u78 78) u127 127),Z247,Z247⟩,⟨Z1286,(R Z7116 u88 88),Z1286,Z1286⟩,Z2203,Z3506⟩,⟨⟨Z483,(R Z6018 u119 119),Z483,Z483⟩,⟨Z1414,(R Z7593 u118 118),Z1414,Z1414⟩,(R u109 Z2323 109),Z3823⟩,⟨⟨(R u109 Z663 109),Z6300,(R u109 Z663 109),(R u109 Z663 109)⟩,(R u23 Z1589 23),(R u49 Z2579 49),(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5115 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1097 30),(R Z6897 u118 118),(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R u104 Z1973 104),(R u30 Z3178 30)⟩,⟨⟨Z309,Z5270,Z309,Z309⟩,⟨(R u30 Z1318 30),Z7249,(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u107 Z2230 107),Z3603⟩,⟨⟨(R u43 Z522 43),Z6094,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u84 Z1447 84),Z7689,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2361 109),Z3881⟩,⟨⟨Z776,(R Z6392 u119 119),Z776,Z776⟩,(R u30 Z1627 30),(R Z2757 u56 56),Z4772⟩⟩,⟨⟨⟨Z139,(R (R Z5133 u14 14) u78 78),Z139,Z139⟩,⟨(R (R Z1144 u88 88) u118 118),(R Z6956 u119 119),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,(R u104 Z2079 104),Z3323⟩,⟨⟨Z359,(R Z5607 u127 127),Z359,Z359⟩,⟨Z1353,(R (R (R Z7338 u16 16) u88 88) u116 116),Z1353,Z1353⟩,(R u43 Z2247 43),Z3680⟩,⟨⟨(R Z586 u16 16),(R Z6158 u119 119),(R Z586 u16 16),(R Z586 u16 16)⟩,(R Z1515 u94 94),(R u128 Z2473 128),(R (R Z4137 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6466 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1768,(R u60 Z2959 60),(R (R Z4912 u14 14) u78 78)⟩⟩,⟨⟨⟨Z185,(R (R Z5155 u14 14) u78 78),Z185,Z185⟩,⟨(R u23 Z1166 23),(R (R Z7031 u118 118) u119 119),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u109 (R u107 Z2129 107) 109),Z3434⟩,⟨⟨(R u104 Z397 104),Z5712,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1388,(R Z7427 u88 88),Z1388,Z1388⟩,(R u45 Z2306 45),Z3761⟩,⟨⟨Z608,(R Z6242 u16 16),Z608,Z608⟩,Z1573,(R u113 Z2516 113),(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R u84 Z924 84),(R Z6620 u119 119),(R u84 Z924 84),(R u84 Z924 84)⟩,Z1833,Z2997,Z4996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5015,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z960 u20 20),(R (R Z6690 u118 118) u119 119),(R Z960 u20 20),(R Z960 u20 20)⟩,Z1853,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u1 Z195 1),(R (R Z5160 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1209 23),(R Z7057 u16 16),(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2175,Z3464⟩,⟨⟨(R u1 Z420 1),Z5777,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1393,Z7451,Z1393,Z1393⟩,(R u45 Z2311 45),Z3773⟩,⟨⟨Z614,(R Z6256 u16 16),Z614,Z614⟩,Z1578,(R u49 Z2524 49),(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5089 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1044 23),(R Z6781 u88 88),(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R u109 Z1931 109),(R u45 Z3117 45)⟩,⟨⟨Z285,(R (R (R Z5186 u14 14) u78 78) u127 127),Z285,Z285⟩,⟨Z1302,(R Z7178 u16 16),Z1302,Z1302⟩,(R u43 Z2213 43),Z3560⟩,⟨⟨Z499,(R Z6040 u16 16),Z499,Z499⟩,⟨(R u60 Z1423 60),(R Z7633 u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2328 109),Z3859⟩,⟨⟨(R Z748 u16 16),Z6318,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1601,(R u60 Z2642 60),(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5120 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u30 Z1106 30),(R Z6919 u16 16),(R u30 Z1106 30),(R u30 Z1106 30)⟩,(R Z1994 u118 118),(R Z3232 u64 64)⟩,⟨⟨Z335,Z5437,Z335,Z335⟩,⟨(R u30 Z1325 30),(R (R Z7303 u16 16) u118 118),(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u107 Z2236 107),Z3618⟩,⟨⟨(R u107 Z548 107),Z6116,(R u107 Z548 107),(R u107 Z548 107)⟩,(R Z1462 u124 124),(R u45 (R u43 Z2394 43) 45),Z3886⟩,⟨⟨Z812,Z6418,Z812,Z812⟩,(R (R Z1672 u88 88) u94 94),(R u49 Z2908 49),Z4861⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5140 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u23 Z1150 23),(R Z6974 u88 88),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u104 Z2086 104),Z3373⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5623,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1359 u94 94),(R Z7351 u16 16),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u60 (R u43 Z2252 43) 60),Z3708⟩,⟨⟨(R Z591 u16 16),Z6178,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u30 Z1523 30),(R u49 Z2505 49),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6518 u118 118),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1780,Z2978,(R (R Z4919 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5058 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z6719 u88 88),Z982,Z982⟩,(R Z1863 u40 40),(R u107 Z3045 107)⟩,⟨⟨(R u65 Z226 65),(R (R Z5166 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1255,(R (R Z7064 u16 16) u118 118),Z1255,Z1255⟩,Z2193,Z3489⟩,⟨⟨(R u65 Z446 65),Z5903,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R (R Z7561 u118 118) u119 119),Z1407,Z1407⟩,(R u109 Z2315 109),Z3799⟩,⟨⟨Z618,(R (R Z6276 u16 16) u116 116),Z618,Z618⟩,Z1582,(R u49 Z2529 49),(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5093 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,(R (R Z6825 u88 88) u118 118),Z1088,Z1088⟩,Z1962,(R u109 Z3139 109)⟩,⟨⟨(R Z295 u78 78),(R Z5221 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1307,Z7200,Z1307,Z1307⟩,(R u43 Z2223 43),Z3578⟩,⟨⟨(R Z506 u78 78),Z6050,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1432 60),(R Z7660 u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2332 45),Z3863⟩,⟨⟨Z753,(R Z6338 u119 119),Z753,Z753⟩,(R (R Z1620 u87 87) u127 127),(R u113 Z2726 113),(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5126 u14 14) u78 78) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1111,(R Z6924 u16 16),Z1111,Z1111⟩,(R Z2018 u40 40),Z3237⟩,⟨⟨(R Z349 u87 87),Z5494,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1337,(R (R Z7317 u16 16) u119 119),Z1337,Z1337⟩,(R u107 Z2240 107),Z3637⟩,⟨⟨(R u107 Z557 107),Z6130,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1503,(R u109 (R u107 Z2421 107) 109),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z822,(R Z6438 u119 119),Z822,Z822⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2928 113),Z4892⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5146 u14 14) u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u23 Z1155 23),(R (R Z6979 u88 88) u119 119),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u120 (R u104 Z2091 104) 120),Z3399⟩,⟨⟨(R u104 Z383 104),(R Z5646 u127 127),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1381,(R (R Z7372 u16 16) u116 116),Z1381,Z1381⟩,(R u107 Z2275 107),Z3719⟩,⟨⟨Z596,Z6194,Z596,Z596⟩,(R u30 Z1530 30),(R u113 Z2509 113),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R Z905 u20 20),(R Z6558 u119 119),(R Z905 u20 20),(R Z905 u20 20)⟩,Z1807,Z2990,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5063 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1023 84),(R Z6765 u16 16),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u104 Z1876 104),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z5172 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1281,(R Z7095 u88 88),Z1281,Z1281⟩,Z2199,Z3496⟩,⟨⟨Z474,Z5978,Z474,Z474⟩,⟨Z1411,(R (R Z7573 u88 88) u116 116),Z1411,Z1411⟩,(R u109 Z2320 109),Z3813⟩,⟨⟨(R u109 Z657 109),(R (R Z6284 u16 16) u119 119),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u23 Z1586 23),(R u113 Z2558 113),Z4421⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5097 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1093,(R Z6885 u16 16),Z1093,Z1093⟩,(R Z1967 u40 40),(R Z3153 u127 127)⟩,⟨⟨(R Z299 u78 78),(R Z5257 u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1313 30),Z7238,(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2227 107),Z3598⟩,⟨⟨(R Z511 u78 78),Z6070,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1442,(R (R (R Z7678 u88 88) u116 116) u118 118),Z1442,Z1442⟩,(R u109 Z2356 109),Z3874⟩,⟨⟨Z773,(R Z6356 u88 88),Z773,Z773⟩,(R (R Z1624 u87 87) u127 127),Z2752,(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5130 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,(R Z6934 u88 88),Z1127,Z1127⟩,(R u104 Z2026 104),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z353,(R Z5597 u127 127),Z353,Z353⟩,⟨Z1347,(R (R Z7333 u16 16) u88 88),Z1347,Z1347⟩,(R u43 Z2244 43),Z3656⟩,⟨⟨Z568,(R Z6152 u116 116),Z568,Z568⟩,Z1510,(R (R Z2458 u16 16) u64 64),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R Z827 u78 78),(R Z6456 u88 88),(R Z827 u78 78),(R Z827 u78 78)⟩,Z1749,(R u60 Z2947 60),(R (R Z4909 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5150 u14 14) u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u23 Z1160 23),(R Z7012 u118 118),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u120 (R u104 Z2095 104) 120),Z3420⟩,⟨⟨Z390,(R Z5671 u127 127),Z390,Z390⟩,⟨Z1385,Z7413,Z1385,Z1385⟩,(R u45 Z2299 45),Z3758⟩,⟨⟨Z604,(R Z6234 u16 16),Z604,Z604⟩,(R u30 (R Z1540 u14 14) 30),(R u113 Z2513 113),(R (R Z4160 u14 14) u78 78)⟩,⟨⟨(R u84 Z921 84),Z6604,(R u84 Z921 84),(R u84 Z921 84)⟩,(R u107 Z1827 107),(R Z2994 u124 124),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5067 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u84 Z1038 84) u88 88) u116 116),(R Z6769 u16 16),(R (R (R u84 Z1038 84) u88 88) u116 116),(R (R (R u84 Z1038 84) u88 88) u116 116)⟩,(R u109 Z1918 109),Z3105⟩,⟨⟨Z263,(R (R Z5178 u14 14) u78 78),Z263,Z263⟩,⟨Z1287,Z7150,Z1287,Z1287⟩,Z2204,Z3517⟩,⟨⟨(R Z484 u14 14),(R Z6020 u119 119),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1416,(R Z7608 u118 118),Z1416,Z1416⟩,(R u109 Z2324 109),Z3830⟩,⟨⟨(R u109 Z664 109),(R Z6302 u88 88),(R u109 Z664 109),(R u109 Z664 109)⟩,(R u23 Z1590 23),(R u113 Z2616 113),(R Z4732 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5116 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1098,(R Z6898 u119 119),Z1098,Z1098⟩,Z1976,(R Z3179 u64 64)⟩,⟨⟨(R u23 Z310 23),(R Z5276 u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u30 Z1319 30),Z7255,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u107 Z2232 107),Z3604⟩,⟨⟨(R u43 Z531 43),(R Z6108 u16 16),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u84 Z1450 84),Z7695,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2363 109),Z3882⟩,⟨⟨Z808,Z6394,Z808,Z808⟩,(R u30 Z1636 30),(R u23 Z2805 23),Z4774⟩⟩,⟨⟨⟨Z141,(R (R Z5136 u14 14) u78 78),Z141,Z141⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R Z6959 u88 88),(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,(R u120 (R u104 Z2081 104) 120),Z3326⟩,⟨⟨Z365,Z5608,Z365,Z365⟩,⟨(R Z1354 u94 94),(R (R (R Z7339 u16 16) u88 88) u118 118),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u60 (R u43 Z2248 43) 60),Z3683⟩,⟨⟨(R Z587 u16 16),(R Z6160 u119 119),(R Z587 u16 16),(R Z587 u16 16)⟩,(R Z1516 u94 94),(R u128 (R u104 Z2478 104) 128),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z6478 u88 88) u118 118),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1772,(R u60 Z2960 60),(R (R Z4913 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z5156 u14 14) u78 78) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u23 Z1167 23),(R Z7032 u118 118),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u109 (R u107 Z2139 107) 109),Z3437⟩,⟨⟨(R Z400 u88 88),(R Z5716 u127 127),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1389,(R (R Z7429 u88 88) u116 116),Z1389,Z1389⟩,(R u45 Z2307 45),Z3762⟩,⟨⟨Z609,(R Z6244 u16 16),Z609,Z609⟩,(R u23 Z1574 23),(R u113 Z2517 113),(R (R Z4164 u14 14) u78 78)⟩,⟨⟨Z926,(R Z6638 u118 118),Z926,Z926⟩,Z1837,(R Z2998 u124 124),Z5000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5035 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z970 84),(R Z6694 u118 118),(R u84 Z970 84),(R u84 Z970 84)⟩,(R Z1858 u40 40),(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u1 Z200 1),(R (R Z5163 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1215,(R Z7060 u16 16),Z1215,Z1215⟩,Z2176,Z3465⟩,⟨⟨(R u65 Z434 65),(R Z5782 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R Z7470 u118 118),Z1397,Z1397⟩,(R u45 Z2312 45),Z3774⟩,⟨⟨Z615,(R Z6262 u16 16),Z615,Z615⟩,Z1579,(R u49 Z2525 49),(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5090 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1067,(R Z6789 u118 118),Z1067,Z1067⟩,Z1939,(R u45 Z3119 45)⟩,⟨⟨Z289,(R (R (R Z5192 u14 14) u78 78) u127 127),Z289,Z289⟩,⟨Z1304,(R Z7186 u16 16),Z1304,Z1304⟩,(R u43 Z2214 43),Z3561⟩,⟨⟨Z500,Z6044,Z500,Z500⟩,⟨Z1425,(R Z7635 u88 88),Z1425,Z1425⟩,Z2329,Z3860⟩,⟨⟨(R Z749 u16 16),Z6320,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1604,(R (R Z2651 u20 20) u56 56),(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5121 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R (R Z6920 u16 16) u88 88),Z1107,Z1107⟩,Z1996,(R Z3234 u64 64)⟩,⟨⟨Z341,Z5443,Z341,Z341⟩,⟨(R u30 Z1326 30),(R Z7305 u16 16),(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u107 Z2237 107),Z3619⟩,⟨⟨(R u107 Z551 107),Z6118,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1466,(R u45 (R u43 Z2395 43) 45),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z813,Z6422,Z813,Z813⟩,(R u49 (R u1 Z1688 1) 49),(R u49 Z2911 49),Z4874⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5141 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1151 23),(R Z6975 u88 88),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u120 (R u104 Z2087 104) 120),Z3378⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5630,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1360,(R Z7354 u16 16),Z1360,Z1360⟩,(R u107 Z2269 107),Z3712⟩,⟨⟨Z592,Z6182,Z592,Z592⟩,(R u30 Z1524 30),(R u113 Z2506 113),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6522 u119 119),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1781,Z2979,(R (R (R Z4920 u14 14) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5060 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z988 u87 87),(R Z6727 u118 118),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u104 Z1864 104),(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5167 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1275,(R (R Z7065 u16 16) u119 119),Z1275,Z1275⟩,Z2195,Z3491⟩,⟨⟨(R u65 Z449 65),Z5960,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,(R Z7568 u88 88),Z1408,Z1408⟩,(R u109 Z2316 109),Z3800⟩,⟨⟨(R u45 Z631 45),(R (R Z6278 u16 16) u118 118),(R u45 Z631 45),(R u45 Z631 45)⟩,(R u23 Z1583 23),(R u49 Z2532 49),(R (R (R Z4186 u14 14) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5094 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1089 u87 87),(R Z6858 u116 116),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R Z1964 u40 40),(R u109 Z3141 109)⟩,⟨⟨Z296,Z5242,Z296,Z296⟩,⟨(R u30 Z1308 30),(R Z7227 u88 88),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u43 Z2224 43),Z3579⟩,⟨⟨(R Z507 u78 78),(R Z6054 u88 88),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1434 u20 20),(R (R Z7663 u88 88) u118 118),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u45 Z2334 45),Z3864⟩,⟨⟨Z758,(R Z6340 u119 119),Z758,Z758⟩,(R Z1621 u127 127),(R (R Z2731 u118 118) u119 119),(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5127 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u30 Z1112 30),(R (R Z6928 u16 16) u118 118),(R u30 Z1112 30),(R u30 Z1112 30)⟩,(R Z2020 u40 40),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R Z350 u87 87),Z5588,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1341,(R (R Z7320 u16 16) u88 88),Z1341,Z1341⟩,(R u107 Z2241 107),Z3641⟩,⟨⟨(R u107 Z558 107),Z6132,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1506,Z2435,Z4088⟩,⟨⟨(R Z824 u78 78),Z6442,(R Z824 u78 78),(R Z824 u78 78)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2937 113),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨Z176,(R (R (R Z5147 u14 14) u78 78) u127 127),Z176,Z176⟩,⟨(R u23 Z1156 23),(R Z6980 u88 88),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u120 (R u104 Z2092 104) 120),Z3412⟩,⟨⟨Z384,Z5653,Z384,Z384⟩,⟨Z1382,(R (R Z7373 u16 16) u118 118),Z1382,Z1382⟩,(R u107 Z2277 107),Z3722⟩,⟨⟨Z597,(R Z6218 u118 118),Z597,Z597⟩,(R u30 Z1532 30),(R u113 Z2510 113),(R (R Z4150 u14 14) u78 78)⟩,⟨⟨(R Z906 u20 20),(R Z6560 u119 119),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u107 Z1815 107),Z2991,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5064 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1029 84),(R Z6766 u16 16),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R Z1887 u116 116),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z5173 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,(R Z7110 u88 88),Z1283,Z1283⟩,Z2201,Z3498⟩,⟨⟨Z475,(R Z5984 u88 88),Z475,Z475⟩,⟨Z1412,(R (R Z7574 u88 88) u118 118),Z1412,Z1412⟩,(R u109 Z2321 109),Z3817⟩,⟨⟨(R u109 Z659 109),Z6296,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u23 Z1587 23),(R u49 Z2576 49),Z4423⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5100 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1094 u87 87),Z6887,(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R Z1969 u40 40),Z3158⟩,⟨⟨Z300,Z5258,Z300,Z300⟩,⟨(R u30 Z1314 30),Z7240,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2228 107),Z3601⟩,⟨⟨Z512,Z6072,Z512,Z512⟩,⟨(R u84 Z1444 84),(R (R (R Z7682 u88 88) u118 118) u119 119),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2358 109),Z3875⟩,⟨⟨Z774,Z6362,Z774,Z774⟩,Z1625,Z2754,(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5131 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z6942 u118 118),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R Z2048 u119 119),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z354,Z5599,Z354,Z354⟩,⟨Z1348,(R (R Z7335 u16 16) u88 88),Z1348,Z1348⟩,(R u60 (R u43 Z2245 43) 60),Z3672⟩,⟨⟨Z573,(R Z6154 u118 118),Z573,Z573⟩,(R Z1513 u94 94),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R Z829 u78 78),(R Z6462 u88 88),(R Z829 u78 78),(R Z829 u78 78)⟩,Z1754,(R u60 Z2950 60),(R (R Z4910 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5151 u14 14) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u23 Z1161 23),(R Z7018 u118 118),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u104 Z2097 104),Z3432⟩,⟨⟨(R u104 Z392 104),(R Z5701 u127 127),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1386,(R Z7419 u118 118),Z1386,Z1386⟩,(R u45 Z2300 45),Z3759⟩,⟨⟨Z605,(R Z6236 u16 16),Z605,Z605⟩,(R u30 (R Z1544 u14 14) 30),(R u113 Z2514 113),(R (R Z4161 u14 14) u78 78)⟩,⟨⟨(R u84 Z922 84),(R Z6614 u118 118),(R u84 Z922 84),(R u84 Z922 84)⟩,(R u107 Z1828 107),(R Z2995 u124 124),(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5068 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u116 116),(R Z6771 u16 16),(R (R (R u84 Z1040 84) u88 88) u116 116),(R (R (R u84 Z1040 84) u88 88) u116 116)⟩,(R u109 Z1924 109),(R u45 Z3108 45)⟩,⟨⟨(R Z268 u14 14),(R (R Z5181 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1292,(R (R Z7167 u118 118) u119 119),Z1292,Z1292⟩,Z2205,Z3546⟩,⟨⟨Z488,Z6030,Z488,Z488⟩,⟨(R u60 Z1417 60),(R Z7614 u118 118),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2325 109),Z3848⟩,⟨⟨Z724,(R Z6304 u88 88),Z724,Z724⟩,Z1591,(R u113 Z2617 113),(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5117 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1100 30),(R Z6905 u88 88),(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R u104 Z1980 104),(R u128 Z3185 128)⟩,⟨⟨(R u23 Z320 23),Z5296,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u30 Z1320 30),(R (R Z7295 u16 16) u88 88),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u107 Z2233 107),Z3613⟩,⟨⟨(R u107 Z542 107),Z6110,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1451,Z7746,Z1451,Z1451⟩,(R Z2381 u78 78),Z3883⟩,⟨⟨Z809,(R Z6402 u88 88),Z809,Z809⟩,(R (R Z1650 u16 16) u64 64),(R u23 Z2807 23),Z4782⟩⟩,⟨⟨⟨Z146,(R (R (R Z5137 u14 14) u78 78) u127 127),Z146,Z146⟩,⟨(R (R Z1146 u94 94) u118 118),(R Z6967 u118 118),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R u120 (R u104 Z2083 104) 120),Z3328⟩,⟨⟨(R Z374 u16 16),Z5609,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1355 u94 94),(R (R (R Z7340 u16 16) u88 88) u119 119),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u43 Z2249 43),Z3684⟩,⟨⟨(R Z588 u16 16),Z6162,(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1517 u94 94),(R u128 (R u104 Z2481 104) 128),(R (R Z4139 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6480 u88 88) u118 118),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1774,(R u60 Z2962 60),(R (R Z4914 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5157 u14 14) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u23 Z1168 23),(R Z7053 u16 16),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3439⟩,⟨⟨Z406,Z5741,Z406,Z406⟩,⟨Z1390,(R (R Z7430 u88 88) u118 118),Z1390,Z1390⟩,(R u45 Z2308 45),Z3763⟩,⟨⟨Z610,(R (R Z6246 u16 16) u88 88),Z610,Z610⟩,Z1575,(R u113 Z2518 113),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨Z934,(R (R Z6674 u116 116) u118 118),Z934,Z934⟩,Z1840,Z2999,(R Z5001 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22948 ok22948)
