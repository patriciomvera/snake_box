import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33181 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34021431997) (lf 3589) (lf 3589)) (node (lf 31052357287) (lf 26894755912) (lf 31052357287) (lf 31052357287)) (node (lf 8106588688450694) (lf 14596199980062) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61196965) (lf 16247762769928) (lf 61196965) (lf 61196965))) (node (node (lf 20573393541) (lf 212243) (lf 20573393541) (lf 20573393541)) (node (lf 14914706983) (lf 24204353552) (lf 14914706983) (lf 14914706983)) (node (lf 8318657665534092) (lf 33866971232) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62248619) (lf 34418280484) (lf 62248619) (lf 62248619))) (node (node (lf 6581132813) (lf 197963) (lf 6581132813) (lf 6581132813)) (node (lf 5588619561848556566) (lf 22588473368) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 124627) (lf 8951010109725742) (lf 124627) (lf 124627)) (node (lf 8953285932850350) (lf 15352409923644) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 14863981684872) (lf 201607) (lf 14863981684872) (lf 14863981684872)) (node (lf 5733016363415923758) (lf 14179586563102) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 128735) (lf 8458431312731200) (lf 128735) (lf 128735)) (node (lf 8883537143515316) (lf 17623361310732) (lf 8883537143515316) (lf 8883537143515316)))) (node (node (node (lf 99979) (lf 34560931575) (lf 99979) (lf 99979)) (node (lf 87595) (lf 26894712904) (lf 87595) (lf 87595)) (node (lf 31327621829) (lf 17349552955422) (lf 31327621829) (lf 31327621829)) (node (lf 62771943) (lf 15350786721804) (lf 62771943) (lf 62771943))) (node (node (lf 19682827) (lf 207141) (lf 19682827) (lf 19682827)) (node (lf 16380782793870) (lf 13218336505872) (lf 16380782793870) (lf 16380782793870)) (node (lf 27836386959) (lf 28501432404) (lf 27836386959) (lf 27836386959)) (node (lf 34020383467) (lf 29975142442) (lf 34020383467) (lf 34020383467))) (node (node (lf 19498866824) (lf 221525) (lf 19498866824) (lf 19498866824)) (node (lf 8471737907) (lf 16516873510936) (lf 8471737907) (lf 8471737907)) (node (lf 45639) (lf 17069857894476) (lf 45639) (lf 45639)) (node (lf 32409246417) (lf 16385217453124) (lf 32409246417) (lf 32409246417))) (node (node (lf 15897) (lf 24196957712) (lf 15897) (lf 15897)) (node (lf 17071673) (lf 33333243934) (lf 17071673) (lf 17071673)) (node (lf 32815693) (lf 16519547371592) (lf 32815693) (lf 32815693)) (node (lf 64874167) (lf 17617730960422) (lf 64874167) (lf 64874167)))) (node (node (node (lf 51712645) (lf 34560930545) (lf 51712645) (lf 51712645)) (node (lf 23264578189) (lf 12389944668176) (lf 23264578189) (lf 23264578189)) (node (lf 5948486421909898250) (lf 13767293308974) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 12674634408839240) (lf 14527764144142) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 27560057483) (lf 197939) (lf 27560057483) (lf 27560057483)) (node (lf 32662973107) (lf 7261743893483536) (lf 32662973107) (lf 32662973107)) (node (lf 15192072783) (lf 26888683592) (lf 15192072783) (lf 15192072783)) (node (lf 8882986311862444) (lf 16383600024618) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 22295061) (lf 220075) (lf 22295061) (lf 22295061)) (node (lf 32801341) (lf 45174814) (lf 32801341) (lf 32801341)) (node (lf 126687) (lf 8950049110786102) (lf 126687) (lf 126687)) (node (lf 64349875) (lf 34422242926) (lf 64349875) (lf 64349875))) (node (node (lf 18979) (lf 51147806) (lf 18979) (lf 18979)) (node (lf 102083) (lf 27400369182) (lf 102083) (lf 102083)) (node (lf 54885) (lf 8742244632813646) (lf 54885) (lf 54885)) (node (lf 17144231350488) (lf 34409052216) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 52236935) (lf 203659) (lf 52236935) (lf 52236935)) (node (lf 8468586027) (lf 16512031144976) (lf 8468586027) (lf 8468586027)) (node (lf 5984586550283113540) (lf 34135407674) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 33481396905) (lf 34418272276) (lf 33481396905) (lf 33481396905))) (node (node (lf 4865508142411944966) (lf 205117) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32932981397) (lf 12527360031768) (lf 32932981397) (lf 32932981397)) (node (lf 32401366729) (lf 16516879278126) (lf 32401366729) (lf 32401366729)) (node (lf 32409245359) (lf 32807643184) (lf 32409245359) (lf 32409245359))) (node (node (lf 77335) (lf 211313) (lf 77335) (lf 77335)) (node (lf 8740695583) (lf 47274014) (lf 8740695583) (lf 8740695583)) (node (lf 65385173) (lf 16519547359290) (lf 65385173) (lf 65385173)) (node (lf 33484564181) (lf 7331836686534664) (lf 33484564181) (lf 33484564181))) (node (node (lf 15692245061797) (lf 27431620684) (lf 15692245061797) (lf 15692245061797)) (node (lf 8036082504795268) (lf 17480549957662) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124611) (lf 15343269451784) (lf 124611) (lf 124611)) (node (lf 13378667733375068) (lf 17623375990852) (lf 13378667733375068) (lf 13378667733375068))))) (node (node (node (node (lf 9735) (lf 9024618900863164) (lf 9735) (lf 9735)) (node (lf 15828877659782) (lf 33874077820) (lf 15828877659782) (lf 15828877659782)) (node (lf 14114132549) (lf 17344989535262) (lf 14114132549) (lf 14114132549)) (node (lf 64342725) (lf 15343538936844) (lf 64342725) (lf 64342725))) (node (node (lf 27017945737) (lf 218397) (lf 27017945737) (lf 27017945737)) (node (lf 23533014671) (lf 13767018582032) (lf 23533014671) (lf 23533014671)) (node (lf 14918915655) (lf 24204892206) (lf 14918915655) (lf 14918915655)) (node (lf 61707947) (lf 29974097958) (lf 61707947) (lf 61707947))) (node (node (lf 10884489743) (lf 215373) (lf 10884489743) (lf 10884489743)) (node (lf 25683644055) (lf 12530070088728) (lf 25683644055) (lf 25683644055)) (node (lf 6128983214411523140) (lf 17340694577198) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 15195755057) (lf 34409063996) (lf 15195755057) (lf 15195755057))) (node (node (lf 29031213192) (lf 215421) (lf 29031213192) (lf 29031213192)) (node (lf 34276212399) (lf 17065815596062) (lf 34276212399) (lf 34276212399)) (node (lf 128715) (lf 17343110496320) (lf 128715) (lf 128715)) (node (lf 8883537139837108) (lf 8600948797657102) (lf 8883537139837108) (lf 8883537139837108)))) (node (node (node (lf 3412485) (lf 34560925375) (lf 3412485) (lf 3412485)) (node (lf 10488934797427722) (lf 17482178690124) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 31327621769) (lf 17488603052062) (lf 31327621769) (lf 31327621769)) (node (lf 64872167) (lf 16385202773004) (lf 64872167) (lf 64872167))) (node (node (lf 53287563) (lf 202023) (lf 53287563) (lf 53287563)) (node (lf 15183667729) (lf 12526287350800) (lf 15183667729) (lf 15183667729)) (node (lf 7825252091006094) (lf 24472745014) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 31871310509) (lf 14525087119402) (lf 31871310509) (lf 31871310509))) (node (node (lf 27955371144) (lf 217431) (lf 27955371144) (lf 27955371144)) (node (lf 8202774059) (lf 8949357889481752) (lf 8202774059) (lf 8202774059)) (node (lf 60999) (lf 17070931636308) (lf 60999) (lf 60999)) (node (lf 32408720081) (lf 16245742151248) (lf 32408720081) (lf 32408720081))) (node (node (lf 8139281) (lf 26212318232) (lf 8139281) (lf 8139281)) (node (lf 17070641) (lf 13218583964702) (lf 17070641) (lf 17070641)) (node (lf 66435797) (lf 8458432923343948) (lf 66435797) (lf 66435797)) (node (lf 127609) (lf 34404327466) (lf 127609) (lf 127609)))) (node (node (node (lf 43330181) (lf 34560406209) (lf 43330181) (lf 43330181)) (node (lf 31855040141) (lf 22586342416) (lf 31855040141) (lf 31855040141)) (node (lf 54367883) (lf 16516072398894) (lf 54367883) (lf 54367883)) (node (lf 32407670441) (lf 16385203297294) (lf 32407670441) (lf 32407670441))) (node (node (lf 27560057477) (lf 214327) (lf 27560057477) (lf 27560057477)) (node (lf 32528492723) (lf 8458287431325712) (lf 32528492723) (lf 32528492723)) (node (lf 15187876425) (lf 27693989966) (lf 15187876425) (lf 15187876425)) (node (lf 8882986310277292) (lf 34415137834) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 28628560531) (lf 207203) (lf 28628560531) (lf 28628560531)) (node (lf 34007775917) (lf 44069918) (lf 34007775917) (lf 34007775917)) (node (lf 126615) (lf 14592981903414) (lf 126615) (lf 126615)) (node (lf 125557) (lf 17611280620552) (lf 125557) (lf 125557))) (node (node (lf 84517) (lf 26894700574) (lf 84517) (lf 84517)) (node (lf 11428727301) (lf 32241644574) (lf 11428727301) (lf 11428727301)) (node (lf 52803) (lf 17483234328660) (lf 52803) (lf 52803)) (node (lf 33356411) (lf 34421659704) (lf 33356411) (lf 33356411)))) (node (node (node (lf 52252295) (lf 209815) (lf 52252295) (lf 52252295)) (node (lf 6589009423) (lf 11979775302672) (lf 6589009423) (lf 6589009423)) (node (lf 28105348805) (lf 26887635016) (lf 28105348805) (lf 28105348805)) (node (lf 8741766846058664) (lf 29973569572) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 23526186631) (lf 209815) (lf 23526186631) (lf 23526186631)) (node (lf 16792832795796) (lf 14039194287128) (lf 16792832795796) (lf 16792832795796)) (node (lf 28105347729) (lf 13217510224942) (lf 28105347729) (lf 28105347729)) (node (lf 34288819887) (lf 16385212734514) (lf 34288819887) (lf 34288819887))) (node (node (lf 40185491) (lf 212339) (lf 40185491) (lf 40185491)) (node (lf 17062723103) (lf 26888671262) (lf 17062723103) (lf 17062723103)) (node (lf 65385113) (lf 28479367226) (lf 65385113) (lf 65385113)) (node (lf 32947153589) (lf 8317823746088968) (lf 32947153589) (lf 32947153589))) (node (node (lf 85543) (lf 32263458928) (lf 85543) (lf 85543)) (node (lf 20746823) (lf 26868748318) (lf 20746823) (lf 20746823)) (node (lf 30724709) (lf 15346759126024) (lf 30724709) (lf 30724709)) (node (lf 13378666925963324) (lf 17623916009552) (lf 13378666925963324) (lf 13378666925963324))))) (node (node (node (node (lf 69253) (lf 130687) (lf 69253) (lf 69253)) (node (lf 31317118629) (lf 26220216374) (lf 31317118629) (lf 31317118629)) (node (lf 5912387943877872708) (lf 17070915889182) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 118375) (lf 14522663326732) (lf 118375) (lf 118375))) (node (node (lf 7048438653193348) (lf 215327) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 32123999887) (lf 16515797671952) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853485732934) (lf 16516073447470) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195231821) (lf 14527770435622) (lf 15195231821) (lf 15195231821))) (node (node (lf 12853773) (lf 213327) (lf 12853773) (lf 12853773)) (node (lf 16929599868054) (lf 6767377047903256) (lf 16929599868054) (lf 16929599868054)) (node (lf 32941386389) (lf 27427641402) (lf 32941386389) (lf 32941386389)) (node (lf 15195218481) (lf 15972899016766) (lf 15195218481) (lf 15195218481))) (node (node (lf 40707210) (lf 210303) (lf 40707210) (lf 40707210)) (node (lf 34141732534) (lf 47215646) (lf 34141732534) (lf 34141732534)) (node (lf 113245) (lf 7262026287585352) (lf 113245) (lf 113245)) (node (lf 33353331) (lf 17615046071332) (lf 33353331) (lf 33353331)))) (node (node (node (lf 9705989) (lf 9024756340350174) (lf 9705989) (lf 9705989)) (node (lf 31587130027) (lf 32263430240) (lf 31587130027) (lf 31587130027)) (node (lf 8177644761352328) (lf 28499333204) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 60657319) (lf 15346760698894) (lf 60657319) (lf 60657319))) (node (node (lf 44906123) (lf 199979) (lf 44906123) (lf 44906123)) (node (lf 20905770115600) (lf 13213483693072) (lf 20905770115600) (lf 20905770115600)) (node (lf 107089) (lf 25814925370) (lf 107089) (lf 107089)) (node (lf 34020383437) (lf 14526160865322) (lf 34020383437) (lf 34020383437))) (node (node (lf 4938833749578622995) (lf 215387) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16525325867) (lf 13764321644568) (lf 16525325867) (lf 16525325867)) (node (lf 114393) (lf 34138553440) (lf 114393) (lf 114393)) (node (lf 17624595028200) (lf 16248993536104) (lf 17624595028200) (lf 17624595028200))) (node (node (lf 25461279) (lf 51206174) (lf 25461279) (lf 25461279)) (node (lf 34410429628) (lf 14592978742302) (lf 34410429628) (lf 34410429628)) (node (lf 49759) (lf 17344721109068) (lf 49759) (lf 49759)) (node (lf 13237654830231608) (lf 16798721298480) (lf 13237654830231608) (lf 13237654830231608)))) (node (node (node (lf 69127) (lf 17695063011520) (lf 69127) (lf 69127)) (node (lf 31859235469) (lf 12526286289936) (lf 31859235469) (lf 31859235469)) (node (lf 14651005515) (lf 47272032) (lf 14651005515) (lf 14651005515)) (node (lf 33483510501) (lf 15346493835284) (lf 33483510501) (lf 33483510501))) (node (node (lf 14041895736452) (lf 205113) (lf 14041895736452) (lf 14041895736452)) (node (lf 25414690469) (lf 16512031178768) (lf 25414690469) (lf 25414690469)) (node (lf 15187876369) (lf 33868019808) (lf 15187876369) (lf 15187876369)) (node (lf 17075330607) (lf 29979867184) (lf 17075330607) (lf 17075330607))) (node (node (lf 28635902613) (lf 209257) (lf 28635902613) (lf 28635902613)) (node (lf 33873296044) (lf 27692932126) (lf 33873296044) (lf 33873296044)) (node (lf 31765077) (lf 13769684058170) (lf 31765077) (lf 31765077)) (node (lf 16808995429) (lf 7329775102217224) (lf 16808995429) (lf 16808995429))) (node (node (lf 24338846373) (lf 51167262) (lf 24338846373) (lf 24338846373)) (node (lf 28642218693) (lf 13769684058142) (lf 28642218693) (lf 28642218693)) (node (lf 120549) (lf 17074673999968) (lf 120549) (lf 120549)) (node (lf 66976507) (lf 17620152655932) (lf 66976507) (lf 66976507)))) (node (node (node (lf 9293624183622660) (lf 200969) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 14911036943) (lf 14041359620112) (lf 14911036943) (lf 14911036943)) (node (lf 28105345677) (lf 27692941390) (lf 28105345677) (lf 28105345677)) (node (lf 29153899) (lf 15349987703844) (lf 29153899) (lf 29153899))) (node (node (lf 11976553862278) (lf 206149) (lf 11976553862278) (lf 11976553862278)) (node (lf 7664854567) (lf 16513104886808) (lf 7664854567) (lf 7664854567)) (node (lf 14390073069712) (lf 13217518616622) (lf 14390073069712) (lf 14390073069712)) (node (lf 34288291535) (lf 29980392504) (lf 34288291535) (lf 34288291535))) (node (node (lf 48049799) (lf 209269) (lf 48049799) (lf 48049799)) (node (lf 8471207455) (lf 33331146782) (lf 8471207455) (lf 8471207455)) (node (lf 63051) (lf 34124382266) (lf 63051) (lf 63051)) (node (lf 33484557013) (lf 17611281669132) (lf 33484557013) (lf 33484557013))) (node (node (lf 10351220965000198) (lf 26222876736) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 27037191) (lf 17481623703582) (lf 27037191) (lf 27037191)) (node (lf 28625477) (lf 29966233608) (lf 28625477) (lf 28625477)) (lf 34023009005)))) (node (node (node (node (lf 71303) (lf 13449173917023294) (lf 71303) (lf 71303)) (node (lf 31182900388) (lf 26222837824) (lf 31182900388) (lf 31182900388)) (node (lf 28104298181) (lf 33317503006) (lf 28104298181) (lf 28104298181)) (node (lf 29150791) (lf 29967282188) (lf 29150791) (lf 29150791))) (node (node (lf 11278859) (lf 198949) (lf 11278859) (lf 11278859)) (node (lf 32128196239) (lf 11976541494288) (lf 32128196239) (lf 32128196239)) (node (lf 32132931271) (lf 47274042) (lf 32132931271) (lf 32132931271)) (node (lf 12815647716463716) (lf 16385209588774) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 19499129481) (lf 212309) (lf 19499129481) (lf 19499129481)) (node (lf 16257413657) (lf 13768094421016) (lf 16257413657) (lf 16257413657)) (node (lf 8600134121530516) (lf 26890780744) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 12955629020815408) (lf 34418293822) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 16001549) (lf 217471) (lf 16001549) (lf 16001549)) (node (lf 98881) (lf 27696077854) (lf 98881) (lf 98881)) (node (lf 49757) (lf 8458432386473032) (lf 49757) (lf 49757)) (node (lf 66974455) (lf 14315952300070) (lf 66974455) (lf 66974455)))) (node (node (node (lf 18106885) (lf 8989227831901374) (lf 18106885) (lf 18106885)) (node (lf 16103756617354) (lf 17487010528368) (lf 16103756617354) (lf 16103756617354)) (node (lf 20748875) (lf 33868042364) (lf 20748875) (lf 20748875)) (node (lf 15194180169) (lf 29967806478) (lf 15194180169) (lf 15194180169))) (node (node (lf 20193805) (lf 198961) (lf 20193805) (lf 20193805)) (node (lf 10774259678340642) (lf 13213492084752) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 10892384785) (lf 25814941760) (lf 10892384785) (lf 10892384785)) (node (lf 34019330733) (lf 15971283161130) (lf 34019330733) (lf 34019330733))) (node (node (lf 47003283) (lf 213345) (lf 47003283) (lf 47003283)) (node (lf 5660817893911712794) (lf 16513104920600) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 108231) (lf 24452822070) (lf 108231) (lf 108231)) (node (lf 17624594501840) (lf 16386969361516) (lf 17624594501840) (lf 17624594501840))) (node (node (lf 33297) (lf 51210270) (lf 33297) (lf 33297)) (node (lf 67207868) (lf 17341768297502) (lf 67207868) (lf 67207868)) (node (lf 114383) (lf 16520352677966) (lf 114383) (lf 114383)) (node (lf 34559349465) (lf 17623371272242) (lf 34559349465) (lf 34559349465)))) (node (node (node (lf 18619911) (lf 197891) (lf 18619911) (lf 18619911)) (node (lf 16243074880652) (lf 14038120545296) (lf 16243074880652) (lf 16243074880652)) (node (lf 14651005509) (lf 24471696438) (lf 14651005509) (lf 14651005509)) (node (lf 31332864681) (lf 15348372890644) (lf 31332864681) (lf 31332864681))) (node (node (lf 6316368399) (lf 219451) (lf 6316368399) (lf 6316368399)) (node (lf 32930883237) (lf 22588439576) (lf 32930883237) (lf 32930883237)) (node (lf 15192072721) (lf 24204833838) (lf 15192072721) (lf 15192072721)) (node (lf 6597710796861000750) (lf 29985120304) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 14592728181394) (lf 209261) (lf 14592728181394) (lf 14592728181394)) (node (lf 8740697647) (lf 33330098206) (lf 8740697647) (lf 8740697647)) (node (lf 25473561) (lf 17343110479930) (lf 25473561) (lf 25473561)) (node (lf 13097123769017444) (lf 7330599735944200) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 30783394469) (lf 33874049054) (lf 30783394469) (lf 30783394469)) (node (lf 30791801541) (lf 25795002398) (lf 30791801541) (lf 30791801541)) (node (lf 124647) (lf 17488066179168) (lf 124647) (lf 124647)) (node (lf 66975467) (lf 8176268870715454) (lf 66975467) (lf 66975467)))) (node (node (node (lf 20573393543) (lf 203021) (lf 20573393543) (lf 20573393543)) (node (lf 8468059663) (lf 17065016619024) (lf 8468059663) (lf 8468059663)) (node (lf 8318658068976836) (lf 28498247764) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 28087851) (lf 15972892200996) (lf 28087851) (lf 28087851))) (node (node (lf 14179603914374) (lf 213321) (lf 14179603914374) (lf 14179603914374)) (node (lf 5586648824694721558) (lf 24203309080) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 43603) (lf 7262022797924398) (lf 43603) (lf 43603)) (node (lf 8953355324476590) (lf 15349993995324) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 7656974857) (lf 214393) (lf 7656974857) (lf 7656974857)) (node (lf 17062194735) (lf 12530312829982) (lf 17062194735) (lf 17062194735)) (node (lf 113363) (lf 13769690353728) (lf 113363) (lf 113363)) (node (lf 34021427893) (lf 34396463116) (lf 34021427893) (lf 34021427893))) (node (node (lf 23532490375) (lf 51206240) (lf 23532490375) (lf 23532490375)) (node (lf 52792967) (lf 16520084232222) (lf 52792967) (lf 52792967)) (node (lf 26511909) (lf 14527762571272) (lf 26511909) (lf 26511909)) (lf 34560404157))))) (node (node (node (node (node (lf 5637) (lf 34021423805) (lf 5637) (lf 5637)) (node (lf 31052353159) (lf 28505368660) (lf 31052353159) (lf 31052353159)) (node (lf 102985) (lf 27674057758) (lf 102985) (lf 102985)) (node (lf 64346853) (lf 16385201724424) (lf 64346853) (lf 64346853))) (node (node (lf 22720877189) (lf 198933) (lf 22720877189) (lf 22720877189)) (node (lf 14910508559) (lf 12530067991568) (lf 14910508559) (lf 14910508559)) (node (lf 8318658068973708) (lf 34135407712) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 65920747) (lf 14522670142502) (lf 65920747) (lf 65920747))) (node (node (lf 4464137) (lf 203083) (lf 4464137) (lf 4464137)) (node (lf 25683650215) (lf 17065018716184) (lf 25683650215) (lf 25683650215)) (node (lf 108179) (lf 14591908161582) (lf 108179) (lf 108179)) (node (lf 123505) (lf 15972898492476) (lf 123505) (lf 123505))) (node (node (lf 29031214228) (lf 211325) (lf 29031214228) (lf 29031214228)) (node (lf 5733016363414871070) (lf 14591904996382) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 108235) (lf 14594324080704) (lf 108235) (lf 108235)) (node (lf 8883537143507124) (lf 17614234994702) (lf 8883537143507124) (lf 8883537143507124)))) (node (node (node (lf 99987) (lf 34560931567) (lf 99987) (lf 99987)) (node (lf 7931188747) (lf 17344202864712) (lf 7931188747) (lf 7931188747)) (node (lf 28104297097) (lf 17486992433182) (lf 28104297097) (lf 28104297097)) (node (lf 64869095) (lf 15352397340684) (lf 64869095) (lf 64869095))) (node (node (lf 37558923) (lf 208165) (lf 37558923) (lf 37558923)) (node (lf 16380782791822) (lf 14042970232848) (lf 16380782791822) (lf 16380782791822)) (node (lf 32132404879) (lf 47274080) (lf 32132404879) (lf 32132404879)) (node (lf 32408721069) (lf 14523744937002) (lf 32408721069) (lf 32408721069))) (node (node (lf 14313150027912) (lf 210263) (lf 14313150027912) (lf 14313150027912)) (node (lf 8471737899) (lf 17066629328920) (lf 8471737899) (lf 8471737899)) (node (lf 61017) (lf 27696087118) (lf 61017) (lf 61017)) (node (lf 34557255401) (lf 16797534316612) (lf 34557255401) (lf 34557255401))) (node (node (lf 15889) (lf 13426105548816) (lf 15889) (lf 15889)) (node (lf 17071665) (lf 33870116894) (lf 17071665) (lf 17071665)) (node (lf 47693) (lf 17344184238152) (lf 47693) (lf 47693)) (node (lf 66973415) (lf 17623368126502) (lf 66973415) (lf 66973415)))) (node (node (node (lf 39131781) (lf 34560930497) (lf 39131781) (lf 39131781)) (node (lf 31855040165) (lf 6765864145661968) (lf 31855040165) (lf 31855040165)) (node (lf 54368971) (lf 14042171217966) (lf 54368971) (lf 54368971)) (node (lf 12674635349150792) (lf 15352397864974) (lf 12674635349150792) (lf 12674635349150792))) (node (node (lf 23257750149) (lf 199987) (lf 23257750149) (lf 23257750149)) (node (lf 32662447763) (lf 13763247902736) (lf 32662447763) (lf 32662447763)) (node (lf 13040393745) (lf 27425554508) (lf 13040393745) (lf 13040393745)) (node (lf 8460567284127916) (lf 16385210637354) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 22292997) (lf 197987) (lf 22292997) (lf 22292997)) (node (lf 21732014455354) (lf 23397948446) (lf 21732014455354) (lf 21732014455354)) (node (lf 114327) (lf 14043226085430) (lf 114327) (lf 114327)) (node (lf 64874163) (lf 7327988395808776) (lf 64874163) (lf 64874163))) (node (node (lf 20003) (lf 25786598942) (lf 20003) (lf 20003)) (node (lf 104131) (lf 27669328926) (lf 104131) (lf 104131)) (node (lf 58981) (lf 16521157984340) (lf 58981) (lf 58981)) (node (lf 17625670865112) (lf 34409577528) (lf 17625670865112) (lf 17625670865112)))) (node (node (node (lf 39657095) (lf 205711) (lf 39657095) (lf 39657095)) (node (lf 6589011471) (lf 17061789056016) (lf 6589011471) (lf 6589011471)) (node (lf 5984022775292528652) (lf 13769709228096) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8742248285587656) (lf 15346766466084) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 4866635141830415366) (lf 208189) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32930876053) (lf 20416314392) (lf 32930876053) (lf 32930876053)) (node (lf 28105872017) (lf 17341513005102) (lf 28105872017) (lf 28105872017)) (node (lf 34288819943) (lf 67223088) (lf 34288819943) (lf 34288819943))) (node (node (lf 14430743) (lf 216433) (lf 14430743) (lf 14430743)) (node (lf 17062723127) (lf 24472742942) (lf 17062723127) (lf 17062723127)) (node (lf 56994457) (lf 27405621306) (lf 56994457) (lf 56994457)) (node (lf 33484564149) (lf 8598474091169800) (lf 33484564149) (lf 33484564149))) (node (node (lf 15691170269828) (lf 44089379) (lf 15691170269828) (lf 15691170269828)) (node (lf 8036632260609156) (lf 14045636759582) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 16661580728514) (lf 15343537888264) (lf 16661580728514) (lf 16661580728514)) (node (lf 13378667733375036) (lf 17623912863812) (lf 13378667733375036) (lf 13378667733375036))))) (node (node (node (node (lf 9739) (lf 9024618898766012) (lf 9739) (lf 9739)) (node (lf 15829951401606) (lf 34142513278) (lf 15829951401606) (lf 15829951401606)) (node (lf 10890807817) (lf 17482429013022) (lf 10890807817) (lf 10890807817)) (node (lf 64342693) (lf 15344344246284) (lf 64342693) (lf 64342693))) (node (node (lf 27022140041) (lf 220445) (lf 27022140041) (lf 27022140041)) (node (lf 32123999911) (lf 14041896491024) (lf 32123999911) (lf 32123999911)) (node (lf 10622897679) (lf 23399003182) (lf 10622897679) (lf 10622897679)) (node (lf 8812479994762410) (lf 15349719791654) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 4463113) (lf 216397) (lf 4463113) (lf 4463113)) (node (lf 13081309170838) (lf 23125324824) (lf 13081309170838) (lf 13081309170838)) (node (lf 6128138514200037396) (lf 17478134054958) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 15195742769) (lf 34418292796) (lf 15195742769) (lf 15195742769))) (node (node (lf 15899) (lf 217469) (lf 15899) (lf 15899)) (node (lf 34275684015) (lf 17340694551582) (lf 34275684015) (lf 34275684015)) (node (lf 104091) (lf 17480549974080) (lf 104091) (lf 104091)) (node (lf 126583) (lf 17624167144462) (lf 126583) (lf 126583)))) (node (node (node (lf 9703941) (lf 34291445439) (lf 9703941) (lf 9703941)) (node (lf 10492234943714850) (lf 27700019278) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 8177645701663940) (lf 23399059502) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62770887) (lf 16797519636492) (lf 62770887) (lf 62770887))) (node (node (lf 40705675) (lf 204071) (lf 40705675) (lf 40705675)) (node (lf 20899323730960) (lf 12526297312272) (lf 20899323730960) (lf 20899323730960)) (node (lf 8389164252632206) (lf 24472764470) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34020383461) (lf 15349720840234) (lf 34020383461) (lf 34020383461))) (node (node (lf 27955370120) (lf 218455) (lf 27955370120) (lf 27955370120)) (node (lf 8202769947) (lf 13214557434904) (lf 8202769947) (lf 8202769947)) (node (lf 60951) (lf 32259498080) (lf 60951) (lf 60951)) (node (lf 34557254353) (lf 16247781644368) (lf 34557254353) (lf 34557254353))) (node (node (lf 25443865) (lf 24199071256) (lf 25443865) (lf 25443865)) (node (lf 17068593) (lf 13768341875742) (lf 17068593) (lf 17068593)) (node (lf 66435789) (lf 14595934693452) (lf 66435789) (lf 66435789)) (node (lf 16271069753) (lf 17623906048042) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 51718789) (lf 34560402113) (lf 51718789) (lf 51718789)) (node (lf 25412586125) (lf 23123213328) (lf 25412586125) (lf 25412586125)) (node (lf 61707915) (lf 17478145080366) (lf 61707915) (lf 61707915)) (node (lf 33481412297) (lf 16797520160782) (lf 33481412297) (lf 33481412297))) (node (node (lf 11839114384516) (lf 198969) (lf 11839114384516) (lf 11839114384516)) (node (lf 16654588274322) (lf 8458424870280208) (lf 16654588274322) (lf 16654588274322)) (node (lf 10891858449) (lf 28499296340) (lf 10891858449) (lf 10891858449)) (node (lf 122479) (lf 34418283562) (lf 122479) (lf 122479))) (node (node (lf 28635900563) (lf 199017) (lf 28635900563) (lf 28635900563)) (node (lf 34006723245) (lf 25813876766) (lf 34006723245) (lf 34006723245)) (node (lf 8670640303869078) (lf 16517131452470) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16808995443) (lf 7328538151626760) (lf 16808995443) (lf 16808995443))) (node (node (lf 39201293316) (lf 27431573534) (lf 39201293316) (lf 39201293316)) (node (lf 5840188786643076100) (lf 33317483550) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 58987) (lf 8742245438120020) (lf 58987) (lf 58987)) (node (lf 32831083) (lf 8598068753628220) (lf 32831083) (lf 32831083)))) (node (node (node (lf 6977933276680327) (lf 213919) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14911036967) (lf 12529531120656) (lf 14911036967) (lf 14911036967)) (node (lf 31864494795) (lf 27424505932) (lf 31864494795) (lf 31864494795)) (node (lf 8742248285573288) (lf 15348377084964) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 27821153927) (lf 222127) (lf 27821153927) (lf 27821153927)) (node (lf 16792832788628) (lf 14176633764888) (lf 16792832788628) (lf 16792832788628)) (node (lf 32401365649) (lf 23379080238) (lf 32401365649) (lf 32401365649)) (node (lf 32409231023) (lf 16797529598002) (lf 32409231023) (lf 32409231023))) (node (node (lf 40185479) (lf 214387) (lf 40185479) (lf 40185479)) (node (lf 8471211567) (lf 28499290142) (lf 8471211567) (lf 8471211567)) (node (lf 47691) (lf 32241664058) (lf 47691) (lf 47691)) (node (lf 34022484709) (lf 8388192490790920) (lf 34022484709) (lf 34022484709))) (node (node (lf 13838863879) (lf 33874071676) (lf 13838863879) (lf 13838863879)) (node (lf 27038279) (lf 16519547359262) (lf 27038279) (lf 27038279)) (node (lf 27576901) (lf 14522662278152) (lf 27576901) (lf 27576901)) (node (lf 34560407285) (lf 8601373194116200) (lf 34560407285) (lf 34560407285))))) (node (node (node (node (lf 71301) (lf 17077952063) (lf 71301) (lf 71301)) (node (lf 31317118601) (lf 51167290) (lf 31317118601) (lf 31317118601)) (node (lf 5911824443228325896) (lf 17345794844702) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29151847) (lf 15347297047564) (lf 29151847) (lf 29151847))) (node (node (lf 7048439726935172) (lf 217375) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 25681546895) (lf 17477870353424) (lf 25681546895) (lf 25681546895)) (node (lf 6020121941324106766) (lf 17065829265454) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16806894181) (lf 15352404156454) (lf 16806894181) (lf 16806894181))) (node (node (lf 10884489741) (lf 216399) (lf 10884489741) (lf 10884489741)) (node (lf 16930540702870) (lf 11977615236120) (lf 16930540702870) (lf 16930540702870)) (node (lf 32939281045) (lf 47235130) (lf 32939281045) (lf 32939281045)) (node (lf 15194169905) (lf 16243326232126) (lf 15194169905) (lf 15194169905))) (node (node (lf 10765) (lf 211867) (lf 10765) (lf 10765)) (node (lf 34141732526) (lf 25817022494) (lf 34141732526) (lf 34141732526)) (node (lf 25475669) (lf 14045642004552) (lf 25475669) (lf 25475669)) (node (lf 33353319) (lf 34402754596) (lf 33353319) (lf 33353319)))) (node (node (node (lf 18094597) (lf 9024756340341950) (lf 18094597) (lf 18094597)) (node (lf 31586604683) (lf 33337176160) (lf 31586604683) (lf 31586604683)) (node (lf 8177645701663880) (lf 45174880) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8671741968485542) (lf 14522663851022) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53302923) (lf 203051) (lf 53302923) (lf 53302923)) (node (lf 91699) (lf 19352548368) (lf 91699) (lf 91699)) (node (lf 10892384841) (lf 45137978) (lf 10892384841) (lf 10892384841)) (node (lf 34020383405) (lf 15350794586154) (lf 34020383405) (lf 34020383405))) (node (node (lf 39660179) (lf 218459) (lf 39660179) (lf 39660179)) (node (lf 5660817894048293914) (lf 14039199553560) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 111303) (lf 17074689732720) (lf 111303) (lf 111303)) (node (lf 16593399697616) (lf 16386432490600) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 12817) (lf 26218093598) (lf 12817) (lf 12817)) (node (lf 34410429628) (lf 24452819998) (lf 34410429628) (lf 34410429628)) (node (lf 48719) (lf 17482160586828) (lf 48719) (lf 48719)) (node (lf 13237654827085880) (lf 34421659696) (lf 13237654827085880) (lf 13237654827085880)))) (node (node (node (lf 3936775) (lf 17695063007424) (lf 3936775) (lf 3936775)) (node (lf 12942525941900) (lf 19342572560) (lf 12942525941900) (lf 12942525941900)) (node (lf 14649955909) (lf 32259526768) (lf 14649955909) (lf 14649955909)) (node (lf 32407669417) (lf 14522665423892) (lf 32407669417) (lf 32407669417))) (node (node (lf 14041896524420) (lf 208185) (lf 14041896524420) (lf 14041896524420)) (node (lf 25414690453) (lf 17061789089808) (lf 25414690453) (lf 25414690453)) (node (lf 15192072777) (lf 34136456288) (lf 15192072777) (lf 15192072777)) (node (lf 15195741743) (lf 29980392496) (lf 15195741743) (lf 15195741743))) (node (node (lf 28635900549) (lf 199021) (lf 28635900549) (lf 28635900549)) (node (lf 33872505004) (lf 28498241566) (lf 33872505004) (lf 33872505004)) (node (lf 23374361) (lf 14594320924730) (lf 23374361) (lf 23374361)) (node (lf 16808995413) (lf 7330049980126216) (lf 16808995413) (lf 16808995413))) (node (node (lf 23264053893) (lf 32241632798) (lf 23264053893) (lf 23264053893)) (node (lf 30789702341) (lf 14044563013662) (lf 30789702341) (lf 30789702341)) (node (lf 124645) (lf 17349552955488) (lf 124645) (lf 124645)) (node (lf 66451187) (lf 8389848737566780) (lf 66451187) (lf 66451187)))) (node (node (node (lf 9293625257364484) (lf 201993) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8468059687) (lf 14178798574608) (lf 8468059687) (lf 8468059687)) (node (lf 31867642573) (lf 16520367366222) (lf 31867642573) (lf 31867642573)) (node (lf 28628555) (lf 15350793013284) (lf 28628555) (lf 28628555))) (node (node (lf 14175577117830) (lf 209221) (lf 14175577117830) (lf 14175577117830)) (node (lf 8470687271) (lf 17062862797848) (lf 8470687271) (lf 8470687271)) (node (lf 16520780028048) (lf 8950048037044270) (lf 16520780028048) (lf 16520780028048)) (node (lf 34288291503) (lf 31733897272) (lf 34288291503) (lf 34288291503))) (node (node (lf 12527385519238) (lf 203659) (lf 12527385519238) (lf 12527385519238)) (node (lf 17062196783) (lf 33868019742) (lf 17062196783) (lf 17062196783)) (node (lf 38427) (lf 17074673999930) (lf 38427) (lf 38427)) (node (lf 33484556981) (lf 8172963624921100) (lf 33484556981) (lf 33484556981))) (node (node (lf 10351222038742022) (lf 27431622732) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5876288089845695494) (lf 14183613110302) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 28625445) (lf 15349711927304) (lf 28625445) (lf 28625445)) (lf 34023008957)))) (node (node (node (node (lf 75399) (lf 13449173914926142) (lf 75399) (lf 75399)) (node (lf 15965644998792) (lf 16518897262656) (lf 15965644998792) (lf 15965644998792)) (node (lf 31325523653) (lf 33855422494) (lf 31325523653) (lf 31325523653)) (node (lf 29150759) (lf 15349712975884) (lf 29150759) (lf 29150759))) (node (node (lf 11279883) (lf 199973) (lf 11279883) (lf 11279883)) (node (lf 13080233331854) (lf 8456225847008272) (lf 13080233331854) (lf 13080233331854)) (node (lf 28105870991) (lf 25817077824) (lf 28105870991) (lf 28105870991)) (node (lf 12814822679300172) (lf 16797526452262) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 28089589389) (lf 214357) (lf 28089589389) (lf 28089589389)) (node (lf 21449081646104) (lf 14180411284504) (lf 21449081646104) (lf 21449081646104)) (node (lf 8599858840176788) (lf 16519565205576) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 12955628752379952) (lf 15352412020804) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 9998691924977676) (lf 219519) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 8740698681) (lf 28501387294) (lf 8740698681) (lf 8740698681)) (node (lf 24422989) (lf 14595397822536) (lf 24422989) (lf 24422989)) (node (lf 65400551) (lf 6697972254930982) (lf 65400551) (lf 65400551)))) (node (node (node (lf 37032581) (lf 34560932601) (lf 37032581) (lf 37032581)) (node (lf 31452124810) (lf 17488621141116) (lf 31452124810) (lf 31452124810)) (node (lf 28088907) (lf 24204890158) (lf 28088907) (lf 28088907)) (node (lf 16270021193) (lf 15349713500174) (lf 16270021193) (lf 16270021193))) (node (node (lf 9434636550935556) (lf 201009) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 10774259140674578) (lf 8457462797598736) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 13040393801) (lf 16518489366592) (lf 13040393801) (lf 13040393801)) (node (lf 31869737645) (lf 15972893773866) (lf 31869737645) (lf 31869737645))) (node (node (lf 7400970914441363) (lf 215393) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 96829) (lf 17062862831640) (lf 96829) (lf 96829)) (node (lf 126675) (lf 17341768299574) (lf 126675) (lf 126675)) (node (lf 124531) (lf 16799286225004) (lf 124531) (lf 124531))) (node (node (lf 49681) (lf 24445217822) (lf 49681) (lf 49681)) (node (lf 35395) (lf 17479207775262) (lf 35395) (lf 35395)) (node (lf 130783) (lf 17070110589006) (lf 130783) (lf 130783)) (node (lf 9024343486091480) (lf 17623908145202) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 37556871) (lf 199555) (lf 37556871) (lf 37556871)) (node (lf 16243074877580) (lf 14175560023056) (lf 16243074877580) (lf 16243074877580)) (node (lf 10891856397) (lf 24471715894) (lf 10891856397) (lf 10891856397)) (node (lf 33483510473) (lf 15350788818964) (lf 33483510473) (lf 33483510473))) (node (node (lf 10611335695) (lf 220475) (lf 10611335695) (lf 10611335695)) (node (lf 32930883221) (lf 23125310488) (lf 32930883221) (lf 32930883221)) (node (lf 28105874121) (lf 13218344370222) (lf 28105874121) (lf 28105874121)) (node (lf 6597218146260130862) (lf 31197024304) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 7471476828873860) (lf 197999) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8740697631) (lf 33866971166) (lf 8740697631) (lf 8740697631)) (node (lf 31765065) (lf 17480549957690) (lf 31765065) (lf 31765065)) (node (lf 13096848487663700) (lf 14311925772296) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 24338844293) (lf 34142485534) (lf 24338844293) (lf 24338844293)) (node (lf 28642216581) (lf 16518473613342) (lf 28642216581) (lf 28642216581)) (node (lf 118467) (lf 17488603052128) (lf 118467) (lf 118467)) (node (lf 17488635880682) (lf 17620153180222) (lf 17488635880682) (lf 17488635880682)))) (node (node (node (lf 22720877191) (lf 206093) (lf 22720877191) (lf 22720877191)) (node (lf 14914706987) (lf 17339894528016) (lf 14914706987) (lf 14914706987)) (node (lf 7754883078391948) (lf 17070928490580) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62773995) (lf 16247770109988) (lf 62773995) (lf 62773995))) (node (node (lf 14179603649670) (lf 214345) (lf 14179603649670) (lf 14179603649670)) (node (lf 5588619561984091174) (lf 13216727990296) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 42515) (lf 14042152343598) (lf 42515) (lf 42515)) (node (lf 8460704723606702) (lf 15350799304764) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 14955017) (lf 215971) (lf 14955017) (lf 14955017)) (node (lf 17062194719) (lf 23369112606) (lf 17062194719) (lf 17062194719)) (node (lf 113355) (lf 8458018995867712) (lf 113355) (lf 113355)) (node (lf 34021419701) (lf 8175712404011020) (lf 34021419701) (lf 34021419701))) (node (node (lf 24606232199) (lf 32263460976) (lf 24606232199) (lf 24606232199)) (node (lf 60661447) (lf 17069842143262) (lf 60661447) (lf 60661447)) (node (lf 62247653) (lf 14311929716744) (lf 62247653) (lf 62247653)) (lf 34560400093))))) (node (node (node (node (node (lf 9733) (lf 9024618900871388) (lf 9733) (lf 9733)) (node (lf 12530342776454) (lf 51210336) (lf 12530342776454) (lf 12530342776454)) (node (lf 10890808841) (lf 16520352668702) (lf 10890808841) (lf 10890808841)) (node (lf 62245573) (lf 16797518587912) (lf 62245573) (lf 62245573))) (node (node (lf 22722974341) (lf 205077) (lf 22722974341) (lf 22722974341)) (node (lf 14914706959) (lf 23123227664) (lf 14914706959) (lf 14914706959)) (node (lf 106063) (lf 17487003450480) (lf 106063) (lf 106063)) (node (lf 62772939) (lf 15347303863334) (lf 62772939) (lf 62772939))) (node (node (lf 6581132809) (lf 211277) (lf 6581132809) (lf 6581132809)) (node (lf 25683650199) (lf 17339896625176) (lf 25683650199) (lf 25683650199)) (node (lf 109141) (lf 16516057710638) (lf 109141) (lf 109141)) (node (lf 15195757161) (lf 16247776401468) (lf 15195757161) (lf 15195757161))) (node (node (lf 14863981684872) (lf 212349) (lf 14863981684872) (lf 14863981684872)) (node (lf 25954184879) (lf 23379074078) (lf 25954184879) (lf 25954184879)) (node (lf 128723) (lf 16518473629760) (lf 128723) (lf 128723)) (node (lf 8742593090398388) (lf 34396987406) (lf 8742593090398388) (lf 8742593090398388)))) (node (node (node (lf 13351210519684) (lf 34560931519) (lf 13351210519684) (lf 13351210519684)) (node (lf 14376787499) (lf 17481641819208) (lf 14376787499) (lf 14376787499)) (node (lf 31329718981) (lf 17350626701342) (lf 31329718981) (lf 31329718981)) (node (lf 61198023) (lf 15972885909516) (lf 61198023) (lf 61198023))) (node (node (lf 40704651) (lf 197927) (lf 40704651) (lf 40704651)) (node (lf 15183667759) (lf 24196988944) (lf 15183667759) (lf 15183667759)) (node (lf 32132402831) (lf 32259528816) (lf 32132402831) (lf 32132402831)) (node (lf 34019333837) (lf 28364533802) (lf 34019333837) (lf 34019333837))) (node (node (lf 14313150027912) (lf 213335) (lf 14313150027912) (lf 14313150027912)) (node (lf 8471737883) (lf 12527371054104) (lf 8471737883) (lf 8471737883)) (node (lf 45591) (lf 28501393492) (lf 45591) (lf 45591)) (node (lf 34557255377) (lf 34418296900) (lf 34557255377) (lf 34557255377))) (node (node (lf 33311) (lf 26210254864) (lf 33311) (lf 33311)) (node (lf 8740172337) (lf 34138553374) (lf 8740172337) (lf 8740172337)) (node (lf 64093) (lf 17481623715912) (lf 64093) (lf 64093)) (node (lf 66973367) (lf 17623904999462) (lf 66973367) (lf 66973367)))) (node (node (node (lf 43326085) (lf 34560926401) (lf 43326085) (lf 43326085)) (node (lf 25412589197) (lf 10464712994832) (lf 25412589197) (lf 25412589197)) (node (lf 61709003) (lf 14179610172462) (lf 61709003) (lf 61709003)) (node (lf 12674635349149768) (lf 15972886433806) (lf 12674635349149768) (lf 12674635349149768))) (node (node (lf 27552717445) (lf 202035) (lf 27552717445) (lf 27552717445)) (node (lf 32662972051) (lf 8458012553416720) (lf 32662972051) (lf 32662972051)) (node (lf 15187877393) (lf 16520099979340) (lf 15187877393) (lf 15187877393)) (node (lf 8882986311850156) (lf 16795916888106) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 9716662359303172) (lf 200035) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 25953659565) (lf 47271966) (lf 25953659565) (lf 25953659565)) (node (lf 126663) (lf 14180665039926) (lf 126663) (lf 126663)) (node (lf 65922739) (lf 17611012184072) (lf 65922739) (lf 65922739))) (node (node (lf 22051) (lf 25787400222) (lf 22051) (lf 22051)) (node (lf 100933) (lf 28476208158) (lf 100933) (lf 100933)) (node (lf 54887) (lf 17070915895380) (lf 54887) (lf 54887)) (node (lf 17625670340824) (lf 34411153464) (lf 17625670340824) (lf 17625670340824)))) (node (node (node (lf 43851399) (lf 206083) (lf 43851399) (lf 43851399)) (node (lf 14911036971) (lf 17336668011536) (lf 14911036971) (lf 14911036971)) (node (lf 5984586550283113484) (lf 25813893184) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 8742248285587624) (lf 14522669618212) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 23526186635) (lf 197951) (lf 23526186635) (lf 23526186635)) (node (lf 12943601780884) (lf 13214557420568) (lf 12943601780884) (lf 12943601780884)) (node (lf 32401366673) (lf 12530313882670) (lf 32401366673) (lf 32401366673)) (node (lf 32409243311) (lf 15350796683314) (lf 32409243311) (lf 32409243311))) (node (node (lf 14433815) (lf 218023) (lf 14433815) (lf 14433815)) (node (lf 8740691487) (lf 45118494) (lf 8740691487) (lf 8740691487)) (node (lf 65385161) (lf 27674057786) (lf 65385161) (lf 65385161)) (node (lf 34021435093) (lf 17618528405512) (lf 34021435093) (lf 34021435093))) (node (node (lf 15692244011652) (lf 44089411) (lf 15692244011652) (lf 15692244011652)) (node (lf 8036632797480068) (lf 14183076237342) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117349) (lf 15344343197704) (lf 117349) (lf 117349)) (node (lf 13378667733366844) (lf 8389851421921360) (lf 13378667733366844) (lf 13378667733366844))))) (node (node (node (node (lf 34315) (lf 8918858818762940) (lf 34315) (lf 34315)) (node (lf 15829952974470) (lf 13770115551286) (lf 15829952974470) (lf 15829952974470)) (node (lf 14112033289) (lf 28479367198) (lf 14112033289) (lf 14112033289)) (node (lf 60132005) (lf 15346491738124) (lf 60132005) (lf 60132005))) (node (node (lf 27022144137) (lf 210207) (lf 27022144137) (lf 27022144137)) (node (lf 25681548943) (lf 14179335445520) (lf 25681548943) (lf 25681548943)) (node (lf 14918915599) (lf 13217538539566) (lf 14918915599) (lf 14918915599)) (node (lf 121453) (lf 15349988228134) (lf 121453) (lf 121453))) (node (node (lf 6581131785) (lf 218445) (lf 6581131785) (lf 6581131785)) (node (lf 16930540709030) (lf 23125344280) (lf 16930540709030) (lf 16930540709030)) (node (lf 6128983214411523092) (lf 24474861622) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 15195230801) (lf 15350799829054) (lf 15195230801) (lf 15195230801))) (node (node (lf 30235) (lf 219517) (lf 30235) (lf 30235)) (node (lf 25819966638) (lf 17478134029342) (lf 25819966638) (lf 25819966638)) (node (lf 128667) (lf 8742242753765440) (lf 128667) (lf 128667)) (node (lf 33354359) (lf 8175713477752852) (lf 33354359) (lf 33354359)))) (node (node (node (lf 18092549) (lf 34291441343) (lf 18092549) (lf 18092549)) (node (lf 10492233332311050) (lf 28505325652) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 7614145052117128) (lf 25814978624) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62770855) (lf 34418268172) (lf 62770855) (lf 62770855))) (node (node (lf 44899979) (lf 207143) (lf 44899979) (lf 44899979)) (node (lf 20905770115630) (lf 8738250581634064) (lf 20905770115630) (lf 20905770115630)) (node (lf 8389164252630158) (lf 16517147189302) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408718029) (lf 14525355555882) (lf 32408718029) (lf 32408718029))) (node (node (lf 75283) (lf 210267) (lf 75283) (lf 75283)) (node (lf 16524801579) (lf 20426290200) (lf 16524801579) (lf 16524801579)) (node (lf 6165082517612825622) (lf 33333244000) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34557252305) (lf 16385220598864) (lf 34557252305) (lf 34557252305))) (node (node (lf 17055249) (lf 26212352024) (lf 17055249) (lf 17055249)) (node (lf 34544647869) (lf 14043220831262) (lf 34544647869) (lf 34544647869)) (node (lf 33880910028) (lf 16520084242508) (lf 33880910028) (lf 33880910028)) (node (lf 16267915833) (lf 34409052208) (lf 16267915833) (lf 16267915833)))) (node (node (node (lf 51726981) (lf 34559353537) (lf 51726981) (lf 51726981)) (node (lf 31859235493) (lf 11976528378896) (lf 31859235493) (lf 31859235493)) (node (lf 8247326714725514) (lf 25817075776) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33481412265) (lf 34397005326) (lf 33481412265) (lf 33481412265))) (node (node (lf 14038137640068) (lf 201017) (lf 14038137640068) (lf 14038137640068)) (node (lf 32527967890) (lf 8951006083193872) (lf 32527967890) (lf 32527967890)) (node (lf 15192072781) (lf 32257400928) (lf 15192072781) (lf 15192072781)) (node (lf 15195756111) (lf 29977240624) (lf 15195756111) (lf 15195756111))) (node (node (lf 24333593221) (lf 202089) (lf 24333593221) (lf 24333593221)) (node (lf 25819441324) (lf 26887622686) (lf 25819441324) (lf 25819441324)) (node (lf 25473621) (lf 17066889363510) (lf 25473621) (lf 25473621)) (node (lf 16271074901) (lf 7329637663262728) (lf 16271074901) (lf 16271074901))) (node (node (lf 39217809954) (lf 27700010014) (lf 39217809954) (lf 39217809954)) (node (lf 5840189336398889988) (lf 33855403038) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 6381115388755739682) (lf 8883532683341908) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 32831035) (lf 7331843665856572) (lf 32831035) (lf 32831035)))) (node (node (node (lf 70153) (lf 220075) (lf 70153) (lf 70153)) (node (lf 8468585999) (lf 13216725893136) (lf 8468585999) (lf 8468585999)) (node (lf 31863445133) (lf 17069854748748) (lf 31863445133) (lf 31863445133)) (node (lf 8742248285049000) (lf 29973573668) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 27829019279) (lf 198981) (lf 27829019279) (lf 27829019279)) (node (lf 93751) (lf 14588952198168) (lf 93751) (lf 93751)) (node (lf 32401363601) (lf 17478134035502) (lf 32401363601) (lf 32401363601)) (node (lf 34288293583) (lf 29979867192) (lf 34288293583) (lf 34288293583))) (node (node (lf 48050839) (lf 199029) (lf 48050839) (lf 48050839)) (node (lf 8471211551) (lf 45137950) (lf 8471211551) (lf 8471211551)) (node (lf 63069) (lf 33317503034) (lf 63069) (lf 63069)) (node (lf 34022484693) (lf 8599298724896776) (lf 34022484693) (lf 34022484693))) (node (node (lf 10347922430116870) (lf 34142507134) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 27041351) (lf 17069305270302) (lf 27041351) (lf 27041351)) (node (lf 27576869) (lf 15347295998984) (lf 27576869) (lf 27576869)) (lf 34560407277)))) (node (node (node (node (lf 75397) (lf 17076903487) (lf 75397) (lf 75397)) (node (lf 31317117577) (lf 25795002403) (lf 31317117577) (lf 31317117577)) (node (lf 5912387943877872648) (lf 17483234322462) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27577927) (lf 29967278092) (lf 27577927) (lf 27577927))) (node (node (lf 71179) (lf 218399) (lf 71179) (lf 71179)) (node (lf 32128196263) (lf 12392897469456) (lf 32128196263) (lf 32128196263)) (node (lf 6020685853485732878) (lf 17478146128942) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195228749) (lf 15972892725286) (lf 15195228749) (lf 15195228749))) (node (node (lf 12853769) (lf 218447) (lf 12853769) (lf 12853769)) (node (lf 16257413687) (lf 8456226920750104) (lf 16257413687) (lf 16257413687)) (node (lf 8600134121530564) (lf 13769712373824) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 12955629021876304) (lf 16247776925758) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 31253) (lf 213375) (lf 31253) (lf 31253)) (node (lf 17480567057582) (lf 26890768414) (lf 17480567057582) (lf 17480567057582)) (node (lf 25475661) (lf 8458294947518536) (lf 25475661) (lf 25475661)) (node (lf 33353271) (lf 17618535745572) (lf 33353271) (lf 33353271)))) (node (node (node (lf 9710085) (lf 9024756338244798) (lf 9710085) (lf 9710085)) (node (lf 23399061130) (lf 33874049120) (lf 23399061130) (lf 23399061130)) (node (lf 8177645701662856) (lf 32257429616) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 119401) (lf 15347297571854) (lf 119401) (lf 119401))) (node (node (lf 7118946179815563) (lf 204075) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 7933290003) (lf 17474107503632) (lf 7933290003) (lf 7933290003)) (node (lf 13040393805) (lf 32257400890) (lf 13040393805) (lf 13040393805)) (node (lf 32408705709) (lf 14527771484202) (lf 32408705709) (lf 32408705709))) (node (node (lf 40708755) (lf 207763) (lf 40708755) (lf 40708755)) (node (lf 5660817894048289818) (lf 14588955371544) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126681) (lf 17349567641712) (lf 126681) (lf 126681)) (node (lf 17624595028176) (lf 16798749354088) (lf 17624595028176) (lf 17624595028176))) (node (node (lf 33305) (lf 47203870) (lf 33305) (lf 33305)) (node (lf 34410429628) (lf 16517131430942) (lf 34410429628) (lf 34410429628)) (node (lf 65119) (lf 8742244364378188) (lf 65119) (lf 65119)) (node (lf 34559356649) (lf 34422185008) (lf 34559356649) (lf 34559356649)))) (node (node (node (lf 10228231) (lf 17695061958848) (lf 10228231) (lf 10228231)) (node (lf 16243074880676) (lf 13213483678736) (lf 16243074880676) (lf 16243074880676)) (node (lf 10354461197) (lf 33333268600) (lf 10354461197) (lf 10354461197)) (node (lf 33481411273) (lf 15347299144724) (lf 33481411273) (lf 33481411273))) (node (node (lf 73231) (lf 210235) (lf 73231) (lf 73231)) (node (lf 32932981427) (lf 17336668045328) (lf 32932981427) (lf 32932981427)) (node (lf 13040390673) (lf 17074687635568) (lf 13040390673) (lf 13040390673)) (node (lf 17074802255) (lf 28371355696) (lf 17074802255) (lf 17074802255))) (node (node (lf 12389946041476) (lf 200045) (lf 12389946041476) (lf 12389946041476)) (node (lf 97855) (lf 44089374) (lf 97855) (lf 97855)) (node (lf 25473609) (lf 25795002426) (lf 25473609) (lf 25473609)) (node (lf 16271067733) (lf 14311925768200) (lf 16271067733) (lf 16271067733))) (node (node (lf 30781297317) (lf 32263430174) (lf 30781297317) (lf 30781297317)) (node (lf 30791799493) (lf 14182002491422) (lf 30791799493) (lf 30791799493)) (node (lf 117443) (lf 17486992433248) (lf 117443) (lf 117443)) (node (lf 66451179) (lf 17623910766652) (lf 66451179) (lf 66451179)))) (node (node (node (lf 9293625259201030) (lf 206089) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 6319525391) (lf 22586376208) (lf 6319525391) (lf 6319525391)) (node (lf 31864494733) (lf 17345001093198) (lf 31864494733) (lf 31864494733)) (node (lf 28628523) (lf 14527769911332) (lf 28628523) (lf 28628523))) (node (node (lf 7259957204161670) (lf 209223) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8470687255) (lf 17337741753368) (lf 8470687255) (lf 8470687255)) (node (lf 16520780026000) (lf 7261747920015406) (lf 16520780026000) (lf 16520780026000)) (node (lf 34288279215) (lf 32002333752) (lf 34288279215) (lf 34288279215))) (node (node (lf 78361) (lf 211321) (lf 78361) (lf 78361)) (node (lf 17062196767) (lf 34136456222) (lf 17062196767) (lf 17062196767)) (node (lf 6237280849675981850) (lf 17488066179130) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33484548789) (lf 17612086978572) (lf 33484548789) (lf 33484548789))) (node (node (lf 5299825684776764422) (lf 28505364564) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 54366919) (lf 14595931543582) (lf 54366919) (lf 54366919)) (node (lf 30722629) (lf 15349980363784) (lf 30722629) (lf 30722629)) (lf 34023004861)))) (node (node (node (node (lf 99975) (lf 13449173378055230) (lf 99975) (lf 99975)) (node (lf 31182900360) (lf 17068653080640) (lf 31182900360) (lf 31182900360)) (node (lf 27030030985) (lf 34124382238) (lf 27030030985) (lf 27030030985)) (node (lf 31247911) (lf 14525347691532) (lf 31247911) (lf 31247911))) (node (node (lf 19668491) (lf 202021) (lf 19668491) (lf 19668491)) (node (lf 16380782793894) (lf 8948807059921936) (lf 16380782793894) (lf 16380782793894)) (node (lf 32132931215) (lf 26890819656) (lf 32132931215) (lf 32132931215)) (node (lf 12815647313021004) (lf 34418281510) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 28089589385) (lf 217429) (lf 28089589385) (lf 28089589385)) (node (lf 21456599675446) (lf 14592728147992) (lf 21456599675446) (lf 21456599675446)) (node (lf 8600133718083732) (lf 17344198932552) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409246441) (lf 15972900589636) (lf 32409246441) (lf 32409246441))) (node (node (lf 16530959) (lf 221567) (lf 16530959) (lf 16530959)) (node (lf 8740698673) (lf 47235102) (lf 8740698673) (lf 8740698673)) (node (lf 32815701) (lf 8740319682144328) (lf 32815701) (lf 32815701)) (node (lf 65400503) (lf 8175715893671974) (lf 65400503) (lf 65400503)))) (node (node (node (lf 39129733) (lf 34560932593) (lf 39129733) (lf 39129733)) (node (lf 31452649098) (lf 10464695693328) (lf 31452649098) (lf 31452649098)) (node (lf 20223499) (lf 23397954606) (lf 20223499) (lf 20223499)) (node (lf 12674635349150820) (lf 15349981936654) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 23257750155) (lf 203057) (lf 23257750155) (lf 23257750155)) (node (lf 10774259677545490) (lf 8950044010512400) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 15187877449) (lf 14045661927496) (lf 15187877449) (lf 15187877449)) (node (lf 34019318445) (lf 16246161070122) (lf 34019318445) (lf 34019318445))) (node (node (lf 76309) (lf 217441) (lf 76309) (lf 76309)) (node (lf 17070651) (lf 17337741787160) (lf 17070651) (lf 17070651)) (node (lf 108183) (lf 13218592358454) (lf 108183) (lf 108183)) (node (lf 30729779) (lf 34421718636) (lf 30729779) (lf 30729779))) (node (node (lf 49729) (lf 26220194846) (lf 49729) (lf 49729)) (node (lf 38467) (lf 25786610718) (lf 38467) (lf 38467)) (node (lf 12391577405141072) (lf 17344989544526) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 17625670871272) (lf 13081949796408) (lf 17625670871272) (lf 17625670871272)))) (node (node (node (lf 39654023) (lf 201607) (lf 39654023) (lf 39654023)) (node (lf 89647) (lf 14587878456336) (lf 89647) (lf 89647)) (node (lf 14651005453) (lf 17341779867702) (lf 14651005453) (lf 14651005453)) (node (lf 33483510441) (lf 15972888006676) (lf 33483510441) (lf 33483510441))) (node (node (lf 10615529999) (lf 198973) (lf 10615529999) (lf 10615529999)) (node (lf 25414683285) (lf 11977602120728) (lf 25414683285) (lf 25414683285)) (node (lf 32401366733) (lf 14042978097198) (lf 32401366733) (lf 32401366733)) (node (lf 6597710796860988462) (lf 31733897264) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 14592727393412) (lf 203119) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062723131) (lf 34135407646) (lf 17062723131) (lf 17062723131)) (node (lf 31765017) (lf 14183076237370) (lf 31765017) (lf 31765017)) (node (lf 13097123365570644) (lf 7331286930716680) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 30783396517) (lf 26218156078) (lf 30783396517) (lf 30783396517)) (node (lf 8036632798268098) (lf 17068231524382) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124651) (lf 29973587492) (lf 124651) (lf 124651)) (node (lf 129661) (lf 8600955240108094) (lf 129661) (lf 129661)))) (node (node (node (lf 22722974343) (lf 197903) (lf 22722974343) (lf 22722974343)) (node (lf 14910510607) (lf 17477333482512) (lf 14910510607) (lf 14910510607)) (node (lf 8317833031813260) (lf 32256352352) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 65919723) (lf 16385209064484) (lf 65919723) (lf 65919723))) (node (node (lf 74257) (lf 216393) (lf 74257) (lf 74257)) (node (lf 5588619561984091158) (lf 14041361717272) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 109267) (lf 14179591298094) (lf 109267) (lf 109267)) (node (lf 8953355324464302) (lf 14318905892924) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 20574972553) (lf 219513) (lf 20574972553) (lf 20574972553)) (node (lf 17062190623) (lf 13217510218782) (lf 17062190623) (lf 17062190623)) (node (lf 128733) (lf 14044568262720) (lf 128733) (lf 128733)) (node (lf 32943483573) (lf 17618529454092) (lf 32943483573) (lf 32943483573))) (node (node (lf 31052354215) (lf 33874073724) (lf 31052354215) (lf 31052354215)) (node (lf 54365831) (lf 17344721098782) (lf 54365831) (lf 54365831)) (node (lf 64344805) (lf 15352396292104) (lf 64344805) (lf 64344805)) (lf 34560400061))))) (node (node (node (node (node (lf 5639) (lf 9024618900871356) (lf 5639) (lf 5639)) (node (lf 15829952975015) (lf 33337206904) (lf 15829952975015) (lf 15829952975015)) (node (lf 14112034313) (lf 17070110579742) (lf 14112034313) (lf 14112034313)) (node (lf 62245541) (lf 34418266120) (lf 62245541) (lf 62245541))) (node (node (lf 22722978441) (lf 212253) (lf 22722978441) (lf 22722978441)) (node (lf 25681548967) (lf 13217262764048) (lf 25681548967) (lf 25681548967)) (node (lf 14919441935) (lf 17488614063228) (lf 14919441935) (lf 14919441935)) (node (lf 62772907) (lf 29974093862) (lf 62772907) (lf 62772907))) (node (node (lf 12853775) (lf 212301) (lf 12853775) (lf 12853775)) (node (lf 33201942195) (lf 24204357656) (lf 33201942195) (lf 33201942195)) (node (lf 15725791765) (lf 17065815621678) (lf 15725791765) (lf 15725791765)) (node (lf 15195757105) (lf 16385215355964) (lf 15195757105) (lf 15195757105))) (node (node (lf 29031214216) (lf 213919) (lf 29031214216) (lf 29031214216)) (node (lf 34276212407) (lf 16516057685022) (lf 34276212407) (lf 34276212407)) (node (lf 108187) (lf 17068231540800) (lf 108187) (lf 108187)) (node (lf 8883330578753716) (lf 17617456232462) (lf 8883330578753716) (lf 8883330578753716)))) (node (node (node (lf 68101) (lf 34560929471) (lf 68101) (lf 68101)) (node (lf 14376785419) (lf 27431583820) (lf 14376785419) (lf 14376785419)) (node (lf 31325522569) (lf 17488066179102) (lf 31325522569) (lf 31325522569)) (node (lf 61197991) (lf 16247763818508) (lf 61197991) (lf 61197991))) (node (node (lf 44898955) (lf 200999) (lf 44898955) (lf 44898955)) (node (lf 15179472401) (lf 16516871413776) (lf 15179472401) (lf 15179472401)) (node (lf 8389164252632262) (lf 33333270648) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34019333805) (lf 29975146538) (lf 34019333805) (lf 34019333805))) (node (node (lf 27955371148) (lf 214359) (lf 27955371148) (lf 27955371148)) (node (lf 16525326907) (lf 8738251655375896) (lf 16525326907) (lf 16525326907)) (node (lf 42567) (lf 16521175818324) (lf 42567) (lf 42567)) (node (lf 34557254377) (lf 15972903735376) (lf 34557254377) (lf 34557254377))) (node (node (lf 49695) (lf 17343518406672) (lf 49695) (lf 49695)) (node (lf 17070649) (lf 24442858526) (lf 17070649) (lf 17070649)) (node (lf 58043085) (lf 14183617829964) (lf 58043085) (lf 58043085)) (node (lf 64868023) (lf 14316489170986) (lf 64868023) (lf 64868023)))) (node (node (node (lf 51714693) (lf 34560406257) (lf 51714693) (lf 51714693)) (node (lf 31859235499) (lf 8454714018508816) (lf 31859235499) (lf 31859235499)) (node (lf 53843595) (lf 23397974062) (lf 53843595) (lf 53843595)) (node (lf 33483510503) (lf 16247764342798) (lf 33483510503) (lf 33483510503))) (node (node (lf 27560059533) (lf 213303) (lf 27560059533) (lf 27560059533)) (node (lf 24474904210) (lf 7262018771392528) (lf 24474904210) (lf 24474904210)) (node (lf 13040392777) (lf 17069855797324) (lf 13040392777) (lf 13040392777)) (node (lf 8882779749193900) (lf 16797527500842) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 24333593235) (lf 202083) (lf 24333593235) (lf 24333593235)) (node (lf 34007775925) (lf 24471694366) (lf 34007775925) (lf 34007775925)) (node (lf 102039) (lf 8951011183467574) (lf 102039) (lf 102039)) (node (lf 8813030826419378) (lf 7328125834763272) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 26147) (lf 26222821406) (lf 26147) (lf 26147)) (node (lf 11428729413) (lf 25195550) (lf 11428729413) (lf 11428729413)) (node (lf 58983) (lf 17345794850900) (lf 58983) (lf 58983)) (node (lf 128635) (lf 34420609080) (lf 128635) (lf 128635)))) (node (node (node (lf 43855495) (lf 208131) (lf 43855495) (lf 43855495)) (node (lf 8468586023) (lf 17474107489296) (lf 8468586023) (lf 8468586023)) (node (lf 5984586550283110412) (lf 17343122044992) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 8460291869348008) (lf 15347303339044) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 27821153931) (lf 201023) (lf 27821153931) (lf 27821153931)) (node (lf 16792832795812) (lf 13764315331608) (lf 16792832795812) (lf 16792832795812)) (node (lf 32401365705) (lf 12530323844142) (lf 32401365705) (lf 32401365705)) (node (lf 34288819919) (lf 16247773780018) (lf 34288819919) (lf 34288819919))) (node (node (lf 14429703) (lf 219505) (lf 14429703) (lf 14429703)) (node (lf 17062723119) (lf 25814925342) (lf 17062723119) (lf 17062723119)) (node (lf 56988313) (lf 16520352668730) (lf 56988313) (lf 56988313)) (node (lf 34021435061) (lf 8177086256685064) (lf 34021435061) (lf 34021435061))) (node (node (lf 15692245060228) (lf 51204192) (lf 15692245060228) (lf 15692245060228)) (node (lf 101959) (lf 14595394670622) (lf 101959) (lf 101959)) (node (lf 28627557) (lf 15346490689544) (lf 28627557) (lf 28627557)) (node (lf 13378667731269692) (lf 17623379136592) (lf 13378667731269692) (lf 13378667731269692))))) (node (node (node (node (lf 4650039322884967428) (lf 9024618093459644) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 22726658697) (lf 14044993460278) (lf 22726658697) (lf 22726658697)) (node (lf 14114132489) (lf 16521157978142) (lf 14114132489) (lf 14114132489)) (node (lf 8601235784829092) (lf 15346760174604) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 7047339141565572) (lf 213279) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 32128196267) (lf 23123247120) (lf 32128196267) (lf 32128196267)) (node (lf 14918913551) (lf 23399022638) (lf 14918913551) (lf 14918913551)) (node (lf 16806894187) (lf 15350793537574) (lf 16806894187) (lf 16806894187))) (node (node (lf 10876099081) (lf 210255) (lf 10876099081) (lf 10876099081)) (node (lf 16930540709014) (lf 17065555587096) (lf 16930540709014) (lf 16930540709014)) (node (lf 32940337813) (lf 17479221967926) (lf 32940337813) (lf 32940337813)) (node (lf 15195230769) (lf 15352410447934) (lf 15195230769) (lf 15195230769))) (node (node (lf 15482395) (lf 221565) (lf 15482395) (lf 15482395)) (node (lf 17480567057582) (lf 24474840094) (lf 17480567057582) (lf 17480567057582)) (node (lf 8811378329097370) (lf 8883529998987328) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 31780407) (lf 17623363407892) (lf 31780407) (lf 31780407)))) (node (node (node (lf 5511685) (lf 34290392767) (lf 5511685) (lf 5511685)) (node (lf 23533541003) (lf 17483252431956) (lf 23533541003) (lf 23533541003)) (node (lf 8177095005538440) (lf 27425591372) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64868007) (lf 15346492262414) (lf 64868007) (lf 64868007))) (node (node (lf 53288587) (lf 197931) (lf 53288587) (lf 53288587)) (node (lf 20905766181904) (lf 8949356815739920) (lf 20905766181904) (lf 20905766181904)) (node (lf 8389164117101710) (lf 17066903007286) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32408717997) (lf 15349989276714) (lf 32408717997) (lf 32408717997))) (node (node (lf 13380115) (lf 212315) (lf 13380115) (lf 13380115)) (node (lf 8471209515) (lf 13214565826584) (lf 8471209515) (lf 8471209515)) (node (lf 111315) (lf 33870116960) (lf 111315) (lf 111315)) (node (lf 9023792654438608) (lf 34418303056) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 25443857) (lf 51204126) (lf 25443857) (lf 25443857)) (node (lf 50691260) (lf 14180660309022) (lf 50691260) (lf 50691260)) (node (lf 114271) (lf 17069842153548) (lf 114271) (lf 114271)) (node (lf 13237654830239832) (lf 16383181627440) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 6907426824589445) (lf 17695063011568) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31855037069) (lf 24196955152) (lf 31855037069) (lf 31855037069)) (node (lf 105037) (lf 26890817608) (lf 105037) (lf 105037)) (node (lf 31333388969) (lf 34418269198) (lf 31333388969) (lf 31333388969))) (node (node (lf 14041896524426) (lf 202041) (lf 14041896524426) (lf 14041896524426)) (node (lf 32528492178) (lf 14587881629712) (lf 32528492178) (lf 32528492178)) (node (lf 13040392721) (lf 33331146848) (lf 13040392721) (lf 13040392721)) (node (lf 17075330639) (lf 58486832) (lf 17075330639) (lf 17075330639))) (node (node (lf 28628560517) (lf 204137) (lf 28628560517) (lf 28628560517)) (node (lf 17343127578796) (lf 27424495646) (lf 17343127578796) (lf 17343127578796)) (node (lf 23374409) (lf 17479207796790) (lf 23374409) (lf 23374409)) (node (lf 16807945813) (lf 17614233421832) (lf 16807945813) (lf 16807945813))) (node (node (lf 20079518696452) (lf 28505319454) (lf 20079518696452) (lf 20079518696452)) (node (lf 5840189336935760900) (lf 34124362782) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 118501) (lf 8954176305952852) (lf 118501) (lf 118501)) (node (lf 33355323) (lf 8388199470112828) (lf 33355323) (lf 33355323)))) (node (node (node (lf 9290325648739332) (lf 198921) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14914708015) (lf 13766481711120) (lf 14914708015) (lf 14914708015)) (node (lf 31864494789) (lf 17482171612236) (lf 31864494789) (lf 31864494789)) (node (lf 120427) (lf 15349719267364) (lf 120427) (lf 120427))) (node (node (lf 27829018251) (lf 204101) (lf 27829018251) (lf 27829018251)) (node (lf 8470687283) (lf 20426275864) (lf 8470687283) (lf 8470687283)) (node (lf 16520780028104) (lf 7050091930091566) (lf 16520780028104) (lf 16520780028104)) (node (lf 34288293551) (lf 28369779768) (lf 34288293551) (lf 34288293551))) (node (node (lf 48049811) (lf 205173) (lf 48049811) (lf 48049811)) (node (lf 17062196791) (lf 32257400862) (lf 17062196791) (lf 17062196791)) (node (lf 63059) (lf 33855422522) (lf 63059) (lf 63059)) (node (lf 34022484661) (lf 17620139024392) (lf 34022484661) (lf 34022484661))) (node (node (lf 10351222040579618) (lf 47274051) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 20745735) (lf 17344184225822) (lf 20745735) (lf 20745735)) (node (lf 30726757) (lf 29966229512) (lf 30726757) (lf 30726757)) (lf 34560407229)))) (node (node (node (node (lf 99973) (lf 13449173917031518) (lf 99973) (lf 99973)) (node (lf 22726396040) (lf 25795003968) (lf 22726396040) (lf 22726396040)) (node (lf 5912387943877871624) (lf 32241664030) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27577895) (lf 15348370793484) (lf 27577895) (lf 27577895))) (node (node (lf 3938827) (lf 220447) (lf 3938827) (lf 3938827)) (node (lf 32123997839) (lf 7259957187075088) (lf 32123997839) (lf 32123997839)) (node (lf 6020685853485730830) (lf 24474900534) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16806894157) (lf 16247770634278) (lf 16806894157) (lf 16806894157))) (node (node (lf 10884489737) (lf 211285) (lf 10884489737) (lf 10884489737)) (node (lf 16255315481) (lf 12531143830552) (lf 16255315481) (lf 16255315481)) (node (lf 7755433910044820) (lf 25817038912) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 12955629021863984) (lf 16385215880254) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 31245) (lf 215423) (lf 31245) (lf 31245)) (node (lf 34141465774) (lf 27427641374) (lf 34141465774) (lf 34141465774)) (node (lf 32817757) (lf 14183080959048) (lf 32817757) (lf 32817757)) (node (lf 65400563) (lf 17623904475172) (lf 65400563) (lf 65400563)))) (node (node (node (lf 18098693) (lf 9024755801373886) (lf 18098693) (lf 18098693)) (node (lf 31452649643) (lf 34142485600) (lf 31452649643) (lf 31452649643)) (node (lf 104011) (lf 33331171448) (lf 104011) (lf 104011)) (node (lf 16270021223) (lf 29967802382) (lf 16270021223) (lf 16270021223))) (node (node (lf 72205) (lf 207147) (lf 72205) (lf 72205)) (node (lf 15450533427) (lf 7050087903559696) (lf 15450533427) (lf 15450533427)) (node (lf 15187877453) (lf 33331146810) (lf 15187877453) (lf 15187877453)) (node (lf 34019330765) (lf 15352405205034) (lf 34019330765) (lf 34019330765))) (node (node (lf 47000211) (lf 211297) (lf 47000211) (lf 47000211)) (node (lf 5660817756472759322) (lf 8740313239693336) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 111255) (lf 13218583966774) (lf 111255) (lf 111255)) (node (lf 17624595026128) (lf 34420670056) (lf 17624595026128) (lf 17624595026128))) (node (node (lf 49689) (lf 47220254) (lf 49689) (lf 49689)) (node (lf 67207870) (lf 17066889341982) (lf 67207870) (lf 67207870)) (node (lf 48671) (lf 14596203128910) (lf 48671) (lf 48671)) (node (lf 34559355625) (lf 8175717504284722) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 10231303) (lf 17694793523392) (lf 10231303) (lf 10231303)) (node (lf 16241060825228) (lf 13763241589776) (lf 16241060825228) (lf 16241060825228)) (node (lf 14649955853) (lf 33870139516) (lf 14649955853) (lf 14649955853)) (node (lf 33481411241) (lf 29969375252) (lf 33481411241) (lf 33481411241))) (node (node (lf 10607664647) (lf 212283) (lf 10607664647) (lf 10607664647)) (node (lf 24340417173) (lf 17474107523088) (lf 24340417173) (lf 24340417173)) (node (lf 15187874321) (lf 17349565544560) (lf 15187874321) (lf 15187874321)) (node (lf 17074789935) (lf 29981968432) (lf 17074789935) (lf 17074789935))) (node (node (lf 14588969297028) (lf 203117) (lf 14588969297028) (lf 14588969297028)) (node (lf 8740697655) (lf 32256352286) (lf 8740697655) (lf 8740697655)) (node (lf 31769177) (lf 17068231524410) (lf 31769177) (lf 31769177)) (node (lf 16807938645) (lf 34395414536) (lf 16807938645) (lf 16807938645))) (node (node (lf 24337795717) (lf 33337176094) (lf 24337795717) (lf 24337795717)) (node (lf 28641168005) (lf 14594320924702) (lf 28641168005) (lf 28641168005)) (node (lf 120551) (lf 17350626701408) (lf 120551) (lf 120551)) (node (lf 66975475) (lf 17624179203132) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9293625259201028) (lf 198925) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 14910510631) (lf 16515260801040) (lf 14910510631) (lf 14910510631)) (node (lf 31863442061) (lf 17482440047694) (lf 31863442061) (lf 31863442061)) (node (lf 29152811) (lf 15352403632164) (lf 29152811) (lf 29152811))) (node (node (lf 14179603914378) (lf 211273) (lf 14179603914378) (lf 14179603914378)) (node (lf 8470160935) (lf 17475181231128) (lf 8470160935) (lf 8470160935)) (node (lf 16520779501712) (lf 13767274434606) (lf 16520779501712) (lf 16520779501712)) (node (lf 8953355324476622) (lf 67223096) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 14955029) (lf 213369) (lf 14955029) (lf 14955029)) (node (lf 8470158879) (lf 24204827678) (lf 8470158879) (lf 8470158879)) (node (lf 114397) (lf 7261750335934528) (lf 114397) (lf 114397)) (node (lf 34021427925) (lf 6696456936770572) (lf 34021427925) (lf 34021427925))) (node (node (lf 24607806119) (lf 45137955) (lf 24607806119) (lf 24607806119)) (node (lf 60658375) (lf 27405621278) (lf 60658375) (lf 60658375)) (node (lf 30722597) (lf 14311926571016) (lf 30722597) (lf 30722597)) (lf 34560404205)))) (node (node (node (node (lf 75403) (lf 6885977045520137278) (lf 75403) (lf 75403)) (node (lf 31182899336) (lf 14595423774792) (lf 31182899336) (lf 31182899336)) (node (lf 31325523593) (lf 17074673999902) (lf 31325523593) (lf 31325523593)) (node (lf 27037223) (lf 15349981412364) (lf 27037223) (lf 27037223))) (node (node (lf 11286027) (lf 204069) (lf 11286027) (lf 11286027)) (node (lf 16378768215182) (lf 12531141733392) (lf 16378768215182) (lf 16378768215182)) (node (lf 32132404935) (lf 27427690572) (lf 32132404935) (lf 32132404935)) (node (lf 12815647716460620) (lf 28364529706) (lf 12815647716460620) (lf 12815647716460620))) (node (node (lf 28089588361) (lf 218453) (lf 28089588361) (lf 28089588361)) (node (lf 21456599675416) (lf 24199086104) (lf 21456599675416) (lf 21456599675416)) (node (lf 45651) (lf 27427651660) (lf 45651) (lf 45651)) (node (lf 34557255405) (lf 16247778498628) (lf 34557255405) (lf 34557255405))) (node (node (lf 5155429569463331854) (lf 26210221072) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740696625) (lf 32259498014) (lf 8740696625) (lf 8740696625)) (node (lf 47701) (lf 8951425916250184) (lf 47701) (lf 47701)) (node (lf 66973427) (lf 17617462523942) (lf 66973427) (lf 66973427)))) (node (node (node (lf 43324037) (lf 34560932545) (lf 43324037) (lf 43324037)) (node (lf 25412589221) (lf 11565310947344) (lf 25412589221) (lf 25412589221)) (node (lf 28089931) (lf 13217537490990) (lf 28089931) (lf 28089931)) (node (lf 12674084653025352) (lf 15350787246094) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 27552717451) (lf 204081) (lf 27552717451) (lf 27552717451)) (node (lf 24609384083) (lf 7191375148781584) (lf 24609384083) (lf 24609384083)) (node (lf 10892382737) (lf 14183100881992) (lf 10892382737) (lf 10892382737)) (node (lf 8882986311862476) (lf 16247771682858) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 22293011) (lf 218465) (lf 22293011) (lf 22293011)) (node (lf 32799291) (lf 17475181264920) (lf 32799291) (lf 32799291)) (node (lf 114375) (lf 8738942876680246) (lf 114375) (lf 114375)) (node (lf 6669628066400871474) (lf 16799554660462) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 25461265) (lf 17593374) (lf 25461265) (lf 25461265)) (node (lf 101059) (lf 26862449694) (lf 101059) (lf 101059)) (node (lf 52837) (lf 17482429022286) (lf 52837) (lf 52837)) (node (lf 17625670871256) (lf 15968178829368) (lf 17625670871256) (lf 17625670871256)))) (node (node (node (lf 43848327) (lf 201987) (lf 43848327) (lf 43848327)) (node (lf 6589011495) (lf 19352534032) (lf 6589011495) (lf 6589011495)) (node (lf 14649952781) (lf 44089402) (lf 14649952781) (lf 14649952781)) (node (lf 32407655081) (lf 16247765915668) (lf 32407655081) (lf 32407655081))) (node (node (lf 10615537167) (lf 199997) (lf 10615537167) (lf 10615537167)) (node (lf 32932981413) (lf 24199052312) (lf 32932981413) (lf 32932981413)) (node (lf 28105874065) (lf 24204853294) (lf 28105874065) (lf 28105874065)) (node (lf 34288819947) (lf 32002333744) (lf 34288819947) (lf 34288819947))) (node (node (lf 14592728181380) (lf 205711) (lf 14592728181380) (lf 14592728181380)) (node (lf 8740695599) (lf 23398997022) (lf 8740695599) (lf 8740695599)) (node (lf 56994505) (lf 26868748346) (lf 56994505) (lf 56994505)) (node (lf 34022484723) (lf 7331424369671176) (lf 34022484723) (lf 34022484723))) (node (node (lf 12392635386500) (lf 26894749768) (lf 12392635386500) (lf 12392635386500)) (node (lf 7473132551373956) (lf 17343110479902) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120515) (lf 58500656) (lf 120515) (lf 120515)) (node (lf 16807942717) (lf 17620154753092) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 27017941639) (lf 206095) (lf 27017941639) (lf 27017941639)) (node (lf 8468057615) (lf 11980312173584) (lf 8468057615) (lf 8468057615)) (node (lf 8318658068976780) (lf 33330098272) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 62248651) (lf 16797525927972) (lf 62248651) (lf 62248651))) (node (node (lf 2285640201) (lf 218441) (lf 2285640201) (lf 2285640201)) (node (lf 5588619561984085014) (lf 14591117535256) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108227) (lf 8458428896812078) (lf 108227) (lf 108227)) (node (lf 8953355323415726) (lf 14527776202812) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 20574709896) (lf 199555) (lf 20574709896) (lf 20574709896)) (node (lf 5730834862954798110) (lf 13767268129822) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 113307) (lf 14182007217216) (lf 113307) (lf 113307)) (node (lf 8883537143515348) (lf 8388193027661836) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 24607805063) (lf 26218119214) (lf 24607805063) (lf 24607805063)) (node (lf 60657287) (lf 17482160576542) (lf 60657287) (lf 60657287)) (node (lf 61196997) (lf 15972884860936) (lf 61196997) (lf 61196997)) (lf 34560391869))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2d5467ad85a27ac85ba7a594d67b69e86017855281b9ec21dd8bea283910a1e7828a22f9ed23038d020f1863300984750a2de86154a06e7b094d67b68bea55185ba7a5805e1dd8a0e1689eb27ad910a1e7825e39e9eaa7a9a11a43b8c0e0f1802261790b644191724b6828a3ad817218c8555617c13255185ba7a585a27ac825e5359eda39e838e7ad915e460a0be116857682c8cee1789ebe7b59ea2316852a104510b0978e7a0e391da47790b6431918244292de66e857543bdec27a19ed224188be617455355185ba7a5805e1689eb209794d67b68e7a0e39eb611f849a0ed83ba1a29ea68469ed233a81322f7845a457916642d90c243b91064a992da462857a15da0b21789ebe7a8855222788be7b0877e1f28a0a66eceb618b8289154ded27aa8d3605d9fe6154852a61f55475359eda7aaa10e7b08bea5518c023039ece7b48e1e66e9e8624188be64f847e7a9a11a66259bb02284960ef598b33a838a04c88be81255475359eda8439ec22fa87760f083ca11f8496126804e0249ea68469e867b49e960e2813233a88be283845a1e7915e4bf91d9535cc1684794d67ae85be11f83c1535e11e82284861209e86535a1227a19ed28439ec224188be68854d7847a08a1209e861219ed23059eaa66294d684383ca7b0890600a88be8179eb21909ebe1469e8e092820255154d77a19eaa16c9eb67ac874a1909ebe146850e7a3824a7a8820217894d61c294d9662e146305a11e822848684284827aaa14e0568dfe11e9ed62eba1527a8838630d99ba16c9eb67ac874a84c998966ede867b4a10e7b0890622f99b9854c0ca104614f7a19eaa7a3824a080a12254a614b4c09175851e11e7aa84ba8509ea284d841200c80ca37f9e8e1389ed5850c4ba7aa84d6134a13f7b59e8e84ec15a37f613712e9eaa2eb8c5a11e9ed605684e27a3613317685e27a8840a10380322eb8479822cc160f083c6171808a822611f305a11e0f083c617185be0229e9684adeba849c3327a1611f8469ea60e28c167aaa11e842a12a7aea126830915e42d9eb645ca12f1d2855984adea68479ed233a8c16842a11a0e285be125a10e7a19ec204c88be2f8a04b8128459849dea6305867619484b27ac808a16c83c9847c49e7a1849a7aea11e848c5c6821611b7a99eaa80b84c684680ca7a3611f1279e861269eba30583ca024a085846dea67aa84ba80b84ca1048c5a7b5611700d82b94acd0d24ac598b6628559844d2fe452610f0268c1a0f2610b7b49eaa3818e1e7f99ece7b7a1073108f6e33261034a98d3583fce3e7b7598b45e83de454d0c24544d930f38c1a7b08c0e7b49eaa7a1890622f998a36460fb02283cd83dcc160f360f333a845583bc75215660eb3818df24149edd839cd7e33fccfa33f8b1d838c79a7b060df45d91ce15687023818e1e38490227b49ed633d8df1836dea67aaa02e13086067af607b09b858e024a079835c73e15660d345292fe45c60cf0b88625832d17215745973058e820f3802a16560c73a08f01830e0be1159e8633a849e7b460bf04c845182eccf67b460b74c0916182cc6461979eb21689eb982bc4723439ed582ae08246e60a74bf9195828c5a2565609f1df809a30687c1826ca0a2839ec2825c77e0268c1a1f160933408475823cac228d608b7a1a0870cc9e95820d2fe457607f4539302461607b0ae82aa0b68ac60c360770048575241c9062bd88f981cc88e23f50f749a90f581bc09a30683c581ac5e27ad60674aba0634b99139817ce82166605b3058e82166802a0f3598b0568c6a0f38ba230384727b485223878e66662528f430928e2e660573038e65814c4d2135a04f7a39ed60568d0e11c604b34da04745792fe4a95597163859200a8ba60f3558f3098c79364de867a3824a0809515362c4a23628ba236455830e280ae13a83e1446d32644641f3302900907bc1ee00c81f1268ce8216c8f09262c98a811958e2648966565498b262958e562896e560498b2629b2a25c9b31262c9a22629b21811c9ae265897e6d4558f563959225e957d810c0aa30b83e180fc43a10b8c02331603b3a08bfa3bf60370568d0211e60333168cf638059171949915809e0265a651fb4b291f980bdea27aa84be7a9602b5ca974231d973d809d6b231d96ad336ce5a335ccda2e78cd5212c516808483721288362a560233438df576addae76a8a9570edc3a70f8a95807cb761ca9ce121ac7ee1fc8419217c86a299885d342c77e2898c121f24d073428d062c7601b2b38309805cace0c3601349c8c8b4c39231321cc8a2df8c85803d30e49c600b21c88c548ac89225750db4369229801cb721fa888626d895137fcd0e11e4dfb37f8bae37e60033d287257ffcad20c3431344a92824cd42ff0c48a6e0bf5ffb33a8d317fdc52e1065ff32fe8cc5353cd4e35c8bc57fbcaba18b8f617fade960bb9eb57f9ded67b48e0e7aa415305281522c75fe32e880920f344f70e284f619184557f7c3820e75fdb0218199) (ReplayFast.packedGroup 6 0x53fc28a0e8858d11fdeb60a2847e0e8812a11ca02e7a89ea60e294fe7ac85e25439eba1269ed233a845a458916642e90c2453918a0f783da2e3a075543c65266c54ff0a2847e0e8812a00f847280b9ea27a9838a54395267ae858e16685da2ec83de452914e42d90ba45c916253f845a33b9ed5549c28a0e8812a00f847280b9ea27a9838a1269ed233a845a45890ba45395230f785da163550f0a2847e0e8812a00f847280b9ea60e28b8a116915e42d91967aa858e81e85da1d5950b7fa863553fc03e11c9ea67aa874a66d855a38199b2163859a1918bba7af870e37c54d72ee8df142ccfbe7b44d9316ba06a7ac447f11ca02e11f463315da07e0f6447f11f9e8e7aa820e09494fd120d0b2007447f11c9ea664481467a1847e7ae9916535447f0a299120ec98720c99e9511cc28a7aa9eb611f84820ec84721d2873e7ae9ebe61c85be1689e967b69eb20978e7a0e386327a8a142178857646190ba45383de0f68c3602b9ed67a3851e84e46337ad9eaa11c873e7af847e0a28422143846a11b814e0568d023439e860929e8e7f98e66080952111cc47e7aa84727af86327a8850e364814e0569e860929e8e08094fe1389ed6541cd0e11b4d9311c9ebe18c9ea21438d9118cc4727af848211f9eb67aa86321789eb216885b27aea1427b6950611a84761478cde3409ed27f98bde3ef9105541deb618c85e27aca142176838611f9eaa00f814e056859e7a19e8e2ee820211b8556834a08d18cc4727af847e7aa8632053815a7a1824a7a3820213494fe543870a54146330e184727af9eb67aa8d9212e851e1469e8e823914a42d917215686327f94d9311f846911cc47e7ad9eaa36490b645284727a8838613385e682183de0f68c3602ba04d11cd50a5498472053815a553447311f828a7aa8472656994e0fb952911cc28a1089ece11f9eaa3878e127b49ed6340851611c594f64883ee65655270a284227b3950a1aa848211f9eb67aa85da1779eb216885b27ae9eda3d59526653954e8229ed23878fbe65d99aa66b90921d8594f14480ca11c8bae106554f7a1828a1089ece11f9eaa7a3824a136820253f95221458e127b5552712085a27ae85ae7a5814e849550b36490b6452847e7ad828a7aa954e053815a7a1824a7a3820213694fe543a0865429ea210883ee1458e6e541908a1b79525553cd9242d914a553847e11d554f7ad828a7aa8d023439ed639984de1089ea20e185e630d83dd54ac4de82b4d9345c8d927aa814e0569e867a384da4d0c2021554d9345c9eaa18c8d923439ed67f984de1564d9345c828a12083ae11f9eaa11c84ba15685567f981fa14881967a382027a1463311fa091120c47e1208d9230083ce0229502148851a7af93427f98d0218c55037a19eaa7a3824a08095014d0c28a36484227a8848212e9eb67aa873e8514d93120847e7ad828a7aa9ece10e850e0fb85167af992e7b5873e1778e1264d9eb2652859639b9eda4268f56653448311f828a8149ea21089ece12084723408d0e7f9a109120cd9211fdeb60a29eaa11f84820e89eba7a1874a4d0954e00c84660569e8e847824a0809ea254a84da138a1367af9ed683a841a15885da45e949e430919e552835618d554f4d09eaa1209e861219ed20a283a26709ea21089ece387a1567a3824a080954e37f8e65855d9c27a884824d080ca09581e1670d3427ad847e7ae84860a283a20ea83d210e8dfe670614f3108e4661660c70e185e215c59c30e19eaa1d29ed20a29ed67f98c36135855a67099b645c8cba39a90b6425914a67183de3ef85e27b6a0c67ac53437aa9eb611f9eba1d2848612e934214885121469fe67a89ebe851c55a834a0854d0c4ba7aa9eb611f9eba1d284827a1828a0e884867a3824a0809342155917242d914a8239ea210885167f98e66553608f12ea08602b9ebe82383e184cd14a4bfa12345c8555364c0260538d91847e052120a11b7a19eaa7a3824a08084d254a60537aaa052644610b399994982fe09e7b060ab0e184ba0f783e217b80ae7af851a7a3608f30d851e7b5608b053a091821c4ba0e185e60f783da30d80ae7b585227a3558f3ee8d827b78e0638f8e4e7b59ece3d5958d812c146688c20e7a359bb2828a0e7b098af1df87cb23b87c9626c7762fa8a0e1e7587302485ba0f3586f42d918215d586b4bf91810a2c28a7ad501f414871d403d00e2be901d618c77e1f2585f0348a95616d05237c54d77ac85ae82145533108ccd0a2c5527a1828a0cb9eb94b7cc4233251df47790ef4af92dd154deaa0a29eba1d294d67b6808a43b84821279ea68469ed20e28fbe15483ca6169e9616b9eb2194a0c282a8685616c28a0ca9eb9551c89e066510734c855a85292a9154ded27aa8c020ee9ece38798a6626855262b50ef7aa828a7ae874a5359eda0f18c023039ece7b48e1e3ef986a6169872154d09639c428b5359eda6fc954616e9e967ad828a02284960f1a06e3009ec27b38a0e3d59862823986d)) (q (ReplayFast.packedGroup 6 0x7aa914a45390b642e9172458845a04c9e86125849e7ae9fe684b425b0a283a2005843a7ad847280b9ea27a9838a7aa8c4209685da0f7914a45390b642e917245883d67a381361168cea7b4849a1279eba7a1a11a092874a080870a55043d70a283a211ca02e7aa853218c875666d8036156870e1668e06535425b0a2843a11ca02e7a9838a096a0c20f5844e26843d70a283a211ca02e7a9838a096858e09b9e961168cea7b4849a127a129096c28a10e801611c9ea27a9916242e914e5609e8e14c828a0e885922ee805f8539edd005c28a10e9eb611ca02e7a89ea60e29eaa2e28b9230d9ed611f801617685e20f585e67ac9ebe268915e45990b6430917242f85861d29eba12594fe7a1825a09b8132007805e7a549a30a283a211c9ea60e2845a04c81361649e867a38bba3a0849612785327b69eba7b4a14e3ef900e67145877ad9ea200585e67af85e27ac85da0a2847e0e88c367b581de11ca02e7aa855607e9a2214c858e00d81e1005c28a11f83a27a88c367b58b8e10e9eb611ca02e7a9838a161800e005813204d83da7a19e8e452914e12590b642e9eba45c9162461a0c215d86467ac9ebe7b7853218ca14e00d8bba16645870a2847e0e883a67a88c367b58c222e48b8a2df9eb6077847280b9ea60e29eaa548845a7ac915e45890b642e917246591da45383da00080a202b9e8e18c9ebe1cf8586156863a18d9e963818f520ba826e0ada03e0128a0a201877e8384633077847280b9eaa14c875615581fa078458709e847280b9ea60e28b8a116915e42d91967ad9eaa1cf950911fdea230d9ed63088b922e28b7e0a2843a3009eb611ca02e7a9838a7aa847e013808a02680920eb9e865409ec27a5991204c8532548845a7af9eb2457873e17990b645c9196476855a18e8e063d4a03e201879a2828a0e2689ed911fcb8e0a2843a300847280b9ea27a9838a0f3847e1619eba16898727ac9e96548825e0038631161c47e0a2843a30083ce7a88c367b58b8a7ad847280b9ea60e29eaa1d28586115845a82c800e04d9ebe0f69e8e14c914a42d917246596be15586570d48635161deaa7ad874a11f828a10e8c020f39ea211ca02e7a9838a457916242d90ba465914e18d83da00395227ac85ae7fa447f0a2843a30083ce7a88c367b58c3a3088b922e38b8a2df9eb611ca02e7a9838a6fc9bfa17883d61798d927ac9e9616885b27ae9eda11f865a19592a6011825a16182722f18cf63419ed22c88fbe435845a457916642d90c24b690be3ae828600750d77af9ed67b7905211c9ea66fd9bee05081362ba9e8e4978532435992a4ca90394a9c47280b9eb60a2843a3008b8a7a88c367b583ce1789eb21689eba7aa874a1799ebe1769ea60e2859e2ee92a642d915e11681367a38532853877264652a77aa9eb60a2843a30083ce7a885e27ac85a27ae874a3649e96077847280b90b345c855607e83320659e8511fdeaa1d284727a9838a0cc84567a1915e42d91ba4a592da1a1994e42c41df5498b8e5439eb2077802611ca02e7a8828a7aa9eb610e8c020f385ae16885b27a59eba7b6874a11f915e42d91724a592a64b6855607e99165498b7e30d9ed65539e8e0809e86069889e6539ed23ef8d39653ccf666e958e3ae554f051a125549d50e7ac8026077828a10e8c020f385a211c85ae7a595267a8954e7a9591700981de0a2843a30083ce5439eb216885ae7a5952611c9ea27a98b8a553d5827a3814684a447f549847e04a847280b9ea27a9838a114845a82c8b8a33b9ebe560952b7b585327a355275439eb2077812a009847280b9ea60e2914a45390b642e92964b691621168b822e58cde33a9ed230383ce16b85a216c9eb67a59eda563a12a66e8eb9543c1de04a847280b9ea27a9838a543914e42e9162461845211686522e58cea7ae9ed230398727a59eb609785e215d550f04a952211ca02e543552311ca02e7a89ea60e28b8a2e3845a458916642e90c27ad914e4629525077c12a11ca02e7a89ea60e281de7ac8702458916642e90c2453918a5488b8e7ad9527178a0760f6552311ca02e04a81de7ac870245890ba453950f7a89ea60e2a06a0f7470311c9ea60e2a0c2116865233a9eba1269ed1077c12a11ca02e7a89ea60e2950e07787027b484b233a81461169e8e473d16645495811c0c1de5439eba0a283a211f812a00f847280b9ea27a9838a1279e8654884727a9838a7aa914a45390b642e9172458a0c2116864633b9ebe7b585327ad9e8e1d29341077d50e7ae847e04a847280b9ea27a9838a7aa8b8a3088c361169ed6457916242d90ba7ad9172473874a156855638195267b4849e33d9e860809e8e077853237b9ebe40886461798701549c47280b9ea60e2812a2e2845a45790b645c9eaa5439eba7ad874a1558d1a81284b1543c47e04a803e11ca02e7a89ea60e29eaa125849a7a19ed233a845a457916242d90ba45c914e53f85da0f783da7ad8c3602b9ed67a385327af873e0888555) (ReplayFast.packedGroup 6 0x34d8c8622788be201a0bd2e4c4727a9825a8369eb21c086527ae9eaa1329ed61309ebe0a280161089ece7ad8f523d59eda7b78ff21d6905242847030a283d60e885975c8834e689447f7aa87567ad43d700584727a983d633a8cee7b49ed6303847e0f3808a540852e644844a64c447f0f58b8a7ad84727a99eaa165844a130825a7af85da8369eb23a29eba1d2847d165c01611c9ea60f58cee7b58c5a33a9ed23378b8a0a284227b39eb61659eba16885be7ac9eda3a28f561779ebe14aa0ea648992638f8c39165c4727a983d633a9ed23038cee7b58cde2e58b820a280161089ece7ad9eaa1d285967af864683f8d827b78fba3fb86867b691c63d58eb21a7d0d24b8459700584727a983d633b9ed63168cea7b48cde14aa0ea83f99210f5c28a00584227b39eb67aa8b923099ed62f49eba1d283d61a7859616c87027af4bd30a280161089ece2e48c267b59eb611c9ea60e29eaa2f48d92644852a14b9ebe7a395021cf8136022845a0f3915e30390b67b491723878559364cbd27ad84727a99eaa13090b27af4bd32e48b8e2df828a00584227b39eb611c9ea60e29eaa16885ba16f9eb27a59eda0978f562f484c20969ebe176844e15d918242d92964b68d923214bd30a280167ad84227b385be7b68f561689eb22e48c267b59eaa2f49ebe14a992630e875a1d5991930ecf7a29a8f892f4deb611c9ea60e29eaa1cfa0b2177845618ea0a64574b9311c9ea67aa8b927ae8c3a7af84c23ae85a22f49eb13aec28a0059eb67aa8c3a7af84727a984c264483ee64b85de5659eb130ecb927ae80167ad9eaa30e9eb23ae825a1768e8a42cc75642c4e8b11c9ea60e285ba16f9e967b6825e39e986e3a250b364d875a7b74ebb0058b927ae8c3a7ac828a1089ece7aa8bd2644852614a95027b5808a38483ce81599492f4c28a00584227b384727a9838a16e85be7a59eda39e8bd23a290b64579286116801a2e64e8b0a280167ad84227b38f562f492964b68c82364ceb6201a09930ec6068284b930a280161089ece7ad9eaa1d283d61a785b27b68bd23d585967af860609687027b58e121568c7a45e89a34b992991c0c016181825a0a29eb61089ece7b68f5614a8c5a646992610680361678bba3a1a0ea3de909a648425b00584727a9825a7aa45970f584727a99eaa130a0b2165469f0f59eaa7ad874a11c9ea67ac865216584c211f9ebd165c28a0f583b27aa80167ad874a1089ece11c9ea60e2845645790b645c91ba15686863818e123878fba7b59ed233d8d8111fc28a00584227b39eb611c9ea67aa84ca7b599625b2844e65aa0fe39c909a65b99663d583567b6961617182fd113c01611c9ea67aa84ca7b58c5a12e828a1089ece387a0ba83a43d711c9ea60f59eb219499310f5deaa0a280167ad874a1089ece11c9ea60e283d67af84c2191991211583ee457859642d9eda45c91ba4a58bd215686863848e1e7b59ed23038cf656343d700584727a99eaa11f8606096c4ca1319ed67a3819731680ca7fd401711ca02e7a89ea60e2828a7ad843a30080160659eb217883de45390ba45891860969eba194a0c62e58455096c1de11c9ea60e298727a5825e15d8b9639e845a7b6813216fa0fa7a141df11c9ea60e2a0c21c0865204c9eba1259e85065c0167ad847280b9ea27a9838a0659ebe17983de45390ba45881de83086467ae84961269e867b4813233a8459077c28a11c9ea60e29ea280b80167ad81967af85e60f7914e42e916245290b64a591ba7aa873e10e8c0207785a216ca0b27ae9eda115a0f21a18b82337958e7b441df0a29eb67a881967af85e67aa873e11c9ea60e2a02e00583de45290b6465863a3d491721568e0645390ba45891da10e8c024f799120f3853a013808a02680923109e867b09e9680f8132201845a2e0a05a1e68a0e7b641970a2843a3009eb611ca02e7aa825a06581de1d29eba16899120f385320229501077c25a00581de11ca02e7a89ea60a29eaa1139eba11f83ae16b85b27a583d67b48cea18c90b642c447f11f99350f5dbfa0a2843a30081963108cf638e825a36089a23618b5611ca02e11383d61a79011268cb123e9905a2f18df237b878214c89511a7c43a3109052853909237b8532801a03d0f5c25a0a2843a0658e3a3008cf63618d822d5847280b844e31099364f88bc61608e8a40490521c8419709680160a2843a3009eb6077847280b9ea27a99eaa7b58cee0f5844e18c90b645c855607e869e06599351a7ded67aa847280b9eb60a2843a300825a0f59ea67a8801633b863242d917215581fa11381de11f81970eb85ae7a5819684a46330e2914a45783e2161c00e116447f644870a565444f168a0a2644870a64d43d711c9ea67aa87321d29eba7b785a20f3869e022809a3fe9e867b09ed27f98be2662425b0059eb611ca02e7a89ea60e29eaa0969ed633b83d60f8800e116915e42d91721d5847280b9eaa15685567f9849e0889e850f5c4727a99ed633b838a))) (q (q (ReplayFast.packedGroup 6 0xe085e682183de0f69ea62e28585017c016006842e7a887ca44c92fe457914a7ad9e9a7aa83820699ea680b805e7af873e0fa929a7ae405f0069ea21f291324bf9eb60059e9a7aa81a67a986327b5842e80b93ba61591364c0917645283821d5855a4a68e0612a8cf601783e23088c2e37c9ece414905e2fd8bc63328cce3a08aca3df405f0179e8e7ad80167aa801a10b81a680b98561d5929a12981467ae93ba02890c209b808601241a70179e8e0069ea21f291324bf92b645280167a69eaa0e08d0a056a0367af847a37f9fe63379ed61358c364a983de36c8732176871d017c01a7a887ca44c92fe45280167a69eaa0e084d213a80ae7a983e23428c3630b9ebe7b59ece343805d006c7ca44c92fe45780167a683820069ebe18183523a28c86069847a7a39ea64619ed6316840e017843d0d4c01a7af87ca44c92fe45780167a68382143852a14991ba7a9401b1f291364c0917644c92fe4579eb60059e9a7aa83821cf835217683d6155801a7a182027a381a614b85127b59ea633b813211641a703291c610f8409006deb60059eaa0d485da0f5873e1f291364c09176155801a0699eba4a6843e4719a21069cd0a7a99eaa0d485da0f587ca44c92fe45780167a683821918bd2114843e04d91c67a3401b7aa835217683d67ad873e0059e9a0e087ca44c913645092fe4c0926a4579176478855a1558e061c19ea64a79e8e14b9ed67f9801a33b84f6384845a7ae9ece7b780061288bf63db8ffa3dc9eda3628d8222788ee0699e954a7c20e7aa470714588da7f943537ad9eaa1cf80167a683820d484ba1c19ea614485167a393de7a188da7b49fe62f9855a4a783994f7d3de7aa48db340814e12484751c1c35212e9eb67aa873e1f2913244d91424bf930249a915e4669176478863a15685563d4801a14b9a21006ce067aa80167a683827b59fe633b84f6384845a7ae9ece7b7800600681323138bf63fe9e863318d8a201889e23b9ec22fc87950d4deb67aa873e0059e9a0e09bfa3429ea613087ca44c91364bf9302457919a45d863a15685563d48e0607e87060d49ed67f98cee13d9186384845a7ae9e8e7b39ede04c80ca07a8c4e2fd8ffa7a18cc636287ea236894d0d4c7067ad80167a69eaa3429ea6130873e1f291364c0917615581fa44c92fe45783820d49ed233a845a04d9e8e03281e10d4cc5a7aa8d0a7a984c27ad873e1f291364c091761568e06466855618d91324bf91ca33d83514a6d85661d868a61f47077aa8d0a7a984c27ad873e0059e9a1f291364c091761568e06155919a18d91324bf91ca457838204a845a3378cee7b58c5a0d4cdf240883521c14d0b7ad9eaa1cf929a4a99e8e342814e7a193df08092e31f2929e1554d0b7aa8dfe11e8d0234252a77aa815a80d8dfe342dfe634287c94a7e14a44d529b7aa84de136a13d471cc4e4714d8f4008c0636352973168df1476c1622c741a76269ec1067c19e00981a5360c26e16990d21668bba3a18d823fe8f7d471c0ca10651c32a48309364cc123c0463333b86312f4cd9210380362f451bb7b59e8e461ccee13e81361164d931f291324bf915e104840a316860636447cb0059e9a0e087c913ac0ae13a838246183e22df8b8a0e690b643151870e0914a45392fe4c09132458839a2e090c51f2c39a2e583962f99eda1f29ed1460d2be47050d73108df1434c26e16da05d431c13613a845918cc4ee30d8631430c32a7a543eb17983e942ecaca3308f811e7c77622f879d42de08244c50b349a91e13e2e11244c43eb139864611584522e2800e0fa447338284713dec7f20124ebb1dd8a0e1e6444f1318136113471f408871d3a2cbae2ee841a00d859d364ded67af84f733b84f5342d13685285590f5c4ba0f58c8700c803e1068bd32ec859d0f5c4ba2f4841a00d80ca1679e8e2ee84c60f54bd312e8bae316847a7b584ca7a947cb30180167a6804e01c806a0189ec27a59e861df8a261f24b970e08bee0e6470330b958111ccce234c444f0e084510f5c47a7a9428b2af8a95096c09628982b9077c09634240177aa828a11c9ea60e280161089eb67b383d6096844e7ae874a0779ebe191a0c2457916242d90ba45c855a1558e123879ed67b48c5a1279e860809e8e032852e7fd85da83741df7aa828a0059eb61139eba1d2825a0f583a21089ece11c9ea61c09e861279ed233a8e1e2f391061568fbe45c9eda42d915e0779eb21818b933a085911c0deaa0a280167ad844e7ae874a09683d61089ece11c9ea605b813212c870245790b645c855a3849ed6316852a33da0e91c0c25a0a283d60e8801611c9ea60e281de1169eb233b860616385927b580362ec847f14a8419113c25a0a283d600584227b39eb611c9ea60e29eaa12684967b49e8633a8e1e04c845a45790b645c8756156425b0f5828a00584227b39eb611c9ea67aa84c20969ebe176a0da1139eb211f8702194844a7ae849a1259ed27a18bce2e4863a46691a242e90c64aa929e) (ReplayFast.packedGroup 6 0x296d25229652034938a5947ad25629651034928a59220d20222050cf48188811f9d1ea1f942634408261007d0ce00750bf42f801d81fcc2e0f9c3860f958572d89855540cabe2d3950140ecb6a40e5fef3c79fed1eacb521ea4c632dd8c617accad27ac59c33e899c1461c38a461484b316884948acb7248a47bb1df87b91f1c77e1f14e8f2808e8d09dca0609d4a3b27e8a3928bc9fa28b4a3727e8a35226c78622647bf1df87bd1f0c77e1f049532dc8951200c78220049572dc8955253cb72253495b2dc8959257cb7225750732dd9071418cb76418506b2dd906981ec2da7ff50672dd906541bcb7641b589b1c39899548cf3e54860770b4830181acaca32d8f81816c7ee2a5605722188fd3d8d91a3d860530b185fd1eac9fa3bb87a9318cf46318604f3bb8eca4a9604b350991548fca920c152372dc87ea2a552130c1830e0a49931285c83e2a548cf2a789f22d28d2e1e3a04a285923e48d92824bd931a4848fce0cb88cd812cb4a0ca83263f388ce4c6921b4a0921980bdbee4c6600f3658e297fdcf327facf7e3e18ec62f450c343088217f9c1122165edf4bb8f5d7b6c2a265a5ed725d88293eacfaa3e98bc547dd2f647d5ecf3559ecd445d1d64455ed366c96cd7b3cd422f159b30d299b17b0cece3bc92a53d9cf664ba93234c98b6a4c89031462d2e64625ebf3ce9ebb3b78f7d7adcf9e2da86de3ca90317accf3a3e159733b78c3953fce2a2488d1a53f56cf65c834e5b35eab2dd8dce418906a2a28f4a1c681da5a05ea73c78f6561bcac661b5ea306280497a6c9f22855e971e39fc120ac7d220a5e8f41d9e873cc8f7d432c01e49a90c961bcef661b4a3327e8b5228c5bf727c827a2865bf32b38112095825205181a202380862168a8e0c05bef4a0923d487d3264875a233108ded671cb6a3c68da238c903a46e92c1670cb76670550327e9501102c9fa10259c341e8dd241a52c74b292c566eca6e2a48f7d66dcb56358900928acb5640247ab1ea8a2966cc37a5b6586f27e8b5261b4ed33b48bc54c2c9fa61b461b186930966bc2a60a5804966ac8862c7598b0a4804965dceca2f1461b4c392ed185c6162a4861965bd1124a093191d9d08a1d956175858f5d626cf4a6265163458a14a155596b0b699632b18305626cb7641f9899656c9f23a98a19653c93a07b54d706a94d5652c112805593732292ed64cc10203c8049463d0961dc4e8b3c68e8917ec5fa199918e46bd30e46b592b27c878e28459273e49139648cdde645591b46e92e9491d3264918a59645cf3e3d18bc528ccac628c59134cc92274b29225626cfa2419587f1a3877161dcaa22d289f23a98fca0ca8a1961bc2a228c58672ad8c763d9529b2da86fa4a658572aa89a62de56832728959585ca5220a55973ce8f7d0f0cc020f048fb27c8a9a2de8a16258878a23e558f076a00544bd1d644b554f0448ccd550cb1a40451934bd919154acf363cb8bc5549cfb23eb8bc5548ca023eb8e8d543c9fa2d38a31542c9fa28c55031e88a2953fc86e24054d705b82414f8c9fa28a527f4a0927d163c26e1634bd33288bd14f7cdde3798bc54b8cec63b98bc53afd0823cc8b763af8ed63e890624a9cdbe3718bc54a7cad20c1529b368903548ccad223651e32b28cb63e14d0b3429231472d26e46ed3264c8515f32d8e71452cb56358901544ecb6a3ca86f640c512b1fa8865443d30e4c250f348d8fca4bd9311430d2324c391f13dcd2f648d4e8b2da8f9217b9032360d30a342d30e4ca4c875a0834e6194c633109061317e00e4c24bd33cc8b763238bc63ec8dbe41848db0b683051f2c9fa3b88d062f1471f3af8ed62f147074a091291bfd30e443465749f92824be46330b68f4a18745ef3e48fc9161cf323ba840f2b08f7d0e7c0720e7440b2d387a228b43d73188c5e2a541a72ee8272166401b02f8411005c3d60059eaa0699ebe12e801a7ac9eb6177873e1f2913244d92fe4c091ca46686561bf43d77aa81a67af87460f543eb2fd8cc90f5deaa12e92e1017cbfe20d8cd1005c7ca7aa81a67af801a7ac865e7a9805e1449e8e0f59e86080812e0059e9a01885167b586427ae84ba44d913a4c092e645d90f215781763819fe6384889e340848e7b38bf636143d70699ebe0069eb21979ea6017851214586427ae80167a688da0f59ed27f98cde2f987ca44e92e64ab8d36227848a094819d017c1a67af801a7ac865e7a984ba0059e9a0e09ea217b83ea7a385227b58c3601783dd0fac0167a69ea20069eb20699ebe17b84ba0e080ae01783d90f5c14e12284750d4c382197a0f1069c0167a683820699ea2143852a1499ea67b59e8e46191664b9913a1f241a706983527a941a70069eb21479ed630da0aa017d14a4bf91321f2401b0059e9a0e09eb61f291324bf914a0069ea201781a67af83d67a9851a8239e8d0f5c1a67af805e0069ea20d4c7ca44c92fe0059e9a18c84ea54a41a701784ba0069ea21f291324bf915e4529eb60059e9a)) (q (ReplayFast.packedGroup 6 0x3e793218bfca6e2a388618bec7fa07589518aec1168ae62f747987958bcc9da09562ef0d096758bacb5635e90158b9c93a27962e301d81998b7c87224a62db0d9836e56762d735990154b5c99221c87d24b548cf26488cd3d8cf1e3d862d312da2cf80d84a58b2cdd2398600f346a00d8b1cf9a34b8fcd8b0c1be890e2420cf524f49393198afcfb241c62bb32f89da21762b73a99a490b9c6de1bd9795099c2660b962b38ab99cb67286fa1b9974d672d6f21ba99c98abe2aa1b786f65bd62ab1bb86d61bc979d8a6caae8a662a71108d6612a62a302598618a7c1da094564f3ca964d82fc7d282f51cb40e91ca2de629b2a88aba59a4c4b3128c462a562972c98a198a4d66e2ac9b89891cbfa89153234c88b798a3cc0e12783cd8a2cb761cb62873c68f1e55762831e39e9989fe02e17b56533c68f1e594627b3c68f1e6a762770838561646d91a7ad627382d91753d8cf627ad49c31fa89c2219626f04682da805604734da046116626b374906d899cf921baa0923609031898cdce82b625f374906988ccf3a88c53234c8926d0afcb5635888f10acc2be00a82b1896e18224b62573138419894c70a1d8624f0568049892d28e43362472fd900d890e16224b623f3e786e640c5fef4969fed65ec99e26a997988ec08261862371e18b1d88cd09a478622f373894d88acf3a4219e861c38f86419906e3b98c42549615b1b9a159889d52641847e70fb8431007c7e600762230fc842d887ccf62f1621b1c490657a1d0867a147a732c87a6215621714b8df5884ccc23e151e74799145883cde23768bc5882d50a4f8900a0a7a20730287c1880c8022a561ff4c18fc187eca1264dd9363d752fb3e691d147acf5e47a92f94c7c2ca6498f2a480932d46dc66646d931d87dc88e24061f30b5812187bc7ea25361eb0b6830d879cb4e5438a2e3a4878a7fa61e304682fd877c1120bf604b355a049876c87247451c329a91c1875cd622758e71874c08e1ef61cf2c588fd872cc121f161c71f49325870cad232e8f8586fc10e10f60db2c98a9a263878e83661bb075804986dc7c630288fd85be16e40661032e6a10186ccce647452833cc928186bc10e0bf61ab41d8fa2869cf3241861a309ea19f03682fd866c10e0c361973caa0c1864ccae2f1561747d925a585618f32f89da217843e025a18b306986180ec5ca80e85d5861ca920c361834899279377cc6a3d7471f3798dde1c7617f02f843185ed2264cc903985de02e3f05913248991240b6173270a10985bcb12240616b0fe8f4e31961673e4a14f3c6a14d858d226449615f3ea8b1d6fdce926fd615b3689035855cf9240b614f367902d852cf421608e8d851cae240b61434caa13f443a09184dcf9284bcf1a40b612b27c886621787ce1e291023228a11849cbb23bf60bb0b7a0b9847cf9e846cf1a40c494734189462265ea718b9ea5842c7ea25460ff22388f583cc0821ef56173a98c76585528b0b8928983ad91224860e31e39e9a230921648e60df24b991240d60db7a68c8a49c8b79430cb361e390c27a660cf4939335436d0da4b354d724994d623260c73c6a0c33e4903182fd2024cb903d82ec57e09d60b330487c182bc88625360ab06a87d224b4f13369892d3c1cf122e98f05804cbda7f752572c98ea62dea01228650cb4329255829c57e01260a33d29065826cbfe1f060932d28f9a19f8fc9823c3ee189608b0fda0cd7fadfea3d7608731d882d7fdc09a30683cd7faca5220856833e8906153fe04e418532721c89214c3c5ae10886214c0d3e24bfc0961f052f721b816e23152f336886f240e52e70fb8615235c8d62c752d736789214a6cf924a652d30ec83ae61852cb3ce8f814afc7ea21552b7049807a0208a354aac07a0208a2d4a8c2e20308a954a4c7b24f8528b0b780494a1cb6653f48fb2d888f91f2cec21f252834209fe9484cac6484526b2b49ff52f4d0822f450c72dc96810e7cbf20e744732f384710e1c386431479f2f8879d475c38a83c43db0e183d915dc38e15d45730e3857115ec38e15e43e30e183e10f7c3860f7445b0e28459114c38a11444570e284551e5c7761e5479b1dd87990e6c3820e649272d98925286c9f22864a1327c8a112decb622de50332da90310cfcb6e0cf50372da903540bcb6a40b503f2da903d24bcb6624b49232d9892124acb6624a43970e0839546dd1d646d524f4a0924d47ad28247a51134a0911147fd28247f50bf4b990bd439d2e6439519f4b9919d494d30249451bf4c091bd44dd30244d52674c092a9485d2ca4854e7f4bd8e7d480d2f6480525b4bd92f1492d30e49652074c39205098d30e098520f4c3920d474d32649251ab4c991a91f9d1d21f9526347492a1479d1d247950ff49a90fd43ad26a43a51a34af91a12e6d2fe2e648834bf8881120d2fe120525f4bf92b543ed2fe43e4e7f4b58e7d496d2d239f4b9b4a18b99495d2922e652534a28b992bad2622ba524f4998ae9492d25a2ba52074978ae9) (ReplayFast.packedGroup 6 0x34d880622789e189cdcd273e84e284861332dc8b7689c60cb1249cf67349cf23878b722a18a627739c5e07b823210d830e1c05dcf7319cf2734820e8ff52bb0d59c1a734849273d814e2dc8b7677398de4aea41e717a13273ca0ca73ea2733438c5a38060cb3878b722dd8ce21388c265c69a0236c81b6497a0c984ce41e7179cd22dd9dd673e84e25c6834e68552bb7349cc610c9dd673e8ce238384d64ae5dd72dc8b763438c4238058df2dc8b765ae990663b989606f9c5e07b818e08d98de25a9ced773c3567069cd21249cf6122814e2a08b762a19dce7759cfa14785167389cc61899cda1799775775cb762dc981612e9cde3388e0e4ae9846731850e1449ce2717873a243855a5f09cee45c876a396925e73c8c2636c5dcf12e9cd273d9c1a0539dce7759cf94aecb724ae5dcf14785227735dd72dc8ce23839dd673192bb30d8db24ae925e45491720f8855e02880ae07e81e67175dd71438512773dce20ce9c5d62cc6f662c54ef2dc98e225c98d5121cb7253994ea121898235a94ed74dcf863df8c8e4b85c4f3baa3b970bc6aa46e903562ecb725a181b6622560b17898b9538c0b607944872dc94ea539896a53843570e887020d583a22c08a862bb8a6270b86760c185c65829c267158486713901a3ef9cb3640834e5ad5c2f2a18a6270b83050d5c3a22a18a620d59c2e725c3061c05c2f16e9c36582c3a2582870370b83421c05c2f5aa836e56c560b0e88a86298830e0a39c2e4d796aa0dd960a5245c2f0d383464f394ea582c17a64c47030d396010d5dd36194835670b85ae0ca9c150d5c6520d58cee0e8849e7738752132870217185ae7759c962f78fbe38391051c0c7020ca9cb11c0c6762c08a862bb8a6216c901a0c1867e1c09609848d6860d3988d0d5c35674da1071949dcf76685ae0ca9cad74dc3a268843571d483560e894f619d8772688867e74d834e63e90966405d375ab90965ad5a2362f834e5a4470319f836e64043570e887523818356714849e79c8cea3878e227999e5a1c081fa08d9c9251fc136131916389c85551c0ddea2dc8a8629889ea2149c060c3822a0bd947d0d5ce060e8875253d86762dc8b7637e84ba0d591621c0849e33d8dee3088c5a7079a2270485321d75a23083a13256047032dc8b7637e84ba1d785321c09c8e844820e848470314a853274b870272351632dc8b7637e84ba0e894f66889e623108dee337875e14a853274b91627235a232dc8b761278cf66889c49725dc2e1279dcd0d5ce061d483a2387835653dd8ca0d396950d5c6760e883ba1dc8b722dd8dfa19d875e14a85320d585c6841832a72e435733a8d1a2dc8b7637e84ba1d486762c08a822bb8a62406909e3e08c4233383563ef9c9674d916308391620e143572a199025ad83560d7960a65294f590acc5a854640f1a5a422088a40d909c0620e564232dd8e0638390a679e84a2123849a7169d9674080621328cee04c839642d8459907cb7205680ca07d641b2b48f8517dc34e5b745f317d8a5617c42fb2b28ad204942670be8265905c0567f76413309a409903c132900640b2f6a306901621733d8c5a390893a88564070189fdd900ccee132855e89ce27211663ff02b8c2e8fec4d28fdc55e8fce0d20f863ef2df8b8a34d63eb4249eb98cecdae40d632f1f4897624946132a490624198c5a14a8612106621b2efa32e8868ded6d4c07608ca3396ccdb326ca89766d45b232669b218f9c96e25e9b256c8c9822699b216ccc96a2639b318f8ccf635f639b02e82fa8e663df2b08b523b693e1857cb5685763db2138bfe02087c58eecad20a8950e8ee8a358f5cbf63018f758f4caaa25d8b798f3c26a05580498f2caaa2cb8b79856cf9e8566327032a3258f1c982367a17a40b8a462948b7a860892185ed3324cd922649f89222908b794b5cd9e4b58f2a85e63c32aa89a64c863bf11b847a05384b532bccae3e063bb3ce82da3e0830a8edc0822ff884e1f063b331d98d18ebc36e57b63ab0db95e18e9e3a28bbe2ee60c63a30d3836e579639f3028c1240358a76298c76627639b01e81258e5c5d68e4c26e167638f009803e0ab638b010802e06863870ec8ef217363835198c76510637f23a89e58dec3222c76377518944225e94558dcc34e5e2636f1b686d65bb5507145950507ccb523bb81f24f8636b55283465ce63670d38376529636303e80498d7d5668d6c3465e3635700f82b98d4d07e1db56530d396e1593d022594964d8d3c0960124d572d48d563bb90098d2d06a41b8f4654949c332f89c18d1cb2a2de63433f58b1d8cfcb2a2668b798cec14606663375d08f1e5c76333024809a28b632f2ed8bbe37d632b2e88df58c9c41a3d18c5a41c54ff40594fe40463232b889218c7d50a4f8826e02582a98c6c892012440b2af84098c5c0860238a2d83acdae1f4887283a903d53fcfa281294fd8c4d91641b630f07281d2012628f022a28d8c2cf9a3f25923419992241a630731f92624516303)))) (q (q (q (ReplayFast.packedGroup 6 0x36584ba2dc86aa13d854214ea08205180ca45c81e607e855536dcbce36d9cd236584ba7338b72150853a05180ca07981fa08d823273b9bce385a4021578006003917a4399cda45ac2f60374db72f384ba7338b767348db61499c5e53c9cde45a86521c8860673554f304d8696908820e9004db72f39cd236584ba2dc8b76731853e30d814636d86961c8a42217683de844917215792bb07e81e602d822a6f34db730d9cd22dd9cde36d872217683de736915684491a245c863a1568f5238190aa740516b7338cee115a08245c916a4609cde2dd8db615686863818fba45fd0a67404db71d29cd92f3dcce2dd8db673492ba73e94f27378bce1ce917d53cc4ca2dd869674090a62dd9d024288cba84852bb2dc8b7667a8df936dc7321a28bcf7338b7273484aa2f39cfa33b84ca36d81ee717813645891d70849cee23a8e522794db71328cee2dc81fa05e9162155800e04d917a717915207d80ca7318d3f30d83e12f3cb722dd8e3a37e49a30d5847270689a234f8bce6379cf27338b722dd81fa7348db61a284aa10c843e80c823273e9c5e38481369004db77338b7636d917f1c99ce136dc4c21d199e534fcd3e268835611c9cce2dd870273487e636d872273887465f08ed30d39b1536dcdb61c04d3f26884720d59c1a34f8ed22dd9cd2339957a0d197c13b4ced27338db62dd96ba641835e53e4db71a2917e73c4d3f0d59c1a11c89a23b484ba0ba9cf27338a862989cd24759cf634f84a2737a19a36d51d707e8cea387855e45e9172439a0821168006003813603796227174ed3637a1be2f3dcce2dc81ee7178bce1319cd12f3cb722dd971a68081b654e49a30d59cf211c9cce70689a23b48bce1a291d67338b7207b9c5e04d87322dd92ba10c9cd212aa03208384c673e943733b91614aecb7207b9c5e734820e13194d1475ca86298818e652830e0c19cd2043823208f82a27179cee87484c673988126204bcf3b49cf24758a822dd8a8629883062f385a61c9861d2f3ca86298830e7368a822dd9cde1d3872653d86260fd8bce12a51d780791bf2dda2b13b4ced27338b7673687267349ce21d584c267486ea5be4ed373c9cce2dc8b761cc868a1c0843210f9cd212aa03202f9cfa33b84ca384855a45ca082461845a717812a07d49a30d584727339c1a2689cf634f84a273c8ed245fc432734875e149852a7179cfa04d820e384a401441cd522f14ed37349cde12e9cf21c08db67369cde73c8a822a18a6268883061949cd616d9cfe3e08f565ac834653c4db70ba9cda1cc8a8629881fa155830645e9a22467865218f9cd63d585b673f4d3f0d59c1a73d84727339cd21289cde736874a12e9cf253d843210f83f22f38d3e07e823208f85567179cee45c8136389a082900845273e864614a9ce134fcb7234f820e71781460794d3f521834252a4bcf01d9cd21289cde736874a2a18a62043811a0c1828e0a88bce23a818235a9cee0128e2650d4bcf01d8b726d489e21ef9c5e73b9ce6083881255b49a312e9cf27338b7634689a2737868a7348e1e2f3872217687e61c082ea7368ce618d855a468917d339c7567364bcf7388bce1cf9cd92f3c4ba2a08a86156917282091d61ba86de5a5a08e5d449a319d84a911cc356706848a1249cde73d9cd24ae952e1188db61d4849273d9cf22f39cd2387846212e848a7378b72156917a45d89a245492663398d3e73e8e663388c2634d8c7e2278806278818608f9bce2069ce61f084723048fbe73f4d3f12e85221459c5e73180ae30b83e1339dcf6387855a45e89a22f39cde6ee8ed231e8f523c69d02387855a45d926646f8bce2d78b764278fba1a1910611c8d3e3e78ce60c68b46833902d3b4cb722dd8c223098dee73e4db712e9536731851614385123139cfa7389c5e3388e0e1ce855a740917245d925e46f8ed236d890e73b8e5a58a86861ba86de5ab83ee5da562b2dd8fba3ef909e3db9cfd3b4c55a45d92662dd8b7e8fb91062278fba3ef9cfe2fe8f6e4278e5a73b88b2739877e0238ed261855372dc8b7658a9c5e54d9cfa3108dee67ace4674055373838c3654d562b12e814e2dc851a1489ce273e873a3838c36156917a45483e202880aa079962308c9bcd54bdcd21249cf60538b728329dd673e8e0e54b9cc61358c3654d9c5e07b81f607e80a28fd55372dc80ae8fe81fa08282126f39cee214962a27a552f7759cfa734a41e71784e28489dd673e9cd29079c5e138849273d8e0e2dc84266f3820a588952e54d890e73b962b3969d01588ddd673e9cd2138849273d8e0e1228b72063962273b890e67c99fa67f898e32f99e9588dcd27379cda1d29bce2a18a620c382f6588962a3968771832dcd21249cf61229cde73c8e1e832a41e717a13273e8ce21388c2689ca3ba07e855e45c925e36d890e73b823e10f63bb73c9cfa3099cd21389cf63388bce3878b7290b855e54d917a45da3ba399642f2f38e1e2dc821273b9cda1d2855a45e91768eec9a24998c7e) (ReplayFast.packedGroup 6 0x1e58b86385866223a818e25c4b8726591822dc855e07e8b5e25c897e26a9b7235a9b4d2d7cb7223a89e125ccb7225c49974608b72227866215781fa27888ca25cdd6e6fe8cee461845a721812a53848cb2dc899e25c89966cb46634608b723818e162779d6e6fe8cee461845a721812a196c232538413f16d88061e6879627c8b3622791822dc8b5e2e18cee4618456116812a003814204f8d3e2f28e16232920a47486621969df271d9d166f9852608c80b607a4bcb2d78a7e298855e30c89622f2885530cc8ca482921e4748f9e36e8db230c89252f2cb72267897253b8cbe6dc4b877559bda75d885275b8e16156874a75345b716d8cee75941df002808e23b8c0a1f088062e1918a077400b0e5800a0e641df4608c0a02388ee1f081de33b9132820845a04a819a07e85561578e162f287527814bcb8ed88426fe4b87460880646281de33b80562e190b60e541df75d8bca077518b2f68e12309a3060e64b8720191820158396450914643a92622e18bda3848c2631f51832dc84ba13284d6138902b7429c6a3d6c0ca05181f52e1cb8675d8bcb2109d6e385822e1574b87201808e116812a00380e207e819916dcb727599df6132918611684f671f812a0039e1a34f9d1e15ec0ca14981f5077dbda2139d75002cbee2f68bf22e18b822f2804e001800a015806a3d684ca116916646281de77d9cb679185b6772865215e41df23b87c240a81de79aa3b6702502b6f2884e72e50270e0917a45ca062820839e0e5839a001805601a8bca2e08bda2fb8be639f84923d684ca1164f5b7599caa76388ee289a2a139fd4f2798491f06d84720d584b670d84a636a891e381a0ee45ea0621d3c3961d38399247cdaa70d891e0e6914244d90b245d8e7e1d29c3139fcb72192855638581fa71189ea27988de201889e71080721e54dab12e84d61389c1e9079c11247cb762f68bee7129c567168f6e3fb909d192c55a12e86491d3cbee7158bda7128bf2710805601a9bc24ae9c15192cb72156856213881fa07b9c11141c0ae1418d3d13bcb761c941b706d84720d58b7270a9da619284aa750953644c9146844a08249886861d39dbe4619c6e05181f603280a274384ee34f474f2dc8b7636d8cf637ea0323809db63818e427438c222f68c7e76c84ea2079c6e6f7823207b46871a19dbe14a853274384ea71b468712e8cee461845a71b800e149864f34f9d0d192c1b67699c2a11c83561249dba2f9839a44ca11219284ba146850e1479c6e7439dbe02b8d3d192ddba0539da67688b722dd864e192868637fa28a76f874e5ae8dae5a8474f1768be60e6913e4689d9e18d8b760db874e36b9839243c0be012474f2dc8a8629898060db8376575a19a52d464b76886867699dba2f9839a44f91a28a285da192464f7698b7619385da1cb464f76e8be60e691464ac913e468814e7698b722dd864e5c697025c287268ef8dfe5bd9d9e1cc8cde76f8f9e18d863a3678aba3c68d3634c8b4225a9321193dda219386871d39d9d193ddba2f9839a44f91a2192dd9e0d0863517ae13210c44537079c1202b83d906dc45211c9c2a768849276e8be60e6913244fa11246891be06d9d0e0b985e676742e712e83de0f68c3602b9dbe1489c6d06ddda21249dba2f9839a44ca11244f91a246f84ba45192b2497814e0e08b722dd85161449dbe71b956e06d83ee0b985ea19298161b7975d192cb722dd86ea1b69a8d17ac91a0ce9bbe76886aa2dd85ea5dd86ae1d797c117ac64e190864a3388b5e1b7902a36a8d9e4dd8b9a34d8d322d08fbe39f8ae90b9cce22f9839a44f918244c9bbe0e08b722d78b760ce979e4df97865d3902a40986c636a8d9e243891e77186865de8b9a5e49db23968fbe4269db60b99d9e3d685de17a924a44041b754e81b60ce969106ddda21aa8b722dd8642766857e767873655e86ea63b93da06d804a06194f955ec75e5a5553b338841654e8c223139db63828db21b786ea5a3556f76e8ce27688b722c08b762bb80360ff83f254e8642766859e3a09dc24068fbe34c990e36798e954ecb765a498b263051bf0538b7611e8dfe2eb8bba2ef9dbe54e9d0e9079c6e142952e55b80360fd859e46f9d9a19099d955bc6aa2a08a8610685da1879d9e15f873618d804a01d80866f782f272b553b2dc8c3614083e202880ae07d9c6d114c4720d58b722dd9c2a76884aa750864654d9132844a08213d9dbe1148dfa38f9dc5114c4ba11584522e2800e04d83e271b852e74355370e08a7e2a08a86298839e0e58b9676a806a77088ee0779cad54bcb7661e98961ba968553cdc0272f9e7678f92bb289a3d9475d0a6765517f02b83e12f3c13613a845a74b91662f989a3818839911cc35670684722688bce73e8db612a868a1a599ea2dd917d36dcc422dc8b7633d8e3a37b4bcf2f384ba7338b7233b8db61cc868a73784aa73494f273892ba717813645881fa47552bb1cc8cee12e8b7205185267318c364ae9162155800e8fc54f3)) (q (ReplayFast.packedGroup 6 0x16744573dba3be2eb9ff22019dea0bd80ed113cb022dd8aee08a8556157873238186627a090a642a8ede40643e301580da0e084aa1298546196844e1158db610d83e2121820a722a042718448733d8db62dc8b76155855e3818dee30885b681089710f8cdb60368b7229f8a6219185561578e060f8818e08d88661219b228f998e1121c75278043e312183e1191cb7207e822e07b85320f88e06390855a787873a78043e32dc814607980a233d8b7637b8c220f89d2623aa2e5115cb722dd9e0e74c80aa0f683e21768b8a115864678b87221cc855615681fa08b8e062f2444f2dc844e05180ca07981f607e852e1498556783873a78b444f2dd89a27839c92082844e155865219187327749e2e1818721268cb722dd8cf63168dee3818e42157820a08b9c85196cb722dd9d567618db675da042742a03214a852e7579c6a1ce820a15545470368b7212e865a05181f607b80a203281fa03782ea26884be1519d85268dd32151cdb610d8701005c00a06d84720d58b7215184aa129801612e865a051857a07d9bda03284be6f4465b12e8b722dd865a80c89a271a84be71849a313184d2742465b76184c672440170059d867839c0615e9c9204d865a07e8752155916245e8b82268465b15e9c9213a9d3201d8b722dd865a7998bda0e6913244da08245d844e19486467749e2e18187221cc855a3818e262f2e37e796465b02f842604888527968212121457b2dc8659005cb7236d801675d9bfe15e865a722457b36d9e062dc8b7613a9d2a80c852a15e9e2245c8646820844d005cb722dd8bda0e6913244da08245d8bca6f69be60059bc613a844e6f4864680c852a6fa40172dc8b763838e063898dfa00588ea08da2e5383cb72156855e1ce81fa6fa853207b4bcb2f6839a44d91762dc857a3888bca196c1461964bcb2f6839a44d91762f28e0e1564e232dc88ea390823e2794bcb2f6839a44d91762f2855e383ce2675b9c8613a9d2515eccf62dc8b7680c852e3168dee3818e421568bca157454700281b611c85461249c526f08db67128bda0e69132844857a247c91e707851684c491f2dc8c2e0f880a202b9c12056852207d457b2dc8b7612ea03270784d2704815a15e454700281b611c83562dc84b60538b9644d917615184ba2478b867019e722d79c9236ea2763818e1e3889e66796885208f89e936ec74a77a4b8705384ba37f4b5f2dc8579247c4ba2dc9e0e6f9a13274584d271d857b02d81f5151c54607e8556157875215e45472dc85461568e062e5913284486627019e723878e227999e5a212c85227a46633818b722dd8d0e37e884a37b85223088c4216d8e1e723917e74b45b774a917e722457b3818b722dd9e0a7838e1e3438dee3109e05151cb722dd87321d185461d49e0a7839df22f98d0e84c8e021ca839a7458c22176913284483dd151c7461d484f7783851e77c400b06d84722dc891e409800a124814e13d85b615e8b5e156854607b81e614680b66fa873a6f9454711c81b62479026002849213d85b615e8b5e156866215187462e18db12d7ce0e2d79c0136cdd161439df12e1cb861d4820e15545471518f8a2e5457b07e857a1578e0e7004b877239c62383850e156873a71e45473658b760f48c3614183de1519c8e1768e0e1c88732156466311c81b62479026002849213d85b62e1857a2d78662156875236c4b970e0839e0e5839a2e5806a2f68be639f4db37829c762f9850630ccf8a0e64bcb1d49c760849e0115ec1fa08f857a157466306d84722479026002849213d85b61988b876f99c02383855a1d29be1198c47206d891e409800a12484f616d8b5e15686621574b5f2dc8e063838e1215e89ea2149e61198c1b6002820e19849971ce873e77645b705384ba13584e219885b66f19c8e01d8e0e2f98ce2158839a07e91464ac954634d45b72dc81ee90782326f444f712490262dc84f612e84d6138866216d81ee07e823615e856116dc0560e591464ac8b727238e0e2f98ce21588d3672781fa16d889e27889e62018e5a4629c89198c66290789731d49d1516dcb7207e822e07b9c8513dc4924098b7213d857a156855e07e820a08b9c8678081ee1ce851a787457b3858e0e79544f7015839645090ea0538492409857a20185b613d81fa08d855e0388e0e0299c8d13dcb7213d89e516dc0562dc818e08a855e0388e0e02880a60799c8d15ecb7204f818e27a84f738181df08a855d04fcb722788996277400b11c81b624790260d584aa460800a44c9142844a08249790b243a81de16d8bf201c813e25c8b8620584f623a8b5d13dcb7275b9e0233b918613d845a7219e1e04a800e34f857a7494b874608b721e5889e2d78b8607e820a08b9c8605181e602880ca34f9d252e1c55e0388e160039d6e33b84592d7cb722778b5e265ce0607e855d25cc0da2dc8a7e2988806216886223a8e5227981fa08d855603880a6198c75271d413f16d80722fc8d1a4098662201918a04f46634608996) (ReplayFast.packedGroup 6 0x45d913284483921a5868a05b81b6346835612b83e204f812a04b845211c822215744733468b76381a42219890a67a044532dd84ba1c98b5e37f9c7a1379c910f8d13645d83e2088845211c9bea12e84de37f9c0511cd13645d9132844855e908866270144532dd872614784ba701a42215743e32dd815a1179bc6088872611c9be904fc00a05b839206d8d1a1a28062909914243d84ae0d5913645d86962dd845211787260f8889e22e88be088848a11c9e1e786884604f4473136848504fcb761a2845e1c98b7204f89de1369e1a8ed8471122c15a2dc9c8671fa3b621184722774453909914243d80620f8a42644d91762bb8a6222788ba22f845278d877e8ed80827938e1e12288061ef87c22e88c1211e950a12e99ae15780b60809c85122e4129029e5a30b8dfe1459d25114c8be227845220188522119e3a387a4129029e4230b8dfe1459d1d114cb722dd813e27789e212e8e0607e823a1c98dfe158844e71e84e278b4357002868a018a42645090f606d835634691328448b7229f8a822a18a626f79d4211483e222788ba22f9db276aa3b621189de278832611c877e02087be72b99ae0a880f61c044731a5868a2dc8a822dd8a62009846611787c22e78c123808e623e090a1114c12a003812e71b8b5e12e8522144864e76f43e313981750d5cd1a0e4816e11084ad079cc5a10441b7002819a06d8442909913261aa082844868a077c1de079832672b41e717085a67679dc2766865e1778e7a15c41b776e848e750419b002a42644d91760e486961a2816e005814e12b822244d917644ca1120669e7206d866215741b72dd84ba1c9a13278a84ce74b419b2dda42215784ba137872678a414f2dd848e088814e761a42215784ba1378726757414f2dd814e192855d053cb722dd84ba1c9a03275784ce7424017002a42644d917645090f644ca08201883921a5868a05b844204c84ae0668016130814d005c16e0e4844212b8132909913645d914243d80620888016908a401005c1322dc8b7678b8cf600584ba12fa032746419b002816e0e4844212b8132909913645d914243d913282080621a5868a2dd872612e814f903845a3378222005cb722dd855e05d8e0622790a635f8b9e37b9e81002cb7611c800a1a286960538016128848a2e59132844a08206d81de0669c0275f9e2a15e872672384ea4619d2e14a9e71077dd420d59da5066c4a22e5913645d91464ac9132820848a2dd83e20778cea11681360668e06908863a42986461c9419b04a8be61578d3607e889e066802201d81e66f141df6f6865a15e855e0839c6906dcb9644d917606d845207785b6196cb76192ce0647541df2e5913645d91328208b76077857a6f8873e1568e064299c0d077c1de2dd9c721cf855a38190a672741df13a8b722dd81de4618cde2e08cea0e69e7274b9136316917637b9de6381a0d5114dbde76e9d4215e8be633a9c6e0e690b607741b70f89bde750857a13c9c6d005dc2a1d3913244da11245d81b6709845270f864a36a8016714464b123864a714866216d464b908874619244532dd87261c884ba146850e176845106ddc2a29f8a822dd8a8629881b61969c3a1c984ba1568372157465b13085b71d18559079cb7204a8006079839607e913645d855d077c4f204d8459053c14e0779c29139c3460dc83530dd97b1077c14e11c80560e59132820a11200286961a28b72128848a76e9d420d59da607784f212e84e671b8f5a74341df33a8be6015839645192b245090ea44ca0822dc845a00381de34d889e0d49d9a1699cae76782f203980de20181fa23289e276c43572dd86861c941df2dd8e064299dc5053c472015839644d917644ca11200286961a28b76053835612883e216d81de1c9822a1578e0690890a6191de827659e7a14c852a33a8bce72741df077863b2dd8e064299e3116dc0560e5913645d8b7608a8556157873e38190a677b44872dc8b761578457381a4224298dfa7a043e32dc8b7612e87260f884c213684ce40a444f2dd86ce1b286b25e743e312e8b7275784c612f9c7a3d69d190d5ca7e2a08b762a18a62709822a06d855e12e84c21c99c3906dcb7638190a6716414f122848e0539c529088daa077414f005891e1989c4a1579dd6082852270440172dd84ba84c872670784ce70f400b11c83562dc8b7606d800a00580560e59132450914644da11282090ea49891760f8814e12d9c523408db67128bda24784ba37e8e023818e423088486711414f0d5847206d800a00580560e59132844a08245090ea44d91760f88b72124814e11384ba11581fa08281ee37f9c91115c1b6002801611c80560e59132844913645d8356820914243a83e2124844e2e18455151c0aa0f944872078c7d115c1b6002801611c80560e59132844913645d8356820914243a83e2124844e12e913e43b91a22c08b762bb9e0e79c8be61d485623818e1e7999e82115901a79f909e3ef9dea17585ce3d4826e18e8eb21768e76))) (q (q (ReplayFast.packedGroup 6 0x36a83cd383c9da3394dff0d393cd372c77e1e08ace2184dc38bfa01536cd0922988db21dc4dbb0d383464d24db32b490921dfa3de00b8046010832236c868e0ae830536cc78627f8a862a48f7e3f990062c74a630d38a6136ac6921dc42bf27582bd34fe3be12a4d372dd89fe1e08b833d28b8133ec9ba0afc77e1e182bd339c77e1e08c270448ace2164bcf27287861e0a22d2f2c34e4ed4b972b49ebd2e2cac228b4b872b489fe1e08f3a2e0c2da2a54b5f1c386312b6c3a210f4a630d09359278c3a217349a307388922544997420a1a5261e3e235f8cfa418497f2a68b7925ccb3a85d8a19247ca261f148cb326a19122ecfc62b68fd1212caae49547532a18a62045830d1d3c74e1cf951d1d3c3760d196d91d1cb721d1874e664897e660474f26189aa65f47472dc951e5468976544473f0d394951cecaba6469ea51cdc6f61ba99511c0c6ca56d836e5b646cb0d3834258646b30238c0a62b435f0d794851a1cdca3708bc5198c7260fb8621197c34e5ed465b0d397c1193d56a1b6955d192c37651e4647300808a0f1463b0da837a57745eb00299b111bc51a11b45b7300842a01f83c5113c426113457345090ea037455f2eb8d8514fc36e57a450760d85030d0967913dc85204844ef0d39a71139c34e5e544df1c2875d130d432128c34e4e3448f0d0834e597448b105853d11cd7b20db95c90f8c3e25f044571ba9a6d113cc4e02f84150b9ccea11641c3678834e5be41bb6c481b70d397bd066c34e526414f0a3a0b9005c0be3138411002c00a005814e0b981c206e84a206681b62dc8b7637e816e0938e4a1dc41b700280160b981c20668456123a1221388471066c00a00582e60708b722dd819a37e81b612381df2dc8b7612281de62541b75ab834e63e419b005800a05b81b605384c20b981c206681ba1cc8a862988e061c082ea0c38b5e04a815a12c8e3e8a285da113856245e919e18d9d4e9009de9130c14e0058771128cb7207b94d252494e606f84570cb9c7506ecb7207e81ba07b822271b41bb06e98b9066c2e6005800a05b84b6129a03606641df2dc8b761228da663b419b005800a05b84a612d81c20b9814e1cc8b722dd81de066848e7758dfa84c8e0638f9dce909913645d9dc60808561066c16e12d81de12887322dc848a1218d6a066988e62298ba621896a53484c2115824d130ddb23959dc5066c16e2dc81ba1388dae73494e67718e4e0668241128cb722dd96ba63b81be625448b3688d9e62244872dc8b76642989236b98e5115c16e12d8b722dd84e2625988a4d08d9e45e98928188e569099d01077c7327179c6e909913645d82222dc8b7615885563818dfa7248da607741c30b9814e1cc8016002816e0e884b612984560708486909913645d848a7249c6e1309c8a137855613584a21099c61137cb7207e821a0899bc67218e5221244c31cc8e120888561128dc6e1cc816e2dc8b766f1821a1588da63688242566448b1228472138848f0cb9e0d122c486909913645d87324d08471070c1c20568b5e10b44870cb9cdd06ecb7206e81b25a842e706d8016002816e05382e612983a212e87321138486755813208891621558b8a33b917a783915214c852a71d958274544870cb8009113dd42768a10668842e70b980160538732002875e14684ba11c8222155917a454832e11344730cb9da1113c4f671d850636c43571aa875d0b9c6aa06dc0161d7814d066ddb63098e0635a8d5e395a40a06d880602087c1053c0161138472121844e0538016002816e1298356143851e146819a12382e61d29cde71d848a36c42e773482e63e2a425123dcda71c9d12122e4263e285050d5c356113448700584ee113835611cc9967688736767445736d85e9114c3ee0fca3922f08049113d4f61138a86298834e0d1834255ca19a597444f2a18a625ec836e0dd95ca86694a910dc37a0dc94bd0d5c0167699df21d29de1077cda263b41b77349db276d9dae204a411066de0e36e9dbd053c3a253d83a20d2837a5aa412f1bd86de5de40170058a8629883a216e9c95005c0167348ce604b9d0104fd7ba0d39b0d04bc0161a5868a0028a822dd8a6242990a20c994f67288cba1708f81005c12e002a42644d91760e486961a2816e12b813e005814d04fe42644c986a820a1120779d4104bc13e002a42644c90fa84483921a2819a06d835676f82e67698436743812e71b81c3144a41d04bc12e02981fe0ce81c110dc0aa34f42e72dd87261c8850e17682e674343572dd8356769851e1c9435706d80da2dd8356148851671b9d0e04b80a607f81c20b986f61b083e31b69ab50d5d52e775a13210d41b72dc8b7612e8726769a2aa06d9dbe3438e0284c8c221519d0d06dc4ba142850271ba41e743419b04f800a909913645d86961a28b722dd819a08681b612e872611584ba158844e0d59e2e37f9dd684c815a7889d1a8ff9c790d5c4ba13884d671ea41e74641b744d917644ca11211c855d04fc00a9099136) (ReplayFast.packedGroup 6 0x28ecefa1ec8a394aac9d609347af22189be23f409f1eb92aa8c5a3320275c7b259a1c571dd3de706590b2ce990971cc18e0955c6f2b1926971acdd27064d9328b8d925425c632768e7147ec99247e485f1e2885d115c6f611550331e3903147ecb361e38c7647e50332a88b36284428b0b58289231d22e48e91ba48588c640c41ff7bc9eae07f9f09717d0a27e15c570b0a019270c11a2705c538ad9a5d712cf4e8165c4730287b947ecab647e5c4341e9ea94becfa241e92fa1c6906570fc7ea271934170ed9320bf5c370b69c33046a01970acef23b38bc5709caa287e5a6b8279c261f051fb284923a32291fa4bb9fe9226cd122264fc33f09a693dec7823de5c2730284a9707cb3631da2821b18c8a29492ee6195c1b3d2871641c5c173d2871689a5c132939205702cf4a4185c072fd8cc5676c3a26765a9f21c92f11b0c6d21b09a9d700c5d63018efd6ffcea63f240d70358049546cfa241e951a4be5bfb3bb9509670cc762648e310fdc71667040f725b81be34a40d74a283f603d81d61fe80d56fac4421295be725b81be0cfa16234a5be321c921e4748a4e4c946b71ad9aaa1b49ae11adc6b61ba9b156f7c25624e82416f6e2fe0c05bd310687f6316895d554cb9e5544e4b2f08bbe1e18e496f3cbaa2ed8cc537fcbb61e08bbe1e18dfd6f2c25609081da2775bc70519bc5231cae223148a72db831e3e688a56f1c0b60785bc31c4a269185c6261858f421665bbf044a2f16eec846210843e6d4c09a8625b3331d9e956adc7be1eea09e0208bfe10f4aeb4808ae96a3c0920f25a6f271a29d0e3c11610e438b0e2838e19c5a4f146a035680c3a217559ff8e585cd67cc26e166597f31d997d1fcc16611e428b1fc82890cedfba0ce9f1167ac1de7a059e703da221676c0f60fd842d674d9d21ba86da6a759d36b886f669c59cb0e884a555ed07e55e59c710f842e3139ff165fc54e67159530e884b5646c7721d7870e427590f210a099642caa265658ef30383c9538cb1e34194e1554cbae35f464f19386ea1bd955162ecf9262e58eb1c3a0a1639c61618982de16658e3304808e618460f183860a2a558df3d2906d630cf9a4aea1fd62ecf5a83158b32e98bba35f58af1c3875d4aecb6e4ae58972a88ab66cd589321c896a36ba17a40e588f3229959622c11686358874228771620c1ce86e587b076824d5bed08a1db562b3a485cd588cd1a12c559b30583c9562d58a1ba86fa675558b6b886e268555837fb931155ecfa2405556f37581da255556b2dc87ea0a2411f047843d557c6e64c855473518bc5047e17e047553b1baa11d54dc70e1d9552f0e887e5546e04a40554fb1fa89a1229d10e3228b422a88ea628488a64bc54f31c4875d53bc95625787ea27b54e78f8a2be35f54e337a88993f0cea669348a72298fc1534c98e56254871c4a351494d2aa0c04d2b369a2dd348cd2a3489251186cf5e1868fc1504cc923299525501c3a210b53fb2ca98554fdcb7627e8b523e881514f9c17a06180494f6cac60a4a0754b4d2d210f42770b482754dfca5e29e830548fca6a48f537b0b580d54ddc9ca8a750270b690260c34fe70448fe63725343219885a2ff98614becfa2374907a41852f327c8b3648140ef0a8a1ad03ac0ea00080ed4aec31e4be526b0b6a199497c7163d282da8234e8317585ca3a0859d495d37a012524b0768adf271a1090dfcb6a46e92462b7a1190d8cb368a0435b0df835a0d894890dfd5de0df9479430cb428b146c72a790c1123d08249a44870d2848d04bc6c604b41df0778485475db226cc51bf260a3e51dac68a1da51833ca92f143ee29a8a449f767290228ab426327d8261220c77a22050cf1de90cd43bcb7643e497f1a390ed247cb2625f4613304891d099c0ce18440bb02e82650e7c3820e7479f019879d1eacabe1ea517f3e786ba8465173159866e11084b216884ad458cd9e8c89035256c95a25587fa8c64e3761589a649e92c638d51533d18f3e54992a641a428b27e8289251c9761f4892120ecb1e0578945030c0c220e88013bfc5d61728e823bf50fb27f87822b48f322a550f33e7a3c543bd09242dcede403502b4268771409ca6a1884f8b3e293f9401d4063a994113f9cbb62ea8cd23838cc93f5c10e3334fd327588f53f1ca9a2ce8ea643c8a193e2d3e634b93f53d6d32a4438fc13c0c68a1dc4eb31aa876d39fcf32421a41939dc9d23394e571df8bc22ea8ac628b93e20a88f01392cfb62c74db32ed8f324218db1390cad27a14e2311e84a537fcdf22574db388690611d4ca6236e87520438dfd1d4ce423888a6237f8dba86b8db22ed8baa00e869236a875e4638cc62b3a26e1d48e4a106842e0e8834e5024e4b1a4802e2f0804601083221678e4a0ae83a210b85ce1438e4f3fb84a9392c77e1e189fe2d4a3424f84e232988dfe36ea1ae1df802e1e189fe011804210f8e223908ada0ae8b522b1830e4f88a863f5a379390c34e4fc4e3f8e09461388c02e2ea987e)) (ReplayFast.packedGroup 6 0x98c4860d2834e09887de0df4263098834a0d39afa121801e61b9b061b18ab66c2879286b827a0d8922e46e9b161ada11e6aa479331d8f5242a88063359b321efa1d20a69f020c99f1d0dfc34a0d383161b19b163c68486007986e6c19afa0988ab61e49a7a0b286f6632a1ae09e836248b911a46e837e0cf903a1f387d206a8d964319afd1e4c34a1b1834e6c58f1a0989afa121801e61b9b062ad82da0bf9cf209e836248b91ba632930e0fb99e288f9aa91b1c4860d2834e1f7834a121801e61b834e6c182626be87da6c2899231d87920c5878e2d18ab62018f52632a1ae723827a0a387be0d886c648b923a1f387d244692166bf9cf20b285da6be8fa26aa86da0cf81aa202871a7ec90723788cc62e9859e5b386968e1480b37a9bca4bd895d1f6c34a121834e1f687df04398c91f6c01e41e834a12182620d387923c782ca6be986e6c1878e27c8ab62018b6e632a1ae6ad827a7b2836248b92461f4880a6bf89ca7ef47931e4a1ae632479369e8f4a6be986e6c18b4650b942a2ad82ea09e836248b921e1e49b0a31d899247e9c1e1b18eaa3a687d618d91964668b9a348887683847933e8907a6c0906273b9afd098c486007986e0d2826222981122b3a1ea0c58b6e0d39afa1ad9b066c59aaa69e8f9e7ad82ca4ca93364bc87062b7426322984860448ace4be91c287a8316007986e0d28b6e0d3943250a942e6be9b066c29aaa69e8b4627c8aa21b682ca3c79d2a0cf911e4489126322920248987ce632a1ae723994a09e9c3e4d082d62869e9a6bf89620128e9a3aa87921f787da8b7812a36690ca15a826174ac34a12181122b3834e50c92fa06a98ca723994a0b5804a090817a5b352fb0b4828e0c051c312181122b3a1ea007986e27692fa2b38a8a470829a4d0514b3e8907a4525d1f3e8907a3569ec24185d1b0a08a19630c16e6305d1735e818e1a59951710c6966805b033e89c41068c15206851534549065618c9766c04c0b3029861743c0562f99fdd73fd3e60904613025861173cca6a861530f10e930e10b5c7728ba0b25424f673c68f6570ecb560638d7a1eb59b70728152090595b090825627181f5027cace0a7809d630c24209581aa2588925623cd661a652ef3b29c7547ac9d271c4d5b41e8fa266d48bb0768dd6431401f0d2801e0d39b11007c34a2db801e73f89f23a98aa21218d5a0d39b0a6239a7a0b28f1e22e89be2749afe6bc87d231d91e922ecaa23a98b3a4bb9af231d88b94bbcaa23a98b3a0448ace4bb588f121834a356834e6c29cfe3a992ea6bc9a2e62389627438aa22ce931a4c49bee585a1a2656588f00784860d28d5a0d39b0a73f8ea64ba9af231d94323d490ae2a88b3a27c9aaa82493064c692ba6fb886e6568a1209e878a86b9c3a33583267c04d5b007848673f8aa22ce89f20d289d662388a60d38d5a69e8f1e630922e65698ca09ea1ad630c2ca2db91ba49199261f387d26309b15356c34a0d39a2e121801e0d29cfe0d394322758aa23a98b3a28289f23d49aaa82493064c692ba6fb886e6568a1209e878a86b82fe0409c3a2418d6a35686a20f18efd70ec2fe040a1ae063817e1a89c3a82e857e2bf85d217288f230183c5623c01e275848673f8aa23a98b3a0d28b6e0448ace73c834e69e82ca3c792ef84a8c6a3d782fe4bb827a6235cf34ba848522ecf5e70992ee1e28c8a4439cf2656832a22e5cff0d29cfe0d39b05630e2626bf4c6f0d398c925ccd6a12d48a70d2834e6bc487b4ca8c8a4439875203c3a2724461b1f48966209401f0d0834a73f834e597942a50b9afa6c1880e6c29d1669e9aaa3c782ca3a991fa34b8aa227c8b4a0c58b6e3e688a61b698c225c861a44791020cf887a21c827e0a18c6e02c801d745cea66c291fa6bc92eb0b69949203dcfe0d2834e6c18aa23a989f22d29afa0d0965e2db9d1669e82ca3c7880e27681122b3a12a31a8f5e70992ea1e292461f38859203cf1e6c18aa23a989f26be9af21e38a12709922e31a9a2e632924686b810e203843e6ad85c67b15d170d2834259782da745994a6bc5d172a88ea62d2834a1e38a123dc93127435cff0d29cfe744c34e68b41d707593e5743e0926aa4adf0cf886e21c81aa2b79afd73fc34a121834e73f5d0b3028c064f85cff03b98c973ec0860ab5cc725e87d206f9cc573dc45e66b5cf3346890606396cd73bcd9671e5ce7419906237487196b3d3e61295ac306a824d595c36e5955abb6ae89a625d9acd6aedaba2609ac1738c2ca0cf5cdf1c396f9736d32e735d25a3d75cd30438255342e0c63429909733d27e8f45cc71b88da68904f131f48f1172fc7a223d52d30458cbe4b4a2b972ed31a49f9855707c99270740b702d804972dc1020bf5caf276885972ac9d60955ca301293e60728241725e1b623d5c93043830e10f842e0b5a255723c10a722c29a0bf5c87238a1d171fc0f24f9824d3bec9d62414663198861d))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,58550957),(5,16035036089993),(6,15828877659785),(7,17343116014111),(23,1173420042735280538865814),(39,15146926027397),(45,6835820458218116),(46,24467286665),(48,15833180768905),(53,1912739255313095791748),(58,18151611834377),(59,14661586334353),(61,11759356201950751),(71,4186388964260782212),(75,25803128375),(79,33336389696),(83,12599998100115),(84,8811378329066123),(101,32125832847),(102,11976541756432),(103,27425579149),(104,2309849960703174187652),(105,31588443803),(109,17343110496832),(110,33873262656),(112,25815449646),(117,3735818167751351949),(119,16522650669167),(121,16447352950406),(123,27694538895),(124,9024618896928981),(127,9016976246595601),(150,16862759955090),(152,7190830377136671),(153,17626477186711),(157,12252776573075),(162,8670639898833543),(172,28501422229),(175,17418427926161),(185,20493045880330),(190,8775843361131652),(191,40183944),(196,196383),(206,4403689086428172319),(207,10066995192540174),(212,25786596369),(213,50690111),(214,20438876696),(215,3464122447018606104),(216,11968745252885012),(225,20492642438671),(226,11056284949038618),(227,15969940753553),(229,76564996),(230,76597285),(231,76581413),(240,16035842445477),(245,8142874722520726),(246,20210785996294),(247,20217230548007),(248,8950041578339895),(249,20217230544390),(250,8742248823245992),(253,17557486923439),(258,28642218644),(259,17625670871253),(269,37782046),(275,31320526473),(276,1654142071991236629636),(277,6767923448282655),(278,20492643227146),(283,16106038318735),(284,25809682462),(287,8424896092262022),(288,7009925527627107332),(289,50409503),(290,2199312272033107221638),(291,8989158429780633),(296,26222838336),(304,51216448),(311,25953398447),(313,33317503546),(314,5781604879),(315,24442858527),(317,4204719950711295108),(320,17337741787167),(321,33862776928),(335,17337741787678),(337,20217230544393),(340,8460704588861608),(343,8460566881474732),(348,10310672439315460),(349,21043474884114),(350,29968112265),(353,17626476948149),(355,24474904213),(357,92218),(365,31317904009),(378,58550849),(379,13378805574973500),(380,10911423485731878),(381,32257400929),(382,295535712162958065967576086),(387,4006810751191576243),(388,32935873173),(389,6697630563904658),(390,5911824375046506504),(396,17549015999641),(398,39879198),(401,16034767653517),(402,10464713260056),(403,8949356799213072),(405,193377),(406,17480549974592),(407,16518473630272),(408,4584325795690402454),(417,8531211577296047),(423,208757),(428,31865277069),(432,8949350357302815),(434,45166623),(447,213789),(448,88216),(449,219935),(455,4602590410152182959),(461,12530063539743),(462,4476744286105113),(463,23123247632),(465,15351332020305),(467,88208),(468,34008302111),(473,17555863731388),(474,17618139966125),(485,11406618723912196),(486,11406619797654020),(487,22279762250253),(489,4132911404261149865),(490,34017225417),(491,8318657934729868),(494,15696548434117),(495,14595962014340),(496,15695473642116),(497,15696547383940),(498,1178133293932505732580506),(505,15967526408868),(508,31460252843),(512,15833181032070),(515,1995533360841158374033),(522,5912387943879447048),(525,4439755275991616150),(526,2310156276534588028047),(530,4406374609231892),(535,15970888650821),(538,13839371951271),(542,26336368849493),(544,13694015496033802),(550,14183645927050),(558,16589228957329),(561,1611500467848723836206092),(562,8777570231616681),(563,4406445476190793),(565,2310120247737570400922),(566,29039080084),(574,852691562028743887468669460),(577,16245767637132),(579,6837263969882756),(583,47270111824),(584,11759150178276422),(585,11757088458443790),(586,11759150178276366),(587,11759150178274318),(593,11759152459977801),(595,16383207118022),(596,14321487285390),(597,16383207117966),(598,4294759445659458692),(599,16383071587470),(604,8493546444507276),(607,17419509793461),(609,2365785796453772675276),(610,8458432946446417),(613,17557086397166),(616,14321486209675),(624,8494304916230809),(632,8597930391460521),(637,24473304639),(644,11970670340647492),(645,2273154701721233337481),(646,11970670340647444),(650,9024618900871373),(651,15147331848340),(652,17418832654996),(653,16796599290004),(654,8072368135432852),(662,7642263195390348310),(664,51195935),(694,15967257449096),(698,295536007888346133676176406),(727,17549418652825),(734,24202299093072),(736,4601497422166322841),(737,17140997254809),(738,17140733544596),(740,32931145907),(741,9024618750634649),(754,34142485601),(755,17555867403921),(756,8989158576345794),(770,16315023723140),(777,7332188635869841),(780,77383717),(782,34425137384),(786,8213862748890262),(791,195425),(792,17626477220583),(795,25813876767),(801,88232),(802,213845),(811,8777846450663593),(821,17074703667368),(822,9059457384681640),(825,14320680120977),(830,17418428455619),(831,8354875116201114),(833,8425243860378778),(834,4477021452532756),(842,6020790444394569230),(845,17552508808857),(847,8319617449155236),(851,8918308121838765),(853,9024618900081365),(854,17557487739597),(864,196477),(866,8882986303978125),(867,8636489138272940),(868,2328765853883132373140),(874,34426159789),(876,4602484856356177601),(877,32140284639),(878,51191839),(880,15969947824776),(882,15969947562632),(887,13245351814817880),(894,17487022103726),(895,8953351019256974),(899,16588422853265),(904,4221995893623167114),(909,2039434103625912880),(911,8742243847164512),(912,17556950844057),(914,4584538968481695386),(915,4638618924625515684),(917,8883533780453017),(925,14114521690769),(927,17556947698329),(928,6627193233942674),(930,2292234987865406524),(931,17212950832818),(940,67207743),(942,5840788570236004868),(943,8989434394829506),(948,17480549957663),(958,8495679036007052),(959,2328765360748400822420),(960,34410425005),(961,17350658468020),(964,6020790444393520654),(982,13484220849641564),(984,2292093903012917303),(985,2292129433137478712),(988,215893),(990,13839362495620),(994,8882981872425069),(1002,17419776673986),(1008,4548087266410818160),(1009,2256100635178203156),(1012,4349224717300867724),(1013,2217814751798360351369),(1017,8739563109429905),(1025,8881056515158645),(1027,17626207213756),(1031,9058833401736366),(1033,12599598592648),(1034,33483489980),(1035,26267917806702),(1036,11971017158466121),(1037,26267917802558),(1038,26267916753982),(1039,13449173917031486),(1048,17626477227246),(1049,17626477227198),(1050,17626477223102),(1051,17626476174526),(1052,17557085609150),(1068,207685),(1069,9024618764531893),(1070,17144231334569),(1071,7154040715702963204),(1072,13378666515167291),(1074,276136600307031751799606276),(1075,13940306100655626),(1076,64317077),(1077,8953355324478126),(1078,189263),(1081,203529),(1082,207625),(1083,17556937978518),(1084,2291811122908271675),(1085,207629),(1086,17070924280404),(1087,207631),(1088,7498148007314492438),(1089,4367838971614823597),(1090,2999707120820720249348),(1091,213885),(1092,219933),(1093,221981),(1094,211743),(1098,8177645703238280),(1099,221983),(1101,201509),(1102,26267917774367),(1106,17557486934716),(1108,4620675245585564862),(1111,9024342812893385),(1112,3529349403372005657662),(1114,9292593391471620),(1116,760321565868956895386039834),(1119,26267917517371),(1120,26267915415087),(1121,40026002959),(1122,7641973678629),(1123,34020360892),(1124,215863),(1127,203577),(1128,204601),(1130,211771),(1131,213819),(1133,6867782594183586842),(1134,211839),(1135,14045646463567),(1137,16036111404687),(1138,1173497824663765557310),(1139,20560825044495),(1140,7444245549811274778),(1141,8458432946422353),(1142,4511425704497862283),(1143,191301),(1144,17625670869705),(1145,166693),(1146,14114515919496),(1149,215881),(1150,4265295670975049),(1151,219977),(1152,7588219999861902358),(1153,7516303143849202714),(1155,213837),(1156,7507623408116362),(1158,219981),(1159,211791),(1161,217935),(1162,16383070510219),(1164,33468265108),(1165,8670227180917398),(1167,64828052),(1169,7444104811786046486),(1170,14252096446097),(1171,6867784797507851290),(1172,3970782154280478853),(1173,3283766948358286366),(1174,215929),(1175,17548074373785),(1176,208745),(1177,201581),(1178,14868013200017),(1183,220001),(1184,8989158435554485),(1185,233661715312371593230745868475974),(1186,13356179985540),(1187,7155734524663464994),(1188,8600753134480077),(1189,8953355324447911),(1190,13449174318341663),(1191,33460399252),(1192,4439367835577029255),(1193,8988677405264066),(1194,16588946611340),(1196,208749),(1197,2254401395108352168582),(1198,7444350964144305695),(1199,8177645703238340),(1201,217969),(1202,17143959761079),(1204,4348943173466542737),(1205,2291809883942845495),(1207,8742249091680424),(1208,8777776389260469),(1209,13081309175465),(1210,27025814161),(1211,1206541478492579000053423),(1212,7516303142908367898),(1214,14867740567176),(1215,15695473642133),(1216,2254617815286635663509),(1218,8600134121515673),(1223,1173623361883556310559),(1224,1173570163732780195902),(1225,11759150178277958),(1245,16589222912648),(1246,6977933679333511),(1247,55390868),(1270,28628559496),(1271,8988677133927599),(1272,16797136956100),(1273,6837676288580230),(1277,17557479561867),(1278,24204447881801),(1281,12461489343624),(1284,8989295878964393),(1293,2001853407805841418),(1311,3733948075876367),(1313,34291942063),(1332,2217217242806245169680),(1333,414275385865008536208555676742),(1336,617734968017046588176020618),(1337,2356508169702435035326),(1339,4331843775197945998),(1340,34276210863),(1341,50417728),(1342,14321486996107),(1343,1211282345939534041416892),(1344,32805067465),(1345,32123213479),(1346,16797136956052),(1347,16796599294612),(1350,4602589857029126319),(1352,34289608370),(1353,17557215627458),(1354,17144362944706),(1355,8175374328224425),(1357,17555863730359),(1358,26267917514271),(1360,9024618089248923),(1361,4367980190413980845),(1363,2217814751794065384073),(1364,17349582638796),(1367,600867923831183460300335),(1370,16933634019990),(1371,8493755160682129),(1374,8989432643420860),(1376,26198391418393),(1378,17478126173727),(1379,14252499099281),(1381,17625670332599),(1382,16860475116164),(1410,4546043541639685671),(1413,1989271394516839918768648),(1416,12942525929581),(1418,12943601780853),(1427,8738251657244184),(1428,33331146849),(1429,13214566088762),(1440,17626478013678),(1459,50419776),(1470,34288796350),(1557,24204447889481),(1558,4638161121660468910),(1559,4439367835572841607),(1560,2217327018047162323520),(1561,13237654829437496),(1562,199475),(1563,34013014681),(1564,15693453019797),(1565,13393442825106005),(1566,14321480180364),(1567,34426159797),(1568,7296516234747524),(1569,34288796348),(1570,4348943173463386769),(1571,8918239392398004),(1572,1173497366921583295535),(1573,14595404382297),(1574,34291942071),(1577,8458017399960169),(1579,34276210871),(1580,17349986081484),(1582,2292234987869616190),(1584,6021920192591334413),(1591,17626474052791),(1592,16864779537037),(1593,8672011196655782),(1594,17626477200055),(1595,16310719302276),(1602,23381431069204),(1603,16039743163012),(1604,1173570164624520418374),(1605,17556679805122),(1606,8883536459561143),(1608,4620675243831819439),(1609,26267918560799),(1610,6128983214411520585),(1612,6836301899043977),(1613,12006201807130712),(1618,27017948305),(1619,16452052131983),(1620,8316455413437068),(1622,3627026164300189830),(1624,28628561044),(1626,28636426900),(1627,195357),(1628,17626208522421),(1629,4566279105348217538),(1630,7191378912387601),(1631,1173551972241622195729),(1634,3843903184819522692),(1642,4511425704499190426),(1643,7507627165947014),(1644,88129),(1645,2309849960699274794632),(1646,34425137303),(1648,6633563740597162544),(1649,4476207521075644552),(1650,6627123442307724),(1652,17479199915551),(1654,6451201581589127),(1657,12048634290823),(1658,9023723931524264),(1660,32527967893),(1663,8601642183781028),(1664,8597930390147732),(1672,86074),(1683,31859758735),(1690,3681987733367379076),(1691,14251955397256),(1699,15692244011669),(1703,7516303142908893722),(1709,14595962014377),(1710,8458432382542394),(1712,27955369999),(1715,1792726980670341587590),(1736,7262026296771153),(1748,28507736741),(1774,7473476686678697),(1775,16588411839116),(1776,9024755802145455),(1777,11976553863817),(1779,17074703667395),(1780,3736100264967216262),(1782,4186954117532690568),(1783,16451776092296),(1784,1951464593711159725300250),(1785,1043666891110413513750),(1786,12942524356651),(1787,219989),(1788,7332395190661777),(1789,11979542804607061),(1790,8917412483279508),(1791,6849877880154925628),(1792,2328765677407749621908),(1793,8742248823246024),(1794,17626477223095),(1796,7516303143847104026),(1797,17626474835631),(1798,17557083483823),(1801,2183901960995908164),(1802,8918513877615797),(1803,28406812832878),(1804,13835337804948),(1805,13837221048980),(1806,17413864512145),(1807,1996074709655453241476),(1808,8918438029644436),(1809,16315023724741),(1810,4169151857939541654),(1811,17139786148505),(1812,8881054486424160),(1813,13833189003287),(1815,4584540751424683064),(1816,9023792384938641),(1818,17557084270255),(1819,14661854769809),(1820,14321211220616),(1821,3970782161138690180),(1822,22967089928777),(1823,1921962274406718053513),(1825,14596633102989),(1826,24333586565),(1827,24337789573),(1828,3897525613683094161),(1829,2032968233056112547972),(1832,1792492791837898116228),(1834,16588946610312),(1835,4349083704397734536),(1836,66146428),(1837,20574184069),(1838,26197312714825),(1839,3970676264559809164),(1841,1043666750166766728214),(1843,29493698797129),(1844,14316374139532),(1845,14820951574237272),(1846,13483945434861656),(1847,34288796343),(1848,10066998415078414),(1849,4620675246260060342),(1852,64828040),(1853,1968079417581427829382),(1854,14588969297037),(1855,3500890259753341062),(1858,16317309628629),(1859,39220169225),(1860,25817022495),(1861,8915757970051729),(1862,11970670340647449),(1863,4602590203447968949),(1869,2365677498612075037877),(1953,17556950855873),(1955,17557489051864),(1958,11969020535539732),(1960,3699787515171247238),(1964,17625667169945),(1965,51304494647),(1966,9024618767167669),(1971,8918308660563138),(1972,98476),(1973,5912388563428479496),(1974,28636441241),(1975,14645029713793112),(2038,14038809516682),(2039,39217809924),(2040,16173281397397),(2041,3898442266683978385),(2045,26488166565),(2046,12815647716460587),(2047,33460399240),(2048,16999530720942),(2049,27836912270),(2050,5984022775561750540),(2051,12964304722907216),(2052,39219120644),(2053,27017948296),(2054,13833189533832),(2056,8460704180427947),(2057,8742243840086558),(2058,8742243843232286),(2059,195413),(2062,2328765536670261266580),(2063,4476030912020434056),(2065,1034984973990870144522),(2067,4602590134737414850),(2068,5588619561984085017),(2069,8318658069502604),(2071,32930621074),(2072,203557),(2073,187173),(2074,17144231355081),(2075,26486067365),(2076,8318658068945035),(2078,33468265096),(2079,20217633197574),(2080,199467),(2081,3027449752200130365448),(2082,16930540704391),(2084,51035564091),(2085,28506688165),(2087,27432946341),(2088,17626477198519),(2089,3501244513218268292),(2090,11761421947805257),(2091,16383207119558),(2093,201515),(2095,157513921144741622433232223254),(2096,26267918593086),(2097,26267918594622),(2100,156455),(2102,6677217972756),(2103,1173569881087822822414),(2105,1192254240421764630419610),(2106,600867923232154303364143),(2108,14595962014345),(2109,16860476164740),(2110,15692245060237),(2111,7754883076790411),(2112,539384764021271092560930),(2115,26488164517),(2116,199463),(2117,14592727387780),(2118,26267917808190),(2119,26267917515835),(2121,8883537140631764),(2122,147315368538553383839426681022998),(2123,26267917808238),(2125,26267918594670),(2126,32123737743),(2127,56001620027),(2128,51438217275),(2129,26267916753995),(2130,17212682104501),(2131,13449173917819471),(2132,15828877659791),(2133,26267918593134),(2134,26267915417135),(2135,1196884210842746260915354),(2137,13449174320472655),(2138,8389854532038313),(2139,2337916957218235840652),(2140,16589230019214),(2142,6903391588219657802),(2144,181071),(2149,26267918564407),(2150,14866129955985),(2151,40183817),(2152,40118793),(2153,17626477228782),(2154,34291970798),(2155,22722979985),(2156,3811454250301361529882),(2159,15965644468881),(2160,9024343485272729),(2162,16864778488452),(2163,8318658068952716),(2165,9024617689750161),(2166,3811453721503374023194),(2167,27017947281),(2168,27022144148),(2169,466259532108406891104662757449),(2170,29039080072),(2171,16383207118025),(2172,3608801210791957124),(2173,8318657663932555),(2176,1163827537165161588665478),(2177,16313948932740),(2178,620167088609134041604657305),(2179,8988677133934274),(2180,9024343478735529),(2181,16455819415183),(2183,8531073870448834),(2184,12048634286215),(2185,4620674970305546434),(2186,4602447398063926965),(2187,8988604248200390),(2188,17143548969655),(2189,8811378329093786),(2190,15696548432521),(2191,26267916727855),(2193,17626204326588),(2194,276136600307456858147800074),(2195,6837538849098884),(2196,17618139442863),(2197,16036111404678),(2198,12427653247962126),(2199,9024756339014831),(2201,4477021058004511),(2202,9024755802143919),(2203,27025822361),(2206,17479206497888),(2207,12006615063509052),(2209,8949356814462480),(2210,29980716206),(2211,31856872077),(2213,11970671011736084),(2214,28494066265),(2215,14321480180360),(2216,15696548432533),(2217,8918232810735659),(2218,34107846191),(2221,7471473197640288),(2224,520199608483264574796822),(2226,9024755129766063),(2227,4276039089151614604),(2228,6626642404384396),(2229,4620604876839286957),(2230,28491950105),(2231,11759150178277902),(2232,14038137640073),(2234,9024618890623149),(2235,33325903968),(2237,10315903189158404),(2238,14321487258247),(2239,15969947823752),(2240,1173497366922792041531),(2242,13378666921752635),(2243,6837813727534724),(2244,4620674420012319934),(2247,4403268670215775896),(2249,4602480794114018959),(2250,8460704186473646),(2251,11758256689549838),(2252,15147331832453),(2253,17066905103902),(2254,13449173906783279),(2255,24204447887437),(2257,24202298040397),(2258,9024754724996286),(2259,6944672916771974),(2260,34291942078),(2261,14592727389828),(2262,25195537),(2263,37797946),(2264,3500750003434492548),(2265,37798458),(2266,47259744),(2267,12392876242487),(2268,28479629370),(2269,8458432408240209),(2274,27431622797),(2275,28494080651),(2278,13766483585673),(2279,17626203261628),(2280,33325903969),(2281,65089656),(2282,16513104921118),(2283,17475181265438),(2284,7048435559879264),(2285,31326309001),(2288,1173570164832963957310),(2290,24206058496073),(2291,6836439740124292),(2292,24202299088457),(2293,9024343484254936),(2294,31328406153),(2295,34022468292),(2296,8882986581084364),(2298,8918790362464949),(2305,39217809933),(2309,39217809929),(2310,17625670865049),(2313,76565005),(2314,16447352950415)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33181,get4 s33181 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33181 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30e4183060819201251cf25aa346744926d461d1ce0e1516f3cc906d2c6c8963458b1a05a48b32ff87c51e5c8b220587953aeca0e3ae91de3ad511f35a890510dc84e33443530d4834a0d1834e55c435310d835252a412300c802604850ff39e8575393cbee01a9fdd071c13646181c643f916d38ac5e27594dcb37399168894d2b1499bf1334cbfe3344ccb2b38f7a01280fe2164cb31bd92d5203d8fe0d396b11fbc27a625464749b91ba856409f0448ace2d387a210289d2027885a0a48f7a05fa0fd144c30687c82fd0d7c496191435b0d695ca0d7965d0fac7ee218426b09a83210b0c5260b0811247aa0160bf82d20b582da09e85123f993e66ef8242203a30e0a68092025a2fe32c851a69384ae1a495520fa4cb331a875e1a48cca71484ee32c9a49332ce2a60c480f044a0160b482d61448fe64f982426ef82da0bf82c247a995a009815a0ae868a3c0875e12984b20ee8c0a3329d7e554451304482fe80582da0b482c22b3851220396a27244cb32a88d223c79a19144c1120bf91ea0b0988a80582d60b49cf21498d2a09082566a281ca6eea2fe32c85120e883a6502804934ac1120bf91ea0b0827a80582da0b582d2149818605e93e60ae8dca519944e1a283a2516942231a8b4610b8aa23c7845258a8d21149c2c204491ea2b38d2a49aa0160bf82d26228526061817a0ae868a3c083a2203875e10b8712114850e4278e4e173452734a811247a82c20bf988a80582d60b49cf22b3926a09082566eea2fe32c9a8a6b99936144c42e14985121db911e12b5ae70448ace6b95a8b044824280582d60b482fe2b3926a1a4875e6a29ae7203995a00982b96a2c52610b99370e896a30e982b934ac2c204491ea3f9994a0b482d64f99bbe090825606a89622718b325a899360d3983e5fd980e6088a9a2de926e4878d2a8b79712367948661356a32ab811247a8fe665282d60b493e62cc825627189620909bbe2de926e487834e5ab81aa5a796a25a28d2a87796860a6a30d64dd12664d9a8a1398f9a2d8831a19f834e5fd980e60890c221c89f24935a8b6e59ae66e09b6a60f89f224788724ae926d6a1d6b65ab8d2e5a7576b0d39769539c34e60851270d39849447d4e64274dc30d3968d332c1122b3a0163708a8e72b8cc92c8c34e49542c30b08fe603b940a202c34e4dc46b70d393a90b0c1124f682c220293e513bcb462d29b610b0dd860448256271896209081aa6ef93da27e91ea80582fe0b08a860b582da0a8829e8f3804a8c3815e0568b2219d86b613b83160d399be1bb833e447912644392266a19a566a29ac603d9ac96a2d0c268f5a876e99b7a6f99b6113bc4ee0d399cd13bda861b884ed38ac34e69646b75d096ee5cf8e2a1ad981138add9a5cb9722488910e43046b760d97fa2ab8b321ad8d292c8dd8e06a875e1dc84b21aa904a6938d1a5548b1e1068b2210e8c6a38a9ba16a1c3160d399ce6a29a866f99a9538ace2a2ab8b7a49b921e0d39d9b5cb96ee5cf8d2a5cc4e2b5ce83160cf91264b199be6958e2a3699a456e8d7420d383166dd9b5e6e89be66835d8f427872e1db5d8704482424f686922d4809e8c3a0161d787720b69d7f41f872d75dc34e5db5d6f10f843202f8419759e11261a85462e3857563bd8ee12c83bd757caa22ab9a49687cf1a3c79a1d195caae31d98561958f5d755c07e753cc020f25d4386b810e61c842d74cca0627e82b9494cac60a7925165dc31e0b286da0cf500b2d48d5665d90096a3c5c66a35a4f74c84b669384a574cc09263b83ca12c8ba2056851a11e530b2b193095afd91e0d396bd74bc94e25587fa0785d2b2b48f7d4afc3d688045ff3ca85fd42dc69642d49b726d92bd744cb662caa1d973bc9fa2808f0d735cf4a41c492b24b892a294a145715cdd64855c1f68b834e5c95bdb3cc908287058bb2cb8aae3c6a0c64c898ba4cb8e1a7354ebf3af8d5932accaa32595254a4cee22b0929134ac96e34a58931c49891625ca9a8a5519b2a69199344caae62543632a783611fccd121fc4b272ada1e523ecb2623e56172a796156f2cb52882445309b84516f0c96683a531f2da931d6e6cf324219bc1222c88a3455b338f680821f18c123e05b0312c98ee1295af71e1877e2405aef3e48fcd678cdea4854c6f3548df1098cc6e0989af531bc9a631b59ab232843d64dcb2e2c99b99624d08a89758632b0950d548c6fa8ce537b046937953ec11a715542f27194f950ac78e821537b2b39bd94d0c9fe88d530f31d8e294bdcb2e17b521707689be2218955470cc5e3f3519b2c98a11431ca06280859d0fcc3f24de49bb22189ba23f4eab2dc99a9366c7b628b47db3d2870e41b4793272a22d007c01e1f642632699861007c01e098834a0d38d9a1e44e9b8c38241366dd165b34d2364d8a1931bc9826bb4b9b1a691492b7c7f62a548a70d28c6d202c2d665243130c4833d1f7cb2a624426309887db0d29d111e4c34a63246c721082451ade1822de437f54892a5) (ReplayFast.packedGroup 6 0xd39392349c9764c84b232b99fee1308b222f28a0a00b80460bf82ba4218e4217087712c8d39a7fb84c203d8ae6044892e2828d2631a8b21349c02e0118e7e51c909a9068c3a1dc923e17082b92c8c9760369ed647d92762474ae77fb84c203d946211d93cd161d09a2b48f3a48c9e867a5959511dd09a2b4a1c22a4a1990e1cb322d28b3e7ef40f70e18b3203d43870e1847651b40f70e180f64c1926e3819fee13098561618e763618a4b0d393964ec8a4319f90c11a7c02e011804200e8b21161c652512438703d930649b939a7fb84c21618b3261590f20e188721a782da652892f0d393911a7d41a39d941d0e1deb64cc9226260891e3678b7a615a17a2928a422b9887221f892e38182ea3d4834e0e1869e39d8d865fe469f1df943e8f794450e1deb64ca91ae1b78f9e4cb9192824867e58a8fce19a856e3498eb64b6869e82091a60e185ff18f85fd161cf9e0c685865089eb61b7932a50291ae769946a2d2867e4308fce19a93f25138d1a1108a3f063920d161cad249a93cd03dd39a46e80f611d946e7fa86ea4e844777fb84c238190861948ce639d896211d858650240f74e69fee13080f646e8bc20118f9e7ad9fea36786aa1ba902e3c58a3e0b69232187859a169875d28fc02e011804200e925503dce067fb84c203d8e762f286532b489fe1e080422ed8baa00e90863908e7e2e08db23338fa2043a1ae1db87721c485c207d9f021a9849609040f74878e064e69fee1308ad21df89fe1e0804200e8d861948a3e42190ee2e0858636c8afa2e280ba1db87721c486a607d82421259c924d793c203d93b928fc98251494767fc831a19f9d124308a3e31746534e69fee1308e06361898211d9086514945e7fc89f20c69d1111dcbaa2ef8e067fb84c23618d7e2f08046010954e3c084763e29e7a7d59fd22e189de16781128059dce7dd99ba19485c27ea554f00b8bc22ea8f0e7d199ba4a74d871df802e2ef8bb62eaa3de4248daa361897e7d1a1ae48f82fe553a4197fbc34a7fb5ff33e78f9a51d5fef0de93a17facf9e36790357efc77e51aa3de5165def3ba82a905cc17277b5fbb3ba94557eccac628b5d571a29951668ce92515cac6668442b10a9d554e6d39a0d394557b5caaa7b54ce33388be634ca0669055f8f0d3984d7dccb524f855473579545658c09216e83bd483c68a12c47d71f487d689251ef8318ea68504a5b0a89961186c9661f489f22cd878e4409246296920e47b92261865f4701182b97c7cd6a39a5f1346b96297c2df727e385e27d15f0310ba25610f5ee70cb832a7b95efb8f487d28965ef31bc87dd7b1d3324899c797b0cc763d95def1e39ef93b3cece77b59a30a88a355b9d6e60d399a1436c7d2259854a36999c243693257afc2a2775597b1c2991d644cf923c6896e21ca166367997a644524f49390c17aad3064305c1309e9d9965edc124ca58c33ca9039186c61a03698c1545e33283d52bf61792bd544c3764b54ed765e95162639511215ccb62b4a41a2a28c3a21588663b68ed688e5ea778f96d9005c4260055e432ce9e417a5c2da43486217a1c2da0c3988a0065e7f0b5830d323cf363238f8579dc70a0065e730d396e979acbb23d39e67166861d798c11265280fe0bf82d28d35e570d396c5793c68e4635e4736f8d1532acf322b28caa3e15e432a78a1978fc3465475e3b09ea1dd78dc0868455e33237a20534ac9da34a5e2f0d396d54d0c04201183224d05e2b0d3999d53fcb523e894fd788c8e26434e2b2b193e1097c25e38a510b2dd90a91e7ca0e019910a1e75e1f16fa0f5786c10e7ff51e781b8a351e6cbf21e691e60e75e0f426876d782d0961a4a2d5781cf4a18958c31f48872630a009780c10e0905df71c496f977ccdae8375237281923577bcfa68525deb8f48dae49b921e46e9de78518945778c2827a65ddb2b08eea7a15d1b2cf9d19775ceea6185dd32d48b1d773c2fe48f8852906596f65b8335042c10a0c25dcb3ba9309770cc4a3335a975da9a951c7c71e86a50b72ca896a42d5dbf2d58d7a85b48f7221a0061fa88f608c88596a3caca21954bb3059a8d45ac21645a483f20f8ccd397d4ba3975dbb2ce8ea63a25db74229c1576bc11a8055dab0b4828e4a75da71a39da34248771503da665d15007401940d2e0cb762e05a673a997353f0cfc26995d9f23a8d89538cb7641194e1311cc4631288361f18ac23355d9b3a9a09280b9909736cf1a7369539763d70a0d09625761e41a2fe8e41759cad28845caf48791ba4c99bbb294902d6e9cf1a1955ba33ce861d6e5c2da1875b8342499716dad23281e807a0ae5ae72e78c4e3c38f816a2cd824305a4f11084b1656c7d28b059371a2875d317cc5e8d1588b1c2876d5a8c5d209e833605b959d58acf9a19f831a19950b736b887285ea339423cd6642390b5567c4b216e84ad034c0d210454bb2f48fae26554ab3e691b63f252d752e834e56751df4048c3a3df8c463ea40ff0b580fe80541933b98bf6)) (q (ReplayFast.packedGroup 6 0x167ca06167534f0f684cf1339d3d02dc07627f8a0605180b515cc0560bc85727f7534b2d388fd301cc0673b534726a89b26ca41e300e804207852db2a799294a4c27a0d8512b2b3811a44a505f2a2905e25352572dc8a722508b1d493c71a7028725483cbfa3c251ff8008719440c21e038506b09b82ad0d6c35a597836655c435b0da835924ecea640c41eb051823624e80ca07a41c713e81c540bcf9262e4def2648ded401ccfa7474bab01c8ba93f9cfb279143f303e83f11e6c0721e64fd30b69e053f2c7320074ebf2a99de13adccfa3af47972f8879539dcf327614e4b08c9bc537fcaa674644ef2cc84ed226cdfe03d4167059889938fcb4e4a44bcf2f380f533eccfa03d4e0f49a9c9137bcaa250a4b9b6268b99348caa23484d9b2b19bc935fc9fe39249730638971115c6d211540cf8a2841a033985d349cc4e1099e761134bcb426915d2efc34e6984bab2fca2f60e74b8b2b490ad2cac52e90a41a70698d05292cb4e366492f3caa3c118ec52284e455b156a0d20f744875ef97ae3a997b911cc48618e8471244cfa241e906920ac2ba01282d648446b70e8a039194c01e0d440f703d86520d394251a7cae261d465303d9381149cb2a21ca17a72b902e49b8a462de44173679de50afc77e00b80462b08b4e4f89dee2d38b8903dc0f60af94660d393ad0afc82a383852620a8b324e686520af8aae1ad89822de92724438c8a03d8baa2928e5624b84165b989124fa441739d9bce395802e0118416043a1ae2b682b9105dbce2f080462ed803a4838bbe6469f7e16784167db9f3a178869d2efc67e4f54a4b149882a2cc939a2ab8a4a1ad4bab149882a4e686521ad80f62ea8b322ab8a4b2608b7a49c910e2924bab2cc8aae2608b7a49c910e3228e560d393b23e6a09261d93ea1a2900524bc3764d392d6244cf9a61d45272c8939a194882a1ad8b322ab89822de926e46e891203d804200e892e39d85263f9a38a78081f60d394864ed492f24b82be2778b563ad882a4e68b322ab86b62608b7a49b91ba2448bc924bc6524e682be20a86b62cc8aae2608b7a49b91ba24480f63399bce24b8c767f3907e2f2492f339892d244cf9e85346b70af86b620ac2be19480f64e68b66518831a3498dee51a8f9a2d2867e3f2946e20a8da64ff87122ea945a27c8aa23a99d9a824827a4c1910e47489122ef94223c78d8644093ce53e8e3d2efd25e4f34bab51a94622ef8baa43b8e56508944e35f8f8a34b9e261b693a120acdee51a867e2d28f9a349831a0af946203d939a2d9882a5168e56513896e6f89ea920acdee51a867e2d28d260c682be51880f64e689f22a88ea67668f8a824827a513931a47f924e38fa376510a19e20a4fcb51a8b6685999124ca944e4438e563f28ea65164def34982be1948fd237b945a61b94093f4d4624e68bbe0108bb600e907e52193a237d93fe07d8da606f9f1537bcb3e27c8d260c68bbe0af946203d939a2d9877e2ed8dee51b8f9e367a14e4ca933248192264b188725138b564939bce38fa3765109fca1f489ea3f49285493ce764d283464e84fd306393f10afc2be3f48d25447cd823f34a871df87862a14fd30af8e0f0db834e4d44a872d38fd1186cf1a1d442bf0af8b22194939a1868a863c68bc92a1ce0e447924e2f28b322ab802e011804200e8f9e0d3939249589762a19321493cb32383870a1d7876e19d90967fc834e4e493b28f492724438fca4dc8ea67b6939d447cbca2cc834e4e49dea4d947532ab8f9e557461b202908a3c0834e4d842bf1948b2238380f64e694421f48ab644794220af946e4229df64e882ca3c7939a2d9804200e81f64ff81be65d912272692010afd3a250882ca1b68f1e38394422ad8b660af944e186945a1d494223c793a21df946a50299a289942bf0af8e564939469447d39a1948b224e88e0e510877e4b686aa1c3870a51b93fe3e78f1a6f0911e51352db5be876e51b90961ba946a47b945a7b69409493d1ee516520f4ef8c764f451a73a98d8545be33e8609c793adcb763ad4f8b3e68b6621c924d194c6520de8f89447d3f243cc9d6063911d395cb4e3954f8b3e2865143bc9fe1e08ac62e04f8b0d293a1194c0f650e86524d1801e4e34eb73e8934136ec31e7314db33699959361cfca4439edd07ac52e07a4a6335e897d03dcd8603d8a624d44d8703d836e349ca624e840f703d8b2336e93a20dd933d1d8c7121d84ae71cb875d2a1c6da1b793b5194c37650c4477426a1c10e1d08645b40f77fb84c203d8ae60e184761ad8bb6161869d11dcad249a84765da43872b980f67fb84c20e1876e42686b50e1cae603d9fee130838619484760d3935d194d4721948e7e33093d10e1ca862b980f60e18b2238386b50e1d39a0e18ae61aa8f2a3e78aaa3494b231df943e7ee94012a1cae62a686aa4e69fee13083862c88f9e3ca8a860448d852a1cf2a4088a9a28283862b4939a00b89fe01180420c382fe0c88a860ae9da63928b5a39d8d87) (ReplayFast.packedGroup 6 0x9cca5668071051c12a6f59d520f9814504ac0da7548002732812a051c332729412b27e8a0629e8a5e024811f0c382b502fdd7203680027328a72297a10e7588862206989d028c00273289fa2818a7a297992e54f83a686682b658b82f2729406b201a095018c32a754405708f84ad000c002752404f27e8129000c3920009d0601a9d5274f874a0288c4e013913e44d91a245d80be15584ba0479c6613884da7609d5a05184aa5b38c863499bd601882f6015414728089fe2fda21d047cc4e7549d3e1d291c685485da10986360bd9bd502fdd3e02f9c6608a82226f580b670840bf07e820208282127089bd675a807602f842613d40a374f806a754874a0e49d722f6839a44d91760289d7a12a8e1e321856210f820e71980b604740a374f806a7549d722f6839a44d91761d2800274180a26f5811e02d9c6608385621558e0638484ba1369d827649d5a3168575047c06a038dd520cb9c21028dd7274f806a0e489fa036843e32180e2129881a1ac9d61023dd8a29d8a5e75c8f823d5880d01ac0027419d3e1d5806a7088222909913645d855615884ba38180620479d723878e123899d7a7649d8275a8c5a8858cf67198df21369052756406374f9c220888756909913645d855612e914243a90f644f91a201880027419bd60bd808e18d80de31385da028841901add3e1d5806a29e8a5e0519bd60c382f608a805657d81771a28c85015dbd60159d3e0e4843e06b9d7a743914205d90ea02880dd06bc0027418c4e01589fa1ac8bf67588bf27f7913e45091a243a863e03a8f5220188163318e5275a41770e4839644f9136468917618d855617684ba7c0414774f875601a800274180be02d9c6608381461099d722f6839a44d91761588e063878e2675e9d9275a8ffa767414727f8a06321868a4f994d904ac806206881e7589c8675a40e3015839645090ea0009d0646280e27608b2a71940e3029820a038411f3139c220e48a0227f89fa109a3da3219d6212b8bf65518cce20188522ea88b675a408f75c9d3e70880620e489fa6f5843e0868c8603780ea12b800e201881a05d9d622279c4501ac21e72982ee087937e01a407375c8a762979d8a3e08f5662a406b4d589fa58e8002741808e6f580be0879ca601a83920e08b0627f8a0674f95f21099d7207aa01201c913275e8206387807602d960e590804a71993e604a9482047a17209f963606b8481023c21e72980027418a0227f89fa29e8a5e03682f20c295f258e81467628e4e283914275890ea07a8c4e2ff9d3e0238bc60819c2208680ea58388063549ab5081c39212b960d023c9fa02388b2788880675a822e03a41eb7628a762979d723e08f565914147297821e29e80da0c29ca60bc95f201a8002741839201c9d7a743914242c90ea0859c220519c660298206037414775e80da2c28b0627f8a060328146012808e758879675a81ea3458a0227f89fa10f99aa483421701c839205b84ae085421f27e82b229e8a5e28182ba01e830d085c07275e9c222c18af27648ff273b8c12758890222f993d02bc08674c40734008c05000c9fa013914243a80022fc8be62fb8bda7589d7a7629d721aca3da7089bd601880aa08580e203788060bc8612729401323a89ed000c0021789d4628085da16740030049c22013821e758807245090ea44ca11200083d20e485e602b9bd602a85460f68c36760823671984d274f42376f59d6208d9d3e10b994e6f59d6229c8a5e75a885a205822e537423707e8236038881675a40af74f87420f680ae15c47431348571179c4ba0f783da30d80ae7608532719457302d9c65004c0020139132844986a15c832e004457733d98590f9c07a74c4013754801276283e60c99ca50f9c07a1709d31004dd520f48a7629e832672985761889d4617890fe00483e60f68c3612e9d82764875a40745772808a06169859915cc04e0879d6201c914243a85766f544cf2c189fa2bc8741087d14243a84ce7088572451926227e821e1799bd68f6884683c9d7287288de30b9d8a75e8f5631e8e1e74f45e7018857702a916915cc0820259bd672980aa0858571087c4ce708806275a857602080966f59ca602a821e15c457775a9c22451926245090ea2c189fa2bc857675c8c2e17988061d0dc961ef45e731f8e2674f457727ea3da22c9bd620180aa44044cf451926245090ea27e808e15d9d6a1339d728f688b26f5880601580aa0bd80e515dc08e27e9e222389d7263887be30b9d8a2018f5632044cf27e86b275e808e30b8e1a31f8c7a2018f568729d89013c39a27e84cd000c9fa000914e44d804e133cbf22f99d6275e86b29099c21013c00245591a2453913675685e627e8a067f7804e01a9ca61d086360ba82ad000dd5a17989fa133986a44c800281f83e675c8b7e7f780720159d628f69bd5000c9fa00080aa7f7a0126f58bf275ca3da75844cf75685e615d84ce0f7457775685e62e3935e7518576004934d4d7ca7629e83d218990c5))) (q (q (ReplayFast.packedGroup 6 0x17820e1658fae3e883961b886da66f9a1a49782da02392ea18798a63358ac668c99f23c19a4a8ad82fe8249f627f580da4c48e16585439708183824218afa696973a410805e083859619f831a2d28fae3e88f8e0e59a1a0b6808e1878ac6159a2b652a43976519a5a3c79a560b09a322ad8c763618e927148ac64f880e202582920b09a320b29a56502882a05e98a20439e023a6988266f8dba6914383017876e081405f08385960818fae3e88f8e2be86aa412870e1c4838201783760d3949e5bb83968cd81320e6c2c25b041335d08aae4da936e2d8867e0c68b4a80a972a36198562698e923a88e96503926e49c92762b193e203891aa1bf910e47d878a09e866a0cd90c220881321128a4e1f592050e5d3722d28e4232a8e925ca839372ea091017c20e1658206412870e41687120e08fae16490562be867e2d28fa22c48f8e2c28b765ce834655299460e482c268c9a1a6968f1e0b299be5028ab631d8dba3619a463a49c522b193e203880960a4882a62080322579bd22a387f67c2a19a01743935028fae3ec8e7e23298a10e0da560d3973d0d7c34e5d442f70d397b9081c20670742f30d397790bbc3425e342b71e080f62f381e2373895d0abd78e097c34259642370db834e571422f2f48e7d08ad08a0838b2e3e394121db8772416867639b8e622588d1a4708b79023cfae1c3808d087dd0a08742230dd94c9087ce622ff8bfa4f842170d09835084c34e57a420f3e897463e8834e69742070de81eb0d2973906bc3d603341470d2837a60c412b2f18402639411f1cc8471038cac636440b72d2831a65ba09102ae10e4f840a30659f3d023c2da18c99f20c140737008fee175406f2148cd9018c4323214053316847d013c4ca50d400327e80027328062013805216d842a8f6849612685be16e85a27589c2275e9d8a7529ca67518bea1e740530009cca018804e01c9d8a02380527589d7227e8a762979d4a3e08f5601b80a216e9ca628392d663d810e0bb966d01bc002732806201c9d8a75c9d4a3d58a5e29d8f8201b9c220149d622c18af23039d7a24088be63683aa66340a30009cca018804e01c9d8a75c9d4a3d58a5e29d8f8201b9c220149d6201f8b062bc83ce1269d7a24088be690407328089fa29d8a5e30585be01c408f01b9c220889d3d01ccf0e3c28ff23e1406f0139d3e02d9c6601c820e01b40730009cca013807e01884967879d8a0149d6275c89fa29d8a5e02b9ca67528f822838f56694406f0009cca013807e01884967879d8a75c80527588bd627e85ba1689d4a7299d463d58a0e01b8e7a4b58eba08f881275a405375c8002732804e01f806274f89fa29d8a7a297a096306884675a807212580b683e83c67879c66168841e0459d8a3e08212014407327e8002732a096013884675a8c1a6d49d7201f806274f8b0629d8a7a2bc8a5e70888fe089849a7fd83c678785a210781167628f82014dd4a75186227418f561789559013dd4a6f580620009cca29e8a5e0239ca60c282f20149d7201c80a270881ea0139631028c0720149d726f5800273280620239ca60bc8a5e29e830a74f89fa29c821a0289b528259ff6219849a27389d275e8e1e52340a36f580720149d720009cca018808e72982f22978a7a0c28a727588862206963101cc05275c9bd60009cca018808e72982f22978a7a0c28a7616f9d8a3e08f5658183a258740536f5800273280620239ca60bc8a5e29e830a2c18a0227f89fa2bc8c0201c9c22014842231395fe2f180a216f9d8a2839d626d4a09681b884235488fd028dc2201880027328b062bc83c2843849a758890275e88be57e408f27e8a0629e8a5e02485ba047405374180aa0149d3e08682f203790de028808e02fca022818599028c0620009cca168808f0979d4501cc0027328c026f5806229d8a7a297808a125835e0f3987210885a2729830a741862275182f21789611018c00273289fa2818a7a29780e2022806205180e2028800273280720189d4a0e89d5274f874a2bc8b0a171849e4069d8a75e8fbe63385ae04a80be349808d028c0027328062038808a27e8a0629e8a5e02881470c382ad028cc860009cca01c806216d841e02840630189ca504add467528a7629e9d06188960902fdd467528a7629e9d5a18785de1909a75028dd727419d4a0009cca29d8a7a29785c616b9d8a3e09d461888f56178995d01cca02281859a028807270880027328a7629e862204a9bd601f841e63b40737519d520009cca29d8a7a02281ae752862201c8422753407374f874a0009cca022820601c40a32808a061669d460519c2275281ae6f58002732808a0289d4e02f40a37549d3e1d281ae6f5800273282061089d06178822a02842076f59d3e0009cca8a39d7a2c28af275c8e1e01381ea68a9a3664e9e0a0ea9cee68e8fbe76241eb27e8a72297886221988e26d441af74f9d520009cca8a39d7a022842a02d9d727198e1e752874a01c841e7418c2e13485e21564073) (ReplayFast.packedGroup 6 0x7d44b7f3fa8d421a48d8e28088464258d9a61f8b9209e86922df993e650a0da64e4b932808692215e1ae321484728081120bf8a026ef8846425987e062809e0ae82d2652484728089da2119096215484728082c221146872bd8afe05a453b1a185392e3c7821e1894e03d4b7f1a399452cdd9d25d9978e1b798392c2cb364b64b0739a8c4239c4a772d48fa63b290111a1cdd603d8685206c81a562970a1b99839297cb666a74a3f092863a39a4a0f58083425aa4a031c089ff4258da927bc9fa774458b3d0858a01248eb606834259a458b1628e8d22dd94622cc34e5b048a70d3a3ad218d67e214c34260e48472769bf1099cd2618841af1599ba1014e352521989a3e88b761a4868e86b810e1579cf2099968206b81960148ac678d9e01210c03600882b920bcad256582da48c90d26e8481f0db95c5206d58a5e347bf2b187bd205c2da4b983ee185862609b923d0efc3be6589cb5204d7360d39a49203cbbe5d2480b5cb834e68f47db1b786f65c847bf2d49ff65459f711e7ccf638e90d51e5e3ce2c747570468cc210f474b009a3551d0cc0261c46d72b49595190c6de47b463f2e7a125184d0861da859116fcc4e00685bd179c70e3f445df0c182d23a045bf0b6a07a8058cd516ec2a20bf456f1b991ed0a1c28615b9491167c09267c8ba60f2422f08ba0a1166c31a52a45970139cb1164cf32017906515bc3765aa42870d1834e53a427f2d38ac24f841772f7a10104edeb619f9a89013c13a5aa8376524836e56c837a5a4867e5a3827e05d96ba013968905dd6ae2cb8f9a3ee8f2a1b7a0c28f0932a5a6910e0448fce6a191ea321404f5ab94925a5867e0c68b2e01391b246a927e4c19856824969a3a48c8639082c1013d69601386aa05d404f5a58596013817705d875d013d6ae5a590865ac8aae0f9969e3e6866a11094922cb875a1c490525a18446321818e0b084b25a68cd68098d1a38d804e7e9427f04e96aa0de96965a4968e09f930646e9eb65ae908a165813a5a2427f04e96aa0de96960dd949209f968e5a4968a0de96960a1932a7ad85ba5ae42870de96968248e923e68c8a0a1859e20342870db95b22cb8aae61d8b7a5a98ac60a8950e877969e263969909fd6925a3926e46e9eb65ae908a165857504eda22164859a0d398fe15d834a63293c64f2813a63c834258082a209f8e920d0834658094ea2b194568778a5a54382d282781763a0427f0d298ca3c7867e2d28f9a89999060d0834658094ea87798d22ad8d868ec85ba63e413b3c7867e2d286da0c78f9a0b28b6e27c8aa23a99d9a8248d8652a828609f93064c6856e44691aa4ae92466fb997619a8cf204e80b230a8a122f590c916ed08a165459b164859a68845b71a28761166c8a616685b60d398a116dc67e1b68f9a0c58b4a0d399063ca859e63ea0c20d1932a53a91ae443866a3f390c21108c863468a3e635459f4268595166c34e6289086165cf02321459337098b515dd8a20d3968915ccb4e87d455f0439d4210b8c0210e455b35a90f206389d625c84b282587f24d244374228e6a39c8dc610d4313253895236581aa0c4903d155c5922e48e8674a45473e5a1b23f344f78688ded0acc2b241a85cd138cb526fe44d3420915d120ca76341952911fcad27ae44232e7855d106c34e5e843db2dd8b7237e43cf2d3a0550e5d0fa8a68a9a2a996750e4d82e0d096710e0cfae3ec93de8c443670d3836e576420f08395dd08bcfae3d298e61f68c5a10480360b89e6504cc6d65c2405f01780e304c80e108ac342083c34e0d1948904cc3420d3963d038d5be0db9739023c36652f405f038880a081805e038808e0d397422ab822a5a240e301782063eb940a08b8afa081940a5ce805e422820e165867e3ec8fa269680e21c49db6374a26a686a31229a86da0878f068ad9f961a98d5e398941262840e3081940a5ce805e422820e16580e209e81322b1834655299466289412383876e1dc849a4168e6104cd73a6968b6e2d28b126929d5e27c990a7379a1a48b83460b28f1e44692ba491954a65d87ce245879269140e35ce83c286b98a1023cfae2c49b9a39f82b62f4405f0838596081805e0e090860e581320d38afa19f831a2d28fae3e8973e4dc97422ab8392023971e8cda36e0f380e209e82920a783da3a493e21e283e65cb87a280a972a61589a649c92761bf91f60dd833620b949e05b80da3a643e72668c5e43043db4dc867e2d2865602d83765ca816e52781123a643cf5d08b4a5cd940e76686560dd827a5caa1de52743935d08b4a2b38ac65ca940e0e441334219042411867e0c68b4a3eb8fa23e381320b6808e1878ace2b1856652a86663f091b249f98560d3972904ccb4a2c48f8e2be834e5cf97428cd8aae04c98562de972a258898287b973104cc37652797424dc973e19f9272322910e61d90c25cd96c25cb968a038809e063810e0a4829e04c8e9a5bb43975ce83960f0c346552439708183824219a5a695973a4109046)) (q (ReplayFast.packedGroup 6 0xe1834e41f8daa66543871508c2a0e184fa19b49270d39b9113ec562304836613480ca211908613e981a609982219f8aae0f944fb249834e6e39a063179a926e2867e3e68d2e29093064c5999644691aa4b182c265d866a25b9b3613e930d249c70e18c85660d39b8e681867e3e686e246d90c1211cb9220bc82e66543870e1948619bc8466e443870e185434b583762f743871d08366134892615081da30480ca30a8b4619f838615845430449a6d0e1cf9a30d871237a85420e1844243093064c691aa49f866a19b856618c8c5e0f993fa2ab9b39317d81a1b69a9130ddb926cf8c2f72e90c125bc99a2649b35249c9266db834e600492724987431d09b8d249cc1203289260448c2a25b8b4619f856221c8d2e4308f8a4c1931a293921e48694d5249cc122778c2a032896e2d1867e158887234b90c23e293062939dfa794921e3629ac22494c2b8dc9ad125bc96a25b9b85158c5626e149873cca3d62614c130c5831a5e24c0f3ca9ef12f9c3a26799acd23ac05e63a450b136850a38b43670d988e923dc68e2d58ede25f8d6e477482f3c09a49134c4d222780de6b4463b26f824d134c4d220b889e0379b866e4863a2f9981a1dc909a6e28f1a4259b8e8999c520d192d623d99952fccf1a6e3a2662fc9c5118ecbe622780de59a882e6e1a2da275999635a818e43c863a12c4bf31a29995134c82e22780de6e1908a66584d22fc4be722780de2f94bef6e886221d68d267ac482f22780de20b8be7665868a692482f20b889e03799952e6c70a6e84a631b786ea5d8482f22780de20b8b9a2988bee2f98c0e1d787126069a4a0e883464b5818e755a2ce7804c0f0139b8d2fccbde4b54bef3819a4a2fa8bde4b59d1663c4beb4278771298c89e0378b9a6a48a626e48be34218771298deb61b7932a69291ae4438a626e3962a82485663a485ce0e898f12e6c89e037882e3818b9a1379a062f792d64ba9b361d787721aa870e4279b926069c3a3e79b6e25e80a71f480a52f7c3466064b9b2b4981a0d192d649a98f12dfd10e19a8fce280c44258849af26b997d20bc89e03788e91d4cf1a2ab8f9e4c887521aa970620596a5099c2da2b4a07a3ce9232424a41a3df90d2099882d1bccbea5c143f741e84d20fd45874268585005cad23e0830a0058625037c0de10d43f70fd907a2f88b9918ec256093a3da18e8e6510dc37a0d397ad037c0ca8dc836603784361bc870e18c989a0c68b320dd834e4b5981e60992ea3e6867e5f3985649b927246a910e3f388125b58d1a06391711bccbde10d831a2cc83760d392d660798225d886f26098f9a19f8b7e5b58a02063868a5f3875e61586aa49b927246a910e19a8fce2fb8bc92f7d0862e4c34e2048f025b546f32f996d5134c18e3019ca910dc4d242283760d392d620484365b544d33ad8ad242283760d392d64e7928213440df032a3720d980de30386f129bc6922f746f303286f22cc83760d392d6607982260a92ea3c697ce61589a649b875246e8bf25c146f32cc83760d38a6e4b5981e608982a5d88b562ab8f1a1bc8f9e1b7a3c25c18b924c84c0f54480ca8dc8366037834e5cd96d623dc68a23d4bcb86b804d037d5122b4834e037926a5a940df2f280de29b4bef34684425674a6f0d38bee2cc981e60a97621b78f2a8f08a6d2f2d09236a9e2d037d5120d3902a19d9e0e42685860378bee2cc8bc9301c9d635a90f28f68e712f2c6aa275872e60a98265d89c5686598024ca9336443927e3f3a3d23468bca5f34bfb0448fd52eacad234d8ba9134d02a13486a5161deb232e8ad232385852fdc72e7834bf33e7834e608981e84ba14e36592166004bef3e78f9a6e74beb60aa15a6074be72d5869235e95792f8cd5a3bc8fa233e900647f9151134c9d635a90f206384d239ca0968f68a3f28f84ad10dc9d635a90f20639d561a284b210d8a3d2f7d09e1db4bd71238bd301789952efc1be3c44bab1c38ad2421a22a1644b935f389825639801257c95e03d4b7f3c78b32699865629bca6e5f348f70b090f282589711bccaae3ca939e1bc8da2472896226989825f398022b388f650b9e6129bd6d6280c3764b588e3274811271c48470d398291d0c34e60945630d3981d157cdae84d452b354846212c446f05f9ea10efca9229b8cba3e0418b23884b5032c0ca5fa40df0149511032c34e6d540af7339335029c1be77c40931ba9fe901dc25201d824d016c34e5d040534639096280987e1a48b920148b5633e89d68758d6239a8b061db8c86043855e7348ca6094852a062817e02b8faa032a3ce3aa81f5014cb921a488464258a023ee8b7e0169096280876e2df8b921a4987e1d098720ef80927f88e723988b9e1579d32272852a0148e01016c76e0ba873238181fa321810e157843e32992fe2ea9f2a7cb9f267a78be2158805a45e917643992660379ffa34c80a67c88cde11b9f052eacbaa158917a818839e7b29d0e7f14bab7d99eae2f99d0e33891467da92b25419ffa) (ReplayFast.packedGroup 6 0x15298365ce978e19e831a3e7917e0dc932a52f96da46b86960e883b28a98669152c3f60d682da01c86ce051868276e981a29697390fdc0721b3814640887325d9872a18a83f65ce978e19e8edd0fdc14618a8072408811e1cc9c5d01cc34a01c867a5e343b304394060fe83a210f8ece676869635384b634f93e62e8828e70d8cc507ad9be06f9a4501cc34a0d6807207a837260e94be3af93a20d681465c296aa04383b260b854a5ce986e606a1ae89ba1ea723827a0a397d229983f65fb8362436923a60192c603598826708d9648a43f774596d90eccfa24e8873241e8cca0fd9c0a3718dbe5ce8ece4b49c2a39b9ece6ad83b101cc34a01c44531a5810e50189e23389c42114828e1178be50ecc3b23298c1d01cc1ea0dc835a051811e4e894be5d9862a1af973a61b96aa043978e1ab96da1a583a25019f7a7e0850e2f984aa0a380711afc1465d9862a1cc970a1af973a1c68edf7de86965b64ebf49796a907ac1ea0dc834a0d6814652f98365e396aa03ba1ae7049819075c9ca73481d630145f3278843215983d217c4ebb11b82553ade20612d4eab2d393090d6c37a051835a3f295dd0d6c7320d64ea30639ca9032cb3e2d180c9301dc7e0944a3f35a8c060638a3d25ae26e524452725a8525397d0823974e975039741256cb8e2564d5705f8d553a3cee632b4e87169858d167c5ae1674e832cf8ebd39dd08639d4e7b2f6a405292cac62924e6f3718dbe37380f62f147d71de87d539acbb26b94c472e78c45399c77e7984e5f2e38e5d394caaa45b43277c683267bd4e4f3a4930a52742030809e9138ecf3e7394d4712d84a63518479092c46e0924e3705b8d1a26e403320080320c84d57275a071332d07a3554adf2dc8f4e2b749cf223840a1e889ce0a48cc9355cf4a5a08dc636f8fa235594fe81392a6402a14a6234e2f60387d25f64e2741e94fd380cd5e380495f1e087862574e233e88b5213892ee54243830e09921387cef67104ca34208f323288eea3b092a62f4459b2d2859937ccad23ba82a27af9fba0bf923e37c4ca32b08ee23288f75222cd162228af64c09509386c9fa4a892b51f8ccb61f84e1364c8e99292c29e2924e030ee84ad145c5163804997373899537ce3b63e04def36b9ec68ce4c973258f81375c95203d4dc32b08eda7a34d533548e21364d1ba8304d8f86b828e0439c8e4dd8252362c0f68c34cdb33685cd35dc3160c69795270cace27047e304489da6a346d303486251b3c6ce1b497090b3d0be4a382ce1f8920135bcf3a6e54d5b034862134dc18e76f4d33143842d338c29a3384d27693866933ec2d603c830d338c6960ed85d5278c6962784cdf0d3947905dcf2605d4cdb6fd85c9034ca960f580d132ae33a2979329320e27e28641470478145309c7ea3094c7f35d910531ec78e5f64c5f2e78ca675b410b0a681092efc97a2ef46f341b86f241c4c3700d82d28804c2f1238bce2c842b71e182b525bcbb225b4c2b37a80f64f74c136da826e48c411f0478bf31cc8351047c37a0474bbb16f8621047c1ea0478bba2b4834a5b689265aa4bdf0b59ca11c7cdea03d8ad23cc871e3df4bbb047837a0d299b24e896aa0439ffe0b482d64f98e9a72397392e4c04e6404a6301396b528adaba6b59aba6af9aba25e9ac925bcbba37d484735e8a29041c0220e981067c0482f3698945204dbde07d453b0fb952e4b98c9232985822f1846214e47530a39ca110dc75210d474310d87421d4c37a60647430d284351bccfa242b466f043843910dc1ae10d9b05158c10e8a744233d0861d064cad2424897e8fa8f0265c842206485432fe9cf10d9df124ca41af06b836601485410d9c36630a44d3272956d0d9c542158874230481ae0d9909a21143670d98f9e13480ca2d1866e0d38d2a53997ce3448f1a26396d64c886aa64d973519bc67e3e78b466069b8a1ba8f1a54ea2664ca8e9271486fe46b910e58a866a3f385661109996346868a5a8456319b81ae4228b92422882d13ecba633143870409c8906bc5421588c2a0d981ae0e1902213480ca2d18f9e13e981a26687525c186f21b990b64cd980249fa33e4fe8aae5f394e64ba89c6424872e7ed475360687525399da65cd47536068f9e2ab8f1a4c88a62137868e1d444fb0d981ae0e184d2032834e13e88120d39a06368945a4089b8a54e93324b199961a482c21d79b3625b872e4c38d1a63c9a4a86b99da755828e4f944fb0d3836613e9b8a204dda669244fb0d3953a4cd870613e9a9265d881206a98f2516a1ae780828e66583a267993e513ec4de1a4999506bc56230a838613480ca2d18f9e06b84fa609970619f8d2e3f38d8285644fb13484fa03249270e88e0d13ec34e3e78b466819b8e4a6867e34b911d06bc3660e184d20328b4606b982619f813a5d892ea5f38c2e60641af0e1836613480ca0d386ea3e78b466e3867e34b8fce04e93066a484de46a82da1c28bf258a81ae6e243870e184fa60a907e36a96d513ec926)))) (q (q (q (ReplayFast.packedGroup 6 0x3af8b2e2d886760d4847219485fe3e6831a3e197520b69eda65297ae33d89f27668c5e09e93064c688da474927e299886e8f498565ea87925ed4f873d4835217f865211c8f865eb9d9a09ea1ae5a54f8717683523cf84713ddc0726c44f43560a0913cfc0ee0134edf3af8edd3c3c9d67c74ef327c8b3a4814eab3a48eaa1214a3b0a88a393b8c0723b7c6525ec4ebf1a283823af96e539bce923a98e6d3afc68a3af96e23af868a5b68ede2158ec25b24edf1a283765254ebf1a29e2a3af834e1a299663b3c8563b0c27a0a89d9a06b4ebf0d3868a78f42230d382213a2cace6ef811203f92fa11b4e8309e82a23f181ad39bceaa06b438339b868a0e095b539bc36e2bec68a5b683831a286c9087d08a37498921c4a26a0e08afa0874a3b2d38a3937fcdfe06b492337a8921399cf9a0c691d1230c8721f48966491920a23042030809e89375d2920bf4dc78c2a02e40c4d9301c97bd28fc6a243ca09628f4d631c58381353e0c68659a7d243c90e24e46633e78669168c5a219843131f38311343e30e3014d0301c97ad33dc0725e844573ce84551f5ceae3a789f22a787d64c740930c78091115c8da0b685bd0f8c3165de412f04b83e26a0412f115812d338cc4e033412f04b9751332cf1e81445bf169861d083cd2e08341eb00785be5e897ae5e98f9207a4ca715f8d5907ac1ea3174c7b2ce8c81317cb3a6ff4a6b33d9295087ca6a0874a8b2998a8a8f54c5301c94f5311c0726c64c1f4759b426d689666dc46c31b097b1131db221314c133588052067484f2b08ec23dd44cf1e087863754083213808233384ce8e68c451fdc94e41787f68894c033e8a2e92fcc07255d407f01f95992fbcafe8734b4301c9b09066c3760664aef07b994e815447b343a02250b84790f3e09e0f3a095103cec21034a473108c523e1499f30092dd056c15a07d45173438c5a145493b4a28621022c08a0268901248c71663748ab22a899e4d148ab22a899a53448ab56489a655f46c31b09b161bd9a79028c0a219a44c746f9b2e2649b4d0dac4c63688369131db7e3699a1512fd7f631e9821028c4be13184ca028471b34087f24768479083cb426bb408f023820d1aed79a7ad9771199cf1a3e491a517fdaae007977916fdb1e00797bd024cf9e297932a02442830a089f20c68b4a43093064c691d24449bee0cd88aa3a045377ad995e54e96c513dc0725ed813a5e943677ad86de0d943f76a99aae3a99ab10f0cb6a48192224ca9bba24843b33108439023c342023436b36799f90b9c34656a41eb80b893904dc17e48482d20b5846d02cd73a0d0994602c86ba5ce813658f83f607a881a0998ad20b9834656a926a64042e70b98f920da858648c827a66f9a564a686664ca436b2b48346559926a62f42e70b68f3a0b9923281e90d22fb42e70b68ad23ce95963e0909a1d682e6189842681e42e70b68ad23ce95963e0875a16f862507ad67e2b4871904dc0b21ae973a58f81367689a626749a5e07a8f920d1954a5029a1a689913a4ca866609ea1ae4a79cb60bf82d20b599324f9845e6c041375ce86ba02c963e69899d23d4831601c86926978b4a3e481ea12e83465529a1a68982ca3ca913a899932a4cb93363a491ae44391921c1866a3f3997611081360b981aa459919e0da875a14d83d217f436b2b499ba866859507ada626978f921cb83c27839a1a6899a5644e813a4cd880a1c1818e65d81aa18e81e902cd9461ae973a0da81ae02c9a5a58f9a6268986ea47b953a697932a4cb93321a48c8a47d92260d1954a0b080521379a3269599be071cbbe6919c3a68f814713d836102cc6ba0da81ae2cf89f25ce83162db807258f99d26989a5a0ec8f1a2a89a1a6899a5e0b28f9e7ad932a4cb93324cd834646b920648092c61c1954a19a99760b0805233c80b22459a3269581c66919c3a51f8145280c346569483f0d195550dad73a58f836a2b18346552926a62846171859e6a104471b0d1a1ea56b810e641436b2b19a625029a1a6899eb64cd83461c1954a65d836a62881aa0b482d60439cfd1b3c33605b9e011afc34656b46bb01c9a2d1abc6526c3468306392a919ece6621646670c68b4a1bf91ae443833619a8fce05b8a0118acf923e69ae917ad09236a454b5f4a26e5aa43f70b6870a3ce9ba218983ee1008c1202f8f3a0b68ad20fd8aee2a5a07a48c858643499f23e08ba620f43f73ce8ad281e923216190d267c93e23e08ba62138ccd0ecda266869a5a1b79db90dec0725ec43732918d924c1436b86698a10d6cb4a3a240730da80710d2ceee4bb41476709a3d047c3aa31740a37eb80a27c340730de834a01c8b6a0d6814604796aa5ce978e19e831a3e7917e1ae932a46b86661598bf2043837260d986e60689f22cf920621b83b20fb90250ecc10e5e386ba17a90221cc97661c8862a7779f7a7e18ffe3f7a1ae66d826a2c743735aa8bf25e380721ae81460d6973a47b80ee606411f4e8814601c835a04786ce0fd96aa) (ReplayFast.packedGroup 6 0x220431f00b875d0bcd09e068c02e1dc40772dc9c5622e89ca13481da29c8af62c4824e01d81a100bc07200b41b741e8fa2493891104bc88626f87ae8be846d00bc0161a386965b34017005812e00b8f7504bc072005802e06d41231618bf500bc2f2005c072005802e04b9b16005802e04b844d005c016048812e0c7435f35a818e2758bed092ca9e09241231a2812e0489ea50b3ca0260c41231a2801604b83826598ece667401704b856a0bd812e15a80160d7820e1a8812201c97b216f85fe2b48df276a9b060d48cfa4f99bbe6bc8a9e14d9afe2729879048c56a1a8812e17f80160d78f3a2b4820e76a923281e829a17085a624386d60b392ca81a81223968d0d005c56a0d4835e00b856a1c980161a845ff01c9431005c0162b4892601345bf01c9a79005c2da3ce85be005456b0d7856a08345371ba8f922ce824b0b28f2a27c8b6a092a0bd0d7c12e2be847107ac0725f0412f01c812e0d396ca1a2977904bc07200b853619680720d3853604b97ba19981ea3e1835d07ac35200b90a208386760b69eda6528a3e07a412f19985360d3938e0c696ce3e68b2e083802e19d835237c8d021ab835e04b9eb64ca933646b910e49f86626bb86461108d1a5e985fe0638efa3a28e021f146af2b482da3ce923281e994a6cc827a5e890f283697a5199c53611c46472d88ef2228891d17fc3b606184ad14dc68a083802e0e09e721a28f9a2cb8676191856a5948aae3a085fe14d932a4cd910e49f92f62de8e6e3b5a1e232145ff3e68e827b688da06b8ace31785fe4c1931a46e927e54e891e26a9495191c68a3e6867615a96523a0885517fc34e5b4456b426858615a45f73a09f8d16ec34e0dd94cd168deb68479d7515ac56a32e804d15ae41a30e85c248f45134dd80f60e18f9a2cb85ba0bf81ae3a0828e2a69d763ca86de4c88962115e30e09443bf1b981990b3c20e00b8f3a32e87e60ef85a1083c2ce0838f760bc820f00b82ce083845601c9b15115c20e00b82ce113c68a669431f01c8ee26c3420f0b3820e0bd82ce083837a0c780721ab431f01c831e0b3820e00b90a60de86ea115872269e9f863ca8366178a2667d08e9274a8c3a1139cf10c7c472083c2ce1a2820e666424b0b289f20c78a9e1f492022ba91222469975083c68a0b3824a0e099661a286765b6999e1ba953a0d6932a39b910e08344f746e953a8e9424b1a282ce0e084566598df206b8b3a27c868a3e48b6a19d831a5b693ee4fc87366558f2a649813a89983464ca93366619daa54791ae481870619899760508cf206a87d6660811203f89d2092420f0839985123d7660d096490bdc0726aa42cf0bd82ce0d38d910bdc2ce0bcc68a5b942cf0bc848e0bd82ce0dd84562fc8c4600780725ed42f312382f60bc82ce19d84567b681ae2a68b2e0d383765e4983e5308ec219992ea86ba025123c38a0bdc2ce0bd8d62115cad200b923211585c21b5875a42943f756395d10fbc64661542f701c82ce00b82f242782f61239eda0fd81ae0fb84e50fddeda0b68b2e6ab83f60dd9ba6558994a6a8448f01c838259542f701c802e42782f20b3848e0bd868a7b681ae59483ef3a98eb240b42f712382f20b382f67b682da2cb87427668ea647b827a6e986aa1b988da48f8ace18999de0fb98c5123c3820db834e57242f301c802e13d802e19642cf01c82ce17f82f20b3c48e144868a1cf82ce17d438b0d3a3a90b3c68a19d870237c81ae79580672cb9eb64ca910e6bb8d1e1b78f9a2a68f2a4c8898226ca3c20f98b620d380665b49e3a52540677ad932a3229e9a1dd91ae1bf932e1b78f2a3208eae3a789f23e6831a0d98ef20cd838a198856a05080660b390cd1cfc02e13d465f11b824d144c48e00b90a604b865a11c835e1978f9a2cb86763ca9eb68f0932a44385ee3a499ba0d397a26528351123c48e14485ff1a2834e5b245ab0d3979d144c2f2123c02e123868a13d965217d868a7958aae3c68f9a2cb86de40b93223a981ae1c08c8603b82a239ba1e222a44f71a29e71123c02e04b8b2e19d84721968d4e4ca910e17b82f619497523aa84f5005c2da35b85aa005402f01c802e1a285121239ea5144c48e00b868a128c3761cf448f358802e1a28ebe39085c2215402f35885fe128802e6c39432123402f1288d623b78ad26f68f324209d2a47885c200b85122f3848d00bc02e12344a33e284a235885fe6c38ad20b68f4a3e38bde48c85c21698bba3e04f8f5ec8ad20d1926a55c4f8b35884a20b68f4a3b78ad20d49232115926a16987162ee84a23588ad20b68f4a3e085c24a74bdf2b4871611544a32f784a263246871a189012f7c1b601384a312885fe6c38d6250c86a20d483a22b4810e76a9c8e7868bde38344a33588ede2b49daa72386a20d483a20438e0e88884a27284edf17f82f5358c38211c4cf73ba8ac24b24923358892203d464b0db8649084c36e08445ff01c85fe3d48edd28fc9d628f45ff01c85fe3d48ebe06d45ff01c8f52)) (q (ReplayFast.packedGroup 6 0x32291f64b196ea05197fe2d59c3a0638d7a60584b63698f1220b891682592850fdc0660c6802a06b8a9a27c8b322d88f9e0fd94c64cf94c23c6856252886de7ada30247ba3c24ca8222258898226694ae48194b652c8ace03fa0061fa886e2dc94928789c8e76b912a1e9a3ce29e8c9e857456353194c200b81ae0b694961378f1a3e7831a27c8b322d8949a85686e6186932a47ba3c22588982266920608894ae52d94b221ba016801a1ee2d58d7a3928aed115c70a0c743f700b8a9a2cc83f61508ae63c683863e7802e1d786aa168a3024cd896249f858a4ea85625f58ace0448455158e3d260285625ab458b2588f1a8f089821628ace0448ce6115d2fa115458b5f2a29e0439699150cf9e2cc983e5db8f2a1b7a3c25f682c25b843f70bc8f9e00b8b324ba84de0fd875e1aa83ee3c6a302150970e5f59dea263980a70e97f1150e3c2260899a5f29c3a5f143ef60f97120fb97d90fdd6de5b88f1a3e78b325b4a3c21aa831d019c34e229802a019847e06b8a9a1628f9e2cc836e0e2854259395c21b7a3028f0898226695ce0fd890d162c02e13785432cc836e0e2a3a656e861a1c082fb260899a2439c3a574406700a909e019426719f836e31795e5019cf020be402b0d3802a019972100ac34e1508066527974a00a82665cf8f9e2b481ae2a68b32151d71e3ca87da151932100acf9e2b481ae2a68b3200a971e3ca87da4c8973e151c9628f089825ca973204480471fa942e19e402b2b48cfa49a82da6da8f3a48c803e00a804609b8b9a24e858a104454301983bd11fc36e51e43bf0d381990bec36e56d419b0db95bd019c1ae0be80668d99da676a838600b85aa2b48cfa2a6834e2cc97925e693823e4804a05f926e46e875e1aa90368658da25d384de5bd417f2de9856260977e50b9785019c2fa2b4802e06b8a9a01990926e0847e2e5a2463c58f3615085ba2cc834e4cf94a2530865a1b794b205dc99a8c040670be806616e8ad200b838633e9daa0d3831a06b8a9a2cc985261193b619f83e65ff846e05d9816620863905dcf9a260891e5ba926e49c91aa443875e3f386aa3468d25019c34e0be8ad200b81ae2cc9daa0ef817653294c201994ae615926e46e9eb685694a21378199019c34e2cc896a52886de7ad873e01941773e7834e0c6802e06b89f22cc8b6205f926e49c91aa46e91d21bf910e7ad877a19798424e99a9619fa09248c92ea13785463f38e9e09e97d65c3a0da05da23d197deb60d3802e2cca15a19786ba795875e1aa844d197cad249a84de5a1417f2b48cfa0e19daa0d381ae2a68b322de896205f93aa620804a50b97d6263865e5fc417f2cc8a9a2de89622b48cfa0e19daa3e7834e0c6802e27c8b628cf89a6244932a481886e05f88fa076924a133824e11b97c523ec02e2b9406719f806505fcf9e2cc89f22d8831a0d38a9a8cf8b7a26989124ca920621b8c8a2588b7281e92322e192ea137993209e98825f1817e26888fa25596d23158c6d244deb685689125d696f25639755244d2ea13796fd0efc34e00b891252d94c2260891e49b91ba7ad9fea52884de0ef491303d8f9e0d3831a2a689f22cc8b620e18cfa244932a4cd8c8a443920649f886e246980a61091ce8f4804a19f97f25f5817e3f3a1de346827a23e491b2cc8a9a2de896203d834e615a33e26097ca5f981123ae49133e7834e00b9eb6244980a6a584de5c386e68ce49137ad834e00ba15a2449702137975d0bedda606b891a08d89aa084836e19f8a9a0d395e24d483e6574812722189be8be802e1c0818e1d7824e09581ce076872e8b48f3a0e883b60be8126012928a48d491b08d81ae00b891a24349ab0db8cdd246c8a60e28982247926e46e89131d786aa7fa490f0db834e57543af0a683ad23dc98e8f248bb0a88eea7ee9ebe82785d5219cf6a2854037258886628a402300880360aa432f0cb9efd22acba234f48a30ca832e7ba488b2ec863e1ad46af0f486ad1a5d08616444832768cb61a5954639c435f2b089fa0d78f0e38f8b4e1208d0674d488300b9951215d0f21e88559213e09e3ad482b2bf9541108c58210847d700b8ba20ee87bf3578d3d1e1c32e7bb43af0eb85d51c6ce921c647773e6a11a1cfd32a1cdc6fe46b910e113472300b90291c6c56617446d72d28e65170c78617041a700b81a51adc02e67f46af18b8cc9131c4c6307415b00b80b1031c0c605646a700b9a011a8c02e672469b00b95351a5cf2e213468f61b87bd103cf2e10345d300b85d1175c02e17545cf00b85cd172c02e172468b00b86a5199c02e1a642ab20a82a9198cba2222465b42488f5177c8da17745ff00b86b5083c20e64645c329289cd169c02e336459b2818c35120ca82120422f1c3822d162cf3639a40170058efd15ac67e166453702f81a5064c05206444d32f0858902dc67e02d408700b83b6175808612940a30c6867e028444f3e4802e0c6867e58a85ee6bb866a1598e9234684425a844471c684a50e0c446) (ReplayFast.packedGroup 6 0xd3802a04980560c8839a39594c627596b204dc136734439b00a8056049a3a60c8d08a6e69dda0ad805e63a83226f685950c8ce3e2d38bd22b08ca28c7837d049c056049832213991260d38f9a19f802a2d38b3260f94c602797da2aa9856269926e49c9276487910e47da0923f38e925b88d1a38a818e1e287ae6038e2e20988220368e0a82a82410c8c0568e881272dd802a2d39086776805e86981224d08e4239f8c62049834e2928e3e2b08b4e5298bfa33e809e1f281360bf85528f39e01049c02a776908601798ea3cc812239f8c623908b4e2dd9342869834e3a4802a38f8b4e01394ca2fe809e1f281364f685520c88156780404f2cca0925cf931a49f98565ca9d66013412300a9dda038405700a80560488126395834e53189d65d0817f2928ac600b8a3a0a89eda29680ee1d785de0b4872e34383c5049c0568e88123049812200a8b4e772834e5274123426812240a868a1db868214c8f0d049c72203840570159f8e015909e049834e00a8b325e594c602783ee6228541049e3a2015c02a01581260d38b4e7729749049c8a6015c34e00a8b4e01582367729721015c39a00a8b4e0499dca5d1802a01595023a4a0924c191ba7ad83be05f809e530417f856817e4ba9499015c02a2d39dca5cf867e00a8a4a2d39dca3e78e3e2b08b3201542f349a9699015d49e4dc972a2aa9856151926e49c82da49aa1ea65a91ba44392120f282920bc9aee1178d0e3468055049c0e200a8eea54082be3e78b320db838a51e95ce0499856243831e49b8d9e70b439b0e688b50efc40a43483be02794a10efc2da2e6439b00a9ebe1c042f35c896ee8569749068d5c656e95ee85695e1066c7121a5417f3e489f605f402b0dd802905fd0368658da25bc414361098565f740770ca8d21019cad2019402b06b802a01d834e529972205f81425e7417f014979a5c8802e05f97963a9875e1aa8d0a0ca835905fc7225c840770d3807503fc37e418407700a817e01d80fe00a81ae068908a01798ea06697465279742766827a0e641a3066974206897465d286425c741a3068870a2059689068d7465d2856e5bb40770d3802a793807505fc05227f949501dc02a01d814342281a101dc02e03f802a06b817e01d94ce5318142532407700b81ae2a68b321d786aa0bc872e01d984a6148f1a3e793222588d8e298407700b875e1cb86aa19f8f9a01d85f60e6407719f8b3216891ee144932a4cd81121bf91ae443927e5f6844e8f4807660342f300b8b324ba84de0bc984a61497de5c5861a26396e615697f90bcc02e13782da4ba875e1aa831a06b8b3219f8f9a0bc984e17d8ea686b82fe48f94aa03c856618885d218f84110bccf9a19f802e47b97da5c4965215687d65fd84be1ee8dee2639f9a272980d064ca660a388d905fc8a68e98212050c75e1aa91ed03fc34e00a81ae03f909a050805e63a819a6f69492014859501fd4ba01f82fd050c1425d1805252741430668586381867e5d2971e1f6812212e831a2cc8b623e6974a5c7a1964ca933646b910e3bc927e19a85ee3f38cea0508eae191a04503fc72200ac19200a80370d3972100ac19200a81ae0ef834e52982f20e193825e48b325e6817e5e58ea6083974e3c786565df81128778ace03f994a09e828e0128a8e2128d2250b8c6a00d43bf08d81930d381925cf83be064802a0fd84fa41f841513ec1ae3a597462a68b32824949e4c6927e6fb8b7a615919a25889825ca878a30997310fdc3be00a819201781ae4218e4239d8e7e3a48c620fd9746105cdaa5b043f7824949e4c68bfa6fb87ee0bf43bf0ef819300a81920e2834e05f94c260f84160bc83f66104417626820d064c34e00b802a064826741f8771064c266064802e06b8a9a27c8b322d8841653194ca3b08ea619f83e682494b24c1931a1b5927e6fb886e2de9856466896226094ae1e294b62b3a1e21fa894e177899e26d44172cc820e10597726128f1e5b982c25f786563a496b604383a22b6888a13e86b5105c1ae083802e0c68a9a2cc867e3e683e60fd97f65b8818e0b097da1d798561aa926e49c91aa2df43f73b0839b86b8a61099c34e064802a11f82660bcd07e068426706b820e14f8a9a2cc867e0db8f9a0f995e657082665748ea63c7931a1958d866fb95ce31a919a56c8116274885d064c02a05fd0860684067196819100ac34e019802a5e794a65c897963c693825e481ae2a68b3200b82360e182f287780fe0a3804a05f942e49b978646e8d9e0d590390bcd7963c697925df98566e9926e49c92763a9921e46e8c8a47d979a10581465e1978270e96c9019c02a019834e5d2973e03882f20e6949d0bcd74203882f2158870a0fd8a6e13745633c68f9e2cc972a8f086de5c743f71c2881632142f32cc972a269861a5bb40670d3806600b802a2cc83f661394ce61193b60bc85625dd8f1e5ba82c21d797e21cb86563a484525ae456306b8b324ba84de5f8971a6158c76269926e49c927649e921e))) (q (q (ReplayFast.packedGroup 6 0xe8802e1ad839a143845e8d894050bcc2f219fa359111c0d211184171cb8415111c51204c90863c042cf184841504cc0d20a1851204c854211182ce03485320e886aa206876a1f9853a3968e462e34447034802e150909e1daa2521aa82ce8d7844619f83f67d69a161539ba9150c2ce2cd8533111853e0d183f65e3413314481321a6820d04cc13202342e74228f0104cc5120b980d20b380d2144828604c8ec20a89a723c7847d04cc1320e886a61728e92159856a8d6853114fc6be60e453352f956654c86e215a4513034a3690e6cbc212a84a662c818203ea221005c3a200b831e7b684de1aa81ae0e6801634244fb175826e173447f06b8b3a0e881ae2228ea675b8c6a11f85fd139c5b6017989112fc0d202c4483421876111fc27a348444756b94be55986ea0fd413304c978e04c99d61bb9a71005c27a005442b522834252f4417056875d104d67e0fd96790b9c71264d41b3675956606c978d088c2220b9407f2b4807e30e8f7e10a9cf1103c86677042e70b99835102c0d22e443f72d28775056c67605643ef0d39bb102ac07e02a43e70d38a010f2c8420bf43bf7f6a2e20bf43b700a98350eac02a60e439b2e883aa1ef435f08d96590d6c0d208a413304c97661b899cd04cc6da04c402700b80260ed818635143238d995650bcd56619f95a908ac0b2087da5e084c67e6894097025884d062c8de06241e300a98fd023c22a02341a30d3883d023c64a023417f0788899050d8a662a40ff0a88ac63ba88ba03f9c322a490b903fc5d603f85d104dce4a08f812313393e503fc5ae47940d3015834e5d180560d396b6034802a0a8a1ae08840d30158211033c70e01780ce735405701380560d380d20488376050949e0dd836e56f817e202813600a8ac634a972a23d926e49c91ba443a0923a493725b0971e7ad880e5a2805e422821e86b810e3839cf216383aa03f413704d81a225a94ad068c02a2b18d2a0bc41373e6867e2cc88f649b927249d86fe44391f604d8fcd05fcaae19f880a0f9973d050c04e0d381225d041372638aaa00a8ac619f831a2cc8b6287a996a036827a0cd88be22b817e2094123034834e013805600a802e0db837604881360508ac60a885de06894920e89495068cf3e00a414357495b619f8aae0f995e200b8b321d787721aa908a1dd95ed04dcaae0db867e00b802a2cc9eda57483e657895361d795ee1aa87761c041230dd802e00a97f68e994c62b182a287785de5f6a09e23d945649c8e9284f40d30d3972200a82368d982a27b68bc9033c5e63d28b760b692ea49a92be37a80d1013c05600a8036776805e4218f328698d96013834e5fe93b214f8e7604d840e883984260496b67598e525f7404f00d80ce00a9dda017908663a8f32066834e0488e423a4804e0ad8135033c036421802a776805e63a8f3206685922b0805627e834e5e093825d3881e39f855604d8c6226197920338d2e7e49f761789f4900dc14200d802a37c814208d417f29386d5050c34e050802a0848df25d141430d38376015814205f872200a909a2b08c8e5cb949e4dc974a5c7902a7ad868a4cd848249f88f65ca417f426802a2b0a2325658e92824931a49f836e16195d223d95cd050c14219f972e527973e5d283e604e8aaa2ac971e5ca92ea56f414300a81420db8df257b95c2574813a578414300a802e713836e0e295d229084de4c191ba06840570dd805504dcca23904127275802e063800a25c8d6a43c8a860d783a239c8b061e88cd1015c34e04d802a0158f520498e5652981425e4817e5c8414300a809e5df8ac62cc985631d89a649d925a47d8b260a8972104dc34e00a80563d481263958b3204d94ca050817e5d1414302797de2b198420508c76269927649691f62c982a25d1413700a81260158b4e0c8835a04d8e4e528a0924c1949e46e802e7ad9886533413700a8f5239589d604d8a6105fc9d600b8772422817d0d6c32200a81260158aae2d38b3265a827a0d68e4e82480b64c6816e49f8b7a258839a52b85c272f439b8f494b626e8d6a525435b00a9eda0b68f523958b4e4848d5635a88b50c8c126015802a2d38b320d683225308e4e5288f1e52786560a8840a52b432300a8f9a19f8f523958b320e6809e5ca8a4a2b18aae3d48b4e5cfa02a8cd98562698d8649d927a3a491f64b18e2a543878a0a488220c887d25cc439b2b1802e0a88a5a03b8cfa10282d28098cd611b83250d6c02a0499eda527802a7b68ac649a8575049c2360db82120d38126015947a0ef95c256f802e3c7802a0e695ce2ab8b4e0d683ca3e6867e0c68b327ad86de4ca93221bf910e25d83363f38e36243435b57095be00b827a0d683cb62188a50d6c67e1b783661c683590f1ce9217443bf51e802a56f802e137885656d439b1e890f256d432322189be04b98828038955049c34e11f80e2049802e00a8b4e27e836e56c877200b8b760c78712412870206388820e88445049c0560388f524278f021c04057) (ReplayFast.packedGroup 6 0x1a8845e143851a14784322578f6e66b808502ec75e02d84de04280421aa80fa1dc908602e803613b85060b7886102ec00202d84de03e810a00280420858772063852a03689fa2b082960a98eea0af8e3e0ab952a0908f8202e840d036c75e02d84de04280421aa80fa1dc908606b80360bb40b7042800a010821603e80021dc90861d7872e3ce80da0e899da02d820e27e8ac20a58eea33d8e8e1738c9a1608606183842e1e0813666b8bc611984a502dc18e8b480b6093a38e0628eea09f40db03e8772421875e04280421aa80da00d84ee14182c621840db03e80021dc90861d7872e042800a01082161aa818e03680d20b340db3ce89fa2b082a63ba82be2d38e3e33d827e5408cce3868bae2ec8c4a09582423ed82e2234879502dcd5212d404308580fa1dc908601082a200d8229029c0021d79e020848241010c0a600080fa1dc908600d822a0e19daa00282160ab80b601080f6133826a26f8b5a35f40b700080fa76a83860ab84de0028ad233e87724f9804a780824211780ba129959e0ee85c602d95528f8848902dc45e14a888e54a816a3e08b0e10340a700080fa1dc908600d822a0e19daa00281ae2b482161d786aa1cb89263cea1ea2e192ea64199020368b3e09e80a602d8a9e06c91f24caa0c208e8a520d8878e48b92423dc882646a91164c489921139ad508ed9f66d6929a5fb41b32cf8c8a1cd83626b140b76d09b2667b9abe5f481b229040a733e804a04d82da249800a22380a68b4823a16780b62bc8d59029cf92301896226f98d20ac982e68280a66dc42b33e4836a40d932a4cc873648999d65e38bbe6b242af0768d8908cc31673842171d786aa03e877242182f22b0823200d822a0029dd63ba84ee28d85d2175a09e15982b20d682160ab962a0b7867e46a9b667aa9ba90d6d5de59e967e596822259242b327e8f3a33d860a20d428357895ce24b95c1083c1ae1d786aa03e877242180d20ac820e2da8b3e3e482ae19f87364ca83220d097ee0a0982d0c8d67285696250bcc23204281ae1d786aa03e877242180d20b384de0bbcb3e0ac820e0b7c2ae1cd932a7ad848d0b3c1ae0ac820e2cf82c70ab87364ca83928569d8d0acd67e0d083a908fca060b78ca508cc00203ea1ae48c8409048c23e08c8121088cf2a0d9871a899410b03e810a1dc421b1338c05084db02117851a147895e64c420f14083b5052c3f60bb4117104965903ecbea086820e03e821a052a3a653c8115052c0d263f40fb086820e08680d203e840a0e883421d798365d9978e1aa8f1e18b82c60c68f423e6867e3a4822217e40fb034821a1028f021d794f24138116592967a3c780f9045c0020b0814903ec0021d783a22d2847e03b8116596967259880fa3e6867e2ad8c762ec82123614287159857e19c93e66fa411727e83a20008abe045842e3388ad9088c566173414b0e880ee052421b1dc909e62b8219087c9a64c3421b08680d2502421b42780e20349a5a6868f1e6899a5e3e68b4a5ce82ca0879a5600082c253c9a3266f8ab631d8dba3619a467148ac633e840a86b810e0a4829e6209cfd080c50e12a40ab2b180a9068ce923bd8dfd023c3a27ad932e4648f9e1b78f623d98e9231a85f1000c0021a49da208681a260c821a068800227f982e023800208890221a48286137821a08081a25c2881a26b85490a1c08e088902208681a200086925d98b365e3831a3e7973a7ad800a61b932a60691ae3228aa22cf96aa1dc83a21698566431867211086a212a8fda3fd8d7a05483bd088c21a06880021a4826660e421b0dd820308081a252f42133a486b5080c1a2000802a0db949e61b9479068c00217a83e60d1834e00089fe56880021a481a2137834e54c8002068834e0d0831610a954a61b81ae2cf8aa227c820256b86fa3c68da240e9332489932e47d925a4ca8c8a46b85da2db8732559954a3e792060a1a26e0e895861698bbe6198146159863619c91961128381068c346080864e2db80020a1808e0f981a28a182ca0c583220d395ae5529eb63e7986e0e8932a4cb933606b91ae32291921c189f22a88b3e1699976480920615986721808cf2082cc3e461420300081ff41f8da906ccd824a6417f07f8202082821a7b8414b22280f904cc21e12f40030008221042d0860d640870e882b2021807a34c40fb75b8cc670188a902de09623c849e725401303e9e7d000c1320bc80d2000870a0b34003023828604c82f22ea82120e887562b482da0428f3a3a39c4e002802e11d817e0348f0287a88da76a80fa09e804a00092ca10c8e923b183fa2f1846622584aa1298c7e29a816e39280120528b5a53b80b633f898a06c9c81000c3a2002802e05f8c9a3db842617385822f1846622584aa129879e31f8e4a004814a2d694ee33f898a748800272084ea73a4213034821202c42f3023851204c82860e8875622e81ae2b480d200b8446120902a76a85de0c79c8e09e8b362d28b2214f82f20e68e9217b837231e439b)) (q (ReplayFast.packedGroup 6 0x2dd8fe0fd98bd029cb4a6ec9ae26d99b4a3a9867e371401b00e802e002902a008803a023801a2cd80b6029814a21440b700e8b362d298326b69a9a0fb862a1cf9139029c002002805200e8022023801a2cd81160298f92846932a322910e61d8f3e06b40a70008022023801a002805200e9ae23b0a1ae102408f008841600282e600e40870e8a1ae04399e61d4405b00b818e25c89d643c8d6a1a083ce82584b20318a5900ec022000800a0148132038800a00e80020439cf211d8ea286b80522dd9df642282b6737805e621906204781063a19d320df8f062888a1e0a48cfa73fa3ce20e403b008803a006805a000407f2599bc236b8a56656403f00f89ca0738c0500ec022000803a016c00a014822900ec0020028052422822e1024023000800a01480d1006c00a42284e5002c00a17a805a8e9803a00286921378086016800a00e989a008801a206807e0298002002869200695de5e393a20c68f9e847932a46b8c8a02381a227840a7021807e000800a1a4803a006989a20680220e89d16016831609783423e7832213d935a599932a48b8b4646b808e27885ca3a48ef609e839628681ad023c3a2676828501fc03a002805a626807d021c01a0168a0d01fc01a218405b000800a1a4803a6268022006986e0b0875e06b86aa01f805a63f407f0e8810e50199c618189e1016d8fa64196aa8ec986e34498be634a11e736932a4cb8e9232291f60168146635405b0638d7a76fa09612d403b006805a8bb805a008800a0068692000803a521a27a2839d160e880d6032839606b8862123807e18b8342023978d01fcb6a27c8b36577835e599831613d82ca3e79eb648b932a4cb933616991ae4bc91924808706159887608c86020828671016c022002869236a986e1d7907e016872e02181e1016c00a1a48002008986e06b8daa41f82c20e1801a00e80ba02198fa01f8059021c0020b080220e183a286b810e679a1be0a39bce728407f62d98be63498d67ad932a4cb8c8a47d8145016d46e6d29b6647e8e92114990500ec00a1a4875e75f8da9008c0e2000800a1a4803a626801a0b0875e13786aa00881ae0169a59008c0020b0800a36a86922d48ac665a802233e926a87a829202a812202584b63fb9f71016da626899a565ce99be8479a324ca932e4cc8c8a47d9226071403b006803a8bb803a006800202d963e6989a1a2ae862e6959a263e79eb61b7873a7b0932e6288c6a68c91921ab838d00ec01a00e805a696403b00082c20008ac633e800a2d4801a1a48daa41f875e1cb802200e829e0a4940a4f980a5016c01a002800236a907e1a49a1a69880b21d786aa0b081ae5ce8b3e68c9a263e7a11e092832a4ca9a463229c3a0d89a3d006c01a002802a016986e8e98ef62d48692424897e8f78ac235c877e477405b36a9092016401b0db834e033807e000800a1a4801a1378085033c00a006989a229807f002802a2cc80021a4801a6268aae3d482c261b875e1aa880e3c6834e5c8973e01f9729006c0ce0e2800a00680ce02d802a2298f1a3bd8b322ab80da08d836e0d38f9e8c08282266950257440db1a48355035cef60e88e1e67986b613e8bc273d8be5033c01a00280bf61b802902ec18e2d58d7a6bd986e0638b5635e84b612ca0961178d362408e1216c85c62c58275006c01a03840b707f8009006c00a00a8b522ab8f521a4800236a82c21d7907e1aa9a1e2cc80221cb803a0a78292006834e5c8973e05d972d006c00a0008daa41f8692505801a029e30e02940872cc95c656e95e20be861901fc9a68c0403b2b1800272d9c75008c00236a907e1a4875e2b18b520638d7a2929af612d80aa86b810e49a82923a6872d006c17a0d393b60aa400b034801a0568009006c01a002802e038401b002802e01780020069086066a1a62b48e763908e7e33e8a462fe82fe0c38a8e0b4825a008855201f91ea11e885a26189c612b80f64f940232b4830e0b482fe33e802e3308e0e12684960e99bde09582420ae89de15c81f5006c00a00b805e2dd8002008870e23a8b5e1799cd602f80ce2b1803a061818e05e8b5a4d081a600683fe5388272012401b316800200b8df6006a1ae09b80d5006cc5a079801a0f2403b002802e00080222d780be0338ac6017870e73585e63d282c200e925e14b80d2696802e3c19c52335802e5ce81420ce403b000802e00ea1ae043a08a780874a204403b3168b2a0068241008c0020b0800a00b805e02d80221c4840a0439cf241c8dea37989de80f81960944023000800a00b840a86b810e021849605e9f0200e802102dc0020b0800a00b805e06380b61c4840a0439e0273c9072379852e80f40b7000818e002840a021c0020b0802e017810e7809cf2021875a418819680f8c6210e408741ca3260eca03d010cd9e0f0400b03e80021dc875e085804204280b613780ba0e899e6036818e05e826a00282963ba86b62f093e5002c3a20028b5a0219cfa3db8ee628184328398201036c3a2) (ReplayFast.packedGroup 6 0x2f80d1006c0725b380225b9986e0064033661878e66040233ee80725b38056659401b00a9965005c0725b3801600b999e4fc99660c680325b687022db83460b69eda547800e137994a0e189f22cf991e00699821b899a63e7953a47b932a4cb96e6322920647d8022014886e664999a05199862d589be72589528be819211b403301c96ce005996600c96da64793f266780725b3802e1b886ca0d19eda0b6951e003994a0e18aa2660801a669953a3c691ee4cb96e649680220149992666988231d814e09c828e0f18f5d006c07200696cd00cc07211596cd008c0725b3989a66986ea84783424cc961a48980725b3834654780524ba84de66699822ef991d003c07206b96cd001c0062d489fa2b18b823d282da003956a00e802209a806228b4023626835227e8ac62e0800e2d490ee001803200e8162008905205593f60258e2a20c8f4a0b6956a030824500ec03200890521c58f4a0b6800e55a8ac643b80063e8803a2d489fa2e08b7627b87f200f8f7a4fd815e0258e2a030a1e900fc0062d482da2b1829228b80c20c240233e89cd63d28b76003828a0b6956a1ea8ac643b8006008989a00e8b5227e8b8200f834a30a8e2a54084d203088324fd808620e8059021c03a3d28b76003828a3e890ee00180220b6956a00f834a1ea9cd630a84d24fd89fa2b18b822d48e2a20c80c2388989a8f3805900fcfa2735800661b8b522dd8df614d8631003c0322b18fa2626803a61b8b5227e8b822dd803e023905224c893e2c786320038272021400f2dd89fa3e88b522c7986e0a4826a4fda05e67c8e2a2e992fe2d488fe1ec800e7b4408f00c803e43b89fa2b18b8200e80061fe808e3e88b522dd996a0a4804a25693f62248b1e058809638a9e322d490ee001803200f89fa2b18b8200e989a1fe808e65a829201293f62dd8fa22248b1e058809638a895a0298ba64bf89be0d440a7626803a27e8ac62e0803e1fe90ee0018032023996a0a4804a4fd8b763e88b522248b1e058809640686661988e2a2f18c1a12b40973bb8eca3fb8b1a2f1408f00e89fa2b18b821fe8fa20018b5243b894a24d8942495a3ce0559c1a74b8a321389c763b28fee70e8bc611a8d15021e05e28c405b091835100fc9fa2b18b8200188022dd8f4a4a8a1e900cd0ee00180223e8989a2d489fa2b18b823d28b7607c9682248803e3418dda016859a00c405b3e88b523d2968243b89fa2b18b82001989a00881f2248803e2dd805a06982da89b8d59018c0c20bf403f37d87ea00f405b2d4901629da21d00fcac607c8bc629d8eca199884636640233e8989a41e9c6a06d8e2636f86663599009003cb523fb8d7a1f08e29001c0060b68ac661b89fa00383d6316840210183fa3138b7600f8a320a480221c9861500fcff24008e6267a400f0b68f4e2ec986e18899f265a40070b68ac627e80061a3800e00f8c4a018403f3d382da27e8ac600386262b78b76321806210b8c9a3248c42327810e1d189ea7979e5a76c9d2642a84d60059979003c3fa32140073d38bb20b68ac661b8b5227e80060038a3240699f22c083d6188400f00f8b760008f4e0b6800e1878622100872500fcac60b689fa0f58f4e18890d223640070b68f4e61b8b5200180aa12783fa0238622003d0d265a400735e8d660008f4e00e82da2b18b5227e803e124800638a808669a400700f8d7a3598f4e2ed803a0b68ac60ba8b5227e8fee3f880060549c4a2a59c761ff82924f99fd9001c49230885da7409dc6765805a7a084ca33b80963139d3a0f79186453915a727913682d90ea15e839e1169c0e79280060039a6a20180e5025de8229f8f4e85a8c6610081dd016dd0230883da36d8c5a12e9e6e74e8bda30c83dd00fcd7a3598f4e2ed8bb22eb8b9e00e986e2d484a60238fe200f805a0f6851e04a405b2d4803a35e84a60238fe200f8fee35980022b189fa0b68ade0ba8a0a01689e627781fa04488067409c5a70380ea1e690e279291366438e7a79b408f35e8d660008f4e0b68ac62d489fa28c8e2a02580877128b024048c96442405b2b189fa0b68ade00e8b523fb8fe200f8a7e7719e827979e167168e1613182260168332730405b2b18a267f98bf100fcac627e82da2b781663d38bb67128a962c79c761ff8162662403b2d482da49440270008c11005c02200a800200584a1008c002321401b1c3831d005dc6e1c0400b39c8e62653817d000c00a00e872200e802e00684de000800a0148022005801a00e983651a834259e83860218b91006c022005800200280520239cde6ed9ade3e7803a0099a1260d86fa0c58b6a6eb946a00b8342847967a4ca82c27b68c8a6d1855a06b9b624bc8a5e0d88b0a21b9b7a09e8e92272803e174a2fa829401700e802e002902a00e801a00b84de000800a014803a008801a737881a005805a214814a8e9405b0459675005c00a0069cde000803a008881a01482c27b6805a06b80a63e480b6005a1ae5198d766839b5e0a38caa0759b75))))) (q (q (q (ReplayFast.packedGroup 6 0x5e40af02ba339031c002707818600081560d480c611c4157000837a0d48472054803a061a1ae03b827a05540c70448ace4be9dae72382d60318121065c0023b4415300081526be40f70448039025c00206e406325d9ef9016cf920b2931e3ca831100dc00200d8dd27059682025a2ca0658f462bd81b601680f6018403b01c8002106800200e408f3cc90523768de202341cf30b817905dc002194408f01d9d2900fc08e00f402f00b817503fc02e03f411700b8115071c02e0c9413300b8131047c02e04740bf00b80bd070c02e452409700b809506dc02e89141b300b9f3506bc02e40641a700b9f9d068c02e77f419f00b9e11066c02e7e841973eb8e39064c2d20c1405700b8055005c02e005413f01c800204f418f043816102cc0b2093418b0c683e1051c29e05141870008c51060c00242b40ab14685221bc40630188fe6019906100fc0aa00f407f1be807d05fc2a27ec417b000820502ec9962c4908237389ca1e48e5e2a280b905dd07604c410b4b092ce487927e20b8ad661540e701c81c102fd8ee039401f000801d02ec0be02e40ff042a09603f4173036890505ac2da3ce8ad21b441673ce803d020cbfe02041630008351037c0720379b05057c8e6235415b0008471055e0da10d41530d38051053d7b25ea89825ed414b32e866d051c29201240137ff801200282d202880b5050cb3a17b402f000802d029cdd2029402f00b8205041c0726aa867e6c4400b041800904ec8e200240230088009049c12600241372208009031c0c60024133300800904bcea2002412b086800902dc0b600241232498009047c52a002411b70e8009045c55a002410b43c800903fc97200240fb745800903dc46200240eb1178009039c4a600240e305e8009036cd7a00240d70638009034c0022d0834e01c80025ed40cf0008b41032c0aa3e040230088181031c02272840c3008812d02fc0221fd40bb008a34902dc02273f40b3008846d02ac02254a40a70088bd5028c02262040970089519023c0222324087008a3cd01dc0224b840670089915018c022549405b0088bc5012c022012405712d8009014c0725e9404f0989af26bf897a6c2403f2b48f8100ec0726bc4037359800900ccb9e8ca402b008a24d009c00268b40230008072130401b4238009000c002002401712c8009003c41e188400b0028026008802a02c801a009800a5b6803200399560d0a07a586400f00c800e00980725b3800a0058022056802a76896e65b683166698f922d2878a7a986f644e87024ca93362b482fe73c86fe322910e1c1827a0cd9e9a17b823205b8a9e3a481aa66086c63e0403300996da0d0961a1d3810e321402b009994600280725b3996619f9da65b9402701c96ce002802600a8ac227e80161df80364248eda2d488b600ba3ea25fa39e20a8a8233f9529009c02a370804d005c00a01c96ce005802200aa3de0134023651802e01c96ce2f88009005c0725b3801600a994600280725b3801600a815a4fc96da1c0834676a8ad2547902a33e8386666804a008995649a8c85008c0725b3801600a800a4fc834654780665b9802201c96ce005802a66986f664993361c1823206a83162da800e3e4932a3bc886e44391ae1bf8b3e088867e04e866a09e83366bb9986110816e3468685005c00a0059946006c0fe1c04017002a3de01c80365b3400b005800a651401722c800b0029652667400b1c080160029e56655400b01596e6006801601c96ce00e8c8600f800e2a88b3e27c93f20c68f1e00b96da2db82ca016800a6698f9e7ad932a4cb93360d1832a322920648087060c7951e7a6886e1f399761cba1ae06a89160a383f2780999211b924a00c400b00b80725b3801a00e8c8600f800e01596e60168b3e3c794865af80620029982009999a31d8075009d98201c96ce41f800e014914a6ad951e0678172661400b01c96ce521907e00e96da00f802e046808666680524528cbe009951e0678009021cace0b286da01c96ce00e831a00b808655e8b5666183466f9951e664838670f408701c96ce41f82ca1b68b6e0038aa22cf8f1e00b80861e2a39e1ac9c2631aa12a237a2a222840873e880725b3907e4fc831a00b80866649be66618b56352901270a8c620fa40871fa885a2719e3d018c0725b380565b994865af8fa241f801a00e96da0b286da2db8c8600f800e2cf831a3c7802e3a483ae40390122d5998630280622b3811a009999a0d19be65479c3e664402704680725b3948641f805200989c254781ee05f40633e88e924048b56661900e3468aa227c93f2660878e7e288c23d599927f0a2463189c063508dc9016d6da2cf80725b3805a09999a5016c31a7ad932a4cd83461bf8706547997686b81aa09e86cd015c01a00580725b3803a321803e0038aa22cf8f1e00b8f9a19f8ec23a98c5e36193064c68c6a46a91ba6fb9eb628499a61e2937a6608c76666876642286aa1c49f5a02896bd00fc0725b3803a0a8a1ae7a9403b) (ReplayFast.packedGroup 6 0x74816100ec0f20584033040816100bc1ca058400700180e5007c8061f1400f2748039002c9c600e400701c8286078815a01c828607e8b3200180ee2dc800a12e82da00b84362a680323d281ee058826e013994a26f88860468e0600e8096269985619f819a49c81a208a8182322801e003a1ea0408261003c2da15f92fa08f800e16940330a1802e10d81ea00c8a662b4813e01c828607e800603b816209b89be82b8d9604680963e4887a84d403300280720a181fa00180ee058826e87a88da33e89be01e828e02880b100bdeda002401f0b68ad22b78f4a2dc8dda0238076108816a32b803d004c9ca0584007058801e09b801e01c8012034834e2608b32002815a0b68006025802e00ea3d249c8c8a061926a86b9e1a2b1827a1d0822e625402f0b681122b3809e81e83021d0813e09e8849001c15a242801212e805225b8032011800a3e8802e036800606b8f0a03e8185014c012034801e2608b32369805e0568052035803a01881aa7808185017c26e007404700780120348982369890a12e8dfa011803a09b805327480d60cb81a5011c012034801e0d381ea24284ba37e807208982222608b323698e521f4a3d2018810a77a926e3c98f2248791ba251916221f84da1428e3231c928e4ab804607f9f69011cfba34e401f021800a0568ad249a8185004c072004804607e8176007813d011c0123818072099801f0738159004c0460178b32004803a8f4926e46e921e25d87d22428dae24a89464c981be2b8805202b89d6007405f004803a01c81ba07e831605d813e00680963e4817a01f805e03f8215004c0820048096006808704f817608e408301c836e0d381de04e826d007c4da13c84fe7d79f4e1459f31004c0720658fba00280121d0801e05e80860808072049821621c8106020408732d8cf5020cf922d28fba2d9813e080855e067932a481831a092405f0029eda056401f3e48dae0d38526014809e05640130028072011801232d801e2a98a9a08182da044a01a059817a1718275007ccb62b28f9236b800a4b28e92007903654886e6008c07207b401f2d2932a322910e286832a050401336b8fba04f82022a88ea63c6855e055932e346925a3779c61002c00a01c808605880120588186008815a05283d2017401304f801e02081f63c780862cc8022004815a8aa81ea1f79dea014812e00e405f00880820218b3207d801205684ba07381d68aa81ea3ca8c0e77a805200e87e221a80d6017408708e80830c5826a008815a01c834e00486ee06f82ca0cf912e4ce808202181b9020cdae630402300280d1004c00a034802200e801205689c206140230088046056800a01c808207e80ce021c1ce09c40830088046002804f01c80d20d3816203b801e02e813d011c07206540230048806008807212e800a03480c60458161008c00a034815a0d3823605886fa2728022025992605d817a4cd813e76a870608c81aa04a40230068271004c25e0d380ed002c0220d38072086815a0a080220b283161bb800a01c82166f9825e05884ba043817604f8ad2004400b0a0802201184ba05d813e013834e05681622b4808286b9e1a0b4812200282b9020c072086405f1e181b1013c17604f804e0d38eea009c072009404f05d813e1bb82ca38195020d3804e056986209f8b4e0a4816203088ee017404f00e83163818072097804e36c405f618829209f87b638f8ac22dd888626f80a20988246376810e02080c900acb560368241008c15a08e80222ab818a2cc8072061802a2588b7a49e92c605889be27480ee00e80d6369821e3468136078402b0628186058810e0358255008c186011818a04f81622dd84ba0569e1a86b8ad20438a7a0b582d200880b6048800a095805e021815e00a40470a080720a181ea031807208e91824cd927e0db81de0588b32615803a0448ace381889e02789d2037891e011814d0a1c15a058817604f8ad212e818604881790a0c2360d381f500ac01600a81c1038c0e2058426f01c826d025c072025419706581e909dc43e06141f701c81f509cc17604f426f0d380c509ac34e08d4267007813d098c0a2255425f01c820d06bcb5606b42433e881ad070c242058418b01c80c503bc072084401f034801e0708176031401f025815a3d480d200780c6227818a04b927200e8c8a05e818686b80ee09e822e79080dd062c01e2cb80d2056812e00ea3d208499e2045412f044812d000c00206240df00080dd096c0021b040ab00080a9039c002039424b00082f5014c002014423b0008379053c00205341070008105013c002013423700085bd07ac00207a422f000848508ac0022e242270009389088c0024e1421b00098c9085c0026be421300097a9083c0026bf420b0009b05081c002597420300090a107fc00242941fb00097b107dc0025d441f300097ad07bc0025de41e700097c1078c0025c941df00095c9075c0021ca41bb0009b1506dc00269e41573c68ea62ce8f923d6a155006c01a)) (q (ReplayFast.packedGroup 4 0x4f801a0348992009878e00581ba0568b3e81e81c206d825a05b8f2a2318dd5002c072000801e085801606e815a009800608e817604f806200680d2002820e0248021002c0460028075007c15a00380da01c801600081ba05680262cf8a0a27c805e007802201580d20c68f9e01a805e2d580da0288902258804e21b80420834003005815a0098b3e28289f201c8b620d3826e07980da2d5805e00880020158f9e00780d2003985649b91d221b8902022809d003c062003401f036805e015808e0148c1a026807e0078061005c15a001803603480ae04f808609b80da00a81320178016015811e305806602a81c201e818e018806e52e8c767b981c5021c08602bc006056a1aa41d871d023c05202840270568072023820a0098df2021408f01c808e2b1834e07c408f0d3843609b8a4a001805e023818e00e80ae012814606440af0178b4e29280ea00b801602f807a237817d023d3da02381c200b8049027cc1a007403741e8035003c00e02740a30178171027c05e01f4023008834e092408f00f81c1020c18e7ff407f095816101ec24e05840770948161003c00e058400b0028161018c0f6058405f0358161014c9d6058404f26f8161011c1da058403f) (ReplayFast.packedGroup 3 0xf802e056817a004ddaa012829a00c82fd000c006002804606a800202580262cf807205d823a084a3d249b92724878c8a443869e8cb400b01c800a054815a0178036070400b227826e00080960568026001807208e817604f800a06e80a603488ce3e68021002c15a08e817604f83160098a9e00080962cf89f201c8f9223380d200282da0208185002cf924088b6e06d825a649931e4ca87d2481820e21b80120164003000823a0028072000801e085801606e815a001817604f801a034804281e802a06d804632c820d010c15a00dc18e061402b0028072000801e0858176))) (ReplayFast.packedGroup 1 0x5e800e000815a018800a0018011003c13e05d8002056807200380c5001c00600b80e2070400b0b5803a7ff4003000813e001800a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2333:=zu 45 0 [44,47,13] (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3072:=zu 59 0 [51,43,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  intro h14 h16 h20 h22 h26 h64 h78 h79 h81 h88 h92 h93 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33181 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 61 1 [57,53,29] (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z980,(R (zp true [25,35] [32] 0 1 (by decide)) u26 26),Z980,Z980⟩,⟨Z1833,(R (zp true [14,38,41] [] 0 0 (by decide)) u79 79),Z1833,Z1833⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,53] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z178,(zb 8 1 (by decide)),Z178,Z178⟩,⟨Z1166,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u22 22) u26 26),Z1166,Z1166⟩,⟨Z1994,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u20 20) u112 112),Z1994,Z1994⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z356,(zb 36 0 (by decide)),Z356,Z356⟩,⟨Z1386,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u20 20) u112 112),Z1386,Z1386⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [22,38,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2839,(zp false [29,39] [46] 0 1 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z613 u80 80),(m.conC 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1594,(R (zp true [14,22,38] [] 0 0 (by decide)) u79 79),Z1594,Z1594⟩,⟨bk109.2.1.1.2.2.2,(zp true [31,38,55] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z2994,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2994,Z2994⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zu 62 1 [63,60,58] (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1042,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z1042,Z1042⟩,⟨Z1875,(R (zp true [14,55,61] [] 0 0 (by decide)) u79 79),Z1875,Z1875⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,33] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 17 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1198 u88 88),(R (zp true [7,25,31] [] 0 0 (by decide)) u26 26),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2035,(R (R (zp true [21,25,41] [] 0 0 (by decide)) u22 22) u26 26),Z2035,Z2035⟩,⟨Z2762,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 41 5 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1467,(R (zp true [11,25,55] [] 0 0 (by decide)) u26 26),Z1467,Z1467⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [25,37,59] [] 0 0 (by decide)) u26 26),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2869,(zp false [33,54] [46] 0 1 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (zp true [7,25] [16] 0 0 (by decide)) u26 26),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u16 Z1631 16),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u26 26) u79 79),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk45.2.1.2.1.2.1,(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zu 63 1 [62,59,55] (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1127,(R (zp true [7,11,25] [] 0 0 (by decide)) u26 26),Z1127,Z1127⟩,⟨Z1913,(R (zp true [19,22,35] [] 0 0 (by decide)) u20 20),Z1913,Z1913⟩,⟨(R Z2652 u20 20),(zp false [6,39] [40] 1 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z283,(zb 24 0 (by decide)),Z283,Z283⟩,⟨Z1284,(zp true [7,35,38] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2057,(R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u112 112),Z2057,Z2057⟩,⟨Z2782,(zp false [20,54] [40] 1 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨(R u14 Z472 14),(m.conC 10 (by decide)),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u14 Z1535 14),(R (R (R (zp true [14,19,21] [] 0 0 (by decide)) u20 20) u22 22) u79 79),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨bk107.2.1.1.2.1.1,(zp true [26,31,62] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [14,28] [32] 0 1 (by decide)) u79 79) u93 93),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [14,28,37] [] 0 0 (by decide)) u79 79) u93 93),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.1.2.1,(zp true [38,55,59] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R Z3102 u92 92),(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1150,(R (zp true [7,14,55] [] 0 0 (by decide)) u79 79),Z1150,Z1150⟩,⟨Z1964,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u20 20) u93 93),Z1964,Z1964⟩,⟨Z2674,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z2674,Z2674⟩⟩,⟨⟨Z321,(zb 29 3 (by decide)),Z321,Z321⟩,⟨Z1352,(R (zp true [11,14,26] [] 0 0 (by decide)) u79 79),Z1352,Z1352⟩,⟨Z2081,(R (zp true [22,25,55] [] 0 0 (by decide)) u26 26),Z2081,Z2081⟩,⟨Z2817,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2817,Z2817⟩⟩,⟨⟨Z512,(zb 55 0 (by decide)),Z512,Z512⟩,⟨Z1578,(R (R (R (zp true [14,21,25] [] 0 0 (by decide)) u22 22) u26 26) u79 79),Z1578,Z1578⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z2975,(zp false [3,33,39] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R Z931 u81 81),(R (zp true [19,37] [32] 0 1 (by decide)) u20 20),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1780,(R (zp true [14,31,62] [] 0 0 (by decide)) u79 79),Z1780,Z1780⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,5] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R Z3179 u64 64),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zl 61 1 [60,63,57,45,29] (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z985 u81 81),(R (zp true [25,61] [32] 0 1 (by decide)) u26 26),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1849,(R (zp true [14,38,61] [] 0 0 (by decide)) u79 79),Z1849,Z1849⟩,⟨bk113.2.1.1.1.1,(zp false [5,6] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z185,(zb 13 4 (by decide)),Z185,Z185⟩,⟨Z1186,(R (zp true [7,21,35] [] 0 0 (by decide)) u22 22),Z1186,Z1186⟩,⟨Z2008,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u22 22) u26 26),Z2008,Z2008⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z363,(zb 37 2 (by decide)),Z363,Z363⟩,⟨Z1403,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z1403,Z1403⟩,⟨Z2176,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z2176,Z2176⟩,⟨Z2847,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),Z2847,Z2847⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zb 61 2 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1607,(R (zp true [14,22,59] [] 0 0 (by decide)) u79 79),Z1607,Z1607⟩,⟨bk109.1.2.1.2.1,(R (zp true [31,47,61] [] 0 0 (by decide)) u112 112),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z2998,(zp false [6,51,57] [] 0 0 (by decide)),Z2998,Z2998⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zu 62 1 [63,54,30] (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z1063 u22 22),(zp true [37,62] [32] 0 1 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1882,(R (zp true [14,61,62] [] 0 0 (by decide)) u79 79),Z1882,Z1882⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,54] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 18 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1221,(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),Z1221,Z1221⟩,⟨Z2044,(R (R (zp true [21,26,28] [] 0 0 (by decide)) u22 22) u93 93),Z2044,Z2044⟩,⟨Z2770,(zp false [20,29] [40] 1 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 42 3 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1471,(zp true [11,26,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [25,41,59] [] 0 0 (by decide)) u26 26),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2878,(zp false [39,53] [40] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [11,14] [32] 0 1 (by decide)) u79 79),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u16 Z1639 16),(R (zp true [14,26,31] [] 0 0 (by decide)) u79 79),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk109.2.1.2.2.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3052,(R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zu 63 1 [61,59,31] (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1131,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u20 20) u79 79),Z1131,Z1131⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [19,22,55] [] 0 0 (by decide)) u20 20),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2661,(zp false [6,54] [46] 0 1 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z292,(zb 26 2 (by decide)),Z292,Z292⟩,⟨(R (R Z1302 u81 81) u93 93),(zp true [7,37,55] [] 0 0 (by decide)),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2061,(R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u112 112),Z2061,Z2061⟩,⟨Z2786,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z2786,Z2786⟩⟩,⟨⟨Z489,(zb 48 4 (by decide)),Z489,Z489⟩,⟨Z1560,(R (R (R (zp true [14,19,28] [] 0 0 (by decide)) u20 20) u79 79) u93 93),Z1560,Z1560⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2946,(R (zp false [3,6,63] [] 0 0 (by decide)) u64 64),Z2946,Z2946⟩⟩,⟨⟨Z883,(R (zp true [14,35] [32] 0 1 (by decide)) u79 79),Z883,Z883⟩,⟨Z1749,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u79 79) u93 93),Z1749,Z1749⟩,⟨bk49.1.1.2.1.1,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1154,(R (zp true [7,19,22] [] 0 0 (by decide)) u20 20),Z1154,Z1154⟩,⟨Z1970,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u20 20) u112 112),Z1970,Z1970⟩,⟨Z2678,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z332,(m.conC 5 (by decide)),Z332,Z332⟩,⟨(R Z1356 u92 92),(R (zp true [11,14,37] [] 0 0 (by decide)) u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2088,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z2088,Z2088⟩,⟨Z2822,(zp false [24,54] [46] 0 1 (by decide)),Z2822,Z2822⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 56 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1582,(R (R (zp true [14,21,35] [] 0 0 (by decide)) u22 22) u79 79),Z1582,Z1582⟩,⟨bk107.2.2.1.1.1,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z2982,(zp false [3,39,53] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨Z936,(R (zp true [19,55] [32] 0 1 (by decide)) u20 20),Z936,Z936⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u79 79) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.1,(zp false [3,18] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R Z3184 u64 64),(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.sepC 62 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1019,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z1019,Z1019⟩,⟨Z1858,(R (zp true [14,41,59] [] 0 0 (by decide)) u79 79),Z1858,Z1858⟩,⟨Z2575,(zp false [5,20] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z190,(zb 14 2 (by decide)),Z190,Z190⟩,⟨Z1190,(R (zp true [7,21,55] [] 0 0 (by decide)) u22 22),Z1190,Z1190⟩,⟨Z2017,(R (zp true [21,22,55] [] 0 0 (by decide)) u22 22),Z2017,Z2017⟩,⟨Z2737,(zp false [18,39] [40] 1 0 (by decide)),Z2737,Z2737⟩⟩,⟨⟨(R u16 Z367 16),(zb 38 1 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1410 u92 92),(zp true [11,22,31] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2200,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u93 93),Z2200,Z2200⟩,⟨Z2856,(zp false [30,51] [46] 0 1 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(zb 62 0 (by decide)),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R (R Z1621 u79 79) u93 93),(R (R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u79 79) u93 93),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨Z2329,(zp true [35,37,38] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨bk43.2.2.2.1.1,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zl 62 1 [63,60,58,54,46] (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1072,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z1072,Z1072⟩,⟨Z1887,(R (R (zp true [19,21,41] [] 0 0 (by decide)) u20 20) u22 22),Z1887,Z1887⟩,⟨bk113.2.1.1.1.2.1,(zp false [6,18] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 20 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R (R Z1227 u20 20) u22 22),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2049,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u22 22) u93 93),Z2049,Z2049⟩,⟨Z2774,(zp false [20,33] [40] 1 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨Z429,(zb 44 2 (by decide)),Z429,Z429⟩,⟨Z1481,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1481,Z1481⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u26 26) u112 112),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z2888 u88 88),(zp false [51,53] [46] 0 1 (by decide)),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [14,21] [32] 0 1 (by decide)) u22 22) u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1673 u88 88) u92 92),(R (zp true [14,26,41] [] 0 0 (by decide)) u79 79),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R Z3075 u64 64),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨Z88,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112),Z88,Z88⟩,⟨Z1141,(R (zp true [7,14,26] [] 0 0 (by decide)) u79 79),Z1141,Z1141⟩,⟨Z1946,(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u20 20) u26 26) u112 112),Z1946,Z1946⟩,⟨Z2665,(zp false [9,17] [46] 0 1 (by decide)),Z2665,Z2665⟩⟩,⟨⟨(R Z298 u78 78),(zb 27 3 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1338,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),Z1338,Z1338⟩,⟨Z2065,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u112 112),Z2065,Z2065⟩,⟨Z2796,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2796,Z2796⟩⟩,⟨⟨Z501,(zb 51 5 (by decide)),Z501,Z501⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R (zp true [14,19,38] [] 0 0 (by decide)) u20 20) u79 79),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2957,(zp false [3,18,39] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨Z920,(R (R (zp true [14,47] [32] 0 1 (by decide)) u79 79) u112 112),Z920,Z920⟩,⟨Z1768,(R (zp true [14,31,35] [] 0 0 (by decide)) u79 79),Z1768,Z1768⟩,⟨bk113.1.1.1.2.2.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 3 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1158,(R (zp true [7,19,37] [] 0 0 (by decide)) u20 20),Z1158,Z1158⟩,⟨Z1982,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u20 20) u112 112),Z1982,Z1982⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z347 u79 79),(zb 33 4 (by decide)),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1362,(R (zp true [11,14,55] [] 0 0 (by decide)) u79 79),Z1362,Z1362⟩,⟨(R Z2097 u112 112),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2830,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 57 5 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1586,(R (R (zp true [14,21,59] [] 0 0 (by decide)) u22 22) u79 79),Z1586,Z1586⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z2986,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),Z2986,Z2986⟩⟩,⟨⟨(R Z959 u20 20),(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨bk43.1.2.1.1.1,(R (zp true [14,35,62] [] 0 0 (by decide)) u79 79),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R Z1037 u88 88) u92 92),(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1864,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u79 79) u112 112),Z1864,Z1864⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 17 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1194,(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),Z1194,Z1194⟩,⟨Z2028,(R (R (R (zp true [21,25,28] [] 0 0 (by decide)) u22 22) u26 26) u93 93),Z2028,Z2028⟩,⟨(R Z2756 u22 22),(zp false [18,54] [46] 0 1 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z380,(zb 41 1 (by decide)),Z380,Z380⟩,⟨Z1432,(R (zp true [11,25,35] [] 0 0 (by decide)) u26 26),Z1432,Z1432⟩,⟨Z2204,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u26 26) u112 112),Z2204,Z2204⟩,⟨(R Z2865 u64 64),(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u14 Z688 14),(zb 62 3 (by decide)),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1625,(R (R (zp true [14,25,38] [] 0 0 (by decide)) u26 26) u79 79),Z1625,Z1625⟩,⟨(R u45 (R u14 Z2333 14) 45),(zp true [35,38,55] [] 0 0 (by decide)),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zl 62 1 [60,58,54,46,30] (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1091 u81 81),(zp true [55,62] [32] 0 1 (by decide)),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u20 20) u22 22),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2640,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z2640,Z2640⟩⟩,⟨⟨(R u14 Z262 14),(zb 23 0 (by decide)),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1276 u26 26),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2053,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u112 112),Z2053,Z2053⟩,⟨Z2778,(zp false [20,51] [40] 1 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 47 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1492,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1492,Z1492⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z2892 u88 88),(zp false [53,54] [46] 0 1 (by decide)),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (R (zp true [14,25] [32] 0 1 (by decide)) u26 26) u79 79),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (zp true [14,26,61] [] 0 0 (by decide)) u79 79),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3095,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 0 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R Z1145 u88 88),(R (zp true [7,14,37] [] 0 0 (by decide)) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1955,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u20 20) u93 93),Z1955,Z1955⟩,⟨Z2670,(zp false [9,24] [46] 0 1 (by decide)),Z2670,Z2670⟩⟩,⟨⟨Z308,(zb 28 4 (by decide)),Z308,Z308⟩,⟨Z1342,(R (R (zp true [11,14,19] [] 0 0 (by decide)) u20 20) u79 79),Z1342,Z1342⟩,⟨Z2069,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u93 93),Z2069,Z2069⟩,⟨Z2809,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2809,Z2809⟩⟩,⟨⟨(R Z508 u78 78),(zb 53 5 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1574,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u20 20) u79 79),Z1574,Z1574⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z2968 u26 26),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z924,(R (zp true [14,61] [32] 0 1 (by decide)) u79 79),Z924,Z924⟩,⟨Z1774,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u79 79) u112 112),Z1774,Z1774⟩,⟨bk113.1.1.2.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [30,33,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z172,(zb 5 2 (by decide)),Z172,Z172⟩,⟨Z1162,(R (zp true [7,19,59] [] 0 0 (by decide)) u20 20),Z1162,Z1162⟩,⟨Z1990,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u20 20) u112 112),Z1990,Z1990⟩,⟨bk49.2.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z351 u79 79),(zb 35 1 (by decide)),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨Z1381,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u20 20) u26 26),Z1381,Z1381⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,37,38] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2835,(zp false [29,30] [46] 0 1 (by decide)),Z2835,Z2835⟩⟩,⟨⟨Z579,(zb 59 2 (by decide)),Z579,Z579⟩,⟨Z1590,(R (zp true [14,22,26] [] 0 0 (by decide)) u79 79),Z1590,Z1590⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z2990,(R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z968,(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),Z968,Z968⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [14,37,55] [] 0 0 (by decide)) u79 79),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zu 61 1 [63,57,29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 61 1 [57,45,29] (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨Z982,(R (zp true [25,41] [32] 0 1 (by decide)) u26 26),Z982,Z982⟩,⟨Z1837,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u79 79) u112 112),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,54] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z179,(zb 9 0 (by decide)),Z179,Z179⟩,⟨Z1167,(R (zp true [7,21,26] [] 0 0 (by decide)) u22 22),Z1167,Z1167⟩,⟨Z1995,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u20 20) u112 112),Z1995,Z1995⟩,⟨bk113.2.2.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 36 2 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1397,(R (zp true [11,19,59] [] 0 0 (by decide)) u20 20),Z1397,Z1397⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2840,(zp false [29,51] [46] 0 1 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zb 61 0 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1597,(R (zp true [14,22,41] [] 0 0 (by decide)) u79 79),Z1597,Z1597⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z2995,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),Z2995,Z2995⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zu 62 1 [63,60,54] (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1056,(zp true [35,61] [32] 0 1 (by decide)),Z1056,Z1056⟩,⟨Z1876,(R (zp true [14,55,62] [] 0 0 (by decide)) u79 79),Z1876,Z1876⟩,⟨bk113.2.1.2.2.1,(zp false [5,39] [46] 0 1 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 17 5 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1199 u88 88),(R (zp true [7,25,37] [] 0 0 (by decide)) u26 26),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2038,(R (R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u26 26) u112 112),Z2038,Z2038⟩,⟨Z2764,(zp false [20,24] [40] 1 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨(R Z401 u80 80),(zb 42 0 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1468,(R (zp true [11,25,59] [] 0 0 (by decide)) u26 26),Z1468,Z1468⟩,⟨bk43.2.1.1.1.1,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u26 26) u112 112),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2871,(zp false [33,57] [46] 0 1 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(zp true [7,31] [32] 0 1 (by decide)),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u16 Z1633 16),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u26 26) u79 79),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp true [35,47,61] [] 0 0 (by decide)) u112 112),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zu 63 1 [62,59,31] (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1128,(zp true [7,11,31] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨bk109.1.1.2.1.1,(R (zp true [19,22,37] [] 0 0 (by decide)) u20 20),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2653 u20 20),(zp false [6,39] [46] 0 1 (by decide)),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z285,(zb 24 1 (by decide)),Z285,Z285⟩,⟨Z1290,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z1290,Z1290⟩,⟨Z2058,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u112 112),Z2058,Z2058⟩,⟨Z2783,(zp false [20,54] [46] 0 1 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R u14 Z477 14),(zb 48 0 (by decide)),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1541 u22 22) u26 26),(R (R (zp true [14,19,22] [] 0 0 (by decide)) u20 20) u79 79),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk113.2.2.2.2.1.2,(zp false [3,5,39] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [14,31] [16] 0 0 (by decide)) u79 79),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [14,28,38] [] 0 0 (by decide)) u79 79) u93 93),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R Z3103 u92 92),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1151,(R (zp true [7,14,59] [] 0 0 (by decide)) u79 79),Z1151,Z1151⟩,⟨Z1965,(R (zp true [19,31,35] [] 0 0 (by decide)) u20 20),Z1965,Z1965⟩,⟨Z2675,(zp false [17,18] [46] 0 1 (by decide)),Z2675,Z2675⟩⟩,⟨⟨Z323,(zb 29 5 (by decide)),Z323,Z323⟩,⟨Z1353,(R (R (zp true [11,14,28] [] 0 0 (by decide)) u79 79) u93 93),Z1353,Z1353⟩,⟨Z2082,(R (zp true [22,25,61] [] 0 0 (by decide)) u26 26),Z2082,Z2082⟩,⟨Z2818,(R (R (zp false [23,63] [46] 0 1 (by decide)) u64 64) u88 88),Z2818,Z2818⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 55 3 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1579,(R (R (zp true [14,21,26] [] 0 0 (by decide)) u22 22) u79 79),Z1579,Z1579⟩,⟨bk107.2.1.2.1.1,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2976,(zp false [3,33,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R Z932 u81 81),(R (R (zp true [19,47] [16] 0 0 (by decide)) u20 20) u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1781,(R (zp true [14,35,37] [] 0 0 (by decide)) u79 79),Z1781,Z1781⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [3,6] [46] 0 1 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R Z3180 u64 64),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zl 61 1 [60,63,53,45,29] (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R Z986 u81 81),(R (zp true [25,62] [32] 0 1 (by decide)) u26 26),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1850,(R (zp true [14,38,62] [] 0 0 (by decide)) u79 79),Z1850,Z1850⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,9] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z186,(zb 13 5 (by decide)),Z186,Z186⟩,⟨Z1187,(R (zp true [7,21,37] [] 0 0 (by decide)) u22 22),Z1187,Z1187⟩,⟨Z2009,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u22 22) u93 93),Z2009,Z2009⟩,⟨Z2731,(zp false [18,29] [46] 0 1 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u16 Z364 16),(zb 37 3 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1407 u92 92),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u93 93),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2177,(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),Z2177,Z2177⟩,⟨Z2850,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(zb 61 3 (by decide)),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1616,(R (zp true [14,22,61] [] 0 0 (by decide)) u79 79),Z1616,Z1616⟩,⟨bk109.1.2.1.1.2,(R (zp true [31,47,62] [] 0 0 (by decide)) u112 112),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z2999,(R (zp false [6,54,63] [] 0 0 (by decide)) u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zu 62 1 [60,58,30] (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1064 u22 22),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1884,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u20 20) u22 22),Z1884,Z1884⟩,⟨bk113.2.1.1.2.1,(zp false [5,57] [46] 0 1 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 18 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R Z1222 u20 20) u22 22),(R (zp true [7,26,47] [] 0 0 (by decide)) u112 112),(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z2046,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u112 112),Z2046,Z2046⟩,⟨Z2771,(zp false [20,29] [46] 0 1 (by decide)),Z2771,Z2771⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 42 4 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1474,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1474,Z1474⟩,⟨bk43.2.1.1.2.1.2,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u26 26) u112 112),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2880,(zp false [39,53] [46] 0 1 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [11,25] [32] 0 0 (by decide)) u26 26),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1642 16),(R (zp true [14,26,35] [] 0 0 (by decide)) u79 79),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk109.2.1.2.1.2,(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3067,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zu 63 1 [61,55,31] (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1138,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u22 22) u79 79),Z1138,Z1138⟩,⟨bk109.1.2.1.1.1,(R (zp true [19,22,62] [] 0 0 (by decide)) u20 20),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2662,(zp false [6,57] [46] 0 1 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R Z294 u78 78),(zb 27 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1304 u81 81),(zp true [7,38,55] [] 0 0 (by decide)),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2062,(R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u112 112),Z2062,Z2062⟩,⟨Z2787,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z495,(zb 51 0 (by decide)),Z495,Z495⟩,⟨Z1563,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u20 20) u79 79),Z1563,Z1563⟩,⟨(R u107 Z2241 107),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2947,(zp false [3,9,39] [] 0 0 (by decide)),Z2947,Z2947⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (zp true [14,37] [32] 0 1 (by decide)) u79 79),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1754,(R (R (zp true [14,28,59] [] 0 0 (by decide)) u79 79) u93 93),Z1754,Z1754⟩,⟨bk49.1.1.2.2.2.2,(zp true [41,55,59] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨bk45.2.2.2.1.2.1,(zp false [29,30,57] [] 0 0 (by decide)),bk45.2.2.2.1.2.1,bk45.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z139,(m.conC 7 (by decide)),Z139,Z139⟩,⟨Z1155,(R (zp true [7,19,26] [] 0 0 (by decide)) u20 20),Z1155,Z1155⟩,⟨Z1972,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u20 20) u112 112),Z1972,Z1972⟩,⟨Z2679,(zp false [17,24] [46] 0 1 (by decide)),Z2679,Z2679⟩⟩,⟨⟨Z333,(m.conC 11 (by decide)),Z333,Z333⟩,⟨(R Z1359 u92 92),(R (zp true [11,14,38] [] 0 0 (by decide)) u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2091,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z2091,Z2091⟩,⟨Z2823,(zp false [24,57] [46] 0 1 (by decide)),Z2823,Z2823⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 56 2 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1583,(R (R (zp true [14,21,41] [] 0 0 (by decide)) u22 22) u79 79),Z1583,Z1583⟩,⟨bk45.1.2.2.2.1,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z2983,(zp false [3,39,54] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨Z956,(R (zp true [19,61] [32] 0 1 (by decide)) u20 20),Z956,Z956⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [14,35,55] [] 0 0 (by decide)) u79 79),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3185,(zp false [51,54,57] [] 0 0 (by decide)),Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 62 0 [60,54,30] (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1025,(R (R (zp true [28,47] [32] 0 1 (by decide)) u93 93) u112 112),Z1025,Z1025⟩,⟨Z1859,(R (zp true [14,41,61] [] 0 0 (by decide)) u79 79),Z1859,Z1859⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z191,(zb 14 3 (by decide)),Z191,Z191⟩,⟨Z1191,(R (zp true [7,21,62] [] 0 0 (by decide)) u22 22),Z1191,Z1191⟩,⟨Z2018,(R (zp true [21,22,59] [] 0 0 (by decide)) u22 22),Z2018,Z2018⟩,⟨Z2745,(zp false [18,39] [46] 0 1 (by decide)),Z2745,Z2745⟩⟩,⟨⟨Z369,(zb 38 3 (by decide)),Z369,Z369⟩,⟨(R Z1411 u92 92),(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2201,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u26 26) u93 93) u112 112),Z2201,Z2201⟩,⟨Z2859,(zp false [30,53] [40] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(m.conC 6 (by decide)),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R Z1622 u79 79) u93 93),(R (R (zp true [14,25,31] [] 0 0 (by decide)) u26 26) u79 79),(R (R Z1622 u79 79) u93 93),(R (R Z1622 u79 79) u93 93)⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk43.2.2.2.2.2.2,(R (R (zp false [17,23,63] [] 0 0 (by decide)) u64 64) u88 88),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zl 62 1 [63,60,58,46,30] (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1078,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z1078,Z1078⟩,⟨Z1888,(R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u20 20) u22 22) u112 112),Z1888,Z1888⟩,⟨Z2626,(zp false [6,20] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 20 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1254,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1254,Z1254⟩,⟨Z2050,(R (R (R (zp true [21,28,47] [] 0 0 (by decide)) u22 22) u93 93) u112 112),Z2050,Z2050⟩,⟨Z2775,(zp false [20,33] [46] 0 1 (by decide)),Z2775,Z2775⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 44 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1489,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z1489,Z1489⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [25,55,59] [] 0 0 (by decide)) u26 26),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z2889 u88 88),(zp false [51,54] [46] 0 1 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (zp true [14,22] [32] 0 1 (by decide)) u79 79),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (zp true [14,26,47] [] 0 0 (by decide)) u79 79) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R Z3077 u64 64),(R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1142 u88 88),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u79 79) u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1949,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u20 20) u26 26),Z1949,Z1949⟩,⟨Z2667,(zp false [9,20] [40] 1 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨(R Z299 u78 78),(zb 27 5 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1339,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1339,Z1339⟩,⟨Z2066,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u112 112),Z2066,Z2066⟩,⟨Z2797,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z505,(zb 53 0 (by decide)),Z505,Z505⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R (zp true [14,19,41] [] 0 0 (by decide)) u20 20) u79 79),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk43.2.1.2.1.1,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2958,(zp false [3,20,39] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z921,(R (zp true [14,55] [16] 0 0 (by decide)) u79 79),Z921,Z921⟩,⟨Z1769,(R (zp true [14,31,37] [] 0 0 (by decide)) u79 79),Z1769,Z1769⟩,⟨bk113.1.1.1.2.2.2,(R (zp true [47,55,61] [] 0 0 (by decide)) u112 112),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [29,51,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 3 2 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1159,(R (zp true [7,19,38] [] 0 0 (by decide)) u20 20),Z1159,Z1159⟩,⟨Z1983,(R (zp true [19,38,55] [] 0 0 (by decide)) u20 20),Z1983,Z1983⟩,⟨bk49.2.2.1.1.1,(zp false [17,33] [46] 0 1 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R Z348 u79 79),(zb 33 5 (by decide)),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1365,(R (zp true [11,14,59] [] 0 0 (by decide)) u79 79),Z1365,Z1365⟩,⟨(R Z2099 u112 112),(zp true [22,31,62] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2831,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R Z559 u79 79),(m.conC 2 (by decide)),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1587,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u22 22) u79 79),Z1587,Z1587⟩,⟨bk45.1.2.1.2.1,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z2987,(zp false [5,9,51] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨(R Z960 u20 20),(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1807,(R (zp true [14,37,38] [] 0 0 (by decide)) u79 79),Z1807,Z1807⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,29] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zu 61 1 [60,57,29] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1038 u88 88),(zp true [31,55] [32] 0 1 (by decide)),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1866,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u79 79) u112 112),Z1866,Z1866⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 17 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1195 u88 88),(zp true [7,22,55] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2029,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u26 26),Z2029,Z2029⟩,⟨(R Z2757 u22 22),(zp false [18,57] [46] 0 1 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z383,(zb 41 2 (by decide)),Z383,Z383⟩,⟨(R (R Z1434 u20 20) u26 26),(R (zp true [11,25,38] [] 0 0 (by decide)) u26 26),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2205,(R (zp true [25,35,55] [] 0 0 (by decide)) u26 26),Z2205,Z2205⟩,⟨(R Z2866 u64 64),(zp false [33,39] [46] 0 1 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u14 Z696 14),(zb 62 4 (by decide)),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1626,(R (R (zp true [14,25,41] [] 0 0 (by decide)) u26 26) u79 79),Z1626,Z1626⟩,⟨bk45.2.1.2.2.1,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zu 63 1 [62,61,59] (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R (R Z1093 u81 81) u93 93),(zp true [61,62] [32] 0 1 (by decide)),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u20 20) u26 26),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2645,(zp false [6,29] [46] 0 1 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R Z270 u22 22),(zb 23 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1278 u26 26),(zp true [7,31,55] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2054,(R (zp true [21,31,55] [] 0 0 (by decide)) u22 22),Z2054,Z2054⟩,⟨Z2779,(zp false [20,51] [46] 0 1 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z455,(zb 47 2 (by decide)),Z455,Z455⟩,⟨Z1519,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2893,(zp false [53,57] [46] 0 1 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (zp true [14,26] [32] 0 0 (by decide)) u79 79),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [14,26,62] [] 0 0 (by decide)) u79 79),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3099,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1147 u88 88),(R (zp true [7,14,38] [] 0 0 (by decide)) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u20 20) u112 112),Z1956,Z1956⟩,⟨Z2671,(zp false [9,33] [46] 0 1 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z309,(zb 28 5 (by decide)),Z309,Z309⟩,⟨Z1343,(R (R (zp true [11,14,21] [] 0 0 (by decide)) u22 22) u79 79),Z1343,Z1343⟩,⟨Z2076,(R (zp true [22,25,31] [] 0 0 (by decide)) u26 26),Z2076,Z2076⟩,⟨Z2810,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Z2810,Z2810⟩⟩,⟨⟨Z509,(zb 54 0 (by decide)),Z509,Z509⟩,⟨Z1575,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u20 20) u79 79),Z1575,Z1575⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z2970 u26 26),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z926,(R (zp true [14,62] [32] 0 1 (by decide)) u79 79),Z926,Z926⟩,⟨Z1775,(R (zp true [14,31,55] [] 0 0 (by decide)) u79 79),Z1775,Z1775⟩,⟨bk113.1.1.2.1.2.1,(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R Z3153 u93 93),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨Z173,(zb 5 4 (by decide)),Z173,Z173⟩,⟨Z1163,(R (zp true [7,19,61] [] 0 0 (by decide)) u20 20),Z1163,Z1163⟩,⟨Z1991,(R (zp true [19,41,59] [] 0 0 (by decide)) u20 20),Z1991,Z1991⟩,⟨bk113.2.2.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z352 u79 79),(zb 35 2 (by decide)),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1382,(R (zp true [11,19,31] [] 0 0 (by decide)) u20 20),Z1382,Z1382⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp true [22,37,47] [] 0 0 (by decide)) u112 112),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2836,(zp false [29,33] [46] 0 1 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z582 16),(m.conC 8 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1591,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u79 79) u93 93),Z1591,Z1591⟩,⟨bk109.1.2.2.2.1,(zp true [31,35,55] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z2991,(zp false [5,29,51] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨Z970,(R (zp true [21,55] [32] 0 1 (by decide)) u22 22),Z970,Z970⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [14,37,59] [] 0 0 (by decide)) u79 79),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.1,(zp false [3,39] [46] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zu 61 1 [63,53,45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zl 61 1 [60,63,57,53,45] (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R Z983 u81 81),(R (R (zp true [25,47] [32] 0 1 (by decide)) u26 26) u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1844,(R (zp true [14,38,55] [] 0 0 (by decide)) u79 79),Z1844,Z1844⟩,⟨bk113.1.2.2.2.1,(zp false [3,57] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z181,(zb 9 3 (by decide)),Z181,Z181⟩,⟨Z1168,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z1168,Z1168⟩,⟨Z1996,(R (zp true [19,55,62] [] 0 0 (by decide)) u20 20),Z1996,Z1996⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z359,(zb 37 0 (by decide)),Z359,Z359⟩,⟨Z1398,(R (zp true [11,19,61] [] 0 0 (by decide)) u20 20),Z1398,Z1398⟩,⟨Z2155,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z2155,Z2155⟩,⟨Z2841,(zp false [29,53] [46] 0 1 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z615 u92 92),(zb 61 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1603,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u79 79) u112 112),Z1603,Z1603⟩,⟨bk109.1.2.2.1.1,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z2996,(R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zu 62 1 [63,60,30] (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1057,(zp true [35,62] [32] 0 1 (by decide)),Z1057,Z1057⟩,⟨Z1877,(R (zp true [14,59,61] [] 0 0 (by decide)) u79 79),Z1877,Z1877⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,51] [46] 0 1 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 18 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1210,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u26 26) u112 112),Z1210,Z1210⟩,⟨Z2041,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u22 22) u26 26),Z2041,Z2041⟩,⟨Z2768,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z402 u88 88),(zb 42 1 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1469,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),Z1469,Z1469⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u26 26) u112 112),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2874,(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1636,(R (R (zp true [14,25,62] [] 0 0 (by decide)) u26 26) u79 79),Z1636,Z1636⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zu 63 1 [62,55,31] (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1129,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Z1129,Z1129⟩,⟨bk109.1.1.2.2.1,(R (zp true [19,22,38] [] 0 0 (by decide)) u20 20),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2654 u20 20),(zp false [6,51] [46] 0 1 (by decide)),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z286,(zb 24 2 (by decide)),Z286,Z286⟩,⟨Z1296,(zp true [7,35,55] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z2059,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),Z2059,Z2059⟩,⟨Z2784,(zp false [20,57] [40] 1 0 (by decide)),Z2784,Z2784⟩⟩,⟨⟨(R Z483 u26 26),(zb 48 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1556,(R (R (R (zp true [14,19,25] [] 0 0 (by decide)) u20 20) u26 26) u79 79),Z1556,Z1556⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [14,31] [32] 0 0 (by decide)) u79 79),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1731,(R (R (zp true [14,28,41] [] 0 0 (by decide)) u79 79) u93 93),Z1731,Z1731⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R Z3104 u92 92),(R (R (zp false [27,33,63] [] 0 0 (by decide)) u64 64) u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 0 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1152,(R (zp true [7,14,61] [] 0 0 (by decide)) u79 79),Z1152,Z1152⟩,⟨Z1967,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u20 20) u112 112),Z1967,Z1967⟩,⟨Z2676,(zp false [17,20] [40] 1 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨Z329,(zb 30 0 (by decide)),Z329,Z329⟩,⟨(R Z1354 u92 92),(R (zp true [11,14,31] [] 0 0 (by decide)) u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2085,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z2085,Z2085⟩,⟨Z2820,(zp false [24,33] [46] 0 1 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(m.conC 9 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1580,(R (R (R (zp true [14,21,28] [] 0 0 (by decide)) u22 22) u79 79) u93 93),Z1580,Z1580⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z2978,(R (zp false [3,33,63] [] 0 0 (by decide)) u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z933 u81 81),(R (R (zp true [19,47] [32] 0 0 (by decide)) u20 20) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1782,(R (zp true [14,35,38] [] 0 0 (by decide)) u79 79),Z1782,Z1782⟩,⟨Z2522,(zp false [3,9] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨(R Z3181 u64 64),(zp false [39,51,54] [] 0 0 (by decide)),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zl 61 1 [60,57,53,45,29] (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R Z988 u81 81),(zp true [26,35] [32] 0 1 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1853,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u79 79) u112 112),Z1853,Z1853⟩,⟨bk113.1.2.1.2.1,(zp false [5,17] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 14 0 (by decide)),Z187,Z187⟩,⟨Z1188,(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),Z1188,Z1188⟩,⟨Z2012,(R (zp true [21,22,31] [] 0 0 (by decide)) u22 22),Z2012,Z2012⟩,⟨Z2734,(zp false [18,30] [46] 0 1 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z365,(zb 37 4 (by decide)),Z365,Z365⟩,⟨(R Z1408 u92 92),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2178,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u26 26) u112 112),Z2178,Z2178⟩,⟨Z2852,(zp false [30,33] [46] 0 1 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(zb 61 4 (by decide)),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R Z1619 u79 79) u93 93),(R (zp true [14,22,62] [] 0 0 (by decide)) u79 79),(R (R Z1619 u79 79) u93 93),(R (R Z1619 u79 79) u93 93)⟩,⟨bk109.2.1.2.1.1,(zp true [31,55,59] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,29,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zu 62 1 [60,54,30] (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1065 u22 22),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1885,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u20 20) u22 22),Z1885,Z1885⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 18 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R (R Z1223 u20 20) u22 22),(zp true [7,26,59] [] 0 0 (by decide)),(R (R Z1223 u20 20) u22 22),(R (R Z1223 u20 20) u22 22)⟩,⟨Z2047,(R (zp true [21,26,55] [] 0 0 (by decide)) u22 22),Z2047,Z2047⟩,⟨Z2772,(zp false [20,30] [40] 1 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z406,(zb 44 0 (by decide)),Z406,Z406⟩,⟨Z1475,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1475,Z1475⟩,⟨(R u43 Z2225 43),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u26 26) u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2883,(zp false [39,54] [46] 0 1 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1655,(R (zp true [14,26,37] [] 0 0 (by decide)) u79 79),Z1655,Z1655⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3072,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88),Z3072,Z3072⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zu 63 1 [59,55,31] (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1139,(R (zp true [7,14,22] [] 0 0 (by decide)) u79 79),Z1139,Z1139⟩,⟨Z1939,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u20 20) u26 26),Z1939,Z1939⟩,⟨Z2663,(R (zp false [6,63] [40] 0 0 (by decide)) u64 64),Z2663,Z2663⟩⟩,⟨⟨(R Z295 u78 78),(zb 27 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1305 u81 81) u93 93),(zp true [7,38,62] [] 0 0 (by decide)),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2063,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u22 22) u112 112),Z2063,Z2063⟩,⟨Z2790,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z499,(zb 51 2 (by decide)),Z499,Z499⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R (zp true [14,19,35] [] 0 0 (by decide)) u20 20) u79 79),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z2949,(zp false [3,17,39] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (zp true [14,38] [32] 0 1 (by decide)) u79 79),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1755,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u79 79) u93 93),Z1755,Z1755⟩,⟨(R u49 Z2505 49),(zp true [41,59,61] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨bk45.2.2.2.1.1,(zp false [29,33,39] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z141,(m.conC 10 (by decide)),Z141,Z141⟩,⟨Z1156,(R (zp true [7,19,31] [] 0 0 (by decide)) u20 20),Z1156,Z1156⟩,⟨Z1979,(R (zp true [19,37,59] [] 0 0 (by decide)) u20 20),Z1979,Z1979⟩,⟨Z2680,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2680,Z2680⟩⟩,⟨⟨Z336,(zb 33 0 (by decide)),Z336,Z336⟩,⟨Z1360,(R (zp true [11,14,41] [] 0 0 (by decide)) u79 79),Z1360,Z1360⟩,⟨Z2094,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z2094,Z2094⟩,⟨Z2827,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 57 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1584,(R (R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u79 79) u112 112),Z1584,Z1584⟩,⟨bk45.2.1.1.1.1,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z2984,(zp false [3,39,57] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R Z957 u20 20),(R (zp true [19,62] [32] 0 1 (by decide)) u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨bk43.1.1.2.2.2.2,(R (zp true [14,35,59] [] 0 0 (by decide)) u79 79),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.1,(zp false [3,20] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zu 61 1 [60,63,53] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 62 0 [58,54,30] (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1031,(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),Z1031,Z1031⟩,⟨Z1862,(R (zp true [14,41,62] [] 0 0 (by decide)) u79 79),Z1862,Z1862⟩,⟨bk49.2.1.2.1.1,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z194,(zb 14 4 (by decide)),Z194,Z194⟩,⟨Z1192,(R (zp true [7,22,25] [] 0 0 (by decide)) u26 26),Z1192,Z1192⟩,⟨Z2020,(R (zp true [21,22,62] [] 0 0 (by decide)) u22 22),Z2020,Z2020⟩,⟨Z2746,(zp false [18,51] [46] 0 1 (by decide)),Z2746,Z2746⟩⟩,⟨⟨(R u16 Z370 16),(zb 38 4 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1420,(zp true [11,22,55] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2202,(R (zp true [25,31,35] [] 0 0 (by decide)) u26 26),Z2202,Z2202⟩,⟨(R Z2861 u64 64),(zp false [30,53] [46] 0 1 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(zb 62 1 (by decide)),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R Z1623 u79 79),(R (R (zp true [14,25,35] [] 0 0 (by decide)) u26 26) u79 79),(R Z1623 u79 79),(R Z1623 u79 79)⟩,⟨bk45.2.2.1.1.1,(zp true [35,37,55] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zl 62 1 [63,60,54,46,30] (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R (R Z1089 u81 81) u93 93),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1889,(R (R (zp true [19,21,55] [] 0 0 (by decide)) u20 20) u22 22),Z1889,Z1889⟩,⟨Z2628,(zp false [6,20] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z244,(zb 20 3 (by decide)),Z244,Z244⟩,⟨Z1266,(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),Z1266,Z1266⟩,⟨Z2051,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u22 22) u93 93),Z2051,Z2051⟩,⟨Z2776,(zp false [20,39] [40] 1 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(m.conC 4 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1490,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1490,Z1490⟩,⟨bk107.2.1.1.1.1,(R (zp true [25,55,61] [] 0 0 (by decide)) u26 26),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z2890 u88 88),(zp false [51,57] [46] 0 1 (by decide)),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (R (zp true [14,25] [16] 0 0 (by decide)) u26 26) u79 79),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp true [14,26,55] [] 0 0 (by decide)) u79 79),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [37,55,59] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3083,(R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88),Z3083,Z3083⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1143 u88 88),(R (zp true [7,14,31] [] 0 0 (by decide)) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1950,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u20 20) u26 26),Z1950,Z1950⟩,⟨Z2668,(zp false [9,20] [46] 0 1 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z300,(zb 28 0 (by decide)),Z300,Z300⟩,⟨Z1340,(R (zp true [7,47,61] [] 0 0 (by decide)) u112 112),Z1340,Z1340⟩,⟨Z2067,(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),Z2067,Z2067⟩,⟨Z2804,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R Z506 u78 78),(zb 53 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1572,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u20 20) u79 79) u112 112),Z1572,Z1572⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2960,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2960,Z2960⟩⟩,⟨⟨Z922,(R (zp true [14,55] [32] 0 1 (by decide)) u79 79),Z922,Z922⟩,⟨Z1771,(R (zp true [14,31,38] [] 0 0 (by decide)) u79 79),Z1771,Z1771⟩,⟨bk113.1.1.1.1.2.2,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 3 4 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1160,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u20 20) u112 112),Z1160,Z1160⟩,⟨Z1985,(R (zp true [19,38,61] [] 0 0 (by decide)) u20 20),Z1985,Z1985⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,39] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z349,(zb 34 5 (by decide)),Z349,Z349⟩,⟨Z1366,(R (zp true [11,14,61] [] 0 0 (by decide)) u79 79),Z1366,Z1366⟩,⟨(R Z2100 u112 112),(zp true [22,35,38] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2833,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2833,Z2833⟩⟩,⟨⟨Z565,(zb 59 0 (by decide)),Z565,Z565⟩,⟨Z1588,(R (R (zp true [14,21,62] [] 0 0 (by decide)) u22 22) u79 79),Z1588,Z1588⟩,⟨(R u45 Z2312 45),(R (zp true [28,59,62] [] 0 0 (by decide)) u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2988,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z2988,Z2988⟩⟩,⟨⟨Z962,(R (zp true [21,41] [32] 0 1 (by decide)) u22 22),Z962,Z962⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [14,37,41] [] 0 0 (by decide)) u79 79),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,30] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zu 61 1 [60,53,29] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R Z1040 u88 88) u92 92),(zp true [31,59] [32] 0 1 (by decide)),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1867,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u79 79) u112 112),Z1867,Z1867⟩,⟨bk49.2.1.1.2.2.1,(zp false [5,30] [40] 1 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 17 2 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R Z1196 u88 88),(zp true [7,22,62] [] 0 0 (by decide)),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2032,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u22 22) u26 26),Z2032,Z2032⟩,⟨(R Z2759 u22 22),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z386,(zb 41 3 (by decide)),Z386,Z386⟩,⟨(R (R Z1435 u20 20) u26 26),(R (zp true [11,25,41] [] 0 0 (by decide)) u26 26),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨Z2206,(R (zp true [25,35,61] [] 0 0 (by decide)) u26 26),Z2206,Z2206⟩,⟨Z2867,(zp false [33,51] [46] 0 1 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z732 16),(zb 62 5 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1627,(R (R (R (zp true [14,25,47] [] 0 0 (by decide)) u26 26) u79 79) u112 112),Z1627,Z1627⟩,⟨bk45.2.1.2.2.2.1,(zp true [35,41,59] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zu 63 1 [62,61,55] (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [7,11,14] [] 0 0 (by decide)) u79 79),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨bk45.1.1.2.2.2.1,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u20 20) u93 93),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R Z2650 u20 20),(zp false [6,30] [46] 0 1 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z276,(zb 23 2 (by decide)),Z276,Z276⟩,⟨(R Z1279 u26 26),(zp true [7,31,62] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2055,(R (zp true [21,35,37] [] 0 0 (by decide)) u22 22),Z2055,Z2055⟩,⟨Z2780,(zp false [20,53] [40] 1 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨Z459,(zb 47 3 (by decide)),Z459,Z459⟩,⟨(R u14 Z1522 14),(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨bk107.1.2.2.1.1,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R (zp true [14,26] [32] 0 1 (by decide)) u79 79),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [14,28,31] [] 0 0 (by decide)) u79 79) u93 93),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨(R Z2456 u64 64),(R (zp true [38,47,61] [] 0 0 (by decide)) u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3100 u92 92),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1148,(R (zp true [7,14,41] [] 0 0 (by decide)) u79 79),Z1148,Z1148⟩,⟨Z1959,(R (zp true [19,26,61] [] 0 0 (by decide)) u20 20),Z1959,Z1959⟩,⟨Z2672,(zp false [9,51] [46] 0 1 (by decide)),Z2672,Z2672⟩⟩,⟨⟨Z310,(zb 29 0 (by decide)),Z310,Z310⟩,⟨Z1350,(R (zp true [11,14,22] [] 0 0 (by decide)) u79 79),Z1350,Z1350⟩,⟨Z2078,(R (zp true [22,25,37] [] 0 0 (by decide)) u26 26),Z2078,Z2078⟩,⟨Z2811,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2811,Z2811⟩⟩,⟨⟨(R Z510 u78 78),(zb 54 2 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1576,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u20 20) u79 79),Z1576,Z1576⟩,⟨bk43.2.2.1.1.1,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z2971 u26 26),(zp false [3,29,39] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z927,(R (zp true [19,22] [32] 0 1 (by decide)) u20 20),Z927,Z927⟩,⟨Z1778,(R (zp true [14,31,59] [] 0 0 (by decide)) u79 79),Z1778,Z1778⟩,⟨bk113.1.2.1.1.1,(zp false [17] [40,46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3158,(zp false [30,51,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z175,(zb 6 0 (by decide)),Z175,Z175⟩,⟨Z1164,(R (zp true [7,19,62] [] 0 0 (by decide)) u20 20),Z1164,Z1164⟩,⟨Z1992,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u20 20) u112 112),Z1992,Z1992⟩,⟨bk113.2.2.1.1.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z353,(zb 35 3 (by decide)),Z353,Z353⟩,⟨Z1383,(R (zp true [11,19,37] [] 0 0 (by decide)) u20 20),Z1383,Z1383⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2837,(zp false [29,39] [40] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z593,(zb 59 4 (by decide)),Z593,Z593⟩,⟨Z1592,(R (zp true [14,22,31] [] 0 0 (by decide)) u79 79),Z1592,Z1592⟩,⟨bk109.2.1.1.1.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z2992,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z2992,Z2992⟩⟩,⟨⟨Z971,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),Z971,Z971⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [14,37,61] [] 0 0 (by decide)) u79 79),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zu 61 1 [63,53,29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zl 61 1 [60,63,57,53,29] (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z984 u81 81),(R (zp true [25,59] [32] 0 1 (by decide)) u26 26),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1847,(R (zp true [14,38,59] [] 0 0 (by decide)) u79 79),Z1847,Z1847⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z184,(zb 13 1 (by decide)),Z184,Z184⟩,⟨Z1185,(R (zp true [7,21,31] [] 0 0 (by decide)) u22 22),Z1185,Z1185⟩,⟨Z2006,(R (zp true [19,61,62] [] 0 0 (by decide)) u20 20),Z2006,Z2006⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 37 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1399,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u22 22) u26 26),Z1399,Z1399⟩,⟨Z2175,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),Z2175,Z2175⟩,⟨Z2844,(zp false [29,54] [46] 0 1 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(m.conC 7 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1605,(R (zp true [14,22,55] [] 0 0 (by decide)) u79 79),Z1605,Z1605⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u112 112),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z2997,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z35,(zu 62 1 [63,58,30] (by decide)),Z35,Z35⟩,⟨Z1062,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z1062,Z1062⟩,⟨Z1879,(R (zp true [14,59,62] [] 0 0 (by decide)) u79 79),Z1879,Z1879⟩,⟨bk113.2.1.2.1.1,(zp false [5,53] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 18 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1211,(R (zp true [7,25,55] [] 0 0 (by decide)) u26 26),Z1211,Z1211⟩,⟨Z2043,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u22 22) u26 26),Z2043,Z2043⟩,⟨Z2769,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 42 2 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1470,(zp true [11,26,59] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [25,41,55] [] 0 0 (by decide)) u26 26),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2877,(zp false [39,51] [46] 0 1 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(zp true [7,61] [32] 0 1 (by decide)),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u16 Z1637 16),(R (R (zp true [14,26,28] [] 0 0 (by decide)) u79 79) u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk109.2.1.2.2.1,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zu 63 1 [61,59,55] (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1130,(zp true [7,11,55] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u20 20) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2659,(zp false [6,53] [46] 0 1 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z289,(zb 26 1 (by decide)),Z289,Z289⟩,⟨(R (R Z1301 u81 81) u93 93),(zp true [7,37,38] [] 0 0 (by decide)),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2060,(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),Z2060,Z2060⟩,⟨Z2785,(zp false [20,57] [46] 0 1 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z488,(zb 48 2 (by decide)),Z488,Z488⟩,⟨Z1558,(R (R (zp true [14,19,26] [] 0 0 (by decide)) u20 20) u79 79),Z1558,Z1558⟩,⟨bk107.1.2.1.2.2.1,(zp true [26,38,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2942,(zp false [3,6,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,31] [32] 0 1 (by decide)) u79 79),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1742,(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u79 79) u93 93) u112 112),Z1742,Z1742⟩,⟨bk49.1.1.2.1.2.2,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3105,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 0 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1153,(R (zp true [7,14,62] [] 0 0 (by decide)) u79 79),Z1153,Z1153⟩,⟨Z1969,(R (zp true [19,31,61] [] 0 0 (by decide)) u20 20),Z1969,Z1969⟩,⟨Z2677,(zp false [17,20] [46] 0 1 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z330,(zb 30 1 (by decide)),Z330,Z330⟩,⟨(R Z1355 u92 92),(R (zp true [11,14,35] [] 0 0 (by decide)) u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2087,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z2087,Z2087⟩,⟨Z2821,(zp false [24,53] [46] 0 1 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 55 4 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1581,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u22 22) u79 79),Z1581,Z1581⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z2979,(zp false [3,39,51] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R Z934 u81 81),(R (R (zp true [19,47] [32] 0 1 (by decide)) u20 20) u112 112),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1784,(R (zp true [14,35,41] [] 0 0 (by decide)) u79 79),Z1784,Z1784⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R Z3182 u64 64),(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zl 61 1 [63,57,53,45,29] (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(zp true [26,37] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1856,(R (zp true [14,41,55] [] 0 0 (by decide)) u79 79),Z1856,Z1856⟩,⟨Z2574,(zp false [5,18] [46] 0 1 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z189,(zb 14 1 (by decide)),Z189,Z189⟩,⟨Z1189,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z1189,Z1189⟩,⟨Z2015,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),Z2015,Z2015⟩,⟨Z2736,(zp false [18,33] [46] 0 1 (by decide)),Z2736,Z2736⟩⟩,⟨⟨Z366,(zb 38 0 (by decide)),Z366,Z366⟩,⟨(R Z1409 u92 92),(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2197,(R (zp true [25,26,62] [] 0 0 (by decide)) u26 26),Z2197,Z2197⟩,⟨Z2853,(zp false [30,39] [46] 0 1 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zb 61 5 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1620 u93 93),(R (R (zp true [14,25,26] [] 0 0 (by decide)) u26 26) u79 79),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u109 Z2328 109),(zp true [31,59,61] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zu 62 1 [58,54,30] (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1071,(zp true [41,62] [32] 0 1 (by decide)),Z1071,Z1071⟩,⟨Z1886,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u20 20) u22 22),Z1886,Z1886⟩,⟨bk113.2.1.1.2.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 20 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R (R Z1224 u20 20) u22 22),(zp true [7,26,62] [] 0 0 (by decide)),(R (R Z1224 u20 20) u22 22),(R (R Z1224 u20 20) u22 22)⟩,⟨Z2048,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),Z2048,Z2048⟩,⟨Z2773,(zp false [20,30] [46] 0 1 (by decide)),Z2773,Z2773⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 44 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1477,(R (zp true [11,31,47] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u26 26) u112 112),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2887,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [14,19] [32] 0 1 (by decide)) u20 20) u79 79),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (zp true [14,26,38] [] 0 0 (by decide)) u79 79),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2382,(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),Z2382,Z2382⟩,⟨(R Z3073 u64 64),(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨Z87,(R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112),Z87,Z87⟩,⟨Z1140,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u26 26) u79 79),Z1140,Z1140⟩,⟨Z1943,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u20 20) u26 26),Z1943,Z1943⟩,⟨Z2664,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z2664,Z2664⟩⟩,⟨⟨(R Z297 u78 78),(zb 27 2 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2064,(R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u112 112),Z2064,Z2064⟩,⟨Z2795,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z2795,Z2795⟩⟩,⟨⟨Z500,(zb 51 3 (by decide)),Z500,Z500⟩,⟨(R Z1567 u93 93),(R (R (zp true [14,19,37] [] 0 0 (by decide)) u20 20) u79 79),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2952,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),Z2952,Z2952⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (zp true [14,41] [32] 0 1 (by decide)) u79 79),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1756,(R (R (zp true [14,28,62] [] 0 0 (by decide)) u79 79) u93 93),Z1756,Z1756⟩,⟨bk113.1.1.1.2.1,(zp true [41,61,62] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [29,39,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 3 0 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1157,(R (zp true [7,19,35] [] 0 0 (by decide)) u20 20),Z1157,Z1157⟩,⟨Z1981,(R (zp true [19,37,62] [] 0 0 (by decide)) u20 20),Z1981,Z1981⟩,⟨Z2681,(zp false [17,29] [46] 0 1 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z342,(zb 33 3 (by decide)),Z342,Z342⟩,⟨Z1361,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u79 79) u112 112),Z1361,Z1361⟩,⟨(R Z2096 u112 112),(zp true [22,31,35] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2828,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 57 3 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1585,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u22 22) u79 79),Z1585,Z1585⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u93 93) u112 112),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z2985,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),Z2985,Z2985⟩⟩,⟨⟨(R Z958 u20 20),(R (R (zp true [21,25] [32] 0 0 (by decide)) u22 22) u26 26),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [14,35,61] [] 0 0 (by decide)) u79 79),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.1,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zu 61 1 [60,63,29] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [31,47] [32] 0 0 (by decide)) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1863,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u79 79) u112 112),Z1863,Z1863⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,24] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 14 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1193,(zp true [7,22,38] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2021,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u22 22) u26 26),Z2021,Z2021⟩,⟨Z2748,(zp false [18,53] [46] 0 1 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z372,(zb 41 0 (by decide)),Z372,Z372⟩,⟨Z1423,(R (zp true [11,25,26] [] 0 0 (by decide)) u26 26),Z1423,Z1423⟩,⟨Z2203,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u26 26) u112 112),Z2203,Z2203⟩,⟨(R Z2864 u64 64),(zp false [30,54] [46] 0 1 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(zb 62 2 (by decide)),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R (R Z1624 u79 79) u93 93),(R (R (zp true [14,25,37] [] 0 0 (by decide)) u26 26) u79 79),(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zl 62 1 [63,58,54,46,30] (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R (R Z1090 u81 81) u93 93),(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1890,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u20 20) u22 22),Z1890,Z1890⟩,⟨Z2633,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2633,Z2633⟩⟩,⟨⟨Z247,(zb 20 4 (by decide)),Z247,Z247⟩,⟨Z1267,(zp true [7,31,35] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2052,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u93 93),Z2052,Z2052⟩,⟨Z2777,(zp false [20,39] [46] 0 1 (by decide)),Z2777,Z2777⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 47 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1491,(zp true [11,41,59] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z2891 u88 88),(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (R (zp true [14,25] [32] 0 0 (by decide)) u26 26) u79 79),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (zp true [14,26,59] [] 0 0 (by decide)) u79 79),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3089,(zp false [24,29,51] [] 0 0 (by decide)),Z3089,Z3089⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1144 u88 88),(R (zp true [7,14,35] [] 0 0 (by decide)) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1953,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u20 20) u26 26),Z1953,Z1953⟩,⟨Z2669,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z2669,Z2669⟩⟩,⟨⟨Z307,(zb 28 1 (by decide)),Z307,Z307⟩,⟨Z1341,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1341,Z1341⟩,⟨Z2068,(R (zp true [21,55,61] [] 0 0 (by decide)) u22 22),Z2068,Z2068⟩,⟨Z2807,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2807,Z2807⟩⟩,⟨⟨(R Z507 u78 78),(zb 53 2 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1573,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u20 20) u79 79),Z1573,Z1573⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z2963,(R (R (zp false [3,23,63] [] 0 0 (by decide)) u64 64) u88 88),Z2963,Z2963⟩⟩,⟨⟨Z923,(R (zp true [14,59] [32] 0 1 (by decide)) u79 79),Z923,Z923⟩,⟨Z1772,(R (zp true [14,31,41] [] 0 0 (by decide)) u79 79),Z1772,Z1772⟩,⟨bk113.1.1.2.1.2.2,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 5 0 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1161,(R (zp true [7,19,55] [] 0 0 (by decide)) u20 20),Z1161,Z1161⟩,⟨Z1988,(R (zp true [19,38,62] [] 0 0 (by decide)) u20 20),Z1988,Z1988⟩,⟨bk49.2.2.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z350 u79 79),(zb 35 0 (by decide)),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨Z1371,(R (zp true [11,14,62] [] 0 0 (by decide)) u79 79),Z1371,Z1371⟩,⟨(R Z2101 u112 112),(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2834,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z577 16),(zb 59 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1589,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u26 26) u79 79),Z1589,Z1589⟩,⟨bk109.1.2.2.2.2.2,(zp true [31,35,38] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z2989,(zp false [5,18,30] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z967,(R (R (zp true [21,47] [16] 0 0 (by decide)) u22 22) u112 112),Z967,Z967⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u79 79) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,39] [40] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zl 62 0 [60,58,54,46,30] (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z1041 u88 88) u92 92),(zp true [35,41] [32] 0 1 (by decide)),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1873,(R (zp true [14,55,59] [] 0 0 (by decide)) u79 79),Z1873,Z1873⟩,⟨bk49.2.1.1.1.1,(zp false [5,30] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 17 3 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R Z1197 u88 88),(R (zp true [7,25,26] [] 0 0 (by decide)) u26 26),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2034,(R (R (zp true [21,25,37] [] 0 0 (by decide)) u22 22) u26 26),Z2034,Z2034⟩,⟨(R Z2760 u22 22),(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z392,(zb 41 4 (by decide)),Z392,Z392⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u26 26) u112 112),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨bk43.1.2.2.2.2.1,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u26 26) u112 112),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2868,(zp false [33,53] [46] 0 1 (by decide)),Z2868,Z2868⟩⟩,⟨⟨Z750,(R (zp true [7,14] [32] 0 1 (by decide)) u79 79),Z750,Z750⟩,⟨Z1630,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u26 26) u79 79),Z1630,Z1630⟩,⟨(R u45 (R u14 Z2336 14) 45),(zp true [35,41,62] [] 0 0 (by decide)),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨bk107.2.2.2.1.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zu 63 1 [62,61,31] (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1126,(R (zp true [7,11,19] [] 0 0 (by decide)) u20 20),Z1126,Z1126⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [19,22,31] [] 0 0 (by decide)) u20 20),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R Z2651 u20 20),(zp false [6,33] [46] 0 1 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z277,(zb 23 3 (by decide)),Z277,Z277⟩,⟨Z1283,(zp true [7,35,37] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2056,(R (zp true [21,35,38] [] 0 0 (by decide)) u22 22),Z2056,Z2056⟩,⟨Z2781,(zp false [20,53] [46] 0 1 (by decide)),Z2781,Z2781⟩⟩,⟨⟨(R u14 Z466 14),(zb 47 4 (by decide)),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u14 Z1529 14),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨bk107.2.1.1.1.2.2,(zp true [26,31,59] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2916,(zp false [54,57] [46] 0 1 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z797 16),(R (R (zp true [14,28] [32] 0 0 (by decide)) u79 79) u93 93),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [14,28,35] [] 0 0 (by decide)) u79 79) u93 93),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3101 u92 92),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 0 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1149,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u79 79) u112 112),Z1149,Z1149⟩,⟨Z1962,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u20 20) u93 93) u112 112),Z1962,Z1962⟩,⟨Z2673,(zp false [9,53] [46] 0 1 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z320,(zb 29 1 (by decide)),Z320,Z320⟩,⟨Z1351,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u26 26) u79 79),Z1351,Z1351⟩,⟨Z2079,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u112 112),Z2079,Z2079⟩,⟨Z2815,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z511 u78 78),(m.conC 3 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1577,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u22 22) u79 79),Z1577,Z1577⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z2973,(zp false [3,30,39] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R Z930 u81 81),(R (zp true [19,35] [32] 0 1 (by decide)) u20 20),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1779,(R (zp true [14,31,61] [] 0 0 (by decide)) u79 79),Z1779,Z1779⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [23] [40,46] 0 1 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3176,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z176,(zb 6 4 (by decide)),Z176,Z176⟩,⟨Z1165,(R (zp true [7,21,22] [] 0 0 (by decide)) u22 22),Z1165,Z1165⟩,⟨Z1993,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u20 20) u112 112),Z1993,Z1993⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z354,(zb 35 4 (by decide)),Z354,Z354⟩,⟨Z1385,(R (zp true [11,19,41] [] 0 0 (by decide)) u20 20),Z1385,Z1385⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [22,38,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2838,(zp false [29,39] [40] 1 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(m.conC 0 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1593,(R (zp true [14,22,35] [] 0 0 (by decide)) u79 79),Z1593,Z1593⟩,⟨bk109.1.2.2.1.2,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z2993,(zp false [5,39,54] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z979,(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),Z979,Z979⟩,⟨bk107.1.2.1.1.1,(R (zp true [14,37,62] [] 0 0 (by decide)) u79 79),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,51] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zu 61 1 [63,45,29] (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
