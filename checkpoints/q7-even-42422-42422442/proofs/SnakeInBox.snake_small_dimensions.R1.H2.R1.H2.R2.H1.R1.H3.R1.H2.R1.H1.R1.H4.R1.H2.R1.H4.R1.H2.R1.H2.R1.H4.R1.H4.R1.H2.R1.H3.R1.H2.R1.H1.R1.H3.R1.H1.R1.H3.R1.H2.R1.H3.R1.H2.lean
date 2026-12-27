import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s28220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212584878104) (lf 57349) (lf 57349)) (node (lf 1044931881915941000) (lf 8855256897381701435422) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 119311039013001) (lf 7674593206973476683784) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941733) (lf 8781496947082539794470) (lf 1941733) (lf 1941733))) (node (node (lf 900803497552822404) (lf 864791194952532022) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12953460905) (lf 1116992771199516718) (lf 12953460905) (lf 12953460905)) (node (lf 1728707) (lf 1098976175009464370) (lf 1728707) (lf 1728707)) (node (lf 991351) (lf 7674701321951836094524) (lf 991351) (lf 991351))) (node (node (lf 10268893331) (lf 954846689523630104) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 9150485882748046737466) (lf 31339772715033) (lf 31339772715033)) (node (lf 12765696388744587329562) (lf 9002749779680795328532) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3293449)) (node (node (lf 10805821592) (lf 954855485616750620) (lf 10805821592) (lf 10805821592)) (node (lf 106115691372703) (lf 122606285078542) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047274535) (lf 1062952876890751036) (lf 7047274535) (lf 7047274535)) (lf 3547567))) (node (node (node (lf 1597587) (lf 107215269134364) (lf 1597587) (lf 1597587)) (node (lf 15906201765) (lf 8855337962174994251806) (lf 15906201765) (lf 15906201765)) (node (lf 12249124497688531386436) (lf 846751500763332616) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856946281) (lf 7674647272159237783600) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 927848738104918074) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094107699) (lf 116553870311470) (lf 4094107699) (lf 4094107699)) (node (lf 729159) (lf 1099005861823414376) (lf 729159) (lf 729159)) (node (lf 136905641238745) (lf 8781695121958818873412) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84122774184073) (lf 9150341748868272947224) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665770) (lf 9150485886046581620800) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321749) (lf 1098959680723943444) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 1026913085091496068) (lf 954863182198259740) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4362543153) (lf 14966587448) (lf 4362543153) (lf 4362543153)) (node (lf 108807456308923179341512744) (lf 765702100364902436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391829))) (node (node (node (lf 11074183301) (lf 900827138461597726) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877964951692) (lf 6863008542915004121128) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 131405532717199) (lf 9002947931467330224136) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584161873) (lf 8707800048277673082928) (lf 7584161873) (lf 7584161873))) (node (node (lf 5436219407) (lf 1116998271643877440) (lf 5436219407) (lf 5436219407)) (node (lf 4093943829) (lf 9150422830154240180278) (lf 4093943829) (lf 4093943829)) (node (lf 1728663) (lf 6936768483318561112078) (lf 1728663) (lf 1728663)) (lf 16443613405)) (node (node (lf 3959676955) (lf 9150422813661565763608) (lf 3959676955) (lf 3959676955)) (node (lf 1548349) (lf 109957605851208) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1098968479770247204) (lf 1876163) (lf 1876163)) (lf 3227943)) (node (node (lf 22542605918217) (lf 954873077803057180) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 1004407182454145074) (lf 1663171) (lf 1663171)) (node (lf 136905372803241) (lf 855774093315080228) (lf 136905372803241) (lf 136905372803241)) (lf 3195235))) (node (node (node (lf 1122313) (lf 1080971124227833896) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 7822320299542938452008) (lf 61026049810447) (lf 61026049810447)) (node (lf 62127843418185) (lf 97867273437234) (lf 62127843418185) (lf 62127843418185)) (node (lf 1990771) (lf 9002857882564526833714) (lf 1990771) (lf 1990771))) (node (node (lf 1946361877) (lf 116559172075604) (lf 1946361877) (lf 1946361877)) (node (lf 105015642841239) (lf 954863183003811894) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 7674728318260832927758) (lf 8120901705) (lf 8120901705)) (lf 925761)) (node (node (lf 1288063580369010702) (lf 1080947480969609240) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4362592311) (lf 9150666041026793046100) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 1098975076840013872) (lf 7315693637) (lf 7315693637)) (lf 3408183)) (node (node (lf 57727649128457) (lf 1117024657037197340) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 6936615357632695353352) (lf 15503794375) (lf 15503794375)) (node (lf 15906726059) (lf 9003074047650059616292) (lf 15906726059) (lf 15906726059)) (lf 3449251)))) (node (node (node (node (lf 1138821) (lf 1080971123154092056) (lf 1138821) (lf 1138821)) (node (lf 10994736881380318601250) (lf 837756398552432670) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8560226109437932765320) (lf 7010528434717234380808) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960527) (lf 9002812842170206535722) (lf 7449960527) (lf 7449960527))) (node (node (lf 900812294652502148) (lf 927848737836482614) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131954281685160) (lf 102261024309294) (lf 131954281685160) (lf 131954281685160)) (node (lf 64327135043605) (lf 127552744915000) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 9002866895261339729980) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671546515) (lf 6198817661073102192664) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 1116994970222952506) (lf 8120705081) (lf 8120705081)) (node (lf 2056413) (lf 6936768486617095995412) (lf 2056413) (lf 2056413)) (lf 3457297)) (node (node (lf 303139) (lf 100059182383132) (lf 303139) (lf 303139)) (node (lf 105565935583390) (lf 116009215361044) (lf 105565935583390) (lf 105565935583390)) (node (lf 16577798375) (lf 936856485370658884) (lf 16577798375) (lf 16577798375)) (lf 3342663))) (node (node (node (lf 2483101701) (lf 113262784528412) (lf 2483101701) (lf 2483101701)) (node (lf 11879620749) (lf 1116979577060163614) (lf 11879620749) (lf 11879620749)) (node (lf 44535523139599) (lf 1098953083654176776) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211049) (lf 855780690384846896) (lf 7584211049) (lf 7584211049))) (node (node (lf 3154370575) (lf 1116994973108994106) (lf 3154370575) (lf 3154370575)) (node (lf 4094058533) (lf 1080977167783411758) (lf 4094058533) (lf 4094058533)) (node (lf 974931) (lf 792721504877281294) (lf 974931) (lf 974931)) (node (lf 1121531563521933528) (lf 8781713142954398154832) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 119307817394313) (lf 83569326538776) (lf 119307817394313) (lf 119307817394313)) (node (lf 105016045559987) (lf 1080969471202000960) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820701) (lf 8707800032884510294036) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 88859811084653856798556166) (lf 864793387331960860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691323553) (lf 122606552809508) (lf 106115691323553) (lf 106115691323553)) (node (lf 136905372803303) (lf 792723698129174564) (lf 136905372803303) (lf 136905372803303)) (lf 3539285))) (node (node (node (lf 1006706695) (lf 954870333990141982) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060971) (lf 8855256902879259574312) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297806) (lf 78074721271822) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 8781695110963702595632) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 149538950479886) (lf 109964249792584) (lf 149538950479886) (lf 149538950479886)) (node (lf 11363716799950966112276) (lf 864791190456238134) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 2023623) (lf 9002812826777043746830) (lf 2023623) (lf 2023623)) (lf 137455329968316)) (node (node (lf 12550627475) (lf 864774697781821464) (lf 12550627475) (lf 12550627475)) (node (lf 4362575901) (lf 1117002666804510792) (lf 4362575901) (lf 4362575901)) (node (lf 1892515) (lf 846768000148668454) (lf 1892515) (lf 1892515)) (lf 3244331)) (node (node (lf 57727649128487) (lf 116553870311452) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 134154579509304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150666052579048063144) (lf 1071946878650089508) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3228009))) (node (node (node (lf 4899020805) (lf 107214866432046) (lf 4899020805) (lf 4899020805)) (node (lf 61027123585039) (lf 1080956277062467624) (lf 61027123585039) (lf 61027123585039)) (node (lf 7583965261) (lf 114359947853904) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 882808885621522488) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 131952334995552) (lf 117108257235091) (lf 117108257235091)) (node (lf 855784546461073558) (lf 1116992771199860790) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885013) (lf 792721505279934484) (lf 16711885013) (lf 16711885013)) (lf 8120967233)) (node (node (lf 88521357582479) (lf 864777994168942620) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576148527) (lf 950362884595482632) (lf 34638576148527) (lf 34638576148527)) (node (lf 15906709733) (lf 936846589766008882) (lf 15906709733) (lf 15906709733)) (lf 3277113)) (node (node (lf 128104447402149) (lf 7379454321087469649950) (lf 128104447402149) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 87970057486344) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 8560081975002093977638) (lf 16846250155) (lf 16846250155)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 92369915805724) (lf 1138823) (lf 1138823)) (node (lf 15772115115) (lf 864777994974527518) (lf 15772115115) (lf 15772115115)) (node (lf 1663051) (lf 6936768480020026228744) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 7010609518202224869418) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403029131) (lf 1080963977066709046) (lf 10403029131) (lf 10403029131)) (node (lf 7718002739) (lf 105558217064494) (lf 7718002739) (lf 7718002739)) (node (lf 102762974726246480931749908) (lf 882808890453426236) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577781943) (lf 8560226102284798001212) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 7822131139562495524888) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 1080966172667281466) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 6936777493816350752788) (lf 1826971) (lf 1826971)) (lf 3424537)) (node (node (lf 1351843) (lf 5100650524) (lf 1351843) (lf 1351843)) (node (lf 35738356260921) (lf 122605479067668) (lf 35738356260921) (lf 35738356260921)) (node (lf 16040911047) (lf 1071986464424575084) (lf 16040911047) (lf 16040911047)) (lf 3391821))) (node (node (node (lf 4630814725) (lf 13087014940) (lf 4630814725) (lf 4630814725)) (node (lf 12684927117) (lf 1080950779504492574) (lf 12684927117) (lf 12684927117)) (node (lf 12322920481182758518798) (lf 8560136001704948105224) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584210993) (lf 1098975073886732336) (lf 7584210993) (lf 7584210993))) (node (node (lf 86871016292486) (lf 107215269232704) (lf 86871016292486) (lf 86871016292486)) (node (lf 7852154917) (lf 131948912312366) (lf 7852154917) (lf 7852154917)) (node (lf 12618104419557378146326) (lf 1071944681774759950) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 1007675)) (node (node (lf 972861642219094152) (lf 7822239225953552613400) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816351084699) (lf 9150512907644345892928) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826975) (lf 747687708834709540) (lf 1826975) (lf 1826975)) (lf 3178789)) (node (node (lf 819747502366670982) (lf 900825483422728220) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115624304800) (lf 122606687027238) (lf 106115624304800) (lf 106115624304800)) (node (lf 136904835915945) (lf 9002803831672416895012) (lf 136904835915945) (lf 136904835915945)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 1116999920575774750) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994319) (lf 8855274917277769089064) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 87970863480852) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057856721) (lf 936846584397103154) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 116559171977292) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 900819987475267638) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1071934784022183950) (lf 1777753) (lf 1777753)) (lf 134156258083004)) (node (node (lf 1279072873654468628) (lf 900803494800850968) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581245) (lf 1117009263874179148) (lf 1581245) (lf 1581245)) (node (lf 1990851) (lf 846770199171924010) (lf 1990851) (lf 1990851)) (lf 3178801)) (node (node (lf 31339370061861) (lf 954876376337989660) (lf 31339370061861) (lf 31339370061861)) (node (lf 1026937276696404162) (lf 1062972120223285308) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9150666052578913616040) (lf 7674692301558441803812) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195245))) (node (node (node (lf 40134926082057) (lf 13086851118) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 1080956277062631464) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595529) (lf 1098968478428069924) (lf 132505178595529) (lf 132505178595529)) (node (lf 16712114419) (lf 1071960072789655608) (lf 16712114419) (lf 16712114419))) (node (node (lf 116558434312338) (lf 136347495694403) (lf 116558434312338) (lf 116558434312338)) (node (lf 1107989974220062870) (lf 7600923351756606799930) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711884953) (lf 855771900063236116) (lf 16711884953) (lf 16711884953)) (lf 3195139)) (node (node (lf 105014031999119) (lf 86867861291036) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228341807) (lf 1044957718224109576) (lf 4228341807) (lf 4228341807)) (node (lf 16443613413) (lf 107762877497400) (lf 16443613413) (lf 16443613413)) (lf 3506491)) (node (node (lf 128104984289445) (lf 864777994169073694) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 6567779555349635563528) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639371844329750628) (lf 855775192826708006) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 100066497314844) (lf 1204363) (lf 1204363)) (node (lf 11879669901) (lf 8855301933377975222302) (lf 11879669901) (lf 11879669901)) (node (lf 59928551710789) (lf 8781442887394336833544) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957436268750) (lf 8707709972986590625834) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 11476787339) (lf 864793393975787578) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 1080969471201902638) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8117540287063797563540) (lf 1071960074803331132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121131065) (lf 8781695117560772362300) (lf 8121131065) (lf 8121131065))) (node (node (lf 10330573011789929414664) (lf 7084306412609045069848) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 67624193466427) (lf 7600959383852160712768) (lf 67624193466427) (lf 67624193466427)) (node (lf 2056395) (lf 9002812830075578630164) (lf 2056395) (lf 2056395)) (lf 3375389)) (node (node (lf 1351717) (lf 131948911902748) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 1098994317488193556) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 6936723459416915230756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408207))) (node (node (node (lf 13221568645) (lf 819744752982736926) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877965000868) (lf 837761893560336424) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131405666967751) (lf 8781505937789120135176) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695729) (lf 8560136023695180660784) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113260302033030) (lf 105564055797824) (lf 113260302033030) (lf 113260302033030)) (node (lf 7852236857) (lf 837769591349788726) (lf 7852236857) (lf 7852236857)) (node (lf 2023641) (lf 6936723447322287325198) (lf 2023641) (lf 2023641)) (lf 16846315707)) (node (node (lf 2080612379) (lf 7084387477402337886232) (lf 2080612379) (lf 2080612379)) (node (lf 9224227824150620029082) (lf 1080969471202164800) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106994141370981130044981282) (lf 846766900637040676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 1035927981061849222) (lf 105559559241756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 122607358115888) (lf 581699) (lf 581699)) (node (lf 132506789388457) (lf 7674647265562168016932) (lf 132506789388457) (lf 132506789388457)) (lf 3440993))) (node (node (node (lf 11208351879) (lf 900827139132686376) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 7822284270745919422504) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 1044916486806503444) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587504) (lf 7010609522600271380530) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 954876383787122766) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1080963973643862070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 8560136005003482988558) (lf 5973385241) (lf 5973385241)) (lf 991345)) (node (node (lf 1279072875734867988) (lf 1116976278525280280) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 35738356244511) (lf 954876377143345230) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315726437) (lf 846773497706807344) (lf 7315726437) (lf 7315726437)) (lf 3424565)) (node (node (lf 57728185999397) (lf 1080980466318344220) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026937276495052932) (lf 87970326577160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449960491) (lf 9002857874867945439268) (lf 7449960491) (lf 7449960491)) (lf 3342703))) (node (node (node (lf 110512261111943) (lf 13087014958) (lf 110512261111943) (lf 110512261111943)) (node (lf 4362477609) (lf 100060658843694) (lf 4362477609) (lf 4362477609)) (node (lf 131955422773448) (lf 936842190377320490) (lf 131955422773448) (lf 131955422773448)) (node (lf 136905641205973) (lf 1098982770468175928) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237015) (lf 756688302966538264) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 9150449853951027707962) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 6567779561946705330196) (lf 761883) (lf 761883)) (lf 3326211)) (node (node (lf 8191210140627843072142) (lf 819747494782369820) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228309023) (lf 14966587532) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 134151156957240) (lf 16443547813) (lf 16443547813)) (lf 3440961)) (node (node (lf 1044931881915957412) (lf 6863008537417445982238) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128107132035269) (lf 8560027915313891016712) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177963) (lf 7231970444888118886438) (lf 16175177963) (lf 16175177963)) (lf 89620398587928))))) (node (node (node (node (node (lf 90119) (lf 927848735823216664) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 9150404802561591132190) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 8560036922513145774088) (lf 128107132035209) (lf 128107132035209)) (node (lf 1957999) (lf 8560226090190170095654) (lf 1957999) (lf 1957999))) (node (node (lf 900812293645844612) (lf 878307492667850806) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16174686377) (lf 864793387331960878) (lf 16174686377) (lf 16174686377)) (node (lf 1990867) (lf 103363488743480) (lf 1990867) (lf 1990867)) (node (lf 8121147447) (lf 8560145037491505184828) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671562903) (lf 83569326391320) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136281) (lf 954865381221695546) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827037) (lf 6936723450620822208532) (lf 1827037) (lf 1827037)) (lf 3375377)) (node (node (lf 105563922088088) (lf 92365419511836) (lf 105563922088088) (lf 105563922088088)) (node (lf 105015911309471) (lf 1004407180038225934) (lf 105015911309471) (lf 105015911309471)) (node (lf 7449927719) (lf 1071960076145508412) (lf 7449927719) (lf 7449927719)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 109964249595932) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684976269) (lf 954849988058906654) (lf 12684976269) (lf 12684976269)) (node (lf 12249124504285802504266) (lf 855758700152291336) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584211053) (lf 8781451916583824146480) (lf 7584211053) (lf 7584211053))) (node (node (lf 9463480452) (lf 954870335869190202) (lf 9463480452) (lf 9463480452)) (node (lf 3825623077) (lf 6443073582) (lf 3825623077) (lf 3825623077)) (node (lf 974937) (lf 720657313769357326) (lf 974937) (lf 974937)) (node (lf 1121531563521933528) (lf 8781713136357328388164) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954929289) (lf 819738698689396760) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550665754) (lf 927847081589702720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321741) (lf 7010609506107596963860) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 1368103) (lf 100062001020956) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 122608298491966) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 108807751456828358694338600) (lf 6936741473815424745508) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3424597))) (node (node (node (lf 13221666949) (lf 107212987531294) (lf 13221666949) (lf 13221666949)) (node (lf 26941189349415) (lf 7084369471799921393704) (lf 26941189349415) (lf 26941189349415)) (node (lf 131405532684431) (lf 87970460827662) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161841) (lf 8781587024572645507120) (lf 7584161841) (lf 7584161841))) (node (node (lf 5436219401) (lf 1116999922857476160) (lf 5436219401) (lf 5436219401)) (node (lf 7852236837) (lf 7379562420672666271798) (lf 7852236837) (lf 7852236837)) (node (lf 1827015) (lf 801718802756026382) (lf 1827015) (lf 1827015)) (lf 16443613373)) (node (node (lf 10671579283) (lf 7379562404179991855128) (lf 10671579283) (lf 10671579283)) (node (lf 4362575931) (lf 1080973869248512072) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 765703206855852070) (lf 1925351) (lf 1925351)) (lf 3326247)) (node (node (lf 57727112241189) (lf 109957605818396) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 116011093688376) (lf 1613893) (lf 1613893)) (node (lf 132506789159081) (lf 936838887815708708) (lf 132506789159081) (lf 132506789159081)) (lf 3309923))) (node (node (node (lf 1677795335) (lf 100066497314862) (lf 1677795335) (lf 1677795335)) (node (lf 34637770711055) (lf 900812290893873192) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436448841) (lf 10738565176) (lf 5436448841) (lf 5436448841)) (node (lf 7852679219) (lf 8781505960878864318514) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 116561319559252) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505322675) (lf 8855392018564662329398) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 8781587005880947834894) (lf 5973286937) (lf 5973286937)) (lf 794689)) (node (node (lf 1288063580368977934) (lf 1116976278525444120) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 35738356146207) (lf 1117024657037197408) (lf 35738356146207) (lf 35738356146207)) (node (lf 7315693605) (lf 97867272749106) (lf 7315693605) (lf 7315693605)) (lf 3424567)) (node (node (lf 57728185999369) (lf 756691601904173086) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 720657313366704136) (lf 13490512007) (lf 13490512007)) (node (lf 16846282987) (lf 6936741474914936373286) (lf 16846282987) (lf 16846282987)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 1116999920173121560) (lf 1204357) (lf 1204357)) (node (lf 10994736874783047434250) (lf 8855274911780210950174) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8560262138234951729288) (lf 7674611221371986198536) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449731119) (lf 846770192461004842) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 100066497658934) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1080966172666970158) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 129751768203320) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 7674728343549600366652) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159251) (lf 6715326495137909162008) (lf 12282159251) (lf 12282159251)) (node (lf 3825541145) (lf 954865382027067450) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 7010555462912068419604) (lf 1810587) (lf 1810587)) (lf 3522833)) (node (node (lf 319523) (lf 102258474074140) (lf 319523) (lf 319523)) (node (lf 105565935550622) (lf 1004392886789505044) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638257863) (lf 1062977066146562152) (lf 15638257863) (lf 15638257863)) (lf 3408201))) (node (node (node (lf 4630585349) (lf 116559171977244) (lf 4630585349) (lf 4630585349)) (node (lf 15906250917) (lf 954849988864278558) (lf 15906250917) (lf 15906250917)) (node (lf 12322920481182758551622) (lf 7010609499510527197192) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856913489) (lf 936845484885475376) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5301854223) (lf 1116999922454822970) (lf 5301854223) (lf 5301854223)) (node (lf 4094058517) (lf 116554675683374) (lf 4094058517) (lf 4094058517)) (node (lf 679959) (lf 846764700405825550) (lf 679959) (lf 679959)) (node (lf 136905708339416) (lf 8781713156148537688168) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 720660063086346376) (lf 1080947480969199640) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399648939) (lf 1116998268757835840) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241755165) (lf 8781587009179482718228) (lf 6241755165) (lf 6241755165)) (lf 3473695)) (node (node (lf 88859811120682653817520134) (lf 954865381221548060) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115557105825) (lf 950362886474530852) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789404873) (lf 6936768495413189017636) (lf 132506789404873) (lf 132506789404873)) (lf 3539287))) (node (node (node (lf 2617319431) (lf 89620801650718) (lf 2617319431) (lf 2617319431)) (node (lf 34637904994343) (lf 9150404808059149271080) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 846754804666957838) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 8781713125362212110384) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1225023082331226120) (lf 1080973874818842696) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 11363716799950965997588) (lf 8855301946572114755638) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1630359) (lf 846754799298215950) (lf 1630359) (lf 1630359)) (lf 137455329837244)) (node (node (lf 12550627467) (lf 8855301930079440338968) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 954876376337989708) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 1044926383753330726) (lf 1990891) (lf 1990891)) (lf 3326251)) (node (node (lf 31338833174537) (lf 6443073564) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 950367286131720252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8855486620552901755048) (lf 1098968476816965668) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309929))) (node (node (node (lf 2751668233) (lf 105564055535662) (lf 2751668233) (lf 2751668233)) (node (lf 91277957943850287122169894) (lf 954855486422417448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223433) (lf 801730903021076516) (lf 6510223433) (lf 6510223433)) (node (lf 9224480056519836713138) (lf 936852081955274808) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 131954482479200) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220161190) (lf 9150666024534118629430) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368537) (lf 801728704534691860) (lf 14564368537) (lf 14564368537)) (lf 7584096321)) (node (node (lf 105014166282391) (lf 900806791724777500) (lf 105014166282391) (lf 105014166282391)) (node (lf 34638576148511) (lf 1004406080123928584) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443580645) (lf 1098976176351641650) (lf 16443580645) (lf 16443580645)) (lf 3359035)) (node (node (lf 97318121824393) (lf 756691605259616286) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 846764700003172360) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 801731996895559718) (lf 15772246187) (lf 15772246187)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 107213658325020) (lf 1204359) (lf 1204359)) (node (lf 1053944578863022218) (lf 7600923336363444011038) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302231115) (lf 7010555456314998652936) (lf 5302231115) (lf 5302231115)) (node (lf 1080995317913796814) (lf 7231970447087142141994) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11476770955) (lf 1080963973643788342) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 927847081589604398) (lf 102816619585683) (lf 102816619585683)) (node (lf 134705007206549) (lf 936852085981970492) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117028513516142774) (lf 8707800054874742849596) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1253401) (lf 711652310450946072) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 1116994970223116346) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728715) (lf 7010564470111323176980) (lf 1728715) (lf 1728715)) (lf 3473689)) (node (node (lf 1368227) (lf 113254932529180) (lf 1368227) (lf 1368227)) (node (lf 4362592317) (lf 950362885400789012) (lf 4362592317) (lf 4362592317)) (node (lf 16040911015) (lf 6272640672762163413028) (lf 16040911015) (lf 16040911015)) (lf 3440973))) (node (node (node (lf 9463472261) (lf 131954482479132) (lf 9463472261) (lf 9463472261)) (node (lf 15906349221) (lf 1116979577060327454) (lf 15906349221) (lf 15906349221)) (node (lf 114912858300615) (lf 8707709954294892953608) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856716849) (lf 7010609521500759752752) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 927828394254614662) (lf 927848738507571264) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852154901) (lf 136347495694382) (lf 7852154901) (lf 7852154901)) (node (lf 1777875) (lf 6567779558648170446862) (lf 1777875) (lf 1777875)) (lf 2056435)) (node (node (lf 972865490711134344) (lf 819738701508034584) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 138001260109995) (lf 954868680561950784) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401323098192) (lf 792723705108496420) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195173)) (node (node (lf 1035927981128999074) (lf 105558217064476) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115624206496) (lf 950362886608748582) (lf 106115624206496) (lf 106115624206496)) (node (lf 128108608430249) (lf 801730897383931940) (lf 128108608430249) (lf 128108608430249)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 878301994170105896) (lf 11208302727) (lf 11208302727)) (node (lf 61027123601455) (lf 7379562412976084877352) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434573) (lf 738671712144752660) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856689) (lf 1062947375842525234) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10134659219) (lf 116561319460940) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 8855337975369133785142) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 7010609502809062080526) (lf 6510288981) (lf 6510288981)) (lf 1007727)) (node (node (lf 10478164998020038606868) (lf 954846689524023320) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 131948912312396) (lf 1564735) (lf 1564735)) (node (lf 1597603) (lf 1071950180540858410) (lf 1597603) (lf 1597603)) (lf 3211569)) (node (node (lf 26940786647049) (lf 113256140750876) (lf 26940786647049) (lf 26940786647049)) (node (lf 954873085387358340) (lf 1071972722408276028) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925227) (lf 8560136017098110894116) (lf 1925227) (lf 1925227)) (lf 3244397))) (node (node (node (lf 79791760605869319544422404) (lf 113262784528430) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288719401) (lf 1116985074618466344) (lf 3288719401) (lf 3288719401)) (node (lf 131955422773448) (lf 846767998806491174) (lf 131955422773448) (lf 131955422773448)) (node (lf 16443662549) (lf 1098981670956531768) (lf 16443662549) (lf 16443662549))) (node (node (lf 954846693886673028) (lf 136352529055840) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 7822284280641524072506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117012018828214424) (lf 1044923084413141012) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3227907)) (node (node (lf 8191075032088930599054) (lf 1080950779503951900) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341791) (lf 116008409989140) (lf 4228341791) (lf 4228341791)) (node (lf 15906676933) (lf 114359947362360) (lf 15906676933) (lf 15906676933)) (lf 3350935)) (node (node (lf 128104447385737) (lf 900806791724908574) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 738665109437841416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13429734148749317144652) (lf 1044926379994841126) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 107214597963804) (lf 1335435) (lf 1335435)) (node (lf 15906250923) (lf 9150449838557864919070) (lf 15906250923) (lf 15906250923)) (node (lf 59928820162629) (lf 801715504221143048) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957436235982) (lf 8781496949281563050026) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 13624270987) (lf 878307492936286266) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 1116998268757737518) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406036) (lf 936856484028481604) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121032761) (lf 9003056046445689634876) (lf 8121032761) (lf 8121032761))) (node (node (lf 10330573028832560988180) (lf 7822176175558769311768) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 33539064487963) (lf 7822320312737077985344) (lf 33539064487963) (lf 33539064487963)) (node (lf 2056347) (lf 846758097833099284) (lf 2056347) (lf 2056347)) (lf 3391773)) (node (node (lf 10773348921001831055364) (lf 136347495284764) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738222010417) (lf 122606553661476) (lf 35738222010417) (lf 35738222010417)) (node (lf 1908841) (lf 7674593222366639472676) (lf 1908841) (lf 1908841)) (lf 3457359))) (node (node (node (lf 10000375941) (lf 878301993499017246) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280492531852) (lf 864783491727212584) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912858267791) (lf 7674728314962298044424) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194641) (lf 8707709976285125509168) (lf 7584194641) (lf 7584194641))) (node (node (lf 927828394254614662) (lf 107215269396544) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3825508373) (lf 7822257256844736544822) (lf 3825508373) (lf 3825508373)) (node (lf 1777815) (lf 7010510423617259749390) (lf 1777815) (lf 1777815)) (lf 16846250171)) (node (node (lf 1946378259) (lf 837753098675372056) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 1116998268757999680) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892581) (lf 855774099891798052) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 1384489) (lf 1080969471201902620) (lf 1384489) (lf 1384489)) (node (lf 614467) (lf 950362887279837232) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 8781451909986754379812) (lf 136904835899561) (lf 136904835899561)) (lf 3473761))) (node (node (node (lf 13355835527) (lf 92369916264488) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 864783493874843688) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465225) (lf 1062930885316018196) (lf 5436465225) (lf 5436465225)) (node (lf 1085498367919390896) (lf 7674692309255023198258) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12013756563) (lf 113262784675918) (lf 12013756563) (lf 12013756563)) (node (lf 93696104703966975552176150) (lf 7822347328837284118582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 8707709957593427836942) (lf 6510288969) (lf 6510288969)) (lf 991329)) (node (node (lf 1302559) (lf 954846690329395224) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 1117005965339394126) (lf 4362592315) (lf 4362592315)) (node (lf 7047258181) (lf 1044931881311469616) (lf 7047258181) (lf 7047258181)) (lf 3506485)) (node (node (lf 57727112224777) (lf 1117009263874179100) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 792710509358350344) (lf 5302198343) (lf 5302198343)) (node (lf 16040960235) (lf 8781505953182282924068) (lf 16040960235) (lf 16040960235)) (lf 3482023))) (node (node (node (lf 92919001325701) (lf 131954482479150) (lf 92919001325701) (lf 92919001325701)) (node (lf 7583703081) (lf 954863182198259758) (lf 7583703081) (lf 7583703081)) (node (lf 16107839688) (lf 846773496364630064) (lf 16107839688) (lf 16107839688)) (node (lf 16443547861) (lf 1098992666072973368) (lf 16443547861) (lf 16443547861))) (node (node (lf 2080579607) (lf 83565970948120) (lf 2080579607) (lf 2080579607)) (node (lf 8120639543) (lf 7600959380553625829434) (lf 8120639543) (lf 8120639543)) (node (lf 1007691) (lf 738671706507608084) (lf 1007691) (lf 1007691)) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 837761893560287260) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 116010423255090) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 882808891795603516) (lf 15369543845) (lf 15369543845)) (lf 3473729)) (node (node (lf 8560081976655523119240) (lf 7084369466302363254814) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455598217) (lf 6494001586253917896712) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941739) (lf 7674692302657953431590) (lf 1941739) (lf 1941739)) (lf 878304192119652376))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870333587488792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747488267) (lf 7084387480700872769566) (lf 32438747488267) (lf 32438747488267)) (node (lf 8560262142083443769540) (lf 6494019600652427411464) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211023) (lf 6936768498711723900970) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379454317793297612932) (lf 900827140072210486) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174817457) (lf 102259682132014) (lf 16174817457) (lf 16174817457)) (node (lf 1728659) (lf 107761535320120) (lf 1728659) (lf 1728659)) (node (lf 974951) (lf 8707718990081450033212) (lf 974951) (lf 974951))) (node (node (lf 10268893319) (lf 1080947480969052184) (lf 10268893319) (lf 10268893319)) (node (lf 4362543145) (lf 102261024456762) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 6567833605142233874452) (lf 1810643) (lf 1810643)) (lf 3408145)) (node (node (lf 12886220958) (lf 1080956277062172700) (lf 12886220958) (lf 12886220958)) (node (lf 105565935583414) (lf 1004417075643023374) (lf 105565935583414) (lf 105565935583414)) (node (lf 6912794663) (lf 1098981673909780540) (lf 6912794663) (lf 6912794663)) (lf 3293509))) (node (node (node (lf 1089541) (lf 10939367452) (lf 1089541) (lf 1089541)) (node (lf 15906201741) (lf 86867861667870) (lf 15906201741) (lf 15906201741)) (node (lf 12249124504285802504260) (lf 936823494652919816) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856946257) (lf 9002812845468741419056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1171471) (lf 102265520914490) (lf 1171471) (lf 1171471)) (node (lf 3825623061) (lf 131948912148526) (lf 3825623061) (lf 3825623061)) (node (lf 729111) (lf 6936642382528994508814) (lf 729111) (lf 729111)) (node (lf 136905708437736) (lf 8707908152260916215888) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88520954912905) (lf 837753097467314200) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 954868679756578880) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321693) (lf 8560136008302017871892) (lf 6510321693) (lf 6510321693)) (lf 3359007)) (node (node (lf 30239724216359) (lf 1080963973643681820) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691421873) (lf 134155385176180) (lf 106115691421873) (lf 106115691421873)) (node (lf 108807751488355205487591464) (lf 9002776810074652622884) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473749))) (node (node (node (lf 13221798021) (lf 927848736225869854) (lf 13221798021) (lf 13221798021)) (node (lf 34637904994347) (lf 7822239234749645635624) (lf 34637904994347) (lf 34637904994347)) (node (lf 8781650092566125297862) (lf 747675612864626702) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 9002947953457562779696) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 149536802717704) (lf 109964249628744) (lf 149536802717704) (lf 149536802717704)) (node (lf 7852236821) (lf 864791189114060854) (lf 7852236821) (lf 7852236821)) (node (lf 2023647) (lf 6936777490517815869454) (lf 2023647) (lf 2023647)) (lf 16443482301)) (node (node (lf 10671579275) (lf 864774696439644184) (lf 10671579275) (lf 10671579275)) (node (lf 35738222026781) (lf 954873078608461896) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 792724804620124198) (lf 1990887) (lf 1990887)) (lf 3162411)) (node (node (lf 31339370061863) (lf 1080973869248479260) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412161093) (lf 122608297689144) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835670185) (lf 1044925280483213348) (lf 136904835670185) (lf 136904835670185)) (lf 3178857))) (node (node (node (lf 4899020807) (lf 107214597963822) (lf 4899020807) (lf 4899020807)) (node (lf 61027123585063) (lf 8855337967672552390696) (lf 61027123585063) (lf 61027123585063)) (node (lf 62128917192781) (lf 103364831576124) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577896691) (lf 9003074055346641010738) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704458261) (lf 1080980471888609364) (lf 5704458261) (lf 5704458261)) (node (lf 105015642742935) (lf 9150539923744552026166) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 738678309751390228) (lf 8120901657) (lf 8120901657)) (lf 8121098337)) (node (node (lf 88521357615247) (lf 9150666008041444212760) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592303) (lf 1004392885984198664) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 846774597218435122) (lf 7852564549) (lf 7852564549)) (lf 3473719)) (node (node (lf 97318121824421) (lf 6862945487022662680606) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 666607515399782408) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 792724797640802342) (lf 16040943819) (lf 16040943819)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 89620801110044) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 9150422816960100646942) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262142083443769480) (lf 8781415865796572561416) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 110620845065368920025317422) (lf 1044928579018096682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2885804043) (lf 107214598307894) (lf 2885804043) (lf 2885804043)) (node (lf 3959873587) (lf 1116994970222805038) (lf 3959873587) (lf 3959873587)) (node (lf 102762089264516544363790356) (lf 134149814779960) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130743) (lf 8707746011679214305340) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671546503) (lf 7084261376612771282968) (lf 10671546503) (lf 10671546503)) (node (lf 8120639529) (lf 8855392020763685584954) (lf 8120639529) (lf 8120639529)) (node (lf 1827019) (lf 8781442893991406600212) (lf 1827019) (lf 1827019)) (lf 3375385)) (node (node (lf 352291) (lf 105557411610652) (lf 352291) (lf 352291)) (node (lf 105015844192414) (lf 950356288330924052) (lf 105015844192414) (lf 105015844192414)) (node (lf 15638257831) (lf 1071984265401319528) (lf 15638257831) (lf 15638257831)) (lf 3424585))) (node (node (node (lf 2483200005) (lf 116561319460892) (lf 2483200005) (lf 2483200005)) (node (lf 12685025421) (lf 8855392005370522796062) (lf 12685025421) (lf 12685025421)) (node (lf 12322785372643846045710) (lf 7231970428395444469768) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129856913457) (lf 1044931877552980016) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301985295) (lf 900825489529700416) (lf 5301985295) (lf 5301985295)) (node (lf 7852236851) (lf 1080980466318344238) (lf 7852236851) (lf 7852236851)) (node (lf 581655) (lf 855771899660582926) (lf 581655) (lf 581655)) (lf 136905574121688)) (node (node (lf 7969714099905612644488) (lf 1116976278525034520) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399648923) (lf 7822347334334842257472) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810645) (lf 8781695095570539806740) (lf 1810645) (lf 1810645)) (lf 3490079)) (node (node (lf 127005875314855) (lf 102261024309276) (lf 127005875314855) (lf 127005875314855)) (node (lf 869299194305052832) (lf 1004407181514620964) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 132506789404841) (lf 8560081973902582349860) (lf 132506789404841) (lf 132506789404841)) (lf 3359067))) (node (node (node (lf 2617368583) (lf 107212987695134) (lf 2617368583) (lf 2617368583)) (node (lf 26941189316623) (lf 7084387486198430908456) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 936826797214531598) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 846774590507515954) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 149538950479880) (lf 1117002671837872200) (lf 149538950479880) (lf 149538950479880)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 855761998687174670) (lf 2023575) (lf 2023575)) (lf 137454792966332)) (node (node (lf 837756402512576650) (lf 9150449835259330035736) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953559227) (lf 116554675683404) (lf 12953559227) (lf 12953559227)) (node (lf 1925315) (lf 1071947981517602854) (lf 1925315) (lf 1925315)) (lf 3359023)) (node (node (lf 57728185999399) (lf 131948912148508) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 1044951124644003900) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150634525732254580904) (lf 7010609514903689986084) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342697))) (node (node (node (lf 4899151881) (lf 107215269134382) (lf 4899151881) (lf 4899151881)) (node (lf 91277957943850287122137102) (lf 8855392010868080934952) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965257) (lf 90169349177380) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 1044938474622779448) (lf 2007157) (lf 2007157))) (node (node (lf 83572884127876) (lf 136347495694371) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107989974220161174) (lf 7379562422871689527354) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885001) (lf 87970862792724) (lf 16711885001) (lf 16711885001)) (lf 1729448235124916288)) (node (node (lf 105014166282383) (lf 927828389891653660) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341815) (lf 950373879711924232) (lf 4228341815) (lf 4228341815)) (node (lf 15638241477) (lf 103364830920760) (lf 15638241477) (lf 15638241477)) (lf 3391803)) (node (node (lf 128104984289447) (lf 9150341752166807830558) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120437257) (lf 6125057697579801018376) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 7010564480006927826982) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 10939121692) (lf 1335431) (lf 1335431)) (node (lf 11879669925) (lf 7822284265248361283614) (lf 11879669925) (lf 11879669925)) (node (lf 99740291179273090748661770) (lf 7674638242969750470664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436268774) (lf 7674692304856976687146) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 13624254603) (lf 1080971125167358006) (lf 13624254603) (lf 13624254603)) (node (lf 133603213631667) (lf 954868679756480558) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470204565) (lf 1044938477039059004) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 8781587031169715273788) (lf 2039929) (lf 2039929))) (node (node (lf 31337759285257) (lf 8855148807692109463576) (lf 31337759285257) (lf 31337759285257)) (node (lf 94300641436780481776779288) (lf 9150666026733141884986) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 2056403) (lf 7674647256766074994708) (lf 2056403) (lf 2056403)) (lf 3490073)) (node (node (lf 1400995) (lf 116553870065692) (lf 1400995) (lf 1400995)) (node (lf 35738356228145) (lf 1004406080929234964) (lf 35738356228145) (lf 35738356228145)) (node (lf 16577781927) (lf 6494001601647080685604) (lf 16577781927) (lf 16577781927)) (lf 3457357))) (node (node (node (lf 10000343173) (lf 136352529055772) (lf 10000343173) (lf 10000343173)) (node (lf 15906152589) (lf 9150666011339979096094) (lf 15906152589) (lf 15906152589)) (node (lf 131405666967755) (lf 8781496930589865377800) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584194665) (lf 7231970450385677025328) (lf 7584194665) (lf 7584194665))) (node (node (lf 113259295359110) (lf 954868685058244672) (lf 113259295359110) (lf 113259295359110)) (node (lf 4094107685) (lf 1117024657037197358) (lf 4094107685) (lf 4094107685)) (node (lf 1827033) (lf 6936714440123032567822) (lf 1827033) (lf 1827033)) (lf 2056427)) (node (node (lf 972865490711117960) (lf 8855256894083166552088) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7010609527555859234970) (lf 8855392024062220468288) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 801730904363253796) (lf 843877) (lf 843877)) (lf 3227941)) (node (node (lf 1035920284480454790) (lf 927847081589604380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115489988768) (lf 1004417077522071594) (lf 106115489988768) (lf 106115489988768)) (node (lf 136905372803301) (lf 6936777502612443775012) (lf 136905372803301) (lf 136905372803301)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 864783498371137576) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 864783492532666408) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465229) (lf 855765302456598548) (lf 5436465229) (lf 5436465229)) (node (lf 132506789224625) (lf 1071954575231483954) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10403094675) (lf 13087014988) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 954863182198439990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973385289) (lf 7231970431693979353102) (lf 5973385289) (lf 5973385289)) (lf 909375)) (node (node (lf 1279072875734867994) (lf 83569326784536) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 35738356244535) (lf 136347495694412) (lf 35738356244535) (lf 35738356244535)) (node (lf 8929278100447367282850) (lf 801737501433020464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244337)) (node (node (lf 57727649128485) (lf 1117005965339246620) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026930679425286276) (lf 1098994320172548156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449976939) (lf 8707709969688055742500) (lf 7449976939) (lf 7449976939)) (lf 3342701))) (node (node (node (lf 92919001325703) (lf 116561319460910) (lf 92919001325703) (lf 92919001325703)) (node (lf 4362477615) (lf 9150666016837537234984) (lf 4362477615) (lf 4362477615)) (node (lf 14027440328) (lf 1071947980175425574) (lf 14027440328) (lf 14027440328)) (node (lf 16712114405) (lf 1044939574134423608) (lf 16712114405) (lf 16712114405))) (node (node (lf 116558232961156) (lf 1117024662070427760) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362543159) (lf 864793389479493690) (lf 4362543159) (lf 4362543159)) (node (lf 761931) (lf 1062937482922655764) (lf 761931) (lf 761931)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 1116979577059786780) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638307647519) (lf 10738565203) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906676901) (lf 127554087092280) (lf 15906676901) (lf 15906676901)) (lf 3375425)) (node (node (lf 128104984289417) (lf 86867861422110) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035271) (lf 6936714436824497684488) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639371844329750604) (lf 1098969576328593446) (lf 1639371844329750604) (lf 1639371844329750604)) (lf 3244417)))) (node (node (node (node (lf 1597579) (lf 107214866432028) (lf 1597579) (lf 1597579)) (node (lf 12684976293) (lf 7822320294045380313118) (lf 12684976293) (lf 12684976293)) (node (lf 100344827939109294114947140) (lf 7674647250169005228040) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877774) (lf 801737494453698608) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11476885643) (lf 900822190994817082) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 954873077803057198) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002017000365523092) (lf 1062963870664851536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643491687329514818043960) (lf 8781713131959281877052) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573028832560988168) (lf 756688306724732952) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 67624059232307) (lf 900825485033406528) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956932425629850) (lf 855765297222058004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440925)) (node (node (lf 11342749829) (lf 837769590141796380) (lf 11342749829) (lf 11342749829)) (node (lf 4362575929) (lf 122607493185586) (lf 4362575929) (lf 4362575929)) (node (lf 66528037642281) (lf 8560036937906308562980) (lf 66528037642281) (lf 66528037642281)) (lf 3539279))) (node (node (node (lf 11074117765) (lf 864780749256523806) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877965000844) (lf 92365419561000) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131405666967695) (lf 8560226073697495678984) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194609) (lf 8781496952580097933360) (lf 7584194609) (lf 7584194609))) (node (node (lf 3288457225) (lf 1080969474624847936) (lf 3288457225) (lf 3288457225)) (node (lf 7852204069) (lf 837769592691966006) (lf 7852204069) (lf 7852204069)) (node (lf 1728711) (lf 8781397854696597929998) (lf 1728711) (lf 1728711)) (lf 16846332141)) (node (node (lf 1946378251) (lf 7822257240352062128152) (lf 1946378251) (lf 1946378251)) (node (lf 9224218816401005428890) (lf 9150666030031676768320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925349) (lf 936838893184614436) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 26940786663461) (lf 1116998268757737500) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 1044957720908464176) (lf 1614019) (lf 1614019)) (node (lf 128108474212521) (lf 9002812838871671652388) (lf 128108474212521) (lf 128108474212521)) (lf 3514795))) (node (node (node (lf 11208417415) (lf 107213658783784) (lf 11208417415) (lf 11208417415)) (node (lf 34637770743823) (lf 8855301938875533361192) (lf 34637770743823) (lf 34637770743823)) (node (lf 6510223439) (lf 1098959682335047700) (lf 6510223439) (lf 6510223439)) (node (lf 1085498367650955440) (lf 8560136024794692288562) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7748434236364146507923) (lf 1080977173353726030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 927841585239539766) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 8781496933888400261134) (lf 8120967257) (lf 8120967257)) (lf 991297)) (node (node (lf 1288046537603203086) (lf 8855392002071987912728) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 35738356211759) (lf 1080980466318442580) (lf 35738356211759) (lf 35738356211759)) (node (lf 7047258149) (lf 1062946279820984368) (lf 7047258149) (lf 7047258149)) (lf 3522869)) (node (node (lf 31339370061833) (lf 131948912312348) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217785703672605851654) (lf 846753704886894600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846266603) (lf 8560226089090658467876) (lf 16846266603) (lf 16846266603)) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 136352529055790) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583834161) (lf 100062001020974) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 97865930571826) (lf 696403) (lf 696403)) (node (lf 1117027414004498644) (lf 1099008059235991608) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 3691192343) (lf 864774695634042904) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558569) (lf 7822320309438543102010) (lf 35737953558569) (lf 35737953558569)) (node (lf 614427) (lf 6936714443421567451156) (lf 614427) (lf 614427)) (lf 3547567)) (node (node (lf 106113677910169) (lf 864783491727163420) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691405495) (lf 116012436521040) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892455) (lf 936852087324147772) (lf 1892455) (lf 1892455)) (lf 3506497)) (node (node (lf 1044928033423917192) (lf 7822239229252087496734) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 747672308692598792) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177957) (lf 8560136018197622521894) (lf 16175177957) (lf 16175177957)) (lf 864780748853870616))))) (node (node (node (node (node (lf 1106053) (lf 107212585041944) (lf 1106053) (lf 1106053)) (node (lf 58827831894059) (lf 7822257243650597011486) (lf 58827831894059) (lf 58827831894059)) (node (lf 7969930299079227113608) (lf 6936741458422261956616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7584210991) (lf 801734195918815274) (lf 7584210991) (lf 7584210991))) (node (node (lf 900812294652502150) (lf 107214598144054) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132504104607913) (lf 954865381221548078) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 114358605185080) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 8781505966376422457404) (lf 974903) (lf 974903))) (node (node (lf 12282175639) (lf 1116976278524887064) (lf 12282175639) (lf 12282175639)) (node (lf 4362543129) (lf 1080966172667117626) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 792714902036152340) (lf 1810635) (lf 1810635)) (lf 3440913)) (node (node (lf 12886220952) (lf 1116985074618007580) (lf 12886220952) (lf 12886220952)) (node (lf 864796144299327646) (lf 87970863013908) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16040927463) (lf 1044939577892864062) (lf 16040927463) (lf 16040927463)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 13086851100) (lf 1409359877) (lf 1409359877)) (node (lf 12685025445) (lf 1080950779504328734) (lf 12685025445) (lf 12685025445)) (node (lf 1695823) (lf 1044909887320424456) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 846773490995888176) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3154239495) (lf 107214866743354) (lf 3154239495) (lf 3154239495)) (node (lf 7852204083) (lf 136347495530542) (lf 7852204083) (lf 7852204083)) (node (lf 680007) (lf 747685508603494414) (lf 680007) (lf 680007)) (node (lf 136905708437720) (lf 8781695128555888640080) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 119307280490633) (lf 954846689523777560) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124557991190806554) (lf 105559559340096) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241820749) (lf 9002857866071852417044) (lf 6241820749) (lf 6241820749)) (lf 3408159)) (node (node (lf 88858040197222780681601030) (lf 1116992771199516700) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691421857) (lf 1004399484933111844) (lf 106115691421857) (lf 106115691421857)) (node (lf 108807751488355205353373736) (lf 6567833613938326896676) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490133))) (node (node (node (lf 7231862348606289805445) (lf 954852741804097566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941189349391) (lf 819747497601056808) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 765690011374141454) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7583965233) (lf 8707908134668730171440) (lf 7583965233) (lf 7583965233))) (node (node (lf 149538950201352) (lf 927851487487967304) (lf 149538950201352) (lf 149538950201352)) (node (lf 7852040213) (lf 7822284278442500816950) (lf 7852040213) (lf 7852040213)) (node (lf 1826967) (lf 8781451897892126474254) (lf 1826967) (lf 1826967)) (lf 137455329968348)) (node (node (lf 12550660251) (lf 7822284261949826400280) (lf 12550660251) (lf 12550660251)) (node (lf 4094124061) (lf 1080973869248675912) (lf 4094124061) (lf 4094124061)) (node (lf 1892547) (lf 91270202982438) (lf 1892547) (lf 1892547)) (lf 3195179)) (node (node (lf 26940786663433) (lf 1117002666804314140) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412128261) (lf 127558314950712) (lf 46734412128261) (lf 46734412128261)) (node (lf 9150666052579048063176) (lf 1062939679261130788) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211625))) (node (node (node (lf 1677795333) (lf 102265520603182) (lf 1677795333) (lf 1677795333)) (node (lf 61026049777679) (lf 92365419806760) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 104464343203902) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 855787287454646328) (lf 16443662515) (lf 16443662515))) (node (node (lf 5704491029) (lf 1117009268907638868) (lf 5704491029) (lf 5704491029)) (node (lf 135802505322663) (lf 1080963973644025910) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368585) (lf 747685509006147604) (lf 14564368585) (lf 14564368585)) (lf 8121098305)) (node (node (lf 105014166282395) (lf 756691601501437980) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 122604673761288) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 855781796473192498) (lf 6778560549) (lf 6778560549)) (lf 3506487)) (node (node (lf 92919941079177) (lf 7084306415907579953182) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503777927) (lf 7674512142180183867400) (lf 15503777927) (lf 15503777927)) (node (lf 16040943787) (lf 6936768496512700645414) (lf 16040943787) (lf 16040943787)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 107212987154460) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 7379562407478526738462) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443753096) (lf 792708304966385672) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507192090831) (lf 1098971775351849002) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9597722763) (lf 1080963973643681827) (lf 9597722763) (lf 9597722763)) (node (lf 3959840787) (lf 900825483422728238) (lf 3959840787) (lf 3959840787)) (node (lf 102762974726248130400632852) (lf 855787292689154108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 8781532987974186729532) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282224791) (lf 7379409281792660979736) (lf 12282224791) (lf 12282224791)) (node (lf 8120639513) (lf 9150539925943575281722) (lf 8120639513) (lf 8120639513)) (node (lf 2056415) (lf 801722101290909716) (lf 2056415) (lf 2056415)) (lf 3408153)) (node (node (lf 417827) (lf 109955994992668) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 116008409301012) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 1099005863165591656) (lf 16577847527) (lf 16577847527)) (lf 3342667))) (node (node (node (lf 4630683653) (lf 10939531292) (lf 4630683653) (lf 4630683653)) (node (lf 15906250893) (lf 9150539910550412492830) (lf 15906250893) (lf 15906250893)) (node (lf 12322920481182758551566) (lf 7674692286165279014920) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211025) (lf 1071953475719856176) (lf 7584211025) (lf 7584211025))) (node (node (lf 43433863667727) (lf 900827140743299136) (lf 43433863667727) (lf 43433863667727)) (node (lf 3422855189) (lf 1117009263874179118) (lf 3422855189) (lf 3422855189)) (node (lf 974871) (lf 936836692953399310) (lf 974871) (lf 974871)) (lf 2056315)) (node (node (lf 972865490711134356) (lf 7084369463003828371480) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911276715) (lf 927847082797678656) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 8781713109969049321492) (lf 1827023) (lf 1827023)) (lf 3522847)) (node (node (lf 127005875298439) (lf 1116994970222805020) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115624304816) (lf 1044957720103157796) (lf 106115624304816) (lf 106115624304816)) (node (lf 136904835915977) (lf 8781442902787499622436) (lf 136904835915977) (lf 136904835915977)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 1080971123556745246) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 837761896110571560) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523156041) (lf 1071934786035892238) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 855781789896474674) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1204243) (lf 113262784528460) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 7822320307239519846454) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002143725928598) (lf 1044913185855307790) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1126034063100707004)) (node (node (lf 1279055281468424212) (lf 7822320290746845429784) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1548475) (lf 1080980466318344268) (lf 1548475) (lf 1548475)) (node (lf 1925283) (lf 93469226237994) (lf 1925283) (lf 1925283)) (lf 3457327)) (node (node (lf 57727112241161) (lf 136347495530524) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 1062965523153518652) (lf 117111478853765) (lf 117111478853765)) (node (lf 9150666052579047833768) (lf 7231970443788607258660) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178861))) (node (node (node (lf 4899282953) (lf 109964249595950) (lf 4899282953) (lf 4899282953)) (node (lf 1450033) (lf 9150539916047970631720) (lf 1450033) (lf 1450033)) (node (lf 7584096337) (lf 846766899294863396) (lf 7584096337) (lf 7584096337)) (node (lf 8121131093) (lf 1062952873400696888) (lf 8121131093) (lf 8121131093))) (node (node (lf 954846693886673028) (lf 136350381572192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 864793388137316410) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564270233) (lf 846764700808478740) (lf 14564270233) (lf 14564270233)) (lf 3187075)) (node (node (lf 105014032031887) (lf 954849988058529820) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576082975) (lf 1004417075240370184) (lf 34638576082975) (lf 34638576082975)) (node (lf 15638241445) (lf 104464342564920) (lf 15638241445) (lf 15638241445)) (lf 3440955)) (node (node (lf 128104447402121) (lf 837756396002197534) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 6493992579054663139336) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 846767993437749286) (lf 1941613) (lf 1941613)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 13086605340) (lf 1597575) (lf 1597575)) (node (lf 12685025451) (lf 864777996316704798) (lf 12685025451) (lf 12685025451)) (node (lf 15772278987) (lf 8560081958509419560968) (lf 15772278987) (lf 15772278987)) (node (lf 1080995317913796814) (lf 8560136020396645777450) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403045515) (lf 1116999922186387510) (lf 10403045515) (lf 10403045515)) (node (lf 837769598262853778) (lf 105559559241774) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9003002018649834406084) (lf 1062952875548573756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131113) (lf 8707908141265799938108) (lf 8121131113) (lf 8121131113))) (node (node (lf 10330428896601853558792) (lf 6715371531134182948888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 900825483691229248) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 8560090972305744085012) (lf 1728667) (lf 1728667)) (lf 3522841)) (node (node (lf 1466531) (lf 6442827804) (lf 1466531) (lf 1466531)) (node (lf 4362592313) (lf 1062965520469164052) (lf 4362592313) (lf 4362592313)) (node (lf 15503777959) (lf 747687701855387684) (lf 15503777959) (lf 15503777959)) (lf 3359055))) (node (node (node (lf 11074084997) (lf 107212987285534) (lf 11074084997) (lf 11074084997)) (node (lf 846773498378748044) (lf 819747494782418984) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 114912858300559) (lf 7674701293364533772296) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 7674692308155511570480) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 113260302033034) (lf 954870336271843392) (lf 113260302033034) (lf 113260302033034)) (node (lf 4094107669) (lf 7084387493895012302902) (lf 4094107669) (lf 4094107669)) (node (lf 1777863) (lf 747675607227482126) (lf 1777863) (lf 1777863)) (lf 2056379)) (node (node (lf 1269787) (lf 9150404799263056248856) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 9150539929242110165056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 90170691354660) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 8486322021408760414342) (lf 954868679756480540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 565315) (lf 116010288349232) (lf 565315) (lf 565315)) (node (lf 132506789388489) (lf 7010564478907416199204) (lf 132506789388489) (lf 132506789388489)) (lf 3408225))) (node (node (node (lf 10134610055) (lf 878307491728326696) (lf 10134610055) (lf 10134610055)) (node (lf 34637770743847) (lf 7600923341861002149928) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412361) (lf 936830095749414932) (lf 53331750412361) (lf 53331750412361)) (node (lf 1085498367919587536) (lf 1098976173398360114) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013707411) (lf 136352529055820) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 100062001201206) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 7674692289463813898254) (lf 8120901717) (lf 8120901717)) (lf 1720442135784570942)) (node (node (lf 10478164998020038606868) (lf 1080947480969445400) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738356244527) (lf 1117024657037197388) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 96767761121328) (lf 1876069) (lf 1876069)) (lf 3375413)) (node (node (lf 31338833158153) (lf 116554675683356) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 1071979320820219984) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 8781496945983028166692) (lf 7315742763) (lf 7315742763)) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 10939531310) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583703087) (lf 864791188308672558) (lf 7583703087) (lf 7583703087)) (node (lf 16107839694) (lf 846770197829746730) (lf 16107839694) (lf 16107839694)) (node (lf 16712114389) (lf 1071961172301299768) (lf 16712114389) (lf 16712114389))) (node (node (lf 116558434312324) (lf 711652306021744664) (lf 116558434312324) (lf 116558434312324)) (node (lf 3825655849) (lf 8855301948771138011194) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 1098966279941685268) (lf 1007709) (lf 1007709)) (lf 3293443)) (node (node (lf 8191210140627843104910) (lf 92362064068636) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309039) (lf 14161281164) (lf 4228309039) (lf 4228309039)) (node (lf 16443547845) (lf 129753110380600) (lf 16443547845) (lf 16443547845)) (lf 3408193)) (node (node (lf 792726454291169416) (lf 1080950779504082974) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128106595147913) (lf 7674584199774221926408) (lf 128106595147913) (lf 128106595147913)) (node (lf 1639371844329701452) (lf 7010609516003201613862) (lf 1639371844329701452) (lf 1639371844329701452)) (lf 107212584484888)))) (node (node (node (node (lf 1335443) (lf 105564055535644) (lf 1335443) (lf 1335443)) (node (lf 11476967565) (lf 900806793335734302) (lf 11476967565) (lf 11476967565)) (node (lf 12249052440094493458500) (lf 9002812823478508863496) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1974385) (lf 6936777509209513541680) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 107214866579514) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 109957605818414) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729171) (lf 1071971069919608912) (lf 729171) (lf 729171)) (node (lf 136905775554793) (lf 9003074060844199149628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330573028832560971784) (lf 8855193843688383250456) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94902964506261946789871642) (lf 8855337980866691924032) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810525) (lf 936830091722686484) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 15369314469) (lf 864791188308672540) (lf 15369314469) (lf 15369314469)) (node (lf 4362575921) (lf 14161281080) (lf 4362575921) (lf 4362575921)) (node (lf 108807751488355205487820840) (lf 6567806592340562624548) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375445))) (node (node (node (lf 13221601413) (lf 878307491057238046) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877562298508) (lf 1080956277062221864) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 113813078204559) (lf 8707800026287440527368) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722499121) (lf 8560226095687728234544) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435940873) (lf 1080971125838446656) (lf 5435940873) (lf 5435940873)) (node (lf 7852204053) (lf 8855274924974350483510) (lf 7852204053) (lf 7852204053)) (node (lf 2023635) (lf 6936741461720796839950) (lf 2023635) (lf 2023635)) (lf 16846332093)) (node (node (lf 3959660571) (lf 837753100017549336) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 954873077803089992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 1044925284241702948) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 31338833174565) (lf 927851479636181020) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 1071972721602969648) (lf 1630403) (lf 1630403)) (node (lf 136905372803273) (lf 846766893926121508) (lf 136905372803273) (lf 136905372803273)) (lf 3539297))) (node (node (node (lf 13356032135) (lf 1080956280485314600) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585067) (lf 9150449844055423057960) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750395977) (lf 96767761809456) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085497268139327664) (lf 8781496953679609561138) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1220629) (lf 1117005970372755534) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 8855364996966898057270) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 8781505941087655018510) (lf 6510288921) (lf 6510288921)) (lf 925793)) (node (node (lf 1288063580369010710) (lf 9150539907251877609496) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 35738356211743) (lf 1117009263874277460) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852630117) (lf 1071953479075741744) (lf 7852630117) (lf 7852630117)) (lf 3359031)) (node (node (lf 57728186064937) (lf 136347495694364) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893181639) (lf 936825697434468360) (lf 13893181639) (lf 13893181639)) (node (lf 15906726091) (lf 9002947946860493013028) (lf 15906726091) (lf 15906726091)) (lf 3408249))) (node (node (node (lf 756688309476966532) (lf 878304194132918326) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11216124835161333678120) (lf 1080963973643681838) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1745107) (lf 1044932979480920114) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 7231979464182001549372) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 900803493189877784) (lf 3691241495) (lf 3691241495)) (node (lf 35737953558553) (lf 900822186498523194) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007643) (lf 7010501419716539875348) (lf 1007643) (lf 1007643)) (lf 3178761)) (node (node (lf 105563922088088) (lf 900812289282998300) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115691405471) (lf 134154579705972) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449944167) (lf 1044938478381236284) (lf 7449944167) (lf 7449944167)) (lf 3522881)) (node (node (lf 1044931881915957384) (lf 819742000042917918) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107668971721) (lf 6936723444023752441864) (lf 128107668971721) (lf 128107668971721)) (node (lf 1974509) (lf 8707709970787567370278) (lf 1974509) (lf 1974509)) (lf 878307490654584856))))))
set_option maxRecDepth 524288 in
private def p28220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126a7b6c47f092d3dae09f834502a53da60a98f6798761c3a7b2c13901f630940af40899d96046a043c087000e02227b1c46718153d860738f269ebf038c793c47d1e4d3d76146872d026a1ef43b84f5b89e204ba7acc2f905b13d5e3f687b49eab14c41c0810f02e93d4e2788f0c9e83136423e8f408efb1ef43be4f518d1a3d3e27685bf0d551fae3f687ea9e9b16fc32f4f4b8fc21c740a84f49823a0adc08c4f478706043c76147a187be10323c5c7a10fd21e2a78ec4f11e393d1607381528f471f843d14f438fd21fba7a0c48f02363cf63d087e90e1d3cee3d087e90e4d3c9e24787a30fc21c740a94f1d82fa040c0974f0d820e04ba783c6710cea1552772c7bd0e593106769815298771fa438d4c3782723adc612c153183b1c943f68718982b13a43534c0b89be14ca5fbc14502e9066e018819a97cf165c2ca84ce8a9f179c30a429d8a96153c06d829c8fcb153c2a1805303691c563de87148e8b08247728c1c8e6b15a42e446fb8ad61722198c7350fba1f4c2f8420984123cf2195c6fb0e650826612833117ee08241958c0a848b163478642099e4e3d0461b8f3b182a091418b8f3b182a0cc45fb8c2503a2062415d82bd17ce310478e8c3b03361cc43f2874504123c1a61dc33118762fda7a0c3291e4d3c7e0cb8f1e9e7f13b42674f2989e204c261dc5670d5a30ea195c32b1e513cf6612833117ee0aec15e8be70bba310279dcf27045a2f7a2eec1970bb93c460cb8f1104253ce62ed823e9e6f1764130808d04153cd62c681ed0e793cce06b8297832e0a5a798c5870c293cbe046825904153cb60cb829c9e5713b42e286a89e530ad46174f27985e0cc45fb82b518493c9600380b08f0b1ecc3c24f2386661cc278cc6211e313c860cb85430a9606e4009829e9e3f004400c81b90a8a0a7a78ec33117ee0094018802d18762f9c24a80d701e93c662ea85f09e2f139c2674f138086125407a4ee586622fdc1518c248d5b010c77246a58d4a12e43564f0f8eaa1f263ee87c88297052c0a480229e1b01640dc47498e921bd461c4f0b84a609fa77fc14906711bc6378800482e305c405847178c5a167a37ec5e90a391b4637e87168d931b2428486d09def017c2674c3f8b0e172a5b6c5870b910f661de83d88fab17c413f86fb0fa11cf602c81b48df71f9c3a946ef802603d22eec0d71df10cc67868c1d06623c2a2e8c54b0c290e5637d87d486630cc406b86ee86630cc41ca831703223c5a199c7e50e790cc60c8818d031e302c60e85d1184a067c10e8c2f056e0ae45f38c4101ae3be4333820f04220cbc199833116d917460c68c0b1e3217746204395872a06442e88575034208cc0208c2f0ddf3c4c5f345d1872a064477b83951e3231042ee8c0b187e157c77f8c15032214fc2b78c3d0c722f7c1188c2f055a0b1460e8be71d923ac43e785d10dde1d14787457b832201142bd81a08bbb08742ee4f19832215e477bcef703411d063e785f28deb1bd43a04395872a3074786cc2505423c2a5b7c3bf00b6110c2c883e88bbb2dbc61742098bae08221cacc251e3a3c345f38191072a3ac43338c4105720d3c6174395872a08d45ef439b8bba177c28e43959e32302c77f85d11e1e1d1437787511e3a06ec60a8c3f073630bc1948c37072a3c7a1cdcc3f03763bfc60a839b1e3f18f413f45d19816174460a4f1d9e1a2f9c06b81911df2310461282b91e1517462e8824505be30da78ccf0d17ce035c0c8821d185e3c6478bcef91e2d3c6610e8c2f033e0cbc1998331041e084478c86671e2d3c6e13f873d0fca1d4278ccc2f16da3c5e6208b6f857230925b6c1911d62035c0208b6d16de3c5c1e0851d092603d278bc555004606bc2aa80230d2204441784f1587ce008a789c2b718493c4600c820f05393c367868c249e1f08245ef85d7046a30fa786c2b71e1730bc1188bde9e131cfc3a3c7e70e8d3c1e3618c3e9e0b0ef4022857b07a93c0e1de80450af60f62780c7e50e893bfe1148bde9dfb13bc2064efb8a5a126a77cc66705393bde01e8bde9deb1f4c779c7dd0e693bc606b866706560a7261cc18d009a09640d44c198e06304e3f68724817315cc36340b7816e004405c4c0d8cce19f2604c04b0b0206a2602cc051812304c12f8c18981309241228c38980b3014606825318113bbe04f851c9ddb12d4259809701361472600c0990bc2084a2e8cc01182a090c60545cf8ba214ec2e74eeb839206f45fc4d93831606240c68d928c2f179c30b4ee9867a3b9e35d86b90aa93b1e763817b081f05140114409881e12dc2044ee5877a12542bb83d89dc717942f1851c9dc3105c28e85e308953b7e27781309dbb13bc0994edb8f6e169e3f487a08b4b169c29a85a49db314a424681511daf1e8c3f0871c9dab14940a885331da71c6c3f487b69da3104c20f4ecf8d6e1b3a766cbfb181e073460b461b8bce084a30cc61b0a861862765c7250fda1c3219bc4f1026504d609f8347064504ae09a84bb02550cd619b851b06693b262eb85f09d8f04240a1817a8b8f15ac2e34eb782723ada762c5fb0c021552761c14702e93b0617a83551d7f0a3416c4ebd899212e475dc07d08153ae6146834305913ade1af8eb4926f24dc18382f9159924de4a682f5126d3ad607f815e9d67024404a851c9d63035c14d4eaf8312066a756c03b0145) (ReplayFast.packedGroup 6 0x41a62778f4f20cf133409950658f361eea831c1030265125e24b848ea0c3125c7ef505f8f6e14ca82ec4ad0859416e1b581411d69416627e815ca0af0f7c23b505580a607e2829c6b70d99414603080c4a09f0dcc7f9504d807e0f52825c471205141262e086a4a08f17142dd83d4a08b01440405043802603b2820c79b0e5540fe0728f40a07b3fbc28e503b9db2102a81cc0a5018d40de2958c3b0f12054427e841ea06b3cf408b50338aaa40c620b860f088940be3ca87c6a05b051c0bd502b803203b2814c3df088d409e7df90259fde1b2a811c0fd05f204723eec03907a5044608887dca04303ec09c815ca03f1ed4609815c88571fc4215441d878a3f7c20e901d8f221e923c5c527078a1e2c7ef501b8212008a801c173028e0e127e5c57707a93e2e209842c9ec3042406e4f5f8b2606e2604c5ef0d910c7618e87728def14ac0718f93078a302229cc6f70a713cbe2b683d49e33104c2154eeb83d20bba770c52518153b6626486aa9d8f010c1ea4eb98cee1a92604cf3d1fbd1fb627685c50816132435447e987be10123f3c0350072126202ac055099d1f862b885730d46132420247dd8216008a3edc5a91f151f662948f608faf14a47af47d18a623b1a3e6c47d1db11f0e3438fca8f8314bc77047bd85ea3ae23d9c2c52005066e2b3819a8f63156478c47af83163cba3c0c1c71dd5082e0e78c08834f062c0d341a9831606a20c6c18d041508360c6820c87930edc1e443cb876e0f2a247c47d091d122e23e848a892311f4248475d8f021d72280c7bd0a011c863de87208de71f74379478f8fce1e3a378c7e70de11cce3f387328f2b1f9c3e847918fb61e52384c7db0e111d663f087588df31fa437c47898fd21e423b9c7ed0f111dae3f6876a8e9b1fb43a644158ee610521eec77307b91eb63b987d88f571dcc3e647878ee61e1a380c7b30e011da63eb87688a731f0c29c478f8f8214e2280c7b10a011e263d685008df31ebc28044b18f5612c220ac78f08290f763c483dc800b1be400246f38de6001280cc5810357062c0d55017820605d21e6c52d07993fae2788fea97ef14c45fb42458326091279bc18d1e6d1cf60c9873c980306546004c0d8af2303277cc1971df1186e0ca861a834306440d043d1877a0f421ebc3bd07ad19ae241866a81bb121406e41b7832606da0dcc193037106d60c981b48367064c0d941b1832606c224ec47f0939126623f849887a70ef41e943d5877a0f52223c52f088d0fa61df83e88427065410944498a5e1122222c52f0889112e297844a853f065c14f429b832e0a6a14cc19705313ac60cb8eb0a02b041c19b41798a6205e20b9c53102e505d6298817482ef14c40bb4fb187063ec279ac1931e69404e35386a51f7e1a247c5417b8a6205ea808c3e1099d403e27e842ca01b137c08e8f7d18153dce07d8f72a01713b42df86a2a01300cc03f50078a8a17221e6c47f0cf60f32802c52f07be133a801c2bf058e36fa800cf9d0e4d3ffe1fb84ce9ffb0e0c08782ec9ff70d4c19c4ff98cda1a927fbc56f0b951e2e3c583f29f473e8c34e4ff59ed2045a7f9c0fb02bd3fc629480e31ed53fbe35a86b30aa91e363f0878c891b11f40718f6b1dae123238dc07106221c6a3bec5551e0e1a24351472d8e5a1df41d14fed9ed63f6c1d147238f021c8a38dc52901c6045c7b38f6a85fb1fa438d8fae84e30bf41384f438e3a3dec08b476d9e861db27aec13f1eba3f3a7f5c68d0d553fa6358836d1f213f9e7c287b70fd21c6c1a381549fcb1fa438d81509fc709cc0d28d449fc303240ee80c69fbf11f42464fdd81c214a47b24fdb98761dda7e1cfc3085e047c3814fd98a56054277dc4e91df53c9e2948f269faf13c43534fd58d56162c26746f7800a1ecc37b4fd38ad215527e8c0fb0235126e23f852d09353f3e1bc8eb49f9b30ec38247a78a5605623cbc7bd0f4d1c2e3c0870a8e0f045c7bd8706823f1fb43cb4117823e129408b4fcb86ee3ed27e4c4ff09ee054a77dc47f1df53f1e22e852508263f0c38187090fda1f6c3cb87bb085a12842994fc588fa135c073866f0a52123a7e1c455019109c6138835d07453f0625d84cd0d4d3efe34585a90d45125e76d8532879b0f3424b4fbd830e3d1a7ddc0e11e813ee63648fb70d4d3bee33b8efa9f2713647c94ecd9bd2078c7664fb78bfa17e47bc4fb5834a0b723a7c7db0e9d3ece07181529e973d9c08d47119e961c427d8c531021e051c0bd4faf827e0d1c07081529f5b19cc2aa42eb81ce14a43378f2685d30ba426682ea9f5703ec7a04fa9820e13ac0974fa78a12142c19c4f478a623d1a7d2c43d016d3e8e2d387de9f43050416c8f9f86461d863b08f9d8fd21db27cdc47d078a122a3afc7ed0ebd3e661468e4e893713ac24d4f97855234da3bfc7810efd1fc63f8879b8fb61e6a7cac4c908153e4e071811a9d7f1a0c17d8ebe9f230a3409a4f8f857e04627c6c68d0d4d3e2e2da8f870aa93dde1a68f768e4b1c943f6871902a13e2603681189f0f17e435a86c69d8714c47614f8589b611ac2994ec386fe3b0a397c7810e5d3e0e6b68d85057a34e27c0c51b0d953dfe16c87638fc21d8a7bec7b91ef71f843884f798d161a242aa4f778d6e1b2a7bac2ad0fda1d7c16c4f579eae1c927b9c4df02820226044815e9ee3098471e4f6f88fe)) (q (ReplayFast.packedGroup 6 0x6d28efc0530361477602991db8b1a06d28ecc5870369475e28785031ee92e8e36d8982863b47445d1431b86360c728eac4db1635474e29889f986ce0d841ad89f8a3a314c40c251cf836a005c2aa51cd835e0bba8e5c6e3130547261bc836d1409471e2988a8306e627c28e2c5310711470e02591b8a383164c0da41ab809606aa8dfc52f0a6202da8dec52f0c3146ee02682672371278e51c837313c546e62c181a8a36f179c2c9861ca36b026430d51b3827214940a851b18f6a42de26990b6a35f1b8c4f551ad94b6295c2288a54a3571eac3a151a98b261cf28d3c52f0a62026402c80ba85af0b5c5e38bb903aa2ea25dec4f10d552e9e15b82bb1bb10b5e16b8bbd03b22e9a16bc1d103be2eba16ac2d7095e0b52042c4ed09e202128d2c0291d5d468e02f8059088d468677a85f2a33f0fec78245358a6a14dc2f9519da33a343c1608db2a33b0aac1548cfaa3370be487851998cce0a6a8cbc0332291465606c82e10535464e23d8444a32313a429686771ed9463e30883e508894636301844aa14f1154853518b891e3b5c7ec409781aa025c0115189894212b42998f5702bd461e10980930481364601c856d07fa0f526c6cd911abe18e46c65185834a0ddc6f84bf9a30a37146ce81cb17f146168c281bf03ae300a8c2cc27038237ca8c1c88d100e20c47dd88e2a2c714b41ec4bfb8ae615dc36443f388be0fca5f7cbef03aa07240f08bec97df2fbc0ed81c317f52fbe8b18bee9e4b3c940514c7f8016028a62ccc7f1d6231628c0c98514e229b4534846701ce125a8bfc035010945f6296867ca2f7028c11f5179838607246d547358c921cd28bbc165012e02c28bac12500fd45ce47588c908b2236a24bc4d3092d45c634d8c82a2df1c2c3df516d82fa05d286fc4d321bd45ae1a387d8a2cb19bc8b25169a1a2172205cc52d0cf602e47b65167861e13940708fd10e1e30ec0a751659f8a039c3d4875d0595458e0e78d94a2c326bc14689a6a2bf35bc1518d3aa2bb03f488dc4df2235456e00c80f4a2b345648ad8dbd057e33e28adc2bd057634628acce571a1e0b1c6d94c81857a3202175c4d705d53e8e3378fa2a0f300ec07a41598b2641e20a7c14f09f205628abc5890d2545568aa86db114d455636d888d21e220c28a9c46708de255a8a8c52d0bfa19ec363514f885e453627a8532a1db170c876514b807e452604780a2a28f024c05151458cbe10f432c51438082011424c42db8316063c16d4fe58e4e14ac7f2514189ca046a89ccf6d22723dba89fcec50d9944f60a38180a2773dbc7b680d72273010c07651378a12142c19d513589ce1032899c24d1a99103e1bb840e885700ec01f8498881f182c1ed841308561b5a0bbd12502f205dc086840ea263023c05a512f8f561cea1f9c3c507b614841f9512d86fe051c19c512b8976132c20551298a9619f2893c2ab05b1443e893910f055e0aac69c512799d635941608d34a00340041915125828604240ba5123855a0b62851d0a307913d860a18f60a2431494392511f849e1b5a4b2c6df12c93026269852908ce14cc76a87b709fa1e242d384231812123a88ec6db1615446e07085251e973d2c7d75119887a11da88bc03301454266209842ea0371b644b04f758bfe1b323c9cf750e191e36086901a87e73b4484c87930f1a1a5c1f94fa389ae3e8c2474fbb8a5203f47dd511582723fca889c5ff0d9144467728766a21f33bc1548ce4a21b123c3adc75b0591442e2ff8240a2131b6c5444fab8a423eaa7b9c3731ee5441626e9104a20f17fc11c408981f6022220ec52708261e2c31a841ca20b135c272895a87ff0ffc1fa84cea207162c2c484cea203148424750ff92be137c5af50fda1a23fba87dc6d915cd43462b590d09d7f03f475f50f981fa046a87bc3c51fbd43d61bc837b14f543ce10885548f2f1d743f1475b8f2e1d6a878c0fd0ec30a341b686871fd21d8416c47d584921f52877c27f0e8e1d4a876c3df08e21032875c4dd1da943a61a690d2a1cf038486346af8d5e16b4872c6d721c7180c32c50e182a61c843b850df9eae42da07bc06b022d03c607b800b01e143762338ed4a1b713b42df8404a1b316340dc50d78ee61c62604c66d18113cee0af8f3b091d1e1e3c38004a1ab026401150d386fa0eba868c5690d91433e2e2847aa19b170c32f50cb82323d2408e82a50645432607290c785f2046a862c2d921871d7c38650c180a6402285fc03907b142f61e0851ca1770a1c1d750b9815e0572857c37b215d42de2908532a16b304c3da8f84a16709bc06650b186ea42be05481628b7b0dbc0b045b38b6616f42aa50ad8ae2176c2aa50598156416421750ab8b8a1aaa854c4fd0845429e05580c6a14b02ac0ae504f8282413a851c7870e7542867b78f6d0d8e03ac84fc57307a91a0e34182fb0d39427609c8fcea13704e40af43e987d2133a84cc5271da24074245505da0ba057284bc57707a132be0558caea12b17f41ea509381be04c2848c1070265423e1ef8444a11b04e40a9508b80ea0414794508988261dca843c03f07a54216278907d210713340975081807e15dc1eb507f8156058283ec4f120f71704355507980b206e283bcf570a6519ae14a866aa0eb0f1464d5073896e132c09850718b761552837c5330f6e169c7e2506d82060612835c4670a65) (ReplayFast.packedGroup 6 0x49be38180ca9833306406446cf86c60d7c53e45fd8cf617f4367526d86e60d9c57a526b807a48da934ce730582372a8ced19d1b7e39341578d1aa4cf2f9c0db46938a8e154434989d2a4cb07dc1228200a283151c1df854d07824502931c08f24c30144058525f85e20ba43478f2c923701bc48d525d85020ed292dc3fb07f23c0c10043d387a60f4478280390ada080292cc0410341495e20185cea4ab023c058525381ae3cb2928c6910d1e3b122e3c1b1036601745f345b387f61f9c1ea409f813e084a27ac191032a08da212c2010b66171a210c42109ea1092927c3ff08f5493620b851ca497389c1558e1c897712e425d82ee8b8f08040fb858d0b8d3cbe1fc8f2ea26f086c89b5249815209dc0645247886e1472922c57503410f8e14283b480f30f8c03c840aa487014403f51f985d20bc40858f2c85c715dc8fc42e185c60b84267524184ee29f291fc4b50a3948f61e28e12a477182c0569098a473083c19d52378af2068291ac37306f62a22919c52f07be39f282ad055040148c614283aea0ab4154040503980c240e2917c891112a008a82bc40b20ae1022916c05301051126224844b07be11ea915c06d14c944a629e9128a45302a40b05227800e00240585225882602ac0ae90410859274e1df8481099d26fe4e98451137d274e227845f13a547b608080dca10712e484151cf832e064c17751c79e5a0bba8bace351c6e106c71d4e7f9d0a39fc20d8e80a2db01440198082a1ff11f429386f8907720ac41680229037206c40c8022907320e441d8022825b041403b812ca1ef149c87b50e78326473a860c52b02a942c607e90e6a0d301f4834478b89aa1e2a3f0c5690fc142368f691c6a0c300d48ba44978a42125a5d3c2bf174d3c5e88290fe882b03fc85843dd8a4a42321ddc3bb08290ee61dc83dc864315dc1904ef183d6430239ac5870e69066e081916c831306240cd4ec3832e3bc2753c4d30a42418274fc1031d3d0f3627383cc9d3f05f47614e7d88fe3c5a6f0c14702e521961b5836f10c9371e6f08e7d05720b0c6e34e7d9cde3a7c15e8dd49bc339f46f082b51d3d048609084ce9d4b3a9471f86271d4d488e8ac8d21054634028a0c61508952fbe28d86cc89e713cc267478197de45043c08d9d03a6300a910c3bd077e13bc205521fa2563b7290ec06b2019486614383b4a417461c11c4ebb89de0ef41df85c31d752e562948b94a0ff0dcc83f4e139c6a33541238e12918b113486d88c508a2117c46348c5919e115c46251838dc6482a8a0cbef182e36b40e08de8a1b70ef41df90da8faf1b7c3eb50df89e212041df868d020e133a79dc1031eb539561a3813f02a536ee7708ed31f5d343e07280e1105930de86f815e972b039c09c8f3a8faf15543eb8e5497230d2461b47d78aaa36ec36c88f300422e444038b95114e3cb43eb888d051a0be46878e77877a4642687c807001e008447180f301ca343a3ebc5551b7600845ca8f2d114e1b644798b910d1a201c1de800f0042464447180f309b220c41a3813f1cee1f5c1d3866d05da12ec3534e7781ca0d1c09f8d111a360a9c90a4b958aaa1b644798dbb17220ef48c88b950d1a43a41be82810302473c08782f09cbf44f428e4b95900e238c07284d90042223414d80fd05f2046c3868c13111a0d344189183213a19b44268f7706fe3e9a5c8c3bd001e120401083bf02fa20c442681391cee229c8c888e301ea039c5c8888d213a1c9c61d8e5e97230d34278868d21d2041c90d84cf17172e2c5ca82b5172139de0be884d106204e427883bd001e120401083bf062e0d1c796919111c603d4073852902a61c64609905b111a1a3408384cf05da0e9c5ca4e6389da42aa72fcfd911a936ee2aa8dbb1cab1b8445d4c3781ce14a461b4ddb86523cb26e4c22b0d9136ee90b85550db223cc0078021243639544538f2d1b760e946ed8dc91cc622341468e5e9cc70f041df82e90d1a0bb425d86ab0c0a3cd48a04ddb8c3e18526e4c8a71b920dc443c4dc99cee376c1518e629b770084796800f2436187c43c86150c0e36ec90c8dc9055239c290cc2a30542375a72fc2cd002e0a0442e81b710f20bdc0d28dea9cab0d341d8861f0042005c1be88790c2a06e4446829b0c0e48646ddcdbb1caa0ad472f521b8502068290cc61f10f21854303921905420aa46e452199ce20b3c700521786a20ed28a0c44b11b51fa645883c5116d0c4e189914087af11c43f44321892a0f5a18fc32109fe0c7a838c5b120e1485626c87d6a42700fc908c57307b1483e59384631639483645d920b8db6230a904cb33240f1b6c59b520595ea480e36d8af8a40347fc55986d9156147fe36d86df156947f628786cc8417065c0ca833c8317062c10551fba25e167a8fcc03f07b12f1e3718962863b0e3c18e4ba98b1a06ca5b3c6e314e513860a08ff287e713841f94b6596ca2ea45b381db178d47de28786caa3eb26841b689aaa3e7100c61f51f18806020a8e9c9b90db626f25c0c0ab1701472629891d32392474c29889fb06e62ada8f7c5d7031947b62988b7106f60dc450251eb93ba47a636d89e0a3cf2a5c36d8a9aa3cb164c0d94baf80b206c25b8c36516e12aa6297853113ee02ac5544a9381562a4a5b8c53106b60d9c4f74b6596ca078c0eb8bae96cb2dc40ec8b64a3c700d404151e180a6))) (q (q (ReplayFast.packedGroup 6 0x3cc01a806d18522fcc1618c20a6eb035c758837d1e5948e618582811479052e011814b24714dce307908ea6e314a47a2536f89e242aa9b6c16d016d06ae01481ab1e463aba9b5c24f0c194da634682eca6cf3d4c80a803501e94d9617b8fb4a6c70df41a6818107614c8e9918178a6c303d4098535f8c1e11d29aec35124614d6e0098ef888cb11942995065a0ca14ca9acc05f03694d5e36586a50d4e16247f7534d820a01dc76e430381fa0c0c08d533f8d6e0d3c3664f4b81c20c1c7a5472d85ea1cb475a47e78fce4a7299ec5690d4944ce13f87550dea46ea3a4c7490f5d400e2c6873c94c329846778d85057e35b2530ca6119da0ae467b4a61856e0b146bc491b923601ac530491b9236253a1e4c41b07da0f22730d33d0db24cfa6afc3fd269932a6801838a994f329c6af91331961329e653825504ce3512653cca9049e329a6ecc6310c8e18f47544dbd802200240414d199b7a39849ab82c3055234626ded3591b7a37641598db49b7b0aac1628dbca6b333e467e82ad1a014d5e7308d110562349a730c2c705820abc73053558022002403f53538e861d2c9a8c1a9000606329a7d14b232e101a7b2c3671ec943e617f90f8a69b15b42e64f638a463d8a9a5c05122614d260a18172a06b40d45b8505d823e304c09c905ca68f4d1482b847a8aef15dc826534589da11ea9a1c27904f62a629a0c013003202d299ed33d0dc21b8c5b1533f8dba1b6c59c533d8f862cea096c007002603d4096533b94661b64518414d81aa053299cc6d911d54cde1a8925ca66b1484291852513914cce36d86df14e94cc60c8819303ed4cbe04c8212a65b4cac53a86df14e54cae36d86d914e14ca68b780c8a64f08040fc930b80a606e2983d30726154c96922823ca64713c404bc133025e014401a8096a50f064494381a0a64300dc98fc56f03414c76242847f01e9454633382989f5b14b48a88fad0d8d4c6e2ac858107e218dc2d053199f8a039c3d48723029d4c5e00480b49caf4c5c6de8e61056a395a98bd3171bb20a8c739531785420aa46e552f186fa4bc296bc19125ae486a98ac2f7034a0a346f543d9807215dc33b83d884db069413652c58d161a242aa8f0725894c4e00881b4a62300dc90d530f809a09340d4530d9b5237140e48d96a61734cc69b81df1a7d4c2667d82b31b954c1e98381d503a235d2983cd5b03b2355a982cbe707d14c0e1c78309126d0b7634382dca60303847b252ff820605f476e4fab823e304c7d552fd8a4642227e1c41308aa02b47e152fb81aa03b28a6c46b22994be6233907708294bde9618e0302c71ed40b152f5a57e2c742368b389a43346c69082c319f54bce29686771eed4bc62788107202a3d4c3468feb1f1a17740fa91dd05dd45ae09f916aa5df038c04452b58dbe2cd28f6c6df1595473e440918b820e1a348e7514f85ea0e8a1ddc3bb0e9544062df8fea82c7058c0b084a5229d416608f8c1320b1380e3958e030f36128421847e189da1f8287bc4d3220142360a491ec9e43134c95a466b8d1e19aa5b8c4d521ed04b6277812c8bd72dc4846409f8bd6027a78fc2df065e3c7c7908212a2ab0c3c8aa44598a52462a20ec4590839428629690a0881f1a1c20746f789b21bda90ec30b243941fe1b981410156117483f52ed8b5e1a8a83fd07f231210b2975c6030dad4b7e26d846b01564b7a974c4e90cee3e3276cc4b71db14b9e19d82f125cb164c2a752e388ba46c696191b08f3b02ac3ce842ea5c307b414452df87b610b296ec5b50d514b0e22e92c29bbb0be46ee52db81ca125a96cc68b0d554b5e0078554a5ab41c41004a6180da2982969c5af0d554b4619482f0a59f0a4c1764f8f8b82080208ecf8f02394b36242848305354b2e03087ec8f871b7c59e430186021f0a964c06b06020472963c017003a0efc0588446a58b16d435252c3823e304c055900f82c60584256900ea25701f489545b7861e0bec49745ab8b6e16aa895c4ef225604c2960c36f156d16ae2d58554a17b120485e52bf88d611bc58f52bd820e4a2295dc5410aa219f295cc4830cf947b614991eca56f01dc76f52b58a42122a82cc0ab20b212b421845bd828216f28a6c06d019510b63958c130f361ed48a6842ca567117429185330f6a304c08f905ca0d7148c835514f89f214ca82ec4131f5702ac82e4e038e56304c3cd87b5229d16f605485bc9bbb03947d54c3d987a37740e08e02a5630f9426752af86ea04e475a50678972419a956c0e3091d4aae006801f01d94aa67b7849d09ce3c12953c30f061a2462952c6db14b54a8e02080f4a5430f1446a529f866606a2190c04306411eb63d68742a53b12647e58f6e879f13bc07583cea53719cc3355299838e470a94bc197032a0cd294acbfb07b14a4e02092369f6b03fc1ba8fb48f3b1e74397815ca5230dec547528f88be2c6a946c05100454a2e7ed81548f9b0f143e64c1998320582944c38905d94a1e2a08022a50b050483f528380b202c2940c42b01450f3e1e787e70856450c02347598872133a164c759059149fe13c89769f1711447c5527d8e161ea2876c07d21d949ee3489010a08302ac2099040a4f309e453852778fce04c22b9c57307a149c6782927107a941060b1904124ed3b4622a8ed0a4ef115421652759c4e0864705527388c60332938c5730471) (ReplayFast.packedGroup 6 0x1dc439093709fe7039c7f94ff580d63fd27f9c5291f453e8634380ff06be0d0c358828d1f413f0e3618658811304e40444f758a4614ca7b7c2750c163f0a7a1c39b0d8d115e22b90b69e572a6476ac6e315613b462b6904c9bc316040e6804d04b246aa013c115004e01ca6c7c57f0b421f14199825b03152bae2758f6c95cf420c5de4ae38dfe01ca56fc58123552b6656c8d790d36363a56cc6990d2e35d2569c6671ff52b2e3f7872706f642bc9c28607095e13fc36b47998f321c9c8074abf89da40ea500c4ed0d1a42aa4d2cf350d4924d602c80b488b70d447ba443187b6116c218489381c63f7a189c52d1df619dc8c886c70086427a031c31300c5223e29492ac8f0f03847a1814e866b417438190a680c72b640318335126a2694573852509be3b843db85a7255a2b8c3c38adf157d1e1e19a8935134a2b9c29284df1dc21edc3c48c3b0f0e3b540a785ef0682414c4d28335126a2b9c77087b709be149403185a7255a14b45714787866a24d407089a4875b00cc04083918022028a031c9a5066a24d43368063140204e4189839100da2b4c57385251dc21edc61d83cb02a22b8c06f84e70a5a3dba1c8c9a515b214ac1898063140204e419a893501f62b9c0c08ee1201a1ed43db87bf182630ec3858ff302aa03341a98341072209bc1d68aca8abf30ec1e5c52901c60542031c063062748a4573406395ce2b644d28335126a018c57190b70f6e30ec0718067829e0d046044063862602945739229066a24d426f8487134a224c4478ee10f6e1efc3858ad9018e019c036806301c21e2461d85251daa40dc7ec855f079604ec09e87869493182c36b48958a563b423f6c52908fa04fc7f886b121ad0c4e573889515c61fb45739229210e2afc4d28335126a038c29284df0a661ee47bd87b70b4e2b2c0c38de101f213347c9831306222bac7958a488fdb48a45719087157e269419a893501c63a9c1e1852509be14cc3dc8f7b0cda0dfc81680f91f260464030806d00d62b4c52487ed0d322baa843c9a5066a24d4071852509be14cc9be87b6912b2b9c9148895157e2b6456fc9a5066a24d429284df0a661edc61d813f1fb2037c77d938a912b22545658adf15cd3626296851c95bf1b6c9798aea866b225419a4a7f9826426a44ac6e315cd1c161f583c508c631a48438d88866b2b9c0a2c33515961c1461d89a50a4a4e340aa8145068e2afa448c68b0d123b120a2c9a50a4a05145698a7f1f0905169c59229112a1c144d28525271a2244571847d271e2afc35886f908222b7c500810302fa4bfc0b9934d1eb600d40a18145245d2b7e35889a50a4a48a429987b50fd6304c1b9907f21362b7c25783df231a1b5a9c7c9a50a4a14cc53fc7b518264e3474f8a0114fe4e160549384912b1c1426e84d315d62b8c9148891934a464477d8ad90786037c81b4705934a149439387b70e0a280436d8aeb245214cc4d284a509a6426c571837325e62afa382c7b7020605f40b98143028a26942928891112a3e1436d8ad315d613bc7ad8133269a00d40114335934a1494565938d014a29fc19a87270e0a1edc7c28ad3270a280497f806100fa2924139922901954e161bd8160866b30ec36d8aeb134a14949c6833515c63bec97980df157e0d1c0a9433598764e34052938506a64e3c19a8a00a71f2694292810302fa3a7c55f937d01be3d6c9c5537da6fa26929c6c9a5027204fc5008e9f157d4e164d29385026e04e40cd8a00a70b29fc052938d076205f4500837b066b4e140b04149866a052419d538d934a0d049b84149829246629c5c6db15d54e262de846720ed4e1e26987d8a70b304c3da90b72453119c56c436386c648a2795c119091e01b43368f2b15a54e0e2769004a70304047ad537f86e2182c35886d6a6fb30ec72a537b89da10329bcc37106f627921fbc4cf07ee04ca9bbc19703260ba29a8c5830bb2096c9a847af86663c0461c85370f5d132e26184b7099612f488181f507ee172a6cdce171bfa096466c4c3da6ee366c0e78c3ca6ef06640ed8c3ca35706a48d5859ea6af17fc99f50a988be42da76ad0a91da94bc603e8edc84db09cc13650358622038c038903481230244051526986be0d645604e6585463992923c5d70e91432e2418f2c9e7f026c05a4055820a015253bca8313e20dac53b4e4d82de491a2e4c5cb0b921a3479f4dc989b203ec09c80e72602022415c8b948b3b13a4296935689c30d4c1d483a50b3a1384544837f06fa27d453e868701fe0a0451e8997213a1ca43b182f705b235b415482ab1a6e4a4c67644e1850228f47268a7d070227d46e48ab307524bc449480fb0d6205042ce835300d6138439387290cee3e747bd8aab09b2432a726c3171b922acc2ce83a5059a19c414c828d050228f417b8e4d068e265a6e4c6d9050a2ac2690c1d70396366254fcdfb037e37423d9cd210f6649a22cec3a5075216741d28dc9074a395c54f82ad057248e61618db29ce70ab472b459d8b3a298254fc3a5153e36d673982a7057a36d2739cdbf0562393254fc3a5153e349c72b859d8b3a4dd254fcba70f6639ca2ceca9f1566151429f83a905020a1451e8ab10b9216741868d74953f199c33486a709da3f5c49486a50a8a14fc91c8a9f03e20a142e54a9f8cd2199c60a8aab1fae24a407286a709da2a7c1d28d2101ae)) (q (ReplayFast.packedGroup 6 0x15442a985470a820512465c54d0aa2154c2a38541119605163eb8144919715440108547002e041c34681b5238d231683b909a90b3041c34692ee8ec30aec6b14311877a0c42280c501106214a446345018a4a14844594457828204fc40741198232115c37180bb0a02231c3588413028243fc39392848a031b8c46a44ab8fae23aa08cc6e3023202ec40386b10a62437c4468831027e2354209852b1fd20bd43b887610956140222bc6e310990c468c888488233233c298811901f2129407e88a10dc622347e1884509da238c46485292542123208cc1191166046446384df0a4a3d2a08dc3bd2322239208cc5510aa615042a685470176233c3eb84d902363f0c27688a1068a04fc90a8ff101c614a4888866d0e3a30ec24683111ef61edc352811910b2170447584571195216642e885907da42da450c6e31061046e26c84870aa2154c2a0854d0a8e1f5c0078021003a005c45088db1062206c17f88c5216e1ee47bd8d0f0235236e1a2813f242a444433682ff0622412442948a19066228403148d988a23dd2467c6e3109a1b8c4188e0d118f0ef48c888e291670ef40078021003a005c8c8883a91430bfc888488982723da47e848038d6e200a422c4e90d1a274a05dc0bb11661b8c46d482989d61262401c531028e42f205dc8db01761b6c46f44b5a2b2488c15282af1b9502ee42280bb21fa200c4448e7711b215342a885470a8212d4450834d21d24b5c46344b59006222446784b51f1a19b473b88d911b6134c8b58828919f200c44488450176437c0c048c7905206040738b8b21bd211640188890d1a39dc46c8ca7105213b446d80e7118e11ac75383c5119d02ee40188890aa200849568f2d017621141c0810f26d102ee46d80bb0dbe237287ece77001e457a863c1f32641200e46d8e772212200c46c90fd218e1ed460988291ff642744228e9f1141442646c84d301ca03f417c811b1ef61ee486390fd8dbe231446e50e78272448484e4fc38d1a329e298810f13a521ce2a885530a8215342a387d68177056c2a68551003a151c2a0801710e602ec142861d194e439c90c85c11f8641227f2c1391fca426a863c8d9216e236a852c5150a1e133a833c5030a0a440a7d3c73d05e13bd62ea85630be23bd48d24ca1a65214ca5f7c50b17dd2a0635b8a80991314946dd4c09a1fa1b32542c62f0c62188c7204a819f4e1b3253cd143263d1a662968f871eda0ef42aa469794f21a5c34c8c8894f3328434d8c8c93230ebc1da892982da4982431c37f07021fe4270817d10c624a4495c6df00c524a649486df125524a69ca86df133113863fc84e1125224b636d8ab092531b64270c4e10ff224a48ff8ab29253464433b8c150d4a3d0c6c8906689c31fe41bf838109c2018c5458aad1ff62662492c0fd218d248e1a38f9101ce3f22270c6df09c2485a47dc98f13220f144ca486981ea001c98b48678f22107a3fcc37f07020f8c0be87f910c724a454447f987c60e9c0be837f0702219c3fc892d214a446c54047f9874e05f41c0886312461fe447d90272739218e1d3838110d22624431902714f6038c6048a7890d3137c1d380fd233620543439027132a4e84864486790d2219c4c5892522122a348098a8701c62a1286cd0d9133524a64948a7c925b1b6c49653a186a61c343af879c87c70d441f150279cee409a9cfc47107b12a166048a84a73b3fec493539b8b821962813c4e9204d4e5636f919b1515446e07e82f922364e529ccc2f9272f03846765395a2122a328afc02101e9436636d899695031b6c54050a58db6266a557c6db155d24a6494919b132d41ee5fa81c71b3141360fb90d904013e262e0865e9ecb06fc7164f598d1a41ea3cec0fd051a3d6219ac45506691b4e8af8d66894f14ac09c841308aa4894852879d094e1c9c36986f889c7138c7c44e0d8a52038c1b38f65073a4132667ce0d1c5a090c1238df302b2333a9c9c193032207e27d9c5291f654c16826839d1fb93bde77b9304a7230bfc7dd527d81c601b45b8927d01994e3e09c8c19815230629c6c139242943861a3813f21c23fa20afc13907ba30740af440d89a645aa1ecc4f11e9e16fc26486a5080a0f64206475b8cde1d6a769c5331da643029c5c1390d0e427407f83790e4e1ca461d87632366430415582b705b14df6201847a9beb1a1c3588fe90edb1db436b4deb9bea365c1588deaa69b041c177837d0bb94b7e3338eb09a9714242f64d319a960764698416381564b7c9618162a15b1a2c2d486aa8cbb1a2c344865c9d7b133475e807d0d5a3b7a32ec65f215a1972180c0fd06014bfe6078bfd037a2fca760c75f1d814bee0c38cec9e8714b423f91910cee3bec3528c15077a15b402192ab098a1a2c34492fb0aaa3fbc7a1515d85f245727cbcd631f2e35b297cc5450d224bbe79682eca593023c75652ad869a0df41d850138a5a13a433b90128eb73f141a380e70eb548be1838ceca453148c97c518d85fe03f4888cff11ece3e4a60cc277183142ae6f981d51bc9429e6908bfea11f05743da9087894a14ca82ecde7198209647024ded834a37b2826c13909b24bba81dc4df216140de07e92c8a04f464433b852d17f6409a7dacfb5222210527cfcf9f05a905de0d98baf0362151c00381769bdb0a341b48deca01f180c806c471211d3fee7f4813f068e) (ReplayFast.packedGroup 6 0x134c2118532866b0ef48c8845d066a42dc211c7bf0e16031a19ac8b3066a234a14fc3bd08ba436c14f80ab19c20ef48c880af10ea21c41e2886e853f0ef4007801d10860c4442083c50146326a08cc477002e007405980bb0a9a151c309811901561e6208cc45d0a9a15442a985470a82338c3eb8423109d03e60a285510042007400b80f9028e04641bf86b7069a0ce405a8fb1053504660a280bb08ba0ef400783bf003a1b8c4588523232222dc051882109a614cc3db87bf0f121c2c44a87e9115e13b414f85bf0816018408c80c6853f02ec2a6854708ee184c45f8605193d03e607983bd2322228c44f85230176117407c87fb18161edc61d80e500ce207207cc0f30a62154401090df053e21fc07c86e3113503e629890df01f2221a216c4ed081502be057860b06f64bda211c60508ba1b548d8811a82c702ac0b1440f8b823fe21f9c0e321f10c6607d8139217105160a280bb015a21f20a2c01d002e02d407988ab063221447d88897028a02ec21183f3030e0dfc207887c884723cc41a8145101602ec22e8ee10f6a047c301909911ad103e305837719bd0fce658860b10f90c660a2880b11e602ec22e80ab01f620d409c901f1dc1051605d814510a223cc22e80ab106a04e41708319094e235a18cc4a5095a10b436a816085c3149409c845d0156380c82c908e828b23cc07988ab1d3e1b8c46140f38a9a15442a985470a8203cc17081450fae23d20a2c2e101e602ec0a283191016413c60987b511e6137c46c88d6863323cc41a83730d6211740a0831911ce11f485b87b525fa235a18cc525077a14b42758499068e037c1ee815f1876129482f4145828a0b8407980bb10a214c43588319020623cc22e88cb112e1a4c27788cd07e61fe420788d687e7066c285851b08b50c6617080f3028a202c18c889706370e049ae431981e60b848cd883485c31b6c99c86db11aa1b6c418813f05c2201c05d800f003a104c295845501460c6442c88e30d6211f486b83ca8633201c0078017010211d4464806d17bd0b8636d88d50176007400b83f31d760b840ad814101660c6426e92b286330504007801d0146104c42e845501563eac3818fe118910b861f984ef05c2233c42642e188460fcc277800f003a028c05d8413028a03cc2a8848100420efc00b84dd0a4623643da87b718760b8440785310d62138c09b90ff110a20ea170c317027e43045bc8b7506361dcc6308319053e0b84633442381761154007801d0146104c0a283170a9a05f422b880f109a149426e88d90f6e30ec3c490c108460d042f7828509c3084c11e43f3828a02ec00e801708ea13840be80b30e0a210442683f3110a2122382c00f003a028c22a80ab1899138623a80bb003a005c46e88db090e11d427087051081138605d814508ea003c00e80a3002e040c05a845502f213840568c4c91b711d446d80bb003a005c46ec15b0166115465748db817611d4442800f003a028c471845118d1221605d83bd09d614b424c80df119e115444248cf828a03cc29881030d26232e1c08886910b115c40790eb1099138e7aa84e290db003c432c01d014520de36d884c82c702b441b4145828a1b74079816290b3139c402c3bd001e008429680ed0931138e081869282c7460c479414581e6483208ec0ad085d0466056886c81f302ec2a6801d0a8e005c43180ad0c16187405a81b902c503ce01083170aa23cb40a2800f0a8203e440388c7090e136407280f3106204fc8cd83471e4e2234336868d096a3f043528eeb034103e605d845d028a0ef48c880f9100a14843fb813f01ce0d1c42c40f98176117408c850101f236ec41040f988ba0ef48c8886500420c5c2a88f2d08ba302c3da87eb09be41fc0078021003a005c6dd8d0f25b6203c08e80f9095e03f49bf881b10c64da208ec66d18161ee47bd84df077a4874271811d10264b2c4114865801e008400e80171b7620ea25ac4b522b20a9c158930890b3310485b4163998e33441678cbc828b058c0a2817d21fa3cea429d19101e905160a280bb10a603fc1b6845710b220c422e8c3711652166429905b0e4e3e747f44853901e3fec18848398fae20ca3ccc54d0aa2154c2a385410fae213a143ce57036e48e46da41b79cae0ae46da41638232051441083bd23223fec45b414589e2046405d801d002e051444190df1f8620fc0598185170105162788119062e02ec2a6801d0a8e005c0db8799028a437c3468fc320fa02cc109861d050e11e40b1845d22e50a1e03e85c52441058e5eb8b85176a18141308aa8828b15342a885530a8e15044468145017611741a9800f0a9a008400e8547002e170475d8287110a058c41c817d24324c9c30e82330cb11e660db83170176003c010801d002e1e64446845d10a63aec443888510720dcc0b14853862e1e644468119119d1e662a8802110b106de18b855100421e6444388590a8e005c42981b710c9221e00e801702fa040c05a817890cb223405d800f0042007400b80b310722194055845d199a32ec96181cb038a49ba3ccc8cb11b6214c44683530176003c010801d002e1ac4443879910721fe405682731f8e206a3ccc523082611740a080ab0f324acc24f86f891b713c40078547002e041c3468f511f1a020c0da934d0261232e2a685510aa6151c2a084ab02320c5c46548cf8a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x371615a82b719c935ce7c18d7305860ae469b4d739af20ad46a04d6988de119c5344d3d9a7a35cc1518d689b7736ec5308ef9001648da6ddc04124a614fc0d04db785f63e626dace671b9a36d415e82bb1d1217746914db59cce37341518e5894830d441d84a39a24a043c0bc814525f21cf24f1d37913c528de5208a3706da28e2520c37106ee29026d8d22b123d36b608292b68e23149409c87108ff71fec84e4da982fa040c99190168cd30a648a886691fad21a69a088689b3b3674794406788ce42dc07387b71876019a6d3c1311b3b41b409547039ec603ec80f415d8e061c2460987bb210e0572501d28b074527ee1a48343135d27e69348a0306aa283242ec9f910ba27ec1b48375140927ee96089fa9b2f365c6ce8e25054636c26cec2bd054e369a6cbce311b520ac470e4d959c4238ac1538e449b1b12fc7718f789b1741c43524d5d8692039c6add3711aa73b5c5b84d4d80a210f46a1c099016927ce1b2836713e5349e2ae81db1d5d343e58b86e316811b9e54b89f5155629f45c889968dcb1b9454b8ab10dce2aca680c4e9099d33f6183939682e315bc0f885ca80af015c0b846e58dca2a643748ab48dcb1b943758a9a99c713b42034ce19e2e441426984d912c5337e3d99253050d3346572915d16bd3336146836905f6393a53fc719094a29fa658c2f7051a32c2663cc61126132f60039042997703841858ff499630da40d28f9e912f225c6204c25827e30942de488ba316222a657c7710e4243025c5cb8b17fd329e0d682f09937039c0708946991700248154c87820e3bdc1794c8589d231a433c86a298eb03944db4c17982e3e32634c56d0ad63db2630c36b1eb9317615d8db69893002c0414c4586de224a620c5251f0930de0b68cca984f01342c0824d2355305e2b586aa981f291c1468a4e98070c9412483a297172e2c6fe4bdf80824c7a5ebc25904c238025dac76b0ee92e9e60881cf1c712e2e0ed8d98970b12148654b8189e23e325bcc3a112f912060ca8483090217847e94929839224a25bac2df1ebd2d0e23f8f029553079c8f04a77890611fc25f84b313a715e4355867c926b11fc24292a29253160498748f58aba070c2c085a091cf093c94c48e58072484246fc2e3268d23761f78b2091b705b491348d783d64772467c03b263923360b68f249197120c2428dda8fbb0fec3ee48c980661204242808f25192316259923e8c1b1eb430648c3857a3992459c53b0a7a1852457c46b08de2d0a451c017003a02c244fc4d32451226e26a8f9a912f3d5c2de489588d211bc5a0489388d24e3a21fc52f097a10fc28e487d990e224c64547b38f6621f45d38cfd057a349a143c2871b6a395a449c41b19090a1e7398286911f18542a78f3890fb1ecc5d382b50572340243dc3a910f305b40c248758312146c74648738bb2096c8e18f0903191c160f5870490e309d413e8ab090df21bc72486351c9521be31186291c8d205e40b888f10f9205e43c80b310e621ec438847110de11341de919110ea0f1475380e7102d223e36d887890f721cc43c83bd001e007436d887d2322436c43880a310ea21bc233907490e721cc43d4887811e10f449a48858ab215fc3d8902f0b4121fe327911890bb27e453b441d8a5237221edc3db08391d860188760860713941814859813224a2428c36d1be9210e17a8fa09083136444943c98ac20f2241dc4d9111d202e20b9372900f0f0440546b98d72201a41bd1410165109696a8424883b135420e481d89d642821e9d25b07a5202e96380b2900f1a3c94d480386124a9a2fec52d0bf91fc63f884308ff7307486047f983de47823f4c68b0b1a2ef23ccc5251189057e07f815e8cd71ae4335478987323c2a3b0c56721460622382c05323811a4e231846d0be5184e01f9213226a427a28dc5631d5d0cb6123808d23dd036e19680db1df114066e281cf1b2d138e0e381c525fd12ae25584e31d9a077c0ee8c0289c712ac5fe8de503c237ca255c4ab09c6071c0e48c2689c712ac60781cf1c5912ae0e281cd0396305a253c4ab094e4c340e281cd1b5912ae25590ab03a207646f444ab9b2e36540ef8d9c894f06f40e18f6488af454c4b0846912a9108e2b191a4866b363419a86270c5a362a19acd5d0c42356a188d32b14e90a7e14f824f049a313a14fcc7504aa31120b1c2af0ec10516087925e81f31d4c13f40f381e635341248d4281e7093c1218d5281df14fc80340bb89e205f483140b381f202cc36d8830816703bc07c80bb01e6003c00e80a3002e03bc0ad80b3017615342a380ab0c3a21e43058c4e81e71374292845d0a661ed417086d5258503be0798163114e03e40b18311100e05140078021053e03bc41888e301c60a7c4718695001e154400e85410cfa028c3378c5c862305141888e9f02c603e436e88ba8623058c07988a6853f14b440141638db603e20a2c83701f1046609c816081f303e408c884d01e6229c0a288c710620a7c073816321be223407f83791fca235214fc84d106214044038dc9109a0dec43c41638a9a15442a985470a82140c3eb935711d5046607c80bb023223547b78878823303e407988a711760dfc1a5923101f215342a885530a8e150425540f9828a03e408c8017003a02cc05d83bd077e0a7c23a84ed0b7e102c030816308ba0cd442183110a46) (ReplayFast.packedGroup 6 0x43d43cc4b4ba55a1e720a8c93d0f3a0544592c37f26b905461ec852b14563d7c0a8493d8f3a0f6449e8b2508ce3d8c3dc87bf1ef61c2c81d892b1f620294874826f01912c963ce893d069a0dfc35b814706762d745928ae1155609dc1bb80f101c2315410c8d0a964b1e745ae86d916be0f6449e8469069a0dfc35b81471f62043c34680f105e243a497380e11e6a2aac3558607268a34aa49ec3d9164a137c4a9893d125648a45a54b2587b228ac5ae893d15c20de44498aaa927b4d8c3ce4449889211da3cec3d9127a275c48089ab164a1b7c4ec8f630f6a1d7c18d89a123ea1a1c3ce4b25927a275c48084df07b2148c4d5896f129f4e244ca493d87b233844a7893d164a1b7c5868f630f723dec81d831b15752c96670894f127a137c1ec8a0702723c2c86e494f99c22c941ec813f1d9a253c66389311fd20d1c6574cc7863625724a7c13f07b214ac488895d0d62331c493cf51124e2c0c4a74ecd99c23b341ec4ce187b214ac592895b1616338458586b11f0533866708a2a9ce7141c28c86ca99c3256c1ec852b05fb0bf48274b259c6239cc6708b251f4d0bf617e87269f4f33844ad919b15c10c0681b90c30601338609f8ce107b23e9c4af80e121b93e9e09f83d90a56256c5af86d916ba0d1c8b38cbb145629ac1c0835121751fc69bf860b015a1fc27c1d19b1f5e2b8438c810f07021dac9b48aab05160dc409a4f5587020eba79fc14f1f9a0332550c2ef1542004c0da4cd180fa36725fec00904252ab63b58fe8945b28b42de8aac96a330742de4b4f8ed63e425a6c6df0db62d825a5c6df1559257636f895c967f1b8c5634b2592be1b6c6684afd9ea22bf4581d0b527092b5683e8fb107063e9a550c4f1215a41f4511c1b523c2001c9b049c9889602ca4a9c6df1459234e371920691a303841838d1c8e231b8c95a43d9964a1c4451183d915aa0e045a543d98e22288c1ec817d12a62a844e443d9969a3e0c3888a2311a6234459f89531b520e0456a8f1d01be2d3499a89c907b243845814b3f969a3e0c3888a2313922a8456a83d9134b043c1c0868d05e24da47aa814302f20ecc77c89a495430f648cd8b028e230f6458186b1169a272436f8b4f1f06318456a8f51167e225c55043d9969a3e0c5a6900707b227243888a2306fe3a7c7a3895301e22b540708cf106ee2a82388cb4d13923cfc09c8b4d07b21c444a98aa1270a304c3da8c41167e0d3495690690a7e0ec2388cb4d07b20384388903b255a2b521ecc3d9164b2ff459243d987b20df45a5cb4d0dbe4d745a743d9969a2b543438aa106ee27243718b2507b2288c0a3837f0336254c07e86b706a20ce414582f9218a40ea1eccb4d13921b6c5a8909d18261ed40ad818118822cfc36f8b4f07b2113423880af1695401e3718b249e7f1b7c5a74bfd8dc62d3251cd2cf26cd1c1e0e18bfc897b3d1c51c443f8e0e033202dc05b097a147421f8f3ea00300dc9924ff9806e49127fac03d263d34660cb81911a31326e0718e0298eb326c63a88fc9fc33c1c3644fdd9c16096466549179fba0c1c17a89169fbb290c17c8918855f34746e082af1c9d32de1218247196d3f4e4018307060a24825b3c6dd16cd3f0e37186dd15653eae059852f21793e869528a5e9f3f142c19e4c71854e31c27cdce1b04aa32fa7ccc6b706793e5e1df83c1088a02ca472d37b11ca10127c6cf790d553e0e36d8b509eeb0d348294f6da16227f244dcf7b2161149e293889a92831b6c4a04f698cb6161c32f4f658a5a1acc33986ca92bf1b6c4af4a2f8db628ba7afc37b1555054688a81390e4e30ec07081509e2f3c5c91a837113e93d762d68fee9e77186c32c4d059e7634146834f3ba496341668282b71e75341668482a11a093d5e28c918f1fdd3cee1528e1e9e7309346f14f2781e24aac79342bf857e35026c4c47f1b113cc6006801f01e93c9e7f78fac824f13c48568f07258a3f5a090c127263a0482792c013000e03d278bd23514113c2e07380e112793c2672c814c9dd73de4353442188c20f142104ecd88ce322224ec52d093912e6083813109720bb255cc06715713aee15390f69d4f0dcc7ee46498bb619247984e898dbe278273bc6b102820dcc800904e92833d0c4a04e73a23a2c3a528c6df14a13996278866d1f1933ee0708cfa9cb300248ad4e57806a03b26a3cb851a8d391608393688b5316a47834e3193b61b6c4eb4e2d81ca380a67fccff120538964ec8e218dbe275a67fc6df120933ee1858cfa98bb33fc62e8d1299ff0a8c1528cfe9c070f1422f8ea69beb2e043344df38a06143c3634d4781b6147269fc6db12e934c669f8d311a8d34fe6f98d75037e34fa6f9c1c3039a34da6edcd6d17d6078c6bf479981f6137c3cc49e980da27a26b5c69f07fd29865f391e0948329046b5837d074a0a0429fc2ad0a7e376c530800b233137a635b822f04321b245f7833d233231fe00c8c7e8a7f0ab49ba92df0a7e49646b94dbb81fe36160738fe49ad729041d282811acb0ab46b28d730bba37226b2cdbb055b0ab46c28d651bd20ad415c8d35252635aa6c2c2a3054e0a841528d851a724a4c67742ad9ada358c7cb82ab055a33b49498d789bd3358c6b282b719d529be36d8a6e9bb7298491b8dc89b97181c42845d18a8a17426e4cdc51ada34e415d8cee9b8b371469b82c119d9)) (q (ReplayFast.packedGroup 6 0x1b444ed83070596045c1d1819900c2074c16d4005800a121c07885ff0d1a13640718529071e402c824813d05ba1fb42468419030e33d216ecaff206a293a16dc26f1f1e293a09ecb0516821c6c533400586921364294800515ae2af409f87ed091a357420983c315a22b7409dc5bf09da0f5a002d18d000a2c12027c04f0dc60e3c7de88e10692039c24380f11459013e371838f1f7a23441a480e30ef20014183804f0cda20ec3d487230f4d013e26c80e30a52053c38e8f7b0f46045c7ef8b7100c20f0c56885bf09da3e54805400589b2038c294847d272203f41f982ff0d0e0d8437b89530e1a1c3c36884b1076e15941e3875f0fd630ec16c82dd05b6054c7e48663009e161409e813b0dae001429c860907711de656b8779154528b61a78d1a93b70d941ad8a8891a31b8c51686e106ca23441a48a3913b628c251cc34901ce0d9429488711472291458886b11caa1c6461d876b0eee04d41d18305054e29c48b58a0109aa2d1a522c68d02060d241c182f1064e0e8c1828a711fd607b41a78e329473018c43882f50692039c1b28327074528be5db85c71bc92346370896111a2383451848d18dc2258426c8a2d06ca14a424380f106920c1c3bc806311a22c4409f86b11fe23d2c38c8c3b095e1dac3f5877718061b5a468c38311a11de6183834901c60d9434383f301fa1c343878f7b0ebe1fac61d877905ba3f2488f914e945b1b8476a40cb88de032a514c8931609288e00881b8943b0d848a74a0781fe3f924edcb9113b61ef24fec4cf17ce4d624edce6500c52746083868d14710fce26c83f28def03f417f86f69383019c51449ab869e444a4d0c0671611265609c8b5515662d44860495f84b235423e6c4d50f9925763ca85f092ab2ba41aa8b129217060c48549538a523e4c79e884092a333047b88e04929f00cc6de80a2927b156c613493197de082a1f4c01302020fa248dc91b1ad9249e11c926b0479246e1d08d589217121c078882c91c724fc4a88955027e3572470c2f51265212624380f1071e060c416890b01ce0bd4676482d81c648ba415c3490f791fee31d8e368fe70ffc77b47bd82724dc453f87d88eaf135456842cf859e3552252c28d0f7a44343ab84a509463b023dfcdfd0c6a37fa397c3c5192113765c8893289b702bc90486dd0dc62d7a218c0ad08610c9e7ed814e82e705cc19386dd16c10c9e3708173815e2cd436c8b3681f72cfc57040c7837a3742057c0fb018e20b441580af12de040c0be84dd1e3a02ec01a832713b2049c07a801301aa05cc9a0860f082e403499b91e2864f031c71040af818e20ac41680fb07b2275c3df8467064e0d3426e81270bf226547ba80af0a06141428389d111c6183c4d0900d2452136c4e044dd818e38c2193c3d9018e03ec4eb87bf08ce148c415882d1356050426e89db024e1ad42fc87fb134247d407f905b051a4624393872f0d621a1c8208f9d0fe61b5c19389d10c06080c423c4170bd91fee06384dd13b605044eb87bf07b2148c7a889951606270226ec0c713ae0f6429184dd129d1efe71280c781f6031c74f87fb11c2211c42486b7069a1efc27890ad024e3ee429e85f90d9a2fbc281850511c60a1410891071dd208f48cc803d1223006405148e389e242b4083837d0d1a42ec267935905e11efe3df88e101f6031c74f8a2e91c31fec3df80fb07b214ac09c846711c624444708c130f6a3e1429984a5094248949c58adb273e2b3a470c139213a2382488c8e307b21efc36d938b15c9238e47187fa91c34e1453d47fb8f7e03ec0638e9f12a61efc1ec87fb271624aa3fdc7bf01f6031c083837d11c22d323dfc0fb018e3a7c1ec8a2b02721efc57080ff0ff642741bc86871fca1ca415582b71efd1efe3df88e3818e0df49ae46ef806a1bbc04147bf81f6031c74f8a2b07b21efc5ae48e189e21a349b490e91fd60bc4149858d03da288a3dfcaab1ebe224a3ced147047104160828132818f1efc07d80c706df05f41f14151a1be36a2063c7bf07b214ac0a880c7140e2c2c36d8b0f27162aec57e8a86818f1efc1ec81510a56031c5158a2f068e055438c8c3b155a1edc4fe8c411ea22872063c0fb0f7e0f64063838d26b9031e0a8852b020e1e740638aaf1ea23f9c54e40c788ce14ac1b79389018e1344252806121263f923cec15115561e742de47bf81f60f643df817d11c22c3409f8b5d169a3c7405d80df00c2119c7ec871f06a21c2485983b491c3244407d87bf02fa1b6436f8b5f11c2238c4d28da915c2372c43147bf87b214ac3df8b0d02a20d1c0aa8719182628b23dfc9110f7e0f6436f8c451555244636f8b0a8f7f254c515479d8e4e30ec1a390c08f33001c1c8470b86f6224a063c5bd01521cac38480c682a304e409f8a0681f70f643ce815113ae240426f834d1c621b7c4ec8f630f721efc7bd870b01f60dfc3cc90bb134240dc4c040fb87b205444eb89011ec61ed4609896f01f642bc4ca479986fe3ec4087868d014a0bc41d7826f1e6a453435584ed138105463ce815112b62574592815112b6257c4ae83d90a56244409c8927271624c20a8c79d07b224f41a6815108ce3d8c3dc87bf1ef61c2c3cc837f123642ec070903b148a03de18580f692370dfc7d890bb014a031c035891b1ea229ba3ccc3d902a23d8c3dc8f7b08ce137c0c08b4b1eda) (ReplayFast.packedGroup 6 0x161407d86e316261ac41a28ab304ea0014574875d176a2872002c0fb0b0a1b8c5898345156604f40348004827b2c4c4ca8a32800b04f408382750b0a03ec3718b1306b600145af813d0a5a04fc1a284eb16aa14ac5018305026229cc03e87e680d304f408386e304ea161407d8b130d620d6c0028b5f0a5a04fc1a284eb08fe23c447688f311de12c406f8b550a5643047b78a030e322d6c182876b09ee29cc1928323040e0814145828f052201a48768b4880d3430438f87090e321fac2958531020e118c0648f3f0092098403080690dae04cc33f84a90d0a0bb43b9853902ce10442ab903c8863182c218475d8b0a03ec3718b1315d225547c8475784ea3f0a396caad0e311c6e3078211108d13de2978691256110ae2159143047504f607d8bc70dc603ec07083071f860d942c28b1304ea13dc09e458581f6001426d852d26ae12c227bc52b16a912c607d838f1cc10f1e1df83c1139109c67388e0b04c2332a097c677170103ee07d83c7025e13a429686771df646447c38fbf077a010c138868d170209e480590951e4d09c6371827087e746441de901284e33bec8c88677071e41242c2857b04e21b3c1a483871e6639e46e082b11c9d0d26296935684e346441de884b202504be1e380fb000a1b8c138868d071e28ac1b3834912b6041c5c0812f05ba1774944412f8d1a41f40978293030a4d9a1a4c34907464c02138c6e3071e28ac570834902720d7c75b872d18261dd41f984b104e229aa1f9cae1030603c427b43c7800a0fcc97483c68cf313a429686770d1a1aa4634918b23220ef477d86b9069e3b3c76385af1d890fce00280fb078e1b8c1f985650dc2018c4218b108cc7198c4b043c7871e1c441e344f7a732256a1f9c6e114610f1e3708b5c85ff02cc297884484f313a433c92dc81f7001417f86e3118e09e41e3888b01f619dc3708b810e3503ee1e384f104f20d241c78b0b01f604fc1ad8aab04ea1b845ae8f5907b229ac295830514050f1e1c781871e86256c0788cfc84f30d2446383c70cee3bec06f83f304f221c427b4279a092404c42d827909ed0fce45286e120262c421e3c36106922c2c4288fe9051a0bd43b78f9d0ec61ddc16a8a1d049e2aaa1d1c52b07b10bfe002856507460bfc3718ae10dc20fcc5ae43a38aca1b8c1a482ff155609d41b08687071e1b845ae914f0eea1ddc3bd87eb18761c241d18b5907b2430427f86d70c064d5c0a7850701be40343ab8b45078e29aa3abcd9d19a201849398b4487472aac7b783d885ff159417f838f030e3d1c3718ae085ff15943718aab069209d44ad82ff06c20e8c3bb8c3b01c2053a13ec27d24f11c6e809806289ef0bd41aa914f027a1dd427b8b4e853b0a7477146f7815a3f1a373c591099d198e03190f11621159633b852d0d6e0d3c365450b888e02ca189c6b706250d8e20890d6864f118c93e40058dc60c9c0028b1306b61ac409f80e713f614a423e838f1ed61c6461d876b0fd61dcc3bb813508223984559827507460a9c8b584a309aa4dfc36b8b49201e2d6a193c6e30a1600141a48327146604e49b8871918260d8a193c1470a160d9435b8349064e0e0c13a834f067638cc10c8c8e864f0014285834901ce2ba413a83271439142e3718005156512be2858f8087af0844107855500461a448e643b9827204fc506412d89de43b2002c3b9000a23441eb86e3025a0d9c09c8487071e0d245c887bd26e219b438c8b8118261dac3f58abd2136046435884af064a1b5c13086e687af234400283b90aca04b216ec1851ea504b62438663037604b43468f4f170219b4097828b0dc614a450f80e706920c1426a910c825f13c485681070d1a2a82096c6630dc606ec2788529090e0e3c426884b07ae27fc0738349024e17e437b866d0e362ef426684bf098a0b7426a8a1f030a04bc096929324ce34c216ec6870692039c294848f0fb21e7c3d484ff0fd61dfc36b82dd14391c6e4ff8487071e16fc50f84d5091e1ea43bf827184e21b9a37bc6a50b7e28940278a1e8cc7198c346907d235d198e1c781850dc60f5c4ff82f509bb0e2c6b7448d8ca2195412043b991a2001426e8663091a1b8c1dc4663871e242a26ec8d1000a13742b2c5650c1319b44d5456586ce20aa26ec48701e20e3c0c1882d0dc6244a246c84906ce4c1437184dc87af0d841b389fe800b23440028565091a1a345c08f4f20fa19b4371852913b60d241eb80e70c1245ac09e84d5060a298a304caff009e2c12246c8d1000a159427890ad071e19a41c2848d03661b8c4ed834907ae16147338e291ade393c6f88227181e37040e08c23024a039c68e448d91a200142b2838f070a1b8c83e90490cba19b424686091ff61d5c8b5465d8b823af2304cabd15120bd413a82831c5115961f985650dc60f5c2c2834f0692389c6f48c828b0b0bd41828a468acb1b8c83e90490b820fcc2b280e706922b5c75e804f15a1159625883f3091a039c1a48327229d12c6824907d0b8209bc13a9393102e17fc093865d0cb23af49af448d86ca0d843718a7c87e713c485681030d1a2b521ebc27904ea28f21e3c46300de033216dc5bf07ad013e6a9814e800b234402786e3000a0b6c1dcc68d1e9e238a16ec26f21c50b6e002893f1ff624ca09ec3451fd9001637180e306920014336883b242a1ea409f877f0eba))) (q (q (ReplayFast.packedGroup 6 0x109c4bb843702da228c7f78d89065630d45ff8c2d049e23ea195cc99192e0cac63949778bea2f721d0c065048a170c7828c83074216b42b78191136626c44108fef0d9a14b439785848beb02f4625406592ee196403282451266087c8cb85f4925b24b455a44b79e0e3de435584b70b3125de0328245043e07cc4999197129e0924201865b13310156041808709e20152473ca13130917d6124899880cb091401e8933043e280c051808f0492266432c8a3912ee170c4c785f5143e09fc05e80650eaa337465c86f511cd07860f081c71bf928e651c8bff038b07146104a39838e28c60ee8dee945b030c6be4a2b87de1dfa244cbd5179612245c94a1f980e30d45ff824304fe1d543a886f51e024d422fac933074230847388e6f1bde382c2ea824f0b064d4c3bd83950be217d42b084551cd23cbc7354a03848a00f450180a30022284c0dd91da943b02f45f54a13942630c40ee8e6c942707840ef8c209407091401e821f0146023c1248977049224cc12281e90cb226624fdcc0718660cb45f049e9984202f466542499f3609241238cdc939330c405e8cd8848b09044aa8244932b38e40ec8e26848b26546d582451822075c71349b7838a36fa4cac95b132926964d28bf503c2374a4d2c1d503a630c24cac245132a2fd40ee8dbe932b09140e981d11841264e1398998866341ec0e981bd17fd0916120824506622554608497f82da4a0a4aec3b5123626ea4adc24112ab00cc3ce490f88ce2ac2473c24f237121be25489308663091411c824101260cc488b8c34866324cc12282390482024c0518025006600fc5fa8c3310ea17542b1833084ab093c12a8cb88e2f15fc34d83a10e2e3c3c13f46278aae24246168be103120954399875304fe0e8461040f9874203e2306c3bf13910a562b191a10845091612282951b5638ec71e886f1de915de1f583ef0aee38d214ac933048a19640308201130909161208245052a36ac71d8e3d1c6e189477a45e9818602f466b42958482091414a80c31d290a564998241048a0a5477a80c31d250a560618dd0848b0a5412243998b0618348e1432b8baa1dea14ac04b0aae08e41258dab1c7a00a443a8731066646ec8dc8cc104ca38cc4668d5884970cac31e832b04960a5405e8cdc852b239c39f873308460a52195ce9d1baa239c0148f2310e9092e1258dcf1bae15842ea88e712ba1cfa125c239005221d4398873306661d4c473824b1d0e23346c1424b8732092c13f4245848a1e2411c85e90aae024c1958e270146152e01d82bb1a110cae49980bd19960cac78f82a3198909162a582390126243c6d58dd51bae36643138059048a36fc05883a11eaa2a641298dcd119a34e2487c54b0aae08e401488750e661d4c4aa8de71bfe3804313890e92ab08e40498059048a02c47aa89531c7638f43118ef492a724c4499c63d0c623a72498c99904ea26ea2a5c61f0a9624c449987899bce02f465c432b99aa330466e8cd303120cac3c449338b1a06d4003879c926308e48018de71b3237fc70084230e661d4c487c7891bee3524466c0931199152e03081f70b72170c2d685570a9605fe0bf85e99b560a5605e8cb482ff17a40c4873b072a159c30f80610472243c0bf85d30be202f471d417f812606548c3933f0a0e11d4051844b000e003c01d9073209a15547d8829521d205fc887490f99ba3bd466d45e99c6a02f466a454b8b7217042d682390126469c02c8245226202c421b890f0a9617a4489cbef0d92362433e490f832a461c1c1868f075e15548c188309217095c0d3c2d1034d19ae783866a8ff3161c3fc48ed880623b2484c05303de22ba47cc5930bce10f430e43f987f23c12476c64b11d923c6328937c91df19549be48af806647c23b0c41b0ec11eb623388ae8ef7239c3d6877a91db161c0f98ff680db23e4036897e914b4a4450746cf95922a5c0d28a5a8c2f10f430b4369964e2ccc1e28b1c84fb09f459c827b14b50d76367837915910d5e03588a486ab0d741ab898b06aa26221aec9a9131a0da44cf435786ae0d744ce48e3a68a4012470c94300de2462468c8d1121e01bc48448d180d627a2463c8c701522a4a463ca13015a27c2452c06d14c502ae05480ab13251bf604f86fc9117156456f488580664152438cb1f078a2ca204bc09702f1216e13b827314e1212e51e827714e1081e23f8206909301b40358a52908f19dc07847bd9dce1ef2027c0e3009d1a3e34782951ff921161a885ff050a4974421c9270d9108162388205246505461c093770a620542420c691194d20b66c1825b1aa120ae0c28fa88d73304471b83ed1c6917f608386b708fe13ac35c85fd09ee1552405ce171d06095c6fe47eda13e09023b2ce67186e35b23a7c74f0ec90e8e29483a28fcf09d451f40058dba00123ded0f306751e9e3cd8f1886c30d84031477f8c422212291c52327111dee2c1936a835707040d547798d6e24c23bbc38f1fa51dd67a389a48ebb1a3460b4685839e4c6a33fc0291a4d16762948840879300ac1e44585815e26da2abc03f1e5d14e6238880a884b4cc421243f789de0fda258c6770b3912a604c89908823073c6c743458a5e3932191c24d226505de0c981768523018461e428f9886317c05e8bd8840f3acc940420589921a3c819413d81be395207dc06d185d01a6074908c800b) (ReplayFast.packedGroup 6 0x21b441140a7805e1b2433b896d0c3e1a540b58e3b00ca17040538e3910b231ea4b6c02f02d6019445086c9104625b44c3d26b18f525b6032816b005e22844118e3b106638e436486770c3e1a5442c89c50479257637189ca90b306ec2ac821f1c0a3b243e987c90b4a167c1f585812102379c71a81e707de3042411c8331c721b2433b8239156a164c3088de722f2208a419c5870b822ad442146f39cc611c40598f78805f05ac71d8065005e1bcc86c91eb0c6a18ec71c8e370b0e298c88c854f10651bce032816b005e08e471d91eb0de6153a419c1e920b91d5e0e08c108de7161c055c6351c7100be01780ab01a205ac63d40d1a4d61b22055c2390482024c0b58dab005e01944c380a3000e00cc60881db038238e48ec8de6805f034456e816b21b231ec0b58ad500ca00f410f802f01463814008808f1982417412e80ab015a164c0dc8e33070225b2017c03d10ca1b242bc861f1c7618443078fef0aaa3eb401786671c3d063e01e81e90146023c82e40d180ca2b74053c757047100be0c78f031c6a15841db803d043e028c702808b011e39647648cc11a121f4c053802f01a21bca411c61f1c7609046d582e30ac638d40c4873b072a1eac2fb85f1083614dc71b864b1c7216841f5847484eb02fc660416b84ea291c364806502d620cc4118859130a210c55a859303aa48dc01b8a1290b305ac13a8a470d92208c33b867513ba2b5403286e315a20ebc5558859047a27743718ad1133200f44ae8aad1446164c5504859875e25744ec88330bce153c7bc89990b262ef40ff890501e221640728ca5049a340a411c275148e47ac0b5c82302d6210a409d1cb12f905ae0b5882300ca204c13a89c58cbe25fe55a86111389208e56a86c902d6019433b82750cbe11343368ae5243202bc85d8aab104608f401e886512fe265c43184970302037c0938f030c1e2a72411c06504ea2b94364816b0cee42ec55580af15aa197c2f38ae1043e3f8430e83bd104e11c464883c510452b960b5806504ea2284422897f8cbe25fc570c6110cbe27164e2847492ff2b547f08ab50c1e08e411e8475007a28045114845932e1b8c4c644398dc620821d6d23717fa249a0b5d0d902d609cc4c3416b95ba09d4364806502d615e455590ba82d7436456e8adb04ea01940b5823d075a164c3088247269607fa1d6c23d047200f443282750cbe1b2456a80651fde028c366808f23ae14142969163225221142c2867d0c3a1994238843912fe27a457083ac93d3272434d89e892ff266c4e7923d138d05ae56e86c900ca1d5c4bf85450b1e16448be816a94df0dfc0c0416b8bce1b243668f750a2a143c1098a6f033a004433e83af076a2b840c0808102d639f2570c1290246133a4bfc065043e179c13a865f15aa1874238843d1e0a25dc6488aa915c214b447d897f18952b863668f751fde00741094adda3a62b6e37186dd13bd2b560c8819504712b464dd8acf8dbe26e255dc5871fea4c7c11e800f156922864508820956736046bd841b1af929be8da821f12ed09d60328275237a43442c386c917de174430a854f0bca178c11c823d1b1200f491b81e914de19f213ac0650b0e1b2413a8ab31026249c55ac1950bce3f82409c81304e6205a559c98704e643624c3cba3130d09d613a8065156601943258239047a07cc01e914911092ace325875703e6087c473475784822abc04980a3000e00cc85d837d209909d613a85c10eae474a427c84f01452abe11c85e7241529be5378aa1133120262c3854e84eb202413a927e9447028c5118aa0955b3d547f58180955708e42f3920b06fa21ca550c03d043e028c047824691cf239c5ee4a9d8c9644ac23a484f806607da404c98d04e625f208dc11b101237744274a938fae23ca4c8c99103fd07560ea81bd0392374a0eacd9903aa37f2543cfc323cd29fe2c786aa8fcf1f9c13993428fcf1f9c52e4a7b9bf6106c6fc4a6f8c7a191c52390cf1d2529ae31e86471d25298e2b78b6c948f18f43218e96943b179c8f2931321a6084a4e2c4ed2159091e1238cbf048632e24bfc24d18e5091e1238f3892a72f841238c0691cf030c64948858bd230bc0608be090e707e42c993268eff28746554245910a0802032c87300ca38ec71e8623139a239c12286c90cee3c0c4ec8e35078a31ec4e2926b0b8a06ec3bf8e3891e722fc37188ea91cf21cc0328e3b1c7a188c4ee887300ca38ec71e862323d121ce0328c7b10e619647fa824490e7091432c80651c7a06ec0f981e91822379c437cc7b007a087c0518e05011621ca1d0d18311761b74479425590c605b4124406592660e8432c806513262612032c0650742239c32c823d126621bc49983a10cb2091447381e704aa2662473c3a10cb224cc47383a100ca08f44a981ff075e0ed44bb8099813225fa522c1ad0719254e1d0865912a528e604c92828743091486383a093c32ca459a8b1f1c062ce2498c9bb0dba278212ac2551c02093466e44378132015a1d0c931074201941d783b512ee400c499843694074db44c7c427065524c61d0806512ee400c5ee8c731906071c5bc44378656109c9b6897686570cac5ee43a1848a07a40328933074225744bb8931075e4db42138999065630d41278bfe874309140f4856f00ca064432d85c30b5a3c141d083af076a2fbc49984750a5e)) (q (ReplayFast.packedGroup 6 0x37fc31d8dfa8383331c4ae80150d922b940e08579042a0ff430c857b1046073c5bc8a63178e30fc35084432622101a0e7c57b0c3215e45348b57154a0974988844318e6338c60181ce87fb2d9c4b68bd51925070600a86c9198e0704447858f0b0e2de44c383fd14d219dc355882309da425a0e0c01515ca331c5b383fd12ba1b2433b80af16ce331c00a8ca70d9219d433b86711f2e2d9c11f81950cda2fbc4c38a9f11de07045a984d30f5a45ac2d787bd160d0ff699689871722173c1fe882316af2d5c36d8b5299a334e46a481bf1ad92b9600a8ae512b9331e142895c998b00144824845908a3cac00286df152d32be6be863b1b0132965bc8bfb90462db65b689cc92bb25741444b6d800a2ca20e0cb67038227324aecb6d042a257461e41c1904607045fd90be92bb2574326898692bb0054652895d000a32bc32b85bf11de2a7c687846b164d2576477895d1365329600a8ca5195f19544c34ca595ba001432b8ba3104636440e0cc7317ba07046374b6d96da30f63648b0d17af19dc6224b6d802a08fc3648b8b16d92e8e59386db16552db600a894f16da2e8c3268c73039f2f5c43d8b0f039e202a5ebcd7f039e2faa5d1c94f105a2db600a823f0d92253c5b68b8b806e48da5b6c16b0c9a193c6cd818f039e098a4a7c6c9150e211433b8005152a2a5c0338a90802b086400a43e1967200144ee40159746465c364866d187a0f8400a932d148219dc1d480af04ba2f2c0a740158d922e8c61e822907c22db433b80af194a09744cc89870d9219d441b8b8b17ae253c00a88ae933326645588067154932965c98c3c971747cc5e34b6d972609744968b8b11662db44c34ba387c208a461e8ca50d9219b45c8932d0cee02bc657814f174644645bc414f930a29c4073852909a6053c76b848e995f30f436483e104522e449968677015e19d465286a1194e2e8c88c8619187e110c9a74ca7930a29c40338a68994b2e4462aca410752097451fcbcb147d30f61f08288929f00cc05186c90cea02546de85af1fc23fbc2f646b59026001452e86df14b50f8610c8229050a0f8435a864d0d9219dc4c38c448d6b0f84326898716190f8614283e088232a5c002899687c330f44a786550c3e1b2433b82e3082200cc4e280a307c2025435a85ec929f30f432b85bf0d9219dc4a78b91188b204c0028a5914b6019c52a4c3d960a2a1a61bc47b07fe144c2244b8b97162ff260bc7e9181f1aac2768086980715bc61f48ef930e2e444778d9110452ff65fe8e970c463a625c5cb6724ae2e2a5fec6290c6a3a725ecc03324592f5e54f863b1baa37fc0df8e6e97ab243c5524a9f953e39aa5d1c28117462f2e36f8a3c978f161c30c8615116617948148c3e96bf0a045208b5f147d2ed623d85af268d2e8e4b68b9387522902474cdfb1c2a096c74a48bd977a41140fe489591d21b8c45e446d88da22525c8cb91214e37ba5c8cb91038234846df4b9197ea06fc6104b8b9716188c6ea8dff038230ca5c5ce011bae070461a4b7996f23a4c31a8e9096f318ec3208e9696cf2d9c74a86231d252d9e317863b1d392d8602c8d4296bf0ea44b64b0f980e095c6154987930e2c3c73681bf1ba52d7634d8de0969b15845a64aa18f9e1f4c7808ef310ee2a846d18e1703b60622550caa10cfe375c79b8cb495433a6479b8cd890ef2a8461a47b180b244c2208ca2310ee10447468e8f1dea30b2208ca230312159c39d83950f622d3474b83ef08212d362cc8ec91c35097612e8b4c96b33f746f74b518e0a19340eb455d8ab215746ea426397c20964603425d84ba32e412b8cbe84bb098c12e8de2969f0a8c15d8d10969b334c6fb82591c212d2e7a78127010d2d166d18d9904b232d2587cb0f130d28ee8688f5c9457385c12f8e828f6330cc61a87b1186121de6ea8dd71ba62fd45158dce83af075c6e98bf503c636fa0ebcb4503ae0764618486b94761b8c51e43e18d9219d41e3816b07c221dc371886a9693200c3bb830b12992d1673681db18412d0674c8e1704c2336259fc50f0a2a3bc48ef91e100a6020c083840124f50f861f08fe0961f07340e18dbe961b2d9c7d04b0b91f631ca584cc9918e6096c63b4b0582d620b64b6887b1059208e4118c9684cb323c1328c9895ff15fc5554a2394462e2a57ec44b08e92b961d48c6495c321ec6324a239446070c0e78bf488233a7474b8dd51c3230cc6ff855d0821278e4f18db4955715740ed91fb0cfd2a866038f3717c12a766038c3504c22f82511cdd3186207046fe49d988fe3402416c82d1a9125b64ec896d1c02095c70d49d99c223a1c12d8df6938b45b4238934a930f37f46cc81d91bdd25b6132825f1bc516662ea85f10f62158c6e9442d885a11d21f0cf790b320f841f2847491f732641338c4a9047324c20d8c908e933cd42c691e119b602fc619418f9bf62ffc05f8cb882d705ac7008de304c232e20b5c16b17ae096c66e416b9c36099c65f40a7807a087c0518e05011e175c3a48cc080cb075c0df8c1123c2379a017c0a7005e1a540b58e3b00ca063c71c863513ba1b2433b86e30b0a208c5de858f0a9e08e411e88591085208e48280f101ca34220c7c0a700ca00bc2c3854f04722aec05380650b0e153c11c823d02d600bc2e286c90cee420471a818f11f5029e017816b00ca1b2405389870482) (ReplayFast.packedGroup 6 0x53c3118169047e06ac02581a70ac2185c6eb86171ce20a040dd84230e6e1da46c1887b030e3a1c0898e61072e0b4434a83148c2f161c30b456183e20a0c11f880916cd069e29a8c65030e31bc0898015037600a421187390e0215820b4c14f0c4618ec00a8281050607d40f881bb043205a437f804b0ea621fc6eb8e710846360c398887b066625b40d38e868ea7012c31d81f1037638547358dd108461cc41998caf10f6242c74046ff985e21fc61a41698c7600540dd816900961d042ab87530f96373c65a8da300561ebc37f85768f97012c01484230e721c042bb47538376354465585f71a711d0670a8cd71ba217de3d78731084505a65fa8be1180e30bc3d785570e620624616414f802a0a0414181f1029e17dc1408169219e39820b4c28103ea31940c3818502d239842e28f290d920c845fd45f7847e3cac4048b0a8a6b324c05f8c4a8357202461a414f802a0a041418219022a053c2fb887f014a086414182811e5607c413781bb0e8221ec0c287530f0a368c708856308460e5c168873b167206ac1ca853508ce38523c2c2570bae373414a914b1cfd1d4e93a82570ec91d060dd86939a7235442eb829522962aca2fbcf2b03ea098e587824790f62faa0a7c01505060a0410c8f2b03ea07c40dd8b45029e098c025802908461ce438082470aef061c089856180e610b61f5847a829f158c1408f2b03ea07c40dd814f0052108c39c873b0e020e5412e8cd704b2385212ec04b05023cac0dd8247030e044c03980bf0d26175c65f424792be32aa0a7cbf5185e2f84603856304b2175c3d7890f0e8104565828f2a818729ac3fd8e3a804b091c82e4015802a00943648b8b12b5009e71d8de71c72389c6608e050ab22d72012c01504ba009401380c30156053a061c3110157291c0558e3a804f030c0128015022a009a171cd59198221e471941158cbe210c08a81c1001e25fa08ac6c90cee197c120809301460b8c0078ab50c2216442164027804a097400a8b0d004e2ffc6f380bd1a9232e48a2936d075d009e08a801504ba00940138b0d0ac2012c05e83b5075e17dc2bb854b19b517de2a589768aef187c10f854b139227a4123888a8ac3009c5868c331862156430f83b5075e308434d8c2717c2152e8a2936c822b005412e80c3161a0094013861f022a02f42a5418b9e36062a2a5c65f0c3e0ebc557837f1f4a336465a8ccb0b02093634d8aaa822b30cc11c8241012600bc00283b5075e09340514027805e1b24586861f1c76304471c85590a964a4c684858100960ed4713869b022a29cc2cf8adf124214943e5817d0e0227b42fb80268a971b241208dab0cfe1cec3d5857711e9030e012825d002a19645fe875304ba0c42012c25d002a00946ff8de70c7a030c3c28310818700540128bff1bce152c32580c31bf5152e0128e01002a37fc6f3863d17fe097401780050a96175405e8cb918e6452c6fc821f0ac21f546f1454b9bfe3bd46cc402584ba00542a580250f0b1d4c2c38ad50d9219c433a88430bce0ff455a47538bea00bc125c6c90cda19dc53885252301053e36486770cda053c5364025802a09742a58025157608e42f3824b0c962b541da83af155e0dfc0c08807024d092e017800510ae20ca012c0250a96097400a824b002a196c2df861f0d9249ac4c784748497092c3c245f782722c0a125c02f0d9219dc94980af01ce3422012c01504ba1d4c32d82410aae08e48a38025049617dc6194753982236ac11c875304811e165eb86c88a97097400a854b062217d42c391688beb24cc4778e3a8a971e142fa864b0a96239a2fac86f0f0a187c12e80150a962c341d783b5140617d22a5cff50a9521be3c2854b0c3e097400a802f000a21bc32588e70c3e00bc002803d043e090e603824304fe1d44780914913f521be5ee821f143d1e1600a8c110a9609743c28c7b0c9638dc608803d229209d23c2c86f1c791d4e0148e3b0126187c051803f10ea3bd471a87391c7a1e1432583c91c6d152e00a825d0a961d4c61982410472024c06180a31d26192c1254753802a09742a58b0d12ba0eba126c02517ea158c75787330ea609fc12688db17c1257600a825d161a08e41209147004a00fc2fb824b0c96179c8c3837f244e17a2125c241007e092a2fbc61f17ea30b42b18eaf0e760e542fb85f108361754617864b1869152e11c82411c4e36ac2a5914683931a7c35081c88eaf1d5c6d541c99ffe01520e3cba70392071c61848ef8c4638f2447cde714622ffa12ec88f04ba23bc5ff80151bce37bc0ef90c71bf923be00a825d1462379a12ec88f002a09740e241cba5261b220e2c1cb038e07120e5cc110396389a447c015111e379c6cc81d11bdd223e00a8757136e36aa3abc1bf037a389a203c3310eae36aa1fec7d710c1097601b81c1a46e1b2200ac25d12ba1b242bc93110382331c4ae825d0d9215ec2bc819117de00541fe932d148219c49a38bb50752068434f800f0f7a47e451b8c8e87fb00546398c8303962f7212ec25d0382331c23d801507fa100c2008bfd130e223c53f932c87fb09744ae81c1198e11ec364801517262e4499686710cea4d141fe8bfd0d561a2c44743fd847e06542d7869f0fae08448fc8a371b6909764ae81c1198e1b2423d866d07fa100c4c3825c87fb19b45c8825da65a19dc0a780ae839f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c0fc821f232e029a061c18b0115029e6f38de319720094877832c811700540018bff000207dc01e9149000600043c44027a2c61b32001c001000608f4013861f0bea202405540278002000c11e8027014e12a40458258814f022c0008003002a06ec133408b8002000c1208027002a07cc1da83af0116012c9b6842718f6239c88c832a81170004001808b004e090400a83b5075e4db421381f318f6239c325832a811700540008003048207cc025c97718f500ae0478990800700ac000802f000a00540dd82650156000c0008015005609940fc402b800200540ff80a7004e00040178005002a06ec08a803d076a0ebc10f80c30aae028c23d808b011e0fac01288630302044c025802b0c7a30cc05e8cda805700ac608404b8486012c015827f0eaa1d4437a8f01035214dc05e818d197d00ae0258e051c6a330401587af15c5030e00080c3022a00f4053821f0146023c012888517aa38da053c001002a029c0178005031607e40dd861f0005062e00082650029029e30f8001005e001400a81bb014e07ec10f803d0315029e00a85c31da2009c0008ad503762fbc8eb81f7007a087c0518865076a0ebc0478095147600946c488631cb2060483980a70c962bf2053c885048d009e000802f002a009c05382411cc2095c0f980ab0d920f840028275965219dc131c0671669095e01380a71cc2000411e8ad5002a095c2fa80ab0bce161c2dd826284af009c0538e61000200540ff802f000a2ca4120823d15aa16c42e28f0510462f742398427005e001445f86c90cee2ad47f08b350ba621c471a877b1d1d029e0008ad5002a095c05382750bea02ac0f985b10b7608e42f387d70aa22ad213ac015000200bc0538005037609940fc8003843e465c001426583e62552131c7d70aa23f82053c257004e000400a80a70156433c06140a784ae009c000802f000a00540dd8b2903ee00f410f80a30486023c05385c5208e11ec2f4917484af3984013c001004e0054131825703760992133c26718f5099632c823d0cbe353430f826484cf325464b8c4b22e2156461342658482467c63d8c91192a312c8b8893c84af000412b82638002009c00a85c3048207cc12e864b0c3e06ec23a8427065638ec6088e3d0baa0e6436a826705c509764738c7a848f38ec6088cc11c0a38dc71a87af0f060f220e7ce3b1b56304471b8e3507da1d82013c61f000200bc00280150376073c123821f04ba000c8a2934a80070094013827f0eaa1d4437a8f0104c61ebc66d8cd923de160400181a884c7385c4948cbe84bb00f430f802f000a062e8a480a7807a090c01280a703162722053ce3b014e160471c42598002095e0ff8014848f00040fc8014839f073c01e9149002a000410f85c10b7216b4012803d005e001456a88651fde1b342968a9b26322a52121c2431821073e000895b0229053e13a8e36822b005400081f680f31dfc6ac402d9e5213345de4001802a0a04016811500021efc0a78dfd002a1b246f78d490d36061c0d38bbd0cee3af484b847b194900b608a8001002a35240c382291bde36640fe81250576340a000c0150502000408a802d043201e2016c001029e091c10a8f2b005a045400a825718ca21ec0c3807d00f6099473081cf1179095e00a8115000208540fe4247805a053c00081151e56325447d8c65030e091c8b881a6848f2ef40e7c68b0a9d069e4988005167900b610c8001822a00b40e780150502053c01680011e56319443d8c8f04ae31da016c0150502000408a802d00f3325c31a8c94805b000464b814f002a000408a81bb1e56366c5ac85810ab21a6c2cf87c70f2a00b47648cbe805b096463b4001802a0a04000814f022a00b40e781a71c3100b600a8115029e0004016808f014a09bc31a8f2b07c2091c226914b01921c243dd90b7105a10f423c80b500f213b42738172848f18d479582290376465c123869310f61e146d18e15084644bc342424784c63caa016c02d039f2de443f8bfc805b3cac0d5880a8003053c08a80150002336c14082290376386474b858118721d0c3d582590aba3cac5bc847b07d6168c34a86e4800300541408229029e045400a81bb000200b431a85810ab23cac5a2842300521ce439d8701072a1eac12e85a1085a1d02016ce1719b217dc6e9400184de06ec0e786350b0215641238f2b168a2d6434d859f0f8a1f1c19987331d5e0004016901905ea0be44dd8b39129601f495f8f3e848f301c9238be0839f30c46cd8dd3006639b415d82bd05461b946928e9b1cba035c33b80f4835721ec6bf418f848e30aa0b4c53517b9053e1418014822b053c0c78015029e06ac0b481f11b3207d45ff8dff037608fc6f185d7022a21fc0e78295229629ea08ac015029e37fc0d58283022a188c70041ab850200520b4c015029e05a20c7c21918e505a60fa8bff03e236640148dff0376146c14187390e022ffc65c8049031e15dc6a4414f82d2053c64b4169802a07d40a78c33009607c46ea80291cde06ec1418281043238640b48cdb03560b44749855710fe21d474e87310b06096c94f42d19b0221ec742839704ae11bc54b41ab829e00540f881f51866375401482830502086470c816919b6069e79582571d0a21ec6c041699baa06ec3d782591b8e1cc4372867710ea1714840414f802a07d40f882830502) (ReplayFast.packedGroup 6 0x38e4713869b10b1045602e803d0002005403cc593072206e2039c001002a164c013801100e6287411e40738002093400a402980ba000400a8593004e00440f48a1d002208f4014805d80020054013801104822abc2c983af06fa099a00ac0010022196432d801502aa009c2b781e90b1a0ed48ed8ba900ba3d540c080730b9a2e049498f2880e7072c6d64015802208e40138001002a0ed41d780990cb216e42e181bb0482196c2ab858d0c3e045200ac0110cb2000400a8240804f004403c865f000201cc01388f902ea062c0f3821f0095062e0ba80790022256c10040278002004403c865f00e608f44438175047200f40f38593005e00140c986c910ca15e40518fef004e1e6436681b90a5a39640c58fe114024d7a0c5c239150e44a46068e131a0a18744e489e912a611c446e417f9ef22ef20bac00100e646a4008859302ea4784025417580020934039407980e6192c0ba85c10b72004400081e904722abc2f381ef0b26064c8db83a11812155428391a303721a3c0088001030a28e403c417580e6004400091a902ea1fe4025417580e6192c0008593032605d48db91db2346005c2838c0882eb00447fa8238829f22140a78c1080e7004432c80730002004412081e90382001c8ed415583d2100c01b922c822b05fc4848c1117ea189c61a407380e6087c04982030002004432c865b1212163401780050326434408a85c10b860e843648bef23ae302405185050a0e147c29684750076062c51c926508762a1c0ba8187119a12e414586670f7a481409f81550e321dac1b8831e82eb043c0ba812b05ce13ca0c5c44b20e6061c03c411580221964061c015000101ce0088659047200a601e800103d20e448ed401180220a04014821918ca01cc000801103da1b240c38e610cee090c045cf25211501ce141801080bf061c6324011800200a403992e500e600445fe80290512091c10c8215192a31bc0ec8c82802300040148ba923b6004402e805f11ae16340398289011600040148ba923b6017479a82190a6a029c3468c370a1a1122053c58d22d1022e61a8b6916d61b542e48c2b0a7a0df41094073800200a410a828500e62d442c98b0d036a005c55a4073811601840148219050a01cc00082150326075c58690271889022e0148219050a01cc00081930116029c51c873d16c214ec2a185450a8e4cbc7a381871fd61b242fe867c814f00a410c8001014e47845ee40a7850a00a410c80730116195c00082150a86165c2ca81af014e030c004803504263ec40c28dc88187020c03f8401020e429436691d70a0a49ea053c02904322f72045c001005208545d791df03622dac61a8b6917c201742e3811504d230ac654818709e2075c586407380023cd446b865502d100a60008073005208fc0f28593036a001c0e04085810a1aaa039c001005208fc0f2807317fa022c0538289048e00a406181e31905030e0148c94814f0004014823f03ca01cc0458285014e02940308c3d129e030c0f18e711c16097c6ed87650309030e74c81ab1455029e61e894f1682078c138408b800200a411f81e50116029c1448aa90a764c42053c02917b9022e0008029047e07940458037155214ec0d0408b850a022c0c7894e81172a744a74073800200a411f81e50093476c003931e8053022c00082291baa029c0dd81ed03d60a0c1408e971cde30cc33f869b00521ce439d87010f56030c0c5888719b610b402480730226061c6c0418b9d2e2de474983f10b49030e74b8e9d17fa2bfa053c001049a022c0c582291baa029c74b8bfd0512030c12340a78452029c000418b8002062c382864f235230cc74980bf19b5062e142861f045237545e78bd100023a740c58e970cae15fc0c68c331de22f648f091df020e10045f3418b8caa1d2474940c383b239ba045c0010116164c06182810315022e114800101860a040458ef117b247848ef84ef020e165c2ca90a50d9a140c0d4408b8186022c1428bfd03ae091e140898504964cb2061c08b0002030c3828257051209940dd81e500b2221c5bc83e104b2091c349426584ae00040618705011609943648e610cee237a132c0010b260992133c7990371099630a86191cc2179476c844684b3301c5fa8c31185e30842eb85630d36119c23585f3205e169212bc28301860004126c59303171e640da40c3811600045fe80c3051207940f5818b1e56063c12b8d7f1b0634e46b6857f0499095e02c8247830e3984121cfeb0fd206e20c7cc07031e30d20c5c08b0186000414486c903d607945fe83e11e562a740c5844d0cda398433b8711216e1edc2d38f2115422d320c5c18b19ba02fc74a418b8316119c66b82611c29030e141808b0cae000406180590e7a27143d88baf24aa165c2ca82290a5e043c0eb8b0d13b231120c7c25f031d030e045865704de000411480c31de22f648f091df00662cfc083840123ae1b340d4c50517cd030e5fe80010f32030a0c5c5d50352098466c818b196906a66d18e170317076c14a40c3818606d42be811503163a646eb818d9556076c34a8b0c8317062c66c8cb503b63bd20c5c2611b46385c555869b24e904560eb886a818721dc61a874b072a1662053d1db000e00448bd408b800207b400ac79923b5000e1ca8ec88003000c63980031bfe00046f3863d005e001400a81bb0186)) (q (ReplayFast.packedGroup 6 0x4324800683570004003873500524cb40d581bd807e06262ba818883574cb439a818b8456261a0c4c03f033e00dc0d0417f800a22e2026c109269101161df83c10a1500460bf8c4a800f00040038221002201140fc8045002200fc0228011001200a49968001000e06542f08861009905fe63d80c1192501360aa804c82df2e8c36e80f98dc62d5205ac01d02fe4d52026c4b70d4901160008007044201140008007002201342548225071e23c40948c7b193231cc05a832318950136022804d00023644003821b11e204a408d80791ba238dc74a8dfb1d160624127873301f239aa08dcb6d08ce0f82026c04d008a001c00085e1032a15a43288f971ef2170400085e1032a2d2a05acc7b18e606f4637404d800217fc7304045802207dc0268029002200f40228001000e089405a825c819f29c496d891e816b000411285690bc20654025847b08ee4d142d783f50a5e12040e284cf086e0eba055c551152501360088029007a07dc35a40458052004401e81f726590046000821b000d00260d581c0800f00440008007045600dc0c580ab0aea06442ff8009248a17ec1d786a51db219b435e86c10ce212dc7d58547078202cc306816f0fae464c4758a0100fa046c03140098022431c003c029031602ac00080110aea064406781bf046a1a9476c81ff243619c40038009001e01140268abf0bbe11ec22280b502d106fe06780ab0b8a00440f88029037d033e01480ab0022000411a80cf0af608ac9a3825c831b009451f40cf819e00040088029015617ec00082350aea06440c6825d07f24d145da81c50d4e49140078f06838b1a241fe8f78810b00dc04240838b8216fc041418b8156000400885750322062c2ff86a50ce217ec25b85471525067e0e3819f1bcd062e05580cf002200a40c581f30b8a06fe0df8000831700448638029031506fe11a847b04b9062e067818d0d6905d664c862f192502ae0008011019e05d40df8029046a07140dd80ab03562d5c0e5919f0315072e64a8c9322e2119c5b141c5800200440678175046a40020e0ce3d0c5238e20dfc175218e00420d5c6310c863a620cfc1c7033d05d601480cf002206a412e81ab193218c423b842702e906ae0678029015702ac90041a9846a00020cfc1e117fd06360e2888e831732645848c91192a320c2ad871682eb32646398c7717ba17643bd40f3a036258a067c011006308ac0004015963a113c5974011802a08dc00881bb000200a406781f703f20ebc079886324c63644478803102ea2f52094c12902eb18bc3238e3c825338dc3188e94819f00a40088015046e033c09440f3804a25b405580f304aa498c0fb416b8b8207e2067c08f109d01366c59071096d005600a818b02e900c60b58d931bf6374470a8e9519ae3a2c73585830bb246ec026808d076e00c42b3873f0e8e1e3c37882a3041a19840678e5b062e3cb20c5c281002105d6582884480af19043178e98802b0a0c008c011046e00540008029147e00944b680ab011e015c0c5817510b609dc430885f0bf618046b48f7911d211dc471847a831728fc13b831082eb2ecc1278bd282ab15c499e4011802a00440aa8a4116be0ea44b68bca82ab0a1400840158022055411b803d007e00a400083b5075e005406182550c62498c01288f117aa01e20aac01119a20ea40aa86d5002905567338df7037e3732063c6db12c9004601486b5002208dc014803d018e0144094c0251089031e01f803d115e01e4061827d0c8e119c5b640c38eae379a055cde71c0a096c71e40799c6e031c6fd403f83aa379c8bc8e38807b101c1988de680230044014882d108900be0028812805317fc00040279e0e4092008c16b108a004443540159c02375c0df8e70802300043298986800300440138241047a0054017800125ca17d4014803f002200bc00a8001004e08f497285f5007a092c12081c1000e00dc8ed8072807b004401780150002009c11e92e50bea00a4120803d007f079c02583b501320eba01ec01500220004013823d25ca17d4496831104e631ea013c001007e164c0138015002200bc9728239007a07a40558029076a46f445985d10c2a17942f18913155a01e201fc0c3002217d400a8001007e087c1da83af0122045449686c90cee2664057411584922542068c58d0b2a1fa47318244807f004411c8093004e00fc88b8200807f004400a80270472030c00083af076a02441e380d1012606ec0c981ef1812028c283803f089222140e740d18d92024c2a18545222e1092061c0110bea00540178029800a2ce40148e60804f000412680d1004d0256496831104e62542048c05902da4952039ca131c72389c0f18c10804f009c06180110bea00540178001076a01941258aad23be0172032c92d062209cc4ca8daa80bb26946d58c1103b638e2014c2750d91009e00a80110bea00bc00288bf14ba08e404980010326009c0eb930705ae014c01990090246008c094848524ce3fac7304027802217d400a802f000a2974000858d0fce36ac0328e26802b0004013801100ba01cc1d7801503ce00a41da854b0095005602e803d0146025400e801900e6067c0488027002200041da81151eaa06041d782e506fa00a455680150a96079c2c9861f005e064c36491d71fde19b46c480af20f204c4268815513d20ee43ec41559c76) (ReplayFast.packedGroup 6 0x3fac35581d709da28fc117847b031e05d46d8402785020022012c031001300042ff8007001200440008025004e1cf42a387e500b2476c0bf8e60804f3fe40154025800e0024008805923b60094004800100e617fc35a40258052001c008800900b2000439e8baf23b616540df86a51eaa1aac35e86c11dda02c2004c0070022000400480250bfe079c0158e60804b00042ff80091cc2009c003801100b249540128f5524c9009e0048e610022001c0008025046e300402c90e9209900960d48029001239840008007002207a42ba805903260ed41d7936d22ee05b429792270162228c04d825d004a0f4c8b1847f1eca36241cd85550d6e2912012c25d08f6046c82b4009800217fc0038011004e079c015805903de090c35281930002017400488f3004a46fc019808f24c62324122878d00a613b45f34025800e009c0f7800100ba002400881e7005623cc352867702aa01641218193046e17847bc802480570ebc25483b5012208da013c01100be4994500868d000e06b4100800100ca055402c819300f21924422802b046e3014898847b02523e5c2588fef2426009c48d8a2d0d722c7a013c15522ee009c3608fd7030d009e297805b004e177c22240798022017c9328a01000e06b4100800100ca05540c98649005608dc048847b202a246c09492f5163e03ec4a5405f800e004402c81e904860004032823500bd019602c83af076a0264048816d046e07a4121818080571784600802b015619aa029c8f30ce23b12025d1e10b2a014c8ed8243181d004600085ff000e012c00881eb0e0a0f1c02991db0fca0004115821b02fe4cb490081c5168207641384011800e012c029800100f200448f091db0b2617fc004809504420192008c0010bfe01e4730804b076a0ebc0de80790002480408a82250022112423d809f00fa29ba03cc0070096014c000807923c21f948ed854702fd01e600085ff000e012c02981ef0486079c03c80d1048a28040dc40798096001c000805d078e05540f38193046e00442f0847b1ef2398a02ec05303de090c35281e70326176c2c988731e0e28040078080809700042ff8079000e00040a780a7009608bc0008079029e001c053805d2659012e02581e52659053e000814f045e00040a78007033e00041128079022a48020a7c07903e2398208dc4ef030101e600085ff000e000403c811b051220dc42281890096089408a411b800205a4117811b029d05a60b4811b83c2001c0c981f7000101e600081ff045e0004003811b038e01e208dc1ff000208d408d82810401046e0008155044a001c0c9858d03da17141d783b508f6011410681d50bb6046a106c8630c9204520ffc1690002001c0f881c7032607de30085fb268e4d141de8f8c838f15a48ed80170bf6071a0f8c2810095079611581d682ff064c0aa817f1ef2305a02ec04b046a01720f0c00703de07b42e2847b029d07561e38007000215a42c681930bf6046a0e7c1d72659072e33189dc838b07146eb41c7832616342e584ed019d071665a82611b45009635584ed004907060638960837f01cc99641bd8002001c0cfc593033d06ae77d8e60833f176c30a4015802a117c2288b18831b001456d418b8db62c820c4c1930bb6164c45985d10aa905fe78386a482cb11542338b2e818705fc41740b5967600f600289de804b0f843718c7513c1001e05a8025007a00a400080070bb6192430a858f018607fc0fc86ab177a00dc27690448187000400380b5007a009401485db0c2a163c73180c308f60042061c0070002192405a80c30079046e2aa8f790ce23f5c0c04027912a23cc01340cf9e0e3baa061c23503f102d601e8281000e00a400085db0c2a163c3248025045e2ef402f403f9526009a015ca9320e10096000803d0052398401f8025000e19240159119016a02160e58b56804b00fc0148001010a48041108024810b06fc01f81f9007900fe0148e61050200f60148001000e176c0d5803d007e19240618051010a1a2c30a40c38002001c01481ab02ca00f4061803f0c9215d40c885db033e49142bd800f23223de40578bbd2232000405a80cf14e229a448f8e2d14c900fe061803d02ca06ac01480070002192401f811b046e46d430c911925e6110c05a818909da23920c4ca6914da29942b9872e8237465c88c8001016a29c442f80cf16de2994309846b1d2230bc1f78e8a819f176c27687e126f616440c540c382ca00a400380010d6a030c0c486490001030e35a8649007d02d605a86470c8238e205ace370c863a4201ec165000200f411a8ff9009500f60df803d02ca06ac0148001000e176c01f8079023611343008477268a11ec297843507f6464406184f5046e02d40c5858f0c361a8c5de86b70cda1b0405780cf179609dc5dd8e5f1ab1062e0e286a30ce20ff478340c3805206fc0b2803f0186000208dc02902ca000400880c3844a063203cc0010096053c9a38eb9242500f60b2802900021ad40de8165000e000401e8235009623b4008403d800200a435a8165007a23c403c811b0c8e030a0b2c007005200042ed818b0c2a163c30c844107ca44640df81ab051208ac5de8b930382288c52086a50d561af436088c502ca44f44f141c1810e490c27680390809062e0008029037e062c1158987043631520c5c1bf005200040c586b4837f))) (q (q (ReplayFast.packedGroup 6 0x1edc2648fdf216e0f0c2268404814f00cc09f8525000a03ec1a380a7000a4dc461d87b702a9029e0538ed307b1032e0198031000a1c44065866d17023fec8f640cb881a1c42062c45d015a09cc65040bb879a14b423f85bf1df619dc02380511f0e1df204cc79d0481014601083bd10a500ce018836f00660a04018817d242d00ce0188e9f02fa0144062805110c602ec01980311d3e05f4081809923be032c7f1932c819700cc4954099826604ac76e84eb1e66173c79281b10956075413b80991aae0b3c6a24051817600cc018817d020614c40cd912502f22fdc28b80cd00a2032c0bb93331a6200dc94340cb8196173a066c03102fa040c89280bb006604cc0958edd09d6173c07a804102ee34c499640bb80623a7c0be80bb242e03161d28d64817700c405d80611e3a037c0be81030a4a066c0bc8137014a0ec41d9834104de054c38f87090189032e077915707ed02ae1a3800081331b6c52540918c42390a023c68b202100ce1c080311d3e05f4892814502064be40bc83b305021cf2018c005008e061c06580330122038404c803119da03c429681e522ba4d5c90240998122038426f8033000a011c0c38f47240a04fc86e816e812300cc002804703c100ce0658047012202ac04c856509be00144d5866d0066019c7b18ac711361ee2019c00507b22b140198fba813307dc2338f43013102ae0488005008e1494497808f21c224e42b2894700ce2512048c0cb008e061c0878f470d1a17fc066809109d20bfc13c852d0cee02ac77d4091800a023c34680f11712024457981131dc2125c3dc866d1ef6412407b8a4c822711ac22e8aed27062bc2048c4df0a4a001409f8c89068e32ec86e846b01222c5a066c005011e149449c8e550e3a30ec3d187b71882250c805866d0cee43dc4a340cb808e398406584df000a011c06691ed21623dec3dc8f6303d503360658047030e14940028f470dbe2bdc09f8c89068e4bd465d8a010d69032e023811281573efc7c38f26808f070402380ab028e0dfc1a686b706764d741a684df0a4a032c979892b21623dec3dc8c0b1ec611bc5ab40cb8002038429280af01e224ac07e82f9207e19b416186c90442089462940ab808e070426f852501560d442ff828500021b241a3866d019603f485882f91ef61b4481f87b90fc602bc605852d0cee19ec226845b0cbe3da42cd8683115622a47f740cb86a217fc3648001068e1b6c5608677157202ba055c1c1008e137c29280ab1f5e24ac8588f7b0f72302c7b1846f160d02ae26f85250e3a30ec7bd87b72162302c237806280b311347c44047863607040708381048a051c1a686b71f620ce419d80a5052608dc0239201265a09cc07b806b0e26033438480cb16ad011e11b810f07021a349748f5505e203c479a873d042a086402c804b0d5614ec2a380ab09da0f440234245848a0d440008175868e1b7c0ba42458382038408783810d1a4ba417880f106a200041a3823700962944121c30b00d62f9211bc2811ea908362388408838308341bf8147069a1adc94b833b0422070422d85ff050a26ac296866d015e039c03384971002113436d8f691fc225620e0c20d0dbe07044ab856500ce02ba106c237041a250211bc0af041a019c49d420d868e0d4400041ff8c22183c7f041f789be00147708c890f72226c55b41f18d0e0ddc52441eb8dbe2db20f3cf050fd9079636d8acc83c31b6c4a641d7a3ca2ea432c40cd9ec645bc23380cc83ab1b6c53a41cf83762d220e3c5b30fb900c69818030838b0ad45a741bf8d761c6a0bfc26f02fd014e0578052837b06541eb41a9868612920d1c48507d1048601a8120833f13146c6418f8d163f520c4cb850539016e261805a82ff068c27141758db62c52086cbaf03620434816416986fe0eba0acc37100ad055607d906b18822c5a0a7c6db1661044e36f8112812f040c04b9016825320c400288ba82372b2400289a2804f0d6c0134115942e00144b84113998a252a07dc4d323a9034692683e88157065486a87d0814f4a3c1ec409b88d6119c58b4099874600144a28ac507b22bbc26c90b11ece3eba044c7a509fa219a036c08900da01bc47f4095983a4272048ca0114a9023e06f8efb18e90226089806b00d9021627280e1061e022203cc1070fe60bba039c68d00cb041c177405f828226a202ec6810fe1015e358832480a72854002896e807f283c002896a80670be456240318b6e24da015c30f143500a609c8a04804f0dcc1b889f0804b279c1b98a4c802324e41b9890c8013313c05f8c9e800f31e405f8c46800300040038009004a07ac00885ff051100460048285000e0044004802503d6012c8f0859723be1c14000821b1e6a4804117802900560e0401380570109009e0138e80805702dc941809b088900a60038011001200940f5804b00024cb402c91df005647841158f3508ee11ec200802909ed00ae0878107244e01fa014cbcd175607645e14025800217fc0128009051200947308007005206b400480250022000479a81930d4a055433886c10bf600fa014c0070012009400880011e6a01640ac81b90b2a39843558e6109da211410d822f268a2b84647802700ae0d8497a40279d2a097c70a402580120a1401280110012001c79a8027039e001c0048011004e1cf42ca91a9175e0094000821b1e6a) (ReplayFast.packedGroup 6 0x5ce1a880010d9217fc0b983311eaa4804102817526760d2c0558b10866305cc1a883af0d9217fc102838d006202ac12d417386a20ebc1a986c90bfe3ddc0b49201040a14b402c8173267602a408c81390e4e30ec198834b8db21c2c5aa43398a2a143c8818fee808b17fc364865b008a3da432f8fe10b82179c49343338066092a198cb5301ce3f62195c1eb1e623462192c4f10d6e0d441d79297048e052433a821104363de40678f7515021aac83383238202466218fc903015624fa18dcfef227d0926124884a862b13ac2bd9143246e2baa189c37d06a24a5c35b810708fe14b427590e905021b34928821b05e20cec28889fc86232584019890485ff135c33780e708b106ce3f481b285cb1eb42368b4708c62d4a136c0a926ca1d3c136427f8d0e09fa148c29104110b8e18682f715d1088607084e5061e0882168c6fd04250b3e1438f330f6504162d892d881d301d408240dd81d2037215acabd05f62c4a152d24100c505a61a58168853b25c436f897284cf099c20a905b13150a560be803312390a4e35284ab1716129a13fc2f71f6909e61d6920a808f13b402342758d1613b4969427186ee0de44fa4269951202a45044267933a16f44c4426594820ed2131c1a506ea37c212fc5fb1d8a3de4976425d828a4cea12dcb110db22c4a12cc6810d39095e26f84e513bd095623f84e90a5a19dc8c88efb1eca201436586c922724aac0218ec50a1e427c06980468037006c00680a309e9093e4d189971bda26b2126c27b1325092e233846f1399079e02181e6849309cc13d8ab081e7038408b870f18763f6436c8b56818f031c079424786963ddc89b86c8848b261436f8982846f265c30389dc84433f447659020841713642474205840a3a244ef42058db61b644ee41f7a2763bfc89c41f1914620da0a5d297029507562ee8ef9022604c20a7cd35054a34da058c6db141901660588059015e053c0f8834d03aa02a42ff828513564aec89480e70cda2fbc3bc86b7092e43dc226879f0cbe3da460990d10aaa2b4c08c41d58db607520f8c059015e0d4400086db068e26820a7c059015e1b6c0a741d580ce2a9a0a7c031138102c60188059028a04e405786df24020514269938518261ed48358b5680b302bc058814f069a075407385ff13560a143bc866d0132016424b40998bfe249c1088127001e48dc04c41d5806202c40c083e2829f02bc073803101620d4400083470bfe0a14364866d092e1134235845d100e3d3432d889d03fe2bea09ec4f11ea21a345c081071eb204c402582ef1df2044e0098c48816304f4057806701ce07541a684d30062066c0a781131cb23c9479880b1106e24ac07f81eb0cda125c5ca846f06ea2a920f5cfd711221b22089c14f03aa04f40cd80af00ce039c2698525022619b424784970f3e11bc4958c13082a2a920a7c0af00ce00c40f5413d815e039c0ea834d0062060407892ad19de053c09e411389e20d3435b8f771fae3f0435286c9095e419c3448131041623c40898ec483d71b7c51341d5815e00c40f581d503ee19b40f841f78272039c269852522d6123c24b879f08de304c9c28a8a83d702bc01881eb0cda07540f8cb811fae37d4352838d0d161a241a886c9050e43441d785fb25ad07ae07384d3006245ac24b846f14150756018818106a249746b241c18bba2e020dfc7b7187604e41e5419b89e20df434690e9020e3fac3ae935d05020bc42c691db0b963c946d641778572448a0a7c0e70dbe439c03141458db61b7c51a413d80621b7c4fb80630d0e0ddc07380310a4a245407e82f920761e4c7a040bba1523b6c29340ada5262e2c09540a7857a3392018c0a70066001436d80ad0a5a051401880ad0a5a04f41e78033014e1b7c27581030a621594002889901762bda09ec005006200cc05386db0dbe02b4296813d028b2be49ab87c2827b0c4c44c80cd15ed02b636d8033000a02b40cd80ad006204f42778103006614c4002814502ee06fc45a88b726ae26ac54a8505029e011c52c8f0704e614e437b8b2c837f019c0564177815a029c019800500ce2bca0a2c0ad0dbe00cc0bb40ad8db600cc0028b2b07b204f40198031000a05148808ac5152202b49cf8b22829f19749b7413d8db600cc002814f027a066e0338b36827b00cc0a7800500ce2a540198005029e03ec835813d00621b7c0bb8067116e2c6c45a87b5023e10c4596812702f317e40df4177800a098a0a7c13d07b21b7c019800516da026c0738609092d04f60538033000a2bcc576813d15dd051636f803316d904f60738e028227151c2a686151f2d032e9b7865d209102b622e80ad0c1642dc3da811f0fd610bc27d81f0814f00cc00280a701961b6c46040cb806200140538033239e0d1c09f85251fd21dc439080cb027a3bea065c0050a4a3d1445a40a78062029c275847f006604fc08185310a4a001406580cd23060d1c089818b079a05bc23390c10e3230ec3b587b70a66127c3588fe9211207940a7927b0409044e1a3813f18821edc077cc3b218205ba066c52d0cee46447c383bd024d032e01880a7006614940028e611df619dc06f8b8121c247b2053c033014e234c033816e814f00cc09f8031000a13c406580a722020d1c0668ac707b21cb486040cd868e16fc09f852509a645ac07393710cda1c7461d900b0f46)) (q (ReplayFast.packedGroup 6 0x19dc0578285003648c41a983e3030213c41c680090116081440b8013106222344268dbb11a9004e0078021003a02bc02c84d31036203c91488268013006c04c4007800e0a0403580ab06a20024974868d02a20e0408780af01e20bc4025801300020204018834701ce0c7c1218a4e802701ac34680ab0702043c178877505020d4435b81471f62031c366833b0e7a46a42838b6104ea165c8c94009800e0a04055806b06a200040048255015e03c4009807f0cea45440a2931102ea00cc18f80e5048628dc0a040338066020667f80b1048901fe364822b059d004e0048007050202ac298806b06a21adc1bf8147225a04341d89297048e052496680c72332084410a8013001600840848fe100fe09d40c7847b05ca1a841488209048a00c41ab829480130d44055817d04c9001e055806b06a20ed41d781691eaa05f40b6886304aa02bc07880070cda45441d78863076a05f47aa808108ae0ccc682827700120a92040cd0504ee0c4403192db00130be40e5400784aa03c441b80010d4a1b2473990d10c9217ec224801b1ef21a9c27682e502e60a5c00980190016084c05180810412001c0048261189905d61d482ac82e705cc15b82ab1ca105ce68a82a11a3d05168ce81c5056e0a8467c41419a46344c1508d1c822f1f5c02c88ea81e715042a385530a9a20e2055c3510156060413240ab86a201ac0a2811701e64ba402c8f1701562a245048a29162103ce1a8800100d60e341d782810366050402c86770a5a03ca0a0c38d068e2a2455e8a09149e0bdc1314117828a01ac278835100020a7408b92e91702041c7f580af0cda05cc4d689dd1396265c78b814108d230620b9c24b092e037c16082b70262431c9be8dc2822f0d440a2829d00d60e343348267075e304c14087b50366091412781170cee14b418a82ce822f045c057414580d613c40f8835125e602bc0cd832506a6051402c832b0cda05d41d4801b040a06cc124817313d627d44ff81a505ee2ec4517417382e6082a102c6710d6e0812105ca7114ce224c51e417381ce05cc53e8a07154505ce07381390a524e1439387291876169c3b18fd9091e2b5c2519364828b01ac0f892f303360c9405786b709e20d441958671028a0a740ba83a902e60914102c1051d8a3c1c5f78211067a08f411c9199033a24420b9c66d06a600040dd824d03660a4c34f820502e6268a102c24b092e037c15b8d05176e38ac5dc9195249d05d61a8925d0a7d05ce11b89970d0e09b20a2c82f10322054412889f1019045e12590b681e71b24365822b0d66337a063c21b07520cea058c0e5048501ae1a88001016209bc1428281040a4804996817501e6045c5b18b5504b611a412e8e9f018e0c2c03580e1087d045e900803300b205140f88117255a0c4c0c0411784fe24aa079c351000202c4142820502ea1adc140932d02e619b418686db04423a7c1bf8147018e0cec03580e10436045c07986cd0e1e13e429685a7041602ba110d20106a200040f8825d027202a411080c7045e0c4c0578fc505fe169c5658b56845f0974117827121f508160588285040902c61a8825705b202c4018833106a2095c16c80b100620ed40be831f075e218c7aa82e302e61a042728351003617fc1d78353000219b41a382b501c2455455e8fbb06060c04057870d149e14b47b2867b0fd61b34357831a81630b6412b835105c6006c8eb83af076a00040b98181071a09a4058833181562c4a058c3b9020e0d4402c852508fe14b47b2867b09d60d1c0588a8d11562c0c18d927b160109a61a882d9075e0e3412b82e302e61b6c1a883b50302041c2ff801b23ae0ebc1a98001068e09a44538a0902321c9c2d38fc506c10b6612b82e30bfe0d441d7835302e619b40b490e926ae14b4057805905b228cc5aa8dbb15d10b6634084d71f8a1e7c2d387eb0fbe0b644ff8a250d060bfc2cd84ff21c90b667e2879f182604e417f8eb515ad095e1a883af06a60ed40008173066205f41bf8f5502da45441a58907134e458412b82f901fa1a1c70e8cc305b202f43b387151e910d2e1a883af06620dfc0b98f5522a20ed40b6817d06a61b6c18f89a3135a095c1878ebf051a1d9c70e8cc30e2a02f4811433185c60d441d783b502e606041a58331071a0d3408383510bfe006c8eb89af1336277c41a836f06c302bc23f852d1eca19ec275836086df134c29189ce869b0d4419883b503020ebc1c6810705c617fc00d91d702e60d3423f852d1eca19ec27586db10620d8618d84f71ed249ec23a434d86a20cc41a582e30bfe00040b9866d015e44a423e84d7241615e4606867d0d66116c28f86db132e26b44e586b1028216f439385a70df2123c2458419056e0aac729433186960b8c1a883af06a600040b9866d21d24d5c28f852d066202ba1a5cd3f12e10cc619889a71336273c44f89de8663135c34086db1346265c17d80ff082a1c9c39485a70ec6449c24742e386a20004102817502d20974900820506a20ebc1a9800121d208bc12d8b5700c64e2c5b1425b8dbe0d2a117d201027202a40b087270e5230ec3b186d916ae018c3408fd905f603fc893417582ea0d1c12d417382e60d4400086c90bfe08bc102834705c605d412d42e386fa091a117c3510d9208ac16783510d9208bc14085ff1eee091c102932d0a5a0ea402c82e318c5) (ReplayFast.packedGroup 6 0x26ec09c8b35037a43dc3cf8c132709012e08389bb01be039c59a84eb0a5a3bec02580450cf6126409881e714ba068437d91e10512129a0f3c07d1f95075e59e86db0379072e37181bc834b3fac5c082750ad619c40d2419f8d661af40cf41c582ea1a9a0dfc10f24f506f600383e0833f18040cf41bb935a0a344d141b380663be408b4095812a367c6d282a71b4106be89284bd052d06b665e917e8357179c0a4400f801e0ce20d2c00f063501660078058833f003c12f419b801e07aa04bc00f012d033e00780ce832f003c3de4193801e3eda0c7c00f1fc1060600785a882fb003c7ab4127801e049a0bac00f1ef105ce007819e82d3003c2d54111801e04420b1c00f1fdd055600787da82a3003c783414f801e1f420a5c00f1d89052600785548047003c0114145855a35cc96f8dc8828312cc2608132827b245c17b8305061624ba094c185006700cc09482bb057d04a66bc82c71a6d045e08b8163029d045e6758ced05463392019c03319ed0436401877714bd042e085897d05ee267a085c30505ea25e2075c0eb191a0ac463e40eb85463202059cc151fae03c204ac0951c1e0a8c7044095857a0ac4703408593e62292041c4df111101466dc8ddf054e370a023c00f008e3c1a00fc68d07090036042800702162204028800d116a207c073803121ce20f2006c00d000e021440f8051006220f4085888101d623040c881970cee0254059400d800e021440f8051006220f4085888101d6230400f800d0326065c076808f0306020c67582d319cd042e003808501d623040288191003e00340cb918b0ffa137c40f80ed011e00c4292883d0306443c6758ce506820a8c44440eb8db60142059c49b01be0f741a08286810b1b8c0284083800e1ff440f8083010a2302041c007103e007c00680ed0ffa107477d88b480a3001c061401785163e62007c0070742001c09486e3001e001c41f80311041003e00784df000e0ef43719191116e22c483581bf1041003e003800f0ffe00143fb400f81660ef48c8810d001e005c028908302562ef404180eb0a9a15442a985470a82045a059c3bd232213c4059852f21be15342a885530a8e1504094810b1142001441f8883213a1f5c60988bf0f6a0b6c0aa410d821205f4085c129006210e2084c007030903f60a2800081e70e7c00040eb8aa203ca06ec0dd13de0d9c54140dd86f60d9450240c781fa4322035c26f00d60202058cb27000a272a055c30d14b5029e57c8005135d01a642a8005102101660ca90f2808b01a4022847f09d6041c93d800700b20d3c8eb8e6080d3001c022847f09d6041c93d84f70a620e2405b85eb17060c744634059808a1a44275867725d9011627581070a8a029c02280ab01620114003852d014e0c5402c86910a92151c025810709d611fc35b8069018e0cbc14485ff23ae08fc2678eb31e29031e35b86910a8e052c1f384cf23ae0a22058c045014e13ac0838545069e02ae92981d50935011602c84eb08fe041c27b86910a92151c02580ab190e0bcc298850d0a2206bc05b80dd004601141168217014101160538059000e041c34880ab051217fc23f84eb09ee011464340ab800e1a442a385450a76012c08384eb08fe0bbc5f38511238a03741a781bd1f31029e02c86910a8a041c0d6884105de029c1d493751f51029e02c8107014e151434881ad05de0a0c41592530cf23982053c0590a8a041c4208691035a0bbc141838324a606aa04cc34715e9024e8d789e680b30164348810709d614b423f809317ce164c0d6858d0a1e0c5416b80990d521b1c2ff932c813319dc36186592659024e02c81070d22151417882ef0652494c7d483a723a20164348810705e21514177832924a6029a02cc0590a5a47f4025847f09d6041c34884cf07ce01642a485470a86026412082390126008c0349186813311fc27581070d222f9c2a2852d062a0bbc04c80ab24a61adc10340ab820e029e23f84eb24f6012c296929c813313ac083847f17ce1a44177884100b215142a1823d065e3c42048c0911c7e391c3128e488123024431b862b1c9502460488e4081033a94319863f1d5501ae31686451d510166025810709d614b423f806b044a0204575805924e102062ff8677000e3982035c5ff000e01ac03fc6771cc101ae08384eb0a5a11fc24d8aeb03ce01668fb927a8097041c296801c808b143c29686cc8067029c6764021856234da00ec4eb01d649da00dc997130626b498a89a2802744e489d810b05d9002609c87252229001e1a88007050a17fc0048b25002600742a6886d09c1004e0098007050a0d44004806b0b823d542ff865903760f8c00d923102da0114364867702fa03c40578001164a454443186750c3e1a541c781ff00420c7c37687f50f9211d41f586f30b4a179c66780e50542345a010c351000e0a142ff806b0026170432c83e30012006c0ff923102da011422686c90cee05f407880af00023d54592915110c619d433690b7092e1edc2d38f21078611d413a86f3157e179c9858d05056e0aac65b8e06802701ac00382850bfe0d44364892700122c9413c85e71eaa075c1f1923102da19dc0be80f1000245444318d05028a49ac14f40098012001c1f1818100d6001c14290e90d1a0d442ff86c90cee04f483e92931cb23ab4885400980d60d4400385ff0d92)))) (q (q (q (ReplayFast.packedGroup 6 0x296a04dc09b241d075e904916515b907360e681e317d906860d089f914360dac56641a193f22be20c8c5e70cb100de01b847b05ca2df2057c3ab030d02860578af2806f2d0c0c88225045e00dc8638233043a29dc00389350a2e14542898483090a12fc260822b046e068429d823500ee008c0508b7710f20cfc14d873d03ad08d60038234846f001c03e8235830e2dda119c22f218e120c23f84bf0966274c49a822f218e11fc25f84b30d52136c1198488845f08bc1128b76846708cc5cc82b7179108ce15c82c5171d08be49a8007045d08ae24184851e5a08aa117c4c11dbe061a115cb7316fe0acc5bd4225846a145428282310d9905c60578947000a2402075c17101d631b2110c0bd1b65086e2758096827713c48564039827616fc23884ed0f4200e48139294816f02dc65642078c22183c0a841ef96e2407421041a38bfe0a0c9cd40c1873a000205fc0bf018106560ca81a2832f4a5c0cb41a985ea06a20f6c6dd12e907ae2848f9e80db072c002806c839f2c8400289c68397212447041bb806225f20dbc9bd00622cea0d5c0e72411068e2c381aa833b0c2417d8173959200c44cf410d839e043205ec1b702e208b46cb84b5012a001c9648cb3017a34d410d8bf0812b02540b8400380061cea04ac2bd054606dc05988c3045a365c111809503a205cc2eb85630c7a17c20b9c5630f9e1f4c7808ef3065a46946649197183d05c6075822082d7304c3da872b0f3623642508f8a825704e40028341213a1c9c61d8f9d26e23fa409580df000e0d3c57981c11df6480a095c341000e0f741a781c082032eb45e082a3178902b60298109015a01948a88007040d034e10a81cb000a29342068a58819b3174157406580a60d3c338867702120192045ca851bb238bc6d782a31c4501967f5868d1ea6494c79291db00c9014e08480d300a6022c0958feb23324b7c9c0408b80a608943368341000e022c066811512924e3433b8b32819b022c0038525011e022c003805301a604240598341069e19dc0788cf319ea18d47958a19184a2bda045c053000e2b42029c0cd0462001c045828301a6042433680b30cbe11340808f5909d203c41158005007a045447b92db00a50406003808b02120d3c3388677004e0e2414c80f119e2359c04780050dc606ea066c08b0506034c0848201019a395c1a781b2819b0a0c06980b30cb2197c0fc80190016033423880a3236e08ea066c28301a6022c005905481170a0c06980cd02d62ef4346808a81d32e6c5d082a317390336066810902023d6c06a828301a602cc2bc800d0d8a41f40b98658819b042427880e90506034c0068171040201ec0664171821213c4074800d033a0336011800d019a3964842412b81a6042405980070256089c2bc817115ce068c19a8012834700341a786770d8a3c240b98bbc82e3211c0098677044a31d4679864319d104ae084812b0cee068a095c109022e034c003812b03d607b2095d2f100fa0404789921e81a7001c2e285c101a607ac2d88171021204ac0f6c47b1a7904ae06981ed0d3e001c1a7866705320e248fc40d38b821a8408480b3000e034c09581ef1e86089463a801319ea18f467441ef816600340788c8b197a3b0c06b84930856008a095c69f0d4204ac96f804b020e42440f781d682571a847ad8f0d0645034e0848007045e034c09590c701b9034e084822f0b8a0c84119919101a508ce117869f0212001c1a792bd040d034e0ce90c701ea034c19b422f8b8a08bc0788321232108be00385c10212045c1188efb044a08ae63a8c50844b001401e89710dd625ca0d1c0f1022d01e608381a30fe601e40eb8ef8811713c400680cd215a022a110cc7118d5086e0928186837f14c40df40b38bfe02ca060c0c117b503760c28116804f009c06e41eba5ea00f40f58114842b259c01e897c84272fcc5f282c7185100866bc80211ac502ce119800d000e180436185fb1cc205d47eb80b30417061c01940c798163df406342098a5e1d62103c85d070e1b4a102ce511b860ac473d41ff823607040ff8005233625220ffc6e1137107c60f881bd88ce11a40de41f1964e11bc59441eb88de11ac51041e7807a26e20e5c9eb14b600f6371803d03ce0c5c0e5815b071e046c346838903d6041c72282f103e21b840de41f18d1a2e047f5907d26b6476a0f5c1e7062e056c1c7838906b200144818183060e35ba01ec6dd0079079e1a7817683af4b4417741778dc605da0e5c2f506be0b340ad838f030a1372045c08b0371047622e860b0239070657a8177800a26b2048cf9906760e0c8cc40819a5e18f4686406b812201ac31c8080813300140188099000101fe3718a1080c71b8c2c2404b83823cca009c007039626ec0098af70d620d1c09f81bd0a4a00c450c8c6105fa3984031894b170204bc33693871669004e0e589bb0d6e004c0318687037a00c450c813901fe3f3c1bc86db0e4e1ca459e8c3b0ec6012c59a84d3172a05dc9b8404b8a5a3bec33b80df0d960d040af40138396075c0e589bb0096252c0de8031002628641a9841d1e862cd2009c68d039626ec0258031143201fc296867709d2004a03fc94b13762cd420e837b1531012e0e589bb009601fc730867713a206f401881848097012c03fc1bd1702072c36d8b3c8097072c025866d0706286454c807f0396) (ReplayFast.packedGroup 6 0x2cc003823b004614c426384c5251214c48e483870201008e35f86c50ad6008c6c492b90a39008e1a7809e803b00740598007001a39844d5818d15ba481409f80230b7216b42e181630d8e05bc296920901ce0d041758128804700740038e611356063490280dd15ba12d41458b0d01b204140a0810d0046038467d8d072412074c24e8d910425036600e800715ba39844d5818d240a12d414580d88253356c0e74023836e00c401140dd800e2b740c68e61096a0a2c141811701b304a424d81b700624824011c0ab0eb50076059856b003a1b1499f80dd0cce3be433e80d90046045e003818d15ba39840a0828301c2043497d40dd800e00742cd818d15ba398414180dd017a040c0db803101561a047f9802324110076003801d0ad602cc362933f0cce19f479680d900460a2c1a081170306063456e920502820384676802b9cee00aa0a0c1e11291045e00e80db01661b1499f8667170a3cb400580190a620b44051823a80471b1441484eb1b2204c200ec56b0166001c0c68add0d8a1afc99f9205027e008c00e867d2412199404c92bd022d02661a082eb036d008e00380bc803b11fc0598007267e003441484eb028214c47b08103013200748818131004601d46af41419056045e42e8387019902f60c3811680a30b9405e82a300a10266759809881db03b41054099813208ea085c10b133e46144c6412f8306318a083c005036e05cc01881c1199a2a5a04ec2cd05f60a341c3885d1c9d0256002803d12ea1ba408a40218042027404a8d40820b060c01940f988f60b9410240cf81f22caa061c13905fd027615e82a7044101ae03580128133027477740458cf619cc022814881030014902834101021b6c03c4081800a0d045648fe9051a0b243b740798062001450d8acd0342057a01bc00f12f225f44bd89810a4206a200bc01300131b8436f8008801f296c0028982801326e436f80050c3e08d405c86771666039c29486750ce2002408a80c3001e02cc2fd814b013205d40a38a970c0e00dc08180470d6a09f400b83830fd20bc200bc047152e19d406181750cee2ccc336811b06ee1b3c17b80170f3e12441b485af1779005e3a6875f04d60b541018016808f13c40824037800a1b7c00780b30172002408a8235013219dc59980e70cda252426c883b0f521b44023400f8dbe001411a80b90cee2ccc073866d00120454007894909b220ec3d486d1006e0264023cfbd124a046a01bc0050dbe08d405c8677166619b4007894910761ea43918529069e3ebc57a400f8dbe001411a80b90cee2ccc07386750ce2002408a8531018613c408180471fd6003c06786c5069e2bd409f86b1020e2a5c303827700f200dc0a1816726cd01e67f584f104ea16c42c681d500e500de36284f10cea3fac007868d0cee19c430f8151010201cc97080791dc606542428b8d20f200dc11d40798d1a13c45df81f11c8614742678d6b086601e2040c61f119617740c484cf0262132c0404107868214a423e85311c8a351c1b19370819f02645f786cd0706419c0cb404780121b7c08a8103046a13c4002861f017219dc59980e70cea19c429880c3019e02645f7933f152e09042828607008e18640de812f1f324b7c8cc81070032002c31a80a318b504be2f3805902ea1b9a083c28b25be466400c800b0146316462b869f0411011e99f85070d6e2fbc0838635008e3e642f692df031e419c69640478a0a19d433b8671042201640239067212e0da475041078a0a19dc69792df0d5a07ac7518211008e0da2067c11b000a041a05cc6df000a08d405c8b810236033c3648107869e2bd40838850819f030c059819a8173001436f82350012045406180b9019e2cca05cc47f09d246442968efb0aca02e402183d5025e02cc0ff86c7037e058a097c6c9033e1b2a067c0050dbe252412080cf0186002408a8235090e038c09784ed0282056c2fd86010389056e27685310d920d3c07881ff172e34a4346810f07fe1a8a0a0c0e308fa14ac00285ef0d920d041a78af5027e1ac40ab87190e3a1dcc3d18232825f001436f894901c609040f78b1c820f181c54b40cf8c3e06f412040098dbe002205cc52d09d2321405c868d0d6e07fa004c005020e252411a80cf166614b433b84e9048200241a9926d0d6e0d3c0fb40098a563bec06f8008820f08d400280cf16663bec06f812f06ba046c07f8fe50481033e00282350472090436f89490486039c0678b2f020e2c742308b710f3e304c0a0909d023505060738005163a13543368feb0b361e2c2568a9706f62e52083c52f01ce056c1ef81a5020e1a3416e9383024206140a041a586ba281c08d40cf8dbe001412180e70cda08e44a4824102b6109c1ed860508a62c7406782450235033e11a861f0cea030c2788275019e00143388065000206940a5834715ea016430c8224848b03fc1bc909d172a1cac25087a6848708d412086df000a08e44a48b81023603fc1ae8d84847308e4120c6df016108e626c80e3027208e439387291876169c7bd8fb310760ae47e842398272157c88a84d90a5200143db846506f62a5a044c52b0f9a2dc41e2808883df0c9c31e81ee846f001404742358c3e3982119c4190b3908be23389b28397072c01e88d082cb05940b7422b872600020b2c45508ce059436e8b5a844b141c6a541bb8376)) (q (ReplayFast.packedGroup 6 0x2c341008e5701ae03a41684019800e00440038183069e087400e81b300320d3c0598217006f001c79d8016805b319c62f82511885009656e818d035500460168025002201040188009068200dc63a80f125f5010600b8041002600944dc80090022017c02189b108d6103c96d40439372148426c8a01133e08bc0634041804a002463a801100be03c40dd830b25f50096004801f060e001400980e501e2002497d401f800a1b8c481401380c6275a008c34f008200241a08011001e024c10a80250a4a1b8c9808918802300b4020800901e20d040258005003e08dc00881c112722814292808280230024016804b000a0d040088949022a3a9c5994011801200b407881830082010c0098ce9016633d45c3804b000a00a41a0852502a61c6438e8c3b18261dac3d187b7009a05c4486801109a63f7c85b86b10232015c20d8773011a175c19684290775013629283411975012e08086e318ea23f44b4830b1ee626a2020c041002d010e42e838719e100b60048f42803f00b400f404180a6412201bc0051292005c18582f9001e2b245008f59163a13a45998005009e2c9a00fc005027a007c0c180370066004c336808f1e86339467481d1069e034a00fc005003d00de0c18dc8805b00b409e8005000208c4009808f006e06ec0c18c50806f0014185805f030633a40ef81dd19e6431c5f1402d8012000200fc05f061606ea00dc1910479005600a8005137d004e3468009015e0d3c00380b3045a089c00d8efb006619b400f80d3002e318c7a783050025007e1a78007044e002405780b3003602f401980db0d7e1b145c281b3001a06bc02680172682016c10383452062060432b401b8d1a002400680f1191611fc27491910cee14b402186a32276027c3638c690222440c0b1401381e2021c0e58c7517c50026009801b0012019200dc01b003e004a004c007002e0024009801b020613c400f9101069e075200fc34f22a1006e1a7801f09e201ac85680130cda0024003804b0cee369c79280df036a01cc0208037070a006c371810a803f13c403590ad00124784004834f000e004c025801f171601cc01683850199012e0568012803f040c2988013001213c40068125006a4c7404b81c9003e1aaa023c6e313650106002803102e607047fd8b32805b0d54002803102e60db40e04013800e00347eb86a50d1201040098155024e00b405982170c9a0892020c6e101722b3a016c6a5001213c45c08fd71f821a240168bdf1d62001c6cb80410d6a09ec00940419fae1a245c084f100121a947e0802d1d622f7c345800d0b6a1a6472c8ead01d500b609890c7008100262788009005a2e047eb86a51f821a2409881f3008312d41a78298805b001c00b8351001217048428185050602cc32c80090b8200b403d907d099a131425f84f11eb242148458047001a1b140a8834f1dc60e148bb814e8013010402590490d4a3f0400981f5066e0eac004404180a219dc06a8f2501ea010401a808b20fa01aa045c0470d1a1a7c0dc81fc80a301442e0806b8026001c00440518d8a19dc27886bf008e00340a88feb0d56133425f84c50a3a105c003834f00a60e14434817a8097011c025805101161a7c10080411d7a01aa045c6a50b8a00340258689008e16ec0b1881d1cb241243468eb100263ab423d82e51b2a02cc31e8c9c80a3012c344868d1d62011c03e807b00d6412435281f301f211ec028406b898a12fc006869f0cee1b140a886c301ea0354771865908f601aa025d36f09e21a9c19091911cb23ab49b784f10d4e0c848c886bf008e00340a886c520fa0d3c056804b0a6211ec0458041126a03d40a180d0811713c435386c30476179c0458012820b19cc33d8148813f027c5cd410183ce045206ecbf903b2073206cc03d000a07b2051c9db152e0dc457a409f974a0ac45ce4025804a00f41ad89e480e306dc02f830f09ca19b41a0859b03322b7407082cb0f2e096202fc8fd0062252201dc47f257100a601d813f005100ee02f896880470d3c0038341031a2b74902813f004614b4904816f05d62b740c680671675008e01d834f000e008c00e80b30d8e1acc9298185004100ee1a78007031a481456e813f1cc2008c059800d036e00c4038809f0d8e3e1c01d86b302fa05a45978b1d00ba2a1a04fc18d15ba0d0404f4071869e001c0c6920515ba06dc09f8e6106821954038809f8a5a0bac9044071800e2b74018818d036e398405980231be60d3c00e800d0d8e3e1c359816924a6365c01d81630b1616342c485ad161a02ac6f5817f024206b201dc00715ba00c40c68e610166008c36386b3001a3e1c0b48b1d069e007492981b70d02166c2b685b9161a02ac7f9920915d605040d6807117e630a41588c1a8047007436286bf0046233c01d85311d663ab201dc007003a008c467803b0d7e1b141a785dd030a03a475980a280470074011834f0166027c11d813701be001c1a0818d15ba05bc902852b000e080c0ab87190ed60564543409f8166008c00e80d51e260d3c06f80070682063456e8e6102de481414186550a562a1c5868c2510fa0c340db8a1a8047008c00e834f0bba02cc003859b031a2b7473082830caa2c3404f8389036e0c343408ff32412125443e816e813f0d3c003809f020e043c1748f3502f5027e01381850da5008e00e834f0bba) (ReplayFast.packedGroup 6 0x160c68049000a119c01f4005800e2a6c0db8a1b137a04e40248525000a2c0c00a4005807e001c4de81b7143604e40248525153602a40ae80050e06253492480c9034e09cc096800e800b001c54d81b7143602a402489bd000a0b8401f8fc702d6094c08c4005800e27540028b308093001c05a403f800e033a00ec34900d5005602680070092062c035800713620054561801d007e2a3c0038049255e1c9c7ce8c3b06ea03fc45683f3163603ec4918b950c122bb200ac00700d601244d8801d007e04e4456808507e62c6c00a8943222a038c8904015800e26c4024806b115a0fcc07d8b1b17023fac336818122d6039c5768b1702f2005424b404d8dc601260038049163900be0088ef8801f001c017800700d6014c48c81bb13ce25f40078069161a0fcc52c80e714aa380c8738a5322020132029c05300af001c5864053800e25f4007806900a6295403583f30072296464d8a5280a7001c8d68007001e06ec4f3897d14ae3b843da8c13063221aa028c007152e00c44c6401d800e0072027c193000605d2026c00712f20014521404b800e26cc01880b0809300144e1401b81760b1470140038006006a022c0030455010600180c0807b000c2464039800600e201dc00301e500de00189268067000c156402d80062fba015c00301f9009600186cc8047000c11f402180060cea00ecb1d006226c200cc00305be03f200bca05068e25a2008c0030d6e051c048400b80060512000c00300010026364800380d602cc01e80090006002c86380168013001c00880070042000c00590c70cb2197c118834f001210f40c28a87071200b2004c0030016431c004400b800e0044010800b0cb2197c0018231000e005c004843d0031002600b8007069e06340c28008802f001c010801c8017000c00581e90091002e001856f0066002c33e8c0d069e1994003818d15ba005c902813f008a008c1c3885d008236dc01b4023800e06349029209002e2b74177810f0096008a005c033000608c4003800d068206341a786730a5a4814012800b0b5a0414026803b009e0a2c929882b028200ac097404f800e0d3c1c482e88077000c0c692050a5a2b742b7803b006206dc0388103163a13ac09881330bba0ba41778a8702da059c264805d0f822cba026c003000e0d3c0c6920504624544020828d009a06dc0ce8c7c809b001c020818d069e481456e809d0256286a020c18d03ca046a005c52d15ba06343368003263e29e418a800b021a050477c80e109760202019c0410066001c0c68add002e48241a79205027e0114025c13f0a520d040a982eb0e321c7459d8a1b0ed61e8c35883731d7604d2022c18d2412026456e403380660104011c007012a000c118802106822b7400b920900460d3c50d80a716760ee41ee83730e3230ec60987b702c202fc85b403380660106001856f001a14b495486c717be16b40b14033800e063401181b6804b000c27385c314f1008e00181990682075a010c2270005005e008802480130e2401388c7016d000e03580090006001c0088b0d00460d3c02680070022063400e81b7045a1a5a004c009007a008a004c0070012080414180168013000c35280070042061c0c28123024a01ec03a84b51cc202cc004800d0506196411d81f90cbe2dd4443814e8043000c0038033004200d406b80ed01ea01f403a80170006008456c86a501660034141865903f22dd410d804080870374021403786822cec03c8036800700f40038e610046011400182830401000e022803d000e2b741a7818d240a04fc001802306822c345b28a87009a040c01881b701460c3417586b100864824658847f09d605cc6d389fd092a1324173840b184601bc58e4045807a001c56e834f031a481409f86c51cc2000c01180b3001a0d040258b0d150e01342988103006206dc051830d05d61ac49048cb108fe19ec275817314c2011469881250932013c0b38ee3038e195a027cdc11be2070c73a404d800e06141c480271a7635bc0ec8d86809700f40038add031a39840018023016600341a0828300fa196432f801d03f2164c020931924124d7c0824041800e0d3c0c6920515ba286c59d81cf112e2a1a001c03d004602cc0038341000639841a78283031a2b7432f8201240a050422680610f0e32241878b3a800700f4011800700061ab45868187022e4c1a001c03d000e043401180410005010e5fc80430e0e2fca021c1db0a01000e05980070012061c6ba8d7717d2353c69b8d710c6a156c001867e808300f4003810d26aa061c88b8c62807b001c008403792ea00f44de401d81660d3c32c8add031a06dc9028603006204fc34086b1003a028c36b401d868203bc3f74019830a0a3a004c0190012063400e80190012001c0db834f240a1a0435880070032002456e813f003a00c41a7821d04060d040118037150e028c301876d02b1007600c8009069e087400382030682007401492050082045459d926d0d021ac402b8f9d00461fbc975803680831b6c00e834f0032002400392050052080c1a08a1b06e6015c3b88ee5270a2a1a00ec0190012036200cc01d000e004400c822315ba063402f80e1030e314201bc0b3042e001c32c8016803b001c0088c8b069e08740598217004600da00cc019191603c41a7814d0a5a11fc0038183043a085c7a18023260e))) (q (q (ReplayFast.packedGroup 5 0x1e943c887090f3e047c01393570a0e17fc0738025031a00d434083a300da0bfc01784fd00a2107c1e1923b00ba11c401b801f0b3601d47d14037a09640e41064025800a063401a868100d6000400e84db00d2113401b802501ce3f1400f87a50f52015c03a87090da23fcc2cd865f00fa09bc07b83df209601fc05290511df900de2ff806a806b01b4233800100d2007426d800509ae0e8c837402f80b601dc061803c804f06340328001068e01a200cc01b0029002e03585ff0012009c005800d031a000c1f98229043200d401b802b003201840178072806f002c0358027031a000c00683f30bfe0864114803500120114066802f821231fc01740359cb23ab2015c009009a00ac63f8010804f0114020803b1c52009c026806b0bfe0024013803b008a0104714800b031a000c33a86710056018463f813b00b20042013c06b031a1a3401d8045008238a400585ff001219d433880270706018c83e813b00b200da013c001068605da005c00b031a1a34020803b00d6355c5d08b9f1e9e0a0c00a800f00de2fa40438055006a3d4a005c0410076355c00580410452318a005c00100d600ec01382830015009e69982c305820aa46b08ce925be3552003c007004d005e00380168053001c0144047800e011a03fc007028101f6003816480f7001c0e04079800e01fa03bc007016101d600380aa80e3001c208406d800e05ba034c00715b90196003920480c7001c0c14061800e061a02fc007136901760038b2e80b7001c5994053800e26e2027c00711f9013600383848093001c5484043800e2a5201fc007131900f60038a168067001c50a402b800e0e2a011c78103f6003a00fc2832199000e00380030bfe002433b80f10046061c000801f00562f8c5c58dc48057001c007806d0b7e33cc0f18cec803f001c63a8237003e039400940238bfe0a0c00680090346081c2e0865f0cea013c7a78474800700f42ff8003001219d43388b8b004600ac8808032805717fc0048b8b005500f6003800309e217fc00486750ce242b401e8da700024a4c1a1802300b21b8c0e0403d800e000c27885ff007e008c024802b1b4e001c001803f0bfe008c024802b001e005403784f1001219dc792809b215a1d140da803d008500ae2ff80090cee044c37784f10bfe002433a8671215a00ac02c8ef8809317fc00486750ce216fc8808049006701dc0198275005601648a84033a5be41840194049801e3fac33b80491e4a06c40214049800e367201fc007000613c42ff800925262e2c6d34003801a17fc2e081270506000a00ec007031a2b7400e8347240900b603585ff0059009628385190049) (ReplayFast.packedGroup 3 0x1ac2ff8009005a0014001800d07e6002c35b8c7f20f2007c01080110056042400c80331ea6004c1ec805b008604e4054870302e100660358005000631fc2ff8009001a007c00883f320f21e64005801900a6039c00e401f8bfe0024338867500060844107821f043201640c091170046164c32c401d80e2042492a801d007900660358005001a0fcc0018c7f20f21e640058019008e012c02480e70212495403c801d8152328a00cc4d3000a01ac9ab851f001600342338067007e006401c805f0826419408e401980320002002c005002a000400e84db00d201b423180e701110016034800500d6000400e84db1f8a)) (q (ReplayFast.packedGroup 2 0x1600180110016014c269852100d6001400380510bfe0024336800d0072017c22e80c525b6003c065804e800f000c008806b0bfe00243368005001600340008007002e00a40098053007e14849718b0300be00e400a4013868e039c03d90f71dae46ca008c06b000a00341f9800b0002004c1a380a08007) (ReplayFast.packedGroup 1 0x2000c0038005068e00c403d40058016000c008800100a6001400a801b008d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28220 : (runProg 6 (evenMask 217) (s28220,get4 s28220 0) p28220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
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
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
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
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h112 h126 h127
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4092 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1041 u92 92),Z5254,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1881,Z6800,Z1881,Z1881⟩,⟨(R u126 (R u86 Z2778 86) 126),Z7536,(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R Z189 u72 72),Z4474,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u86 Z1238 86),(R Z5529 u87 87),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6990 u6 6),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7770,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4915 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,Z5722,Z1421,Z1421⟩,⟨(R (R u45 Z2312 45) u47 47),Z7200,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3357⟩,⟨⟨(R (R (R Z825 u72 72) u78 78) u112 112),(R Z5082 u78 78),(R (R (R Z825 u72 72) u78 78) u112 112),(R (R (R Z825 u72 72) u78 78) u112 112)⟩,⟨Z1604,(R Z6108 u16 16),Z1604,Z1604⟩,⟨(R u49 Z2579 49),(R Z7366 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4152 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1128 86),Z5281,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R Z1966 u6 6),(R Z6839 u92 92),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2841,Z7637,Z2841,Z2841⟩⟩,⟨⟨Z244,Z4528,Z244,Z244⟩,⟨(R u26 Z1308 26),(R (R Z5560 u87 87) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2212 43),(R Z7029 u6 6),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3092,Z7824,Z3092,Z3092⟩⟩,⟨⟨Z593,Z4949,Z593,Z593⟩,⟨Z1488,Z5758,Z1488,Z1488⟩,⟨(R u45 Z2330 45),(R Z7255 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3456⟩,⟨⟨(R Z933 u90 90),(R Z5132 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u64 Z1643 64),(R (R Z6256 u16 16) u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2651,(R Z7413 u92 92),Z2651,Z2651⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4220,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1147 86),Z5352,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2038,Z6872,Z2038,Z2038⟩,⟨(R u64 Z2857 64),Z7674,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u8 Z363 8),Z4578,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1324 26),Z5660,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2234 107),Z7109,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u45 Z634 45),Z5009,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1519,(R (R Z5791 u102 102) u112 112),Z1519,Z1519⟩,⟨(R u113 Z2509 113),(R Z7305 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩,⟨⟨Z992,(R Z5159 u78 78),Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6504,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2672,(R Z7445 u92 92),Z2672,Z2672⟩,Z3767⟩⟩,⟨⟨⟨Z141,Z4300,Z141,Z141⟩,⟨Z1164,Z5384,Z1164,Z1164⟩,⟨Z2061,(R (R Z6921 u6 6) u16 16),Z2061,Z2061⟩,⟨Z2893,Z7703,Z2893,Z2893⟩⟩,⟨⟨(R u26 Z471 26),(R Z4674 u112 112),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1398,(R Z5693 u112 112),Z1398,Z1398⟩,⟨(R u43 Z2250 43),Z7152,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 (R u63 Z3273 63) 64)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5047 u112 112),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 Z1579 63),Z5857,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2528 49),(R Z7341 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3574⟩,⟨⟨Z1008,(R Z5187 u78 78),Z1008,Z1008⟩,⟨(R u107 Z1818 107),Z6739,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2714 113),Z7484,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4108,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1064 u22 22),(R Z5263 u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1886,Z6810,Z1886,Z1886⟩,⟨(R u63 Z2801 63),Z7586,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z193 u72 72),Z4488,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5537 u87 87) u112 112),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2175,(R (R Z6996 u6 6) u92 92),Z2175,Z2175⟩,⟨(R u107 Z3028 107),Z7774,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4921,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1426 26),(R Z5729 u102 102),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2316 109),Z7229,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5103 u78 78) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6170 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2603 113),(R Z7377 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1133 86),(R Z5289 u102 102),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z2000,(R Z6846 u92 92),Z2000,Z2000⟩,⟨(R u64 Z2845 64),(R Z7644 u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u8 Z308 8),Z4542,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u26 Z1312 26),(R Z5568 u87 87),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2217 43),(R Z7056 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3102 u92 92),Z7837,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z609,(R (R Z4974 u87 87) u112 112),Z609,Z609⟩,⟨Z1493,(R Z5764 u102 102),Z1493,Z1493⟩,⟨(R u45 Z2336 45),Z7279,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨Z959,(R Z5138 u78 78),Z959,Z959⟩,⟨Z1659,(R Z6312 u92 92),Z1659,Z1659⟩,⟨Z2659,(R Z7424 u92 92),Z2659,Z2659⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4232,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1152,Z5359,Z1152,Z1152⟩,⟨Z2046,(R (R Z6891 u6 6) u92 92),Z2046,Z2046⟩,⟨Z2867,Z7679,Z2867,Z2867⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R Z4604 u112 112),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R u26 Z1330 26),(R Z5667 u112 112),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2238 107),Z7126,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R u109 Z663 109),(R Z5016 u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u26 Z1531 26),(R Z5808 u112 112),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u113 Z2514 113),(R Z7311 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3521⟩,⟨⟨Z996,(R (R Z5166 u78 78) u102 102),Z996,Z996⟩,⟨Z1754,(R Z6562 u92 92),Z1754,Z1754⟩,⟨Z2676,(R Z7450 u92 92),Z2676,Z2676⟩,Z3795⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4380 u87 87),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1168,(R Z5393 u102 102),Z1168,Z1168⟩,⟨(R u8 Z2065 8),(R (R Z6926 u6 6) u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u113 Z2934 113),(R Z7734 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,(R Z4694 u112 112),Z489,Z489⟩,⟨(R Z1407 u92 92),(R Z5699 u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2271 107),(R Z7176 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z755,(R Z5063 u78 78),Z755,Z755⟩,⟨Z1583,Z5994,Z1583,Z1583⟩,⟨(R u113 Z2549 113),(R Z7347 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3585⟩,⟨⟨Z1019,Z5199,Z1019,Z1019⟩,⟨Z1833,(R (R Z6769 u16 16) u92 92),Z1833,Z1833⟩,⟨(R u113 Z2725 113),Z7507,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4126 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1077 86),(R Z5269 u102 102),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1890,Z6820,Z1890,Z1890⟩,⟨Z2819,Z7597,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z225 65),Z4498,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1261 26),(R (R Z5543 u87 87) u102 102),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2180,(R Z7002 u6 6),Z2180,Z2180⟩,⟨(R u107 Z3045 107),Z7782,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4931,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1430,(R Z5743 u112 112),Z1430,Z1430⟩,⟨(R u109 Z2321 109),Z7239,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5107 u78 78) u87 87) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1626,(R Z6196 u92 92),Z1626,Z1626⟩,⟨(R u113 Z2613 113),(R Z7392 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4172 u78 78) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1138 86),(R Z5303 u112 112),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R Z2021 u47 47),Z6851,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u64 Z2849 64),(R Z7650 u92 92),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4560 u102 102),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u26 Z1316 26),(R (R Z5577 u87 87) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z7065 u16 16),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R Z615 u92 92),Z4996,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1509,Z5771,Z1509,Z1509⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7293 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3488⟩,⟨⟨(R Z983 u87 87),(R Z5148 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z6364 u92 92),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2663,Z7432,Z2663,Z2663⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4244,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1156,Z5369,Z1156,Z1156⟩,⟨Z2051,(R (R Z6901 u6 6) u16 16),Z2051,Z2051⟩,⟨Z2878,(R Z7691 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z414 1),(R Z4626 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1365,(R Z5675 u112 112),Z1365,Z1365⟩,⟨Z2242,(R Z7134 u92 92),Z2242,Z2242⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z5024 u112 112),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R u126 (R u86 Z1560 86) 126),(R Z5825 u102 102),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u113 Z2518 113),(R Z7323 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3545⟩,⟨⟨Z1000,(R Z5172 u78 78),Z1000,Z1000⟩,⟨(R Z1778 u102 102),Z6588,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2680,Z7455,Z2680,Z2680⟩,Z3811⟩⟩,⟨⟨⟨Z161,(R (R Z4392 u87 87) u102 102),Z161,Z161⟩,⟨Z1206,(R Z5408 u112 112),Z1206,Z1206⟩,⟨Z2081,(R Z6944 u6 6),Z2081,Z2081⟩,⟨(R u126 Z2973 126),(R Z7738 u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4699 u112 112),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1411 u92 92),Z5710,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2278 107),(R Z7180 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3319⟩,⟨⟨Z767,(R (R Z5068 u78 78) u112 112),Z767,Z767⟩,⟨(R u63 Z1587 63),Z6012,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u113 Z2553 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3595⟩,⟨⟨Z1028,(R Z5225 u87 87),Z1028,Z1028⟩,⟨Z1856,Z6782,Z1856,Z1856⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z7523 u92 92),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4142 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1124 86),Z5273,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1949,Z6826,Z1949,Z1949⟩,⟨(R (R Z2837 u87 87) u127 127),Z7601,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4514,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1302 u90 90),(R Z5547 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2203,(R Z7006 u6 6),Z2203,Z2203⟩,⟨(R u64 Z3065 64),Z7788,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4942,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1470,Z5754,Z1470,Z1470⟩,⟨(R u109 Z2325 109),Z7246,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3451⟩,⟨⟨Z883,(R (R Z5111 u78 78) u87 87),Z883,Z883⟩,⟨(R u64 Z1634 64),Z6226,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2626,Z7402,Z2626,Z2626⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1143 86),(R Z5329 u87 87),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z2028,Z6860,Z2028,Z2028⟩,⟨Z2853,Z7655,Z2853,Z2853⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4570 u112 112),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u26 Z1320 26),(R Z5655 u102 102),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2229 107),Z7086,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z622 45),Z5002,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1515,(R Z5779 u112 112),Z1515,Z1515⟩,⟨(R u49 Z2505 49),(R Z7298 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩,⟨⟨(R Z988 u87 87),(R (R Z5152 u78 78) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6456 u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2667,Z7438,Z2667,Z2667⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4280,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,Z5376,Z1160,Z1160⟩,⟨Z2055,(R Z6912 u6 6),Z2055,Z2055⟩,⟨(R Z2888 u128 128),Z7697,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4652,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R Z5683 u102 102),Z1383,Z1383⟩,⟨(R u43 Z2246 43),Z7140,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 (R u63 Z3269 63) 64)⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R Z5033 u102 102),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1575,(R Z5838 u112 112),Z1575,Z1575⟩,⟨(R u49 Z2523 49),(R Z7334 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3566⟩,⟨⟨Z1004,(R Z5179 u78 78),Z1004,Z1004⟩,⟨(R Z1782 u102 102),(R (R Z6715 u6 6) u16 16),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2694 49),Z7459,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3825⟩⟩,⟨⟨⟨Z177,(R (R Z4404 u87 87) u112 112),Z177,Z177⟩,⟨(R u8 Z1218 8),(R (R Z5524 u87 87) u102 102),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z6965 u6 6),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2986,(R Z7746 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z512,(R Z4905 u78 78),Z512,Z512⟩,⟨(R u26 Z1416 26),Z5714,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2301 45),Z7191,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3327⟩,⟨⟨Z775,(R Z5076 u78 78),Z775,Z775⟩,⟨(R u63 Z1591 63),(R (R Z6040 u6 6) u16 16),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2557 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3616⟩,⟨⟨(R Z1037 u92 92),Z5247,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1875,Z6788,Z1875,Z1875⟩,⟨(R u126 Z2762 126),Z7532,(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R Z4066 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4096,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1042,Z5255,Z1042,Z1042⟩,⟨Z1882,Z6801,Z1882,Z1882⟩,⟨Z2787,Z7552,Z2787,Z2787⟩⟩,⟨⟨(R Z190 u72 72),Z4476,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u86 Z1240 86),(R Z5532 u87 87),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6992 u6 6) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3009 43),Z7771,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4916 u78 78) u112 112),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1423,(R Z5726 u102 102),Z1423,Z1423⟩,⟨(R u109 Z2313 109),Z7206,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3392⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z5083 u78 78) u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1610,Z6140,Z1610,Z1610⟩,⟨(R u49 Z2588 49),(R Z7367 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1129 86),(R Z5286 u102 102),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨(R Z1967 u6 6),(R Z6840 u92 92),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u64 Z2842 64),Z7640,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4532,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u26 Z1309 26),(R (R (R Z5561 u87 87) u102 102) u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2213 43),(R Z7037 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3099 u128 128),Z7827,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z596,(R Z4967 u87 87),Z596,Z596⟩,⟨Z1489,(R Z5761 u102 102),Z1489,Z1489⟩,⟨(R u45 Z2331 45),Z7257,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3458⟩,⟨⟨Z936,(R (R Z5133 u78 78) u112 112),Z936,Z936⟩,⟨(R Z1646 u16 16),(R Z6264 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2652,Z7414,Z2652,Z2652⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4224 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1149,Z5353,Z1149,Z1149⟩,⟨Z2041,(R (R Z6885 u6 6) u16 16),Z2041,Z2041⟩,⟨(R u64 Z2858 64),Z7675,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u8 Z372 8),Z4580,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1325 26),Z5663,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2235 107),(R Z7118 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u109 Z657 109),Z5012,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1520 26),(R Z5792 u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2511 113),(R Z7307 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩,⟨⟨Z993,(R (R Z5160 u78 78) u112 112),Z993,Z993⟩,⟨Z1731,(R Z6534 u92 92),Z1731,Z1731⟩,⟨Z2673,(R Z7447 u92 92),Z2673,Z2673⟩,Z3773⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4374 u87 87),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1165,(R Z5385 u112 112),Z1165,Z1165⟩,⟨(R u8 Z2062 8),(R (R (R Z6922 u6 6) u16 16) u92 92),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u49 Z2902 49),Z7709,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z472,(R Z4676 u112 112),Z472,Z472⟩,⟨Z1399,Z5694,Z1399,Z1399⟩,⟨(R u43 Z2251 43),Z7160,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5048 u112 112),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1580,(R Z5863 u112 112),Z1580,Z1580⟩,⟨(R u49 Z2529 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3575⟩,⟨⟨Z1009,(R Z5194 u87 87),Z1009,Z1009⟩,⟨(R u107 Z1819 107),(R Z6748 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2718 113),Z7492,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1065 u22 22),Z5264,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1887,Z6812,Z1887,Z1887⟩,⟨(R u63 Z2807 63),(R Z7588 u92 92),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z194,(R Z4494 u112 112),Z194,Z194⟩,⟨Z1254,(R Z5538 u87 87),Z1254,Z1254⟩,⟨Z2176,(R (R Z6997 u6 6) u92 92),Z2176,Z2176⟩,⟨(R u107 Z3033 107),Z7776,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4925,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1427 26),(R Z5738 u112 112),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 Z2317 109),Z7230,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5104 u78 78) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6176,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2604 113),(R Z7388 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4166 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1134 86),(R Z5298 u112 112),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R Z2017 u47 47),Z6848,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2846,(R Z7646 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z309 8),Z4544,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u26 Z1313 26),(R (R Z5572 u87 87) u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2218 43),(R Z7059 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7843,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4975 u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1497,(R Z5765 u102 102),Z1497,Z1497⟩,⟨(R u45 Z2338 45),Z7280,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3464⟩,⟨⟨Z960,(R Z5142 u78 78),Z960,Z960⟩,⟨Z1665,Z6314,Z1665,Z1665⟩,⟨Z2660,Z7425,Z2660,Z2660⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4234 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,Z5360,Z1153,Z1153⟩,⟨Z2048,(R Z6892 u6 6),Z2048,Z2048⟩,⟨Z2872,Z7682,Z2872,Z2872⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4608,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1333 26),Z5668,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2239 107),(R Z7128 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R u109 Z664 109),Z5017,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u86 Z1547 86),(R Z5817 u102 102),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u113 Z2515 113),(R Z7315 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3525⟩,⟨⟨Z997,(R (R (R Z5167 u78 78) u102 102) u112 112),Z997,Z997⟩,⟨Z1755,Z6574,Z1755,Z1755⟩,⟨Z2677,(R Z7451 u92 92),Z2677,Z2677⟩,Z3799⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4382 u87 87),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1170,(R Z5403 u112 112),Z1170,Z1170⟩,⟨(R u8 Z2067 8),(R Z6935 u6 6),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2942,(R Z7735 u92 92),Z2942,Z2942⟩⟩,⟨⟨Z500,(R Z4696 u112 112),Z500,Z500⟩,⟨(R Z1408 u92 92),Z5702,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2272 107),(R Z7177 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3284 64)⟩,⟨⟨Z756,(R Z5064 u78 78),Z756,Z756⟩,⟨Z1584,Z5996,Z1584,Z1584⟩,⟨(R u113 Z2550 113),(R Z7351 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩,⟨⟨Z1021,(R Z5203 u112 112),Z1021,Z1021⟩,⟨Z1837,(R Z6770 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2726 113),(R Z7512 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4128 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1094 u87 87),Z5270,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u45 Z1892 45),Z6821,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2834 u127 127),Z7598,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4499,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R Z5544 u87 87),Z1292,Z1292⟩,⟨Z2200,(R Z7003 u6 6),Z2200,Z2200⟩,⟨(R Z3047 u127 127),Z7783,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z565,(R Z4932 u112 112),Z565,Z565⟩,⟨Z1432,(R Z5744 u112 112),Z1432,Z1432⟩,⟨(R u109 Z2322 109),Z7240,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3436⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5108 u78 78) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1629 64),Z6198,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2614 113),Z7398,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4176 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1139 86),(R Z5304 u112 112),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z2023,Z6852,Z2023,Z2023⟩,⟨Z2850,Z7652,Z2850,Z2850⟩⟩,⟨⟨(R Z348 u72 72),Z4564,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1317 26),(R (R Z5578 u87 87) u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2226 107),Z7071,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z616 u92 92),(R Z4997 u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1510,(R Z5774 u112 112),Z1510,Z1510⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z7295 u16 16),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3489⟩,⟨⟨(R Z984 u87 87),(R (R Z5149 u78 78) u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1676 u92 92) u128 128),Z6366,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2664,(R Z7434 u92 92),Z2664,Z2664⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4268,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1157,Z5373,Z1157,Z1157⟩,⟨Z2052,(R Z6902 u6 6),Z2052,Z2052⟩,⟨Z2879,(R Z7693 u92 92),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z434 65),(R Z4628 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,Z5676,Z1371,Z1371⟩,⟨(R u43 Z2243 43),Z7137,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 (R u63 Z3213 63) 64)⟩,⟨⟨(R Z694 u16 16),(R Z5030 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1572,(R (R Z5828 u102 102) u112 112),Z1572,Z1572⟩,⟨(R u113 Z2520 113),(R Z7329 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3546⟩,⟨⟨Z1001,(R (R Z5173 u78 78) u112 112),Z1001,Z1001⟩,⟨(R Z1779 u102 102),Z6590,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2681,Z7456,Z2681,Z2681⟩,Z3813⟩⟩,⟨⟨⟨Z165,(R Z4396 u87 87),Z165,Z165⟩,⟨(R u8 Z1207 8),(R Z5409 u112 112),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2096 u102 102) u112 112),(R Z6950 u6 6),(R (R Z2096 u102 102) u112 112),(R (R Z2096 u102 102) u112 112)⟩,⟨(R u126 Z2978 126),(R Z7739 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4700 u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1412,Z5711,Z1412,Z1412⟩,⟨(R Z2294 u112 112),(R Z7183 u16 16),(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3321⟩,⟨⟨Z772,(R Z5069 u78 78),Z772,Z772⟩,⟨(R u63 Z1588 63),(R Z6034 u6 6),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u113 Z2554 113),(R (R Z7356 u16 16) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3613⟩,⟨⟨Z1031,(R Z5226 u87 87),Z1031,Z1031⟩,⟨Z1858,(R Z6783 u92 92),Z1858,Z1858⟩,⟨(R Z2757 u22 22),(R Z7526 u92 92),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4144 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1125 86),Z5274,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1955,(R Z6829 u92 92),Z1955,Z1955⟩,⟨(R (R Z2838 u87 87) u127 127),Z7602,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4516,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u90 90),(R Z5548 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2204,(R Z7016 u6 6),Z2204,Z2204⟩,⟨(R u64 Z3070 64),Z7789,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4946,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1472,Z5755,Z1472,Z1472⟩,⟨(R u109 Z2327 109),(R Z7248 u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3452⟩,⟨⟨(R Z906 u22 22),(R (R Z5112 u78 78) u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1636,(R Z6236 u16 16),Z1636,Z1636⟩,⟨Z2628,Z7405,Z2628,Z2628⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4208,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1144 86),(R Z5330 u87 87),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z2029,Z6863,Z2029,Z2029⟩,⟨(R u64 Z2854 64),Z7656,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4572 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1321 26),Z5657,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2230 107),Z7087,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z625 45),(R Z5004 u102 102),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1516,(R Z5780 u112 112),Z1516,Z1516⟩,⟨(R u113 Z2506 113),(R Z7299 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨Z989,(R Z5153 u78 78),Z989,Z989⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6458,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2669,Z7441,Z2669,Z2669⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4294 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1161,(R Z5377 u112 112),Z1161,Z1161⟩,⟨(R u8 Z2056 8),(R Z6913 u6 6),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2890 u128 128),Z7699,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4656 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1384,Z5687,Z1384,Z1384⟩,⟨(R u43 Z2247 43),Z7141,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z724,(R Z5042 u112 112),Z724,Z724⟩,⟨(R u63 Z1576 63),(R Z5844 u112 112),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u49 Z2525 49),(R Z7338 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3569⟩,⟨⟨Z1005,(R Z5180 u78 78),Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R Z6719 u6 6),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2708 113),Z7465,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩⟩,⟨⟨⟨Z181,(R Z4408 u87 87),Z181,Z181⟩,⟨(R u8 Z1220 8),(R Z5526 u87 87),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),(R Z6973 u6 6),(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨(R u126 Z2989 126),(R Z7757 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4907 u78 78) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1417 26),Z5718,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2309 45),(R Z7192 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3328⟩,⟨⟨Z776,(R Z5077 u78 78),Z776,Z776⟩,⟨(R u63 Z1592 63),(R Z6058 u6 6),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2558 113),(R Z7363 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3617⟩,⟨⟨Z1038,Z5248,Z1038,Z1038⟩,⟨Z1876,Z6794,Z1876,Z1876⟩,⟨(R u126 (R u86 Z2769 86) 126),Z7533,(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4100,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1056,Z5258,Z1056,Z1056⟩,⟨Z1884,Z6806,Z1884,Z1884⟩,⟨(R u63 Z2795 63),Z7569,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z191,Z4480,Z191,Z191⟩,⟨(R u86 Z1242 86),(R (R Z5534 u87 87) u102 102),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6994 u6 6) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u63 (R u43 Z3016 43) 63),Z7772,(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4917 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1424 26),(R (R Z5727 u102 102) u112 112),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2314 109),Z7227,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3393⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u112 112),(R Z5084 u78 78),(R (R (R Z827 u72 72) u78 78) u112 112),(R (R (R Z827 u72 72) u78 78) u112 112)⟩,⟨(R (R Z1620 u87 87) u127 127),Z6148,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2591 49),(R Z7368 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3639⟩⟩,⟨⟨⟨Z35,(R (R Z4158 u78 78) u102 102),Z35,Z35⟩,⟨(R u86 Z1131 86),(R (R Z5287 u102 102) u112 112),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨(R Z1969 u6 6),(R Z6842 u92 92),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2843,Z7641,Z2843,Z2843⟩⟩,⟨⟨Z300,(R Z4534 u112 112),Z300,Z300⟩,⟨(R u26 Z1310 26),(R (R Z5562 u87 87) u102 102),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2214 43),Z7044,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7833,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z602,(R Z4968 u87 87),Z602,Z602⟩,⟨Z1490,(R Z5762 u102 102),Z1490,Z1490⟩,⟨(R u45 Z2333 45),Z7260,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3460⟩,⟨⟨Z941,(R Z5134 u78 78),Z941,Z941⟩,⟨Z1653,(R Z6288 u16 16),Z1653,Z1653⟩,⟨Z2653,Z7421,Z2653,Z2653⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4228,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1150,Z5357,Z1150,Z1150⟩,⟨Z2043,(R Z6887 u6 6),Z2043,Z2043⟩,⟨Z2859,Z7676,Z2859,Z2859⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R Z4592 u102 102),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨(R u26 Z1326 26),(R Z5664 u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2236 107),Z7119,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u109 Z659 109),(R Z5013 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1522,(R Z5802 u112 112),Z1522,Z1522⟩,⟨(R u113 Z2512 113),(R Z7308 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3517⟩,⟨⟨Z994,(R Z5161 u78 78),Z994,Z994⟩,⟨Z1742,(R Z6540 u92 92),Z1742,Z1742⟩,⟨Z2674,(R Z7448 u92 92),Z2674,Z2674⟩,Z3793⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4376 u87 87),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1166,Z5386,Z1166,Z1166⟩,⟨Z2063,(R (R Z6923 u6 6) u16 16),Z2063,Z2063⟩,⟨(R u113 Z2921 113),Z7728,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4680,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1403,Z5695,Z1403,Z1403⟩,⟨(R u43 Z2252 43),(R Z7173 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u64 Z3281 64)⟩,⟨⟨Z752,Z5051,Z752,Z752⟩,⟨(R u63 Z1581 63),Z5972,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u49 Z2530 49),(R Z7344 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3577⟩,⟨⟨Z1016,Z5197,Z1016,Z1016⟩,⟨(R u107 Z1827 107),(R Z6754 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2719 113),(R Z7502 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4122 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1068,Z5265,Z1068,Z1068⟩,⟨Z1888,Z6815,Z1888,Z1888⟩,⟨Z2810,(R Z7592 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u1 Z206 1),(R Z4496 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1255 26),(R Z5539 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2177,(R (R Z6999 u6 6) u92 92),Z2177,Z2177⟩,⟨(R u107 Z3035 107),Z7778,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4927,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1428 26),Z5739,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2319 109),Z7235,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5105 u78 78) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6186,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2605 113),(R Z7389 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4168 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1135 86),Z5299,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R Z2018 u47 47),Z6849,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2847,(R Z7647 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u8 Z310 8),Z4554,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1314 26),(R Z5573 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2223 43),(R Z7060 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z613,(R Z4976 u87 87),Z613,Z613⟩,⟨Z1498,Z5768,Z1498,Z1498⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7284,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3465⟩,⟨⟨Z971,(R (R Z5143 u78 78) u112 112),Z971,Z971⟩,⟨(R Z1672 u92 92),Z6320,(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨Z2661,Z7429,Z2661,Z2661⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4236 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1154,Z5363,Z1154,Z1154⟩,⟨Z2049,(R Z6895 u6 6),Z2049,Z2049⟩,⟨Z2873,(R Z7688 u92 92),Z2873,Z2873⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4612,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1360,Z5669,Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R Z7129 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R Z665 u78 78),Z5018,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u126 Z1549 126),(R (R Z5823 u102 102) u112 112),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u113 Z2516 113),(R Z7317 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3536⟩,⟨⟨Z998,(R (R Z5168 u78 78) u102 102),Z998,Z998⟩,⟨Z1771,Z6582,Z1771,Z1771⟩,⟨Z2678,Z7453,Z2678,Z2678⟩,Z3800⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4384 u87 87),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1173,Z5404,Z1173,Z1173⟩,⟨(R u8 Z2068 8),(R (R Z6936 u6 6) u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2946,(R Z7736 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4697 u112 112),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1409 u92 92),Z5708,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2276 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u64 (R Z3290 u62 62) 64)⟩,⟨⟨Z758,(R Z5066 u78 78),Z758,Z758⟩,⟨(R u63 Z1585 63),Z6006,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u113 Z2551 113),(R (R Z7353 u16 16) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩,⟨⟨Z1022,Z5205,Z1022,Z1022⟩,⟨Z1850,Z6779,Z1850,Z1850⟩,⟨Z2731,Z7514,Z2731,Z2731⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4134 u78 78) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1122 86),Z5271,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1913,Z6823,Z1913,Z1913⟩,⟨(R (R Z2835 u87 87) u127 127),Z7599,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4500,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,(R Z5545 u87 87),Z1293,Z1293⟩,⟨Z2201,(R Z7004 u6 6),Z2201,Z2201⟩,⟨Z3052,Z7784,Z3052,Z3052⟩⟩,⟨⟨Z579,Z4933,Z579,Z579⟩,⟨Z1438,Z5747,Z1438,Z1438⟩,⟨(R u109 Z2323 109),Z7242,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5109 u78 78) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1630,Z6200,Z1630,Z1630⟩,⟨(R u113 Z2616 113),Z7399,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4180 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1140 86),Z5307,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z2025,Z6853,Z2025,Z2025⟩,⟨(R u64 Z2851 64),Z7653,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4566,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u26 Z1318 26),(R Z5581 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2227 107),Z7073,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z617 u92 92),Z4998,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1513,Z5775,Z1513,Z1513⟩,⟨(R u49 Z2490 49),(R Z7296 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3491⟩,⟨⟨(R Z985 u87 87),(R Z5150 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1677 u92 92) u128 128),Z6428,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨Z2665,Z7435,Z2665,Z2665⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4274,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,(R Z5374 u102 102),Z1158,Z1158⟩,⟨(R u8 Z2053 8),(R Z6909 u6 6),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2885,(R Z7694 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4632 u102 102) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,(R Z5681 u102 102),Z1381,Z1381⟩,⟨(R u43 Z2244 43),Z7138,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R (R Z5031 u102 102) u112 112),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨Z1573,(R (R Z5829 u102 102) u112 112),Z1573,Z1573⟩,⟨(R u113 Z2521 113),(R Z7332 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3547⟩,⟨⟨Z1002,(R Z5175 u78 78),Z1002,Z1002⟩,⟨(R Z1780 u102 102),Z6594,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2682 49),Z7457,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3817⟩⟩,⟨⟨⟨Z175,(R Z4400 u87 87),Z175,Z175⟩,⟨(R u8 Z1209 8),Z5412,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R Z6956 u6 6),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨(R u126 Z2983 126),(R Z7743 u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4712,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1414 26),(R Z5712 u112 112),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u45 Z2299 45),(R Z7184 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3322⟩,⟨⟨Z773,(R Z5070 u78 78),Z773,Z773⟩,⟨Z1589,(R (R Z6037 u6 6) u16 16),Z1589,Z1589⟩,⟨(R u113 Z2555 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3614⟩,⟨⟨Z1034,(R (R Z5230 u87 87) u112 112),Z1034,Z1034⟩,⟨Z1869,Z6784,Z1869,Z1869⟩,⟨(R (R Z2758 u22 22) u62 62),(R Z7529 u92 92),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩,Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4148 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1126 86),Z5279,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1964,Z6833,Z1964,Z1964⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7633 u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4518,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1305 u90 90),(R Z5553 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2206,(R Z7023 u6 6),Z2206,Z2206⟩,⟨Z3076,Z7791,Z3076,Z3076⟩⟩,⟨⟨(R Z590 u16 16),(R Z4947 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1473,(R Z5756 u112 112),Z1473,Z1473⟩,⟨(R u109 Z2328 109),(R Z7249 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3454⟩,⟨⟨(R u86 Z921 86),(R Z5127 u78 78),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u64 Z1638 64),(R Z6252 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2646,Z7406,Z2646,Z2646⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4214,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1145 86),(R (R Z5335 u87 87) u112 112),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z2032,Z6869,Z2032,Z2032⟩,⟨(R u64 Z2855 64),Z7657,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u8 Z359 8),Z4574,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1322 26),(R Z5658 u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2232 107),Z7092,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u45 Z627 45),Z5006,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1517,Z5783,Z1517,Z1517⟩,⟨(R u113 Z2507 113),(R Z7301 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨Z990,(R Z5154 u78 78),Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6476,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2670,Z7442,Z2670,Z2670⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4296 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1162,Z5378,Z1162,Z1162⟩,⟨(R u8 Z2058 8),(R Z6915 u6 6),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2891 u128 128),Z7700,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z455,Z4660,Z455,Z455⟩,⟨Z1385,(R Z5688 u112 112),Z1385,Z1385⟩,⟨(R u43 Z2248 43),Z7142,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5043,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1577,(R Z5853 u112 112),Z1577,Z1577⟩,⟨(R u49 Z2526 49),(R Z7339 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3570⟩,⟨⟨Z1006,(R (R Z5183 u78 78) u112 112),Z1006,Z1006⟩,⟨Z1807,(R Z6722 u6 6),Z1807,Z1807⟩,⟨(R u113 Z2712 113),Z7474,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3854⟩⟩,⟨⟨⟨Z187,(R Z4412 u87 87),Z187,Z187⟩,⟨(R u8 Z1221 8),(R (R Z5527 u87 87) u112 112),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6982 u6 6) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2996 u90 90),(R Z7764 u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4911 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1418,Z5719,Z1418,Z1418⟩,⟨(R u45 Z2310 45),Z7193,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3339⟩,⟨⟨Z809,(R Z5078 u78 78),Z809,Z809⟩,⟨Z1599,(R Z6078 u6 6),Z1599,Z1599⟩,⟨Z2575,(R Z7364 u16 16),Z2575,Z2575⟩,Z3618⟩,⟨⟨(R Z1039 u92 92),Z5252,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1879,(R Z6796 u92 92),Z1879,Z1879⟩,⟨(R u126 Z2771 126),Z7534,(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4104 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1057,Z5262,Z1057,Z1057⟩,⟨Z1885,Z6809,Z1885,Z1885⟩,⟨(R u63 Z2796 63),(R Z7578 u92 92),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4484 u102 102),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1245,(R Z5536 u87 87),Z1245,Z1245⟩,⟨Z2155,(R (R Z6995 u6 6) u92 92),Z2155,Z2155⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7773,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4918 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1425 26),(R Z5728 u102 102),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 Z2315 109),(R Z7228 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3394⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u112 112),(R Z5085 u78 78),(R (R (R Z829 u72 72) u78 78) u112 112),(R (R (R Z829 u72 72) u78 78) u112 112)⟩,⟨(R Z1621 u127 127),(R Z6169 u16 16),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2602 113),(R Z7372 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4160 u78 78) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1132 86),(R Z5288 u102 102),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1996,(R Z6843 u92 92),Z1996,Z1996⟩,⟨Z2844,(R Z7643 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u8 Z306 8),(R Z4536 u112 112),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u26 Z1311 26),(R (R Z5563 u87 87) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2216 43),(R Z7054 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7834,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z606,(R Z4973 u87 87),Z606,Z606⟩,⟨Z1492,(R (R Z5763 u102 102) u112 112),Z1492,Z1492⟩,⟨(R u45 Z2334 45),Z7263,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩,⟨⟨Z957,(R Z5135 u78 78),Z957,Z957⟩,⟨Z1654,Z6304,Z1654,Z1654⟩,⟨Z2654,Z7423,Z2654,Z2654⟩,Z3713⟩⟩,⟨⟨⟨Z87,Z4230,Z87,Z87⟩,⟨Z1151,(R Z5358 u112 112),Z1151,Z1151⟩,⟨Z2044,(R Z6888 u6 6),Z2044,Z2044⟩,⟨(R u64 Z2860 64),Z7678,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4596,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R u26 Z1327 26),Z5666,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2237 107),Z7125,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R u109 Z660 109),Z5015,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u26 Z1525 26),(R Z5807 u112 112),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u113 Z2513 113),(R (R Z7310 u16 16) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3519⟩,⟨⟨Z995,(R Z5162 u78 78),Z995,Z995⟩,⟨Z1749,(R Z6552 u92 92),Z1749,Z1749⟩,⟨Z2675,(R Z7449 u92 92),Z2675,Z2675⟩,Z3794⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4378 u87 87),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1167,(R (R Z5392 u102 102) u112 112),Z1167,Z1167⟩,⟨(R u8 Z2064 8),(R (R Z6924 u6 6) u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u113 Z2928 113),(R Z7733 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4684,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1404,(R Z5698 u112 112),Z1404,Z1404⟩,⟨(R u107 Z2270 107),(R Z7174 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3282 64)⟩,⟨⟨Z753,(R Z5057 u78 78),Z753,Z753⟩,⟨(R u63 Z1582 63),(R Z5992 u92 92),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u49 Z2532 49),(R Z7345 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3578⟩,⟨⟨Z1018,Z5198,Z1018,Z1018⟩,⟨(R u107 Z1830 107),Z6758,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2720 113),Z7503,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1076 86),Z5268,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1889,(R Z6819 u92 92),Z1889,Z1889⟩,⟨Z2816,(R Z7595 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z221 65),Z4497,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1260 26),(R Z5542 u87 87),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2178,(R Z7001 u6 6),Z2178,Z2178⟩,⟨(R u107 Z3041 107),Z7779,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4928,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1429 26),Z5740,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u109 Z2320 109),(R Z7238 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5106 u78 78) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1625,(R Z6194 u92 92),Z1625,Z1625⟩,⟨(R u113 Z2612 113),(R Z7390 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4170 u78 78) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1137 86),Z5300,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R Z2020 u47 47),Z6850,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u64 Z2848 64),(R Z7649 u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z320,Z4556,Z320,Z320⟩,⟨(R u26 Z1315 26),(R Z5574 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2224 43),(R Z7062 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3105⟩,⟨⟨(R Z614 u92 92),Z4992,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1503,(R Z5769 u112 112),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7287,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3467⟩,⟨⟨Z982,(R Z5145 u78 78),Z982,Z982⟩,⟨(R (R Z1673 u92 92) u128 128),Z6332,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2662,Z7431,Z2662,Z2662⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4240,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z5368 u112 112),Z1155,Z1155⟩,⟨Z2050,(R Z6898 u6 6),Z2050,Z2050⟩,⟨Z2876,(R Z7689 u92 92),Z2876,Z2876⟩⟩,⟨⟨Z406,(R Z4624 u102 102),Z406,Z406⟩,⟨Z1362,Z5674,Z1362,Z1362⟩,⟨(R u107 Z2241 107),(R Z7132 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z692 u6 6) u16 16),Z5023,(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨(R u126 (R u86 Z1554 86) 126),(R Z5824 u102 102),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u113 Z2517 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3540⟩,⟨⟨Z999,(R (R Z5169 u78 78) u102 102),Z999,Z999⟩,⟨Z1772,Z6586,Z1772,Z1772⟩,⟨Z2679,Z7454,Z2679,Z2679⟩,Z3810⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4388 u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1201,Z5405,Z1201,Z1201⟩,⟨(R u8 Z2069 8),(R Z6937 u6 6),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u26 Z2962 26),(R Z7737 u92 92),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4698 u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1410 u92 92),(R Z5709 u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2277 107),(R Z7179 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3318⟩,⟨⟨Z764,(R Z5067 u78 78),Z764,Z764⟩,⟨Z1586,Z6008,Z1586,Z1586⟩,⟨(R u113 Z2552 113),(R (R Z7354 u16 16) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3593⟩,⟨⟨Z1025,(R Z5224 u87 87),Z1025,Z1025⟩,⟨Z1853,Z6781,Z1853,Z1853⟩,⟨Z2734,(R Z7522 u92 92),Z2734,Z2734⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4136 u78 78) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1123 86),(R Z5272 u112 112),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u109 Z1930 109),Z6824,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2836 u87 87),Z7600,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z231 65),Z4504,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1301 u90 90),(R (R Z5546 u87 87) u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2202,(R Z7005 u6 6),Z2202,Z2202⟩,⟨(R u64 Z3063 64),Z7787,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4940,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1466,(R Z5753 u102 102),Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z7243,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3439⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5110 u78 78) u87 87) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1632 64),Z6218,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2617 113),(R Z7401 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4200 u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1142 86),(R Z5328 u87 87),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z2026,Z6857,Z2026,Z2026⟩,⟨Z2852,Z7654,Z2852,Z2852⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4568,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u26 Z1319 26),Z5653,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2228 107),(R Z7085 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z618,Z4999,Z618,Z618⟩,⟨Z1514,Z5776,Z1514,Z1514⟩,⟨(R u49 Z2495 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3493⟩,⟨⟨Z986,(R Z5151 u78 78),Z986,Z986⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6454 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2666,Z7436,Z2666,Z2666⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4276,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1159,Z5375,Z1159,Z1159⟩,⟨Z2054,(R Z6911 u6 6),Z2054,Z2054⟩,⟨(R Z2887 u128 128),(R Z7695 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4640 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R (R Z5682 u102 102) u112 112),Z1382,Z1382⟩,⟨(R u43 Z2245 43),Z7139,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u63 (R Z3237 u47 47) 63)⟩,⟨⟨(R Z696 u6 6),(R Z5032 u102 102),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1574,(R Z5832 u102 102),Z1574,Z1574⟩,⟨Z2522,(R (R Z7333 u16 16) u92 92),Z2522,Z2522⟩,Z3563⟩,⟨⟨Z1003,(R (R Z5178 u78 78) u112 112),Z1003,Z1003⟩,⟨Z1781,Z6664,Z1781,Z1781⟩,⟨(R u49 Z2688 49),Z7458,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3823⟩⟩,⟨⟨⟨Z176,(R (R Z4402 u87 87) u112 112),Z176,Z176⟩,⟨(R u8 Z1211 8),(R Z5522 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),(R Z6962 u6 6),(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨(R u126 Z2984 126),(R Z7745 u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4904 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1415 26),Z5713,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u45 Z2300 45),(R Z7186 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3325⟩,⟨⟨Z774,(R (R Z5074 u78 78) u87 87),Z774,Z774⟩,⟨(R u63 Z1590 63),(R (R Z6038 u6 6) u16 16),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2556 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3615⟩,⟨⟨(R Z1036 u92 92),(R Z5231 u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1873,Z6787,Z1873,Z1873⟩,⟨(R (R Z2760 u22 22) u62 62),Z7531,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4150 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1127 86),(R Z5280 u112 112),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R Z1965 u6 6),Z6837,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2840,Z7634,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z239 65),(R Z4524 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,(R (R Z5554 u87 87) u112 112),Z1306,Z1306⟩,⟨(R u43 Z2210 43),(R Z7024 u6 6),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3080,Z7792,Z3080,Z3080⟩⟩,⟨⟨(R Z591 u16 16),Z4948,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1487,Z5757,Z1487,Z1487⟩,⟨Z2329,(R Z7251 u92 92),Z2329,Z2329⟩,Z3455⟩,⟨⟨(R u86 Z922 86),(R Z5128 u78 78),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u64 Z1640 64),(R (R Z6254 u16 16) u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2650,Z7412,Z2650,Z2650⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4216,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1146 86),(R Z5336 u87 87),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2035,Z6870,Z2035,Z2035⟩,⟨Z2856,Z7673,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z360 8),Z4576,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1323 26),Z5659,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2233 107),Z7098,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3191 126)⟩,⟨⟨(R u45 Z628 45),(R Z5007 u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,(R Z5790 u102 102),Z1518,Z1518⟩,⟨(R u113 Z2508 113),(R Z7302 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩,⟨⟨Z991,(R Z5158 u78 78),Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6482,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2671,(R Z7444 u92 92),Z2671,Z2671⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4298,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1163,Z5379,Z1163,Z1163⟩,⟨Z2060,(R (R Z6920 u6 6) u16 16),Z2060,Z2060⟩,⟨(R Z2892 u128 128),Z7702,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z459,Z4664,Z459,Z459⟩,⟨Z1397,Z5689,Z1397,Z1397⟩,⟨(R u43 Z2249 43),Z7149,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 (R u63 Z3272 63) 64)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5044,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1578,(R Z5854 u112 112),Z1578,Z1578⟩,⟨(R u49 Z2527 49),(R Z7340 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3572⟩,⟨⟨Z1007,(R (R Z5184 u78 78) u112 112),Z1007,Z1007⟩,⟨(R u107 Z1815 107),(R Z6725 u6 6),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2713 113),Z7477,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3859⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4472,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1223 u22 22),(R Z5528 u87 87),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6987 u6 6),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z7769,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z531 43),(R Z4912 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1419,(R Z5720 u112 112),Z1419,Z1419⟩,⟨(R u45 Z2311 45),Z7194,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3351⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5079 u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1601,(R Z6094 u6 6),Z1601,Z1601⟩,⟨(R u49 Z2576 49),(R Z7365 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3619⟩,⟨⟨(R Z1040 u92 92),(R Z5253 u112 112),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1880,Z6797,Z1880,Z1880⟩,⟨(R u126 (R u86 Z2775 86) 126),Z7535,(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩,Z4084⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28220 ok28220)
