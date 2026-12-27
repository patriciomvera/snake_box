import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s22489 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 113259361976336) (lf 57349) (lf 57349)) (node (lf 7315267597) (lf 90169080578056) (lf 7315267597) (lf 7315267597)) (node (lf 9003002018649834406036) (lf 9002803832771928522790) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298276040563618513108)) (node (node (lf 10403045515) (lf 138551351017536) (lf 10403045515) (lf 10403045515)) (node (lf 16443187381) (lf 7231889365801174908940) (lf 16443187381) (lf 16443187381)) (node (lf 794719) (lf 8560172053591711318066) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 29139004465171) (lf 8265006123018195828766) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926222979120) (lf 8707628896098669903892) (lf 175926222979120) (lf 175926222979120)) (lf 16577781927) (lf 3424599)) (node (node (lf 1026919682362613922) (lf 122606285127700) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1062970472298791108) (lf 11812470832) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 140203773452495) (lf 13826023502))) (node (node (node (lf 7158066364012550996100) (lf 9372080975723843518480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401449) (lf 8707691939896383438856) (lf 401449) (lf 401449)) (node (lf 1728711) (lf 8707664936990316838954) (lf 1728711) (lf 1728711)) (lf 2039929)) (node (node (lf 43432789811215) (lf 131955623329876) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120705081) (lf 97865930522636) (lf 8120705081) (lf 8120705081)) (node (lf 8302034753247350751392) (lf 129755123646526) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277077)) (node (node (lf 1269787) (lf 7822284277342989189172) (lf 1269787) (lf 1269787)) (node (lf 14295834821) (lf 101165002326036) (lf 14295834821) (lf 14295834821)) (lf 136904835915945) (lf 3285391)) (node (node (lf 26940786663433) (lf 1004399484933111844) (lf 26940786663433) (lf 26940786663433)) (node (lf 1712209) (lf 1099005863165591656) (lf 1712209) (lf 1712209)) (lf 62129722499121) (lf 107215269134364))) (node (node (node (lf 13221666949) (lf 113260301500446) (lf 13221666949) (lf 13221666949)) (node (lf 132504104607889) (lf 7231790286609372577804) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564368585) (lf 7231925414389403238448) (lf 14564368585) (lf 14564368585)) (lf 8523849851)) (node (node (lf 9346855575561) (lf 1008893184392282140) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466539) (lf 765699907113009166) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 134156257230956) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 10551960982613777399822) (lf 8265042170506912530496) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 855774099891798052) (lf 57729796874311) (lf 57729796874311)) (lf 7449976939) (lf 3219847)) (node (node (lf 92919941079177) (lf 1062972119954849848) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595529) (lf 9002776810074652622884) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367650955440) (lf 1134999476013858856))) (node (node (node (lf 110510650499207) (lf 139649252048936) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987412517) (lf 1098966279404814348) (lf 64324987412517) (lf 64324987412517)) (node (lf 1663131) (lf 8560226095687728234544) (lf 1663131) (lf 1663131)) (lf 16980599021)) (node (node (lf 114908697043081) (lf 1117005965339246620) (lf 114908697043081) (lf 114908697043081)) (node (lf 69823350956063) (lf 828750302298963988) (lf 69823350956063) (lf 69823350956063)) (lf 16443580645) (lf 3227973)) (node (node (lf 105563922088080) (lf 9150666041026793046100) (lf 105563922088080) (lf 105563922088080)) (node (lf 1663115) (lf 801734202898137130) (lf 1663115) (lf 1663115)) (lf 139104396091621) (lf 107212047613968)) (node (node (lf 8560118009301034123428) (lf 81372987424776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1745107) (lf 9002839860469435924516) (lf 1745107) (lf 1745107)) (lf 112434528969722038816768052) (lf 1008922877850550356)))) (node (node (node (node (lf 1204357) (lf 136349106503696) (lf 1204357) (lf 1204357)) (node (lf 4228259879) (lf 6567806576947399835656) (lf 4228259879) (lf 4228259879)) (node (lf 974937) (lf 101166210285606) (lf 974937) (lf 974937)) (lf 9298262528114529304756)) (node (node (lf 7453250302387237781643) (lf 123158724870216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443154581) (lf 6567833600744187363340) (lf 16443154581) (lf 16443154581)) (node (lf 1843423) (lf 8781713126461723738162) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 117110136283283) (lf 9371810767442782191646) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526449) (lf 7010555462912068419604) (lf 12953526449) (lf 12953526449)) (lf 66528037642281) (lf 3440993)) (node (node (lf 335911) (lf 1062965520469164052) (lf 335911) (lf 335911)) (node (lf 1062970471896088716) (lf 1062947379332612146) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1144046262788374734) (lf 15033983072))) (node (node (node (lf 4630585349) (lf 13422362652) (lf 4630585349) (lf 4630585349)) (node (lf 4362477609) (lf 114358336749576) (lf 4362477609) (lf 4362477609)) (node (lf 2023623) (lf 104465013653546) (lf 2023623) (lf 2023623)) (lf 13872496543863466033208)) (node (node (lf 113809185431691) (lf 131956428636256) (lf 113809185431691) (lf 113809185431691)) (node (lf 106115288703145) (lf 104463000387596) (lf 106115288703145) (lf 106115288703145)) (node (lf 843877) (lf 8707908152260916215888) (lf 843877) (lf 843877)) (lf 3440925)) (node (node (lf 10671579275) (lf 7822320306140008218676) (lf 10671579275) (lf 10671579275)) (node (lf 14295801989) (lf 9002947938064399990804) (lf 14295801989) (lf 14295801989)) (lf 136904835899561) (lf 3482023)) (node (node (lf 31339370061861) (lf 1062972119015325738) (lf 31339370061861) (lf 31339370061861)) (node (lf 62128917192783) (lf 16375873652) (lf 62128917192783) (lf 62128917192783)) (lf 13577312604388730732592) (lf 123158389325852))) (node (node (node (lf 2617319431) (lf 136350046027806) (lf 2617319431) (lf 2617319431)) (node (lf 1080969475564830864) (lf 81373255860236) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 16711885001) (lf 97868346441776) (lf 16711885001) (lf 16711885001)) (lf 2072827)) (node (node (lf 26939175837705) (lf 1116991671687872540) (lf 26939175837705) (lf 26939175837705)) (node (lf 2056363) (lf 10738581518) (lf 2056363) (lf 2056363)) (lf 1990819) (lf 3424567)) (node (node (lf 105014166282391) (lf 8855365002464456196160) (lf 105014166282391) (lf 105014166282391)) (node (lf 57729796874249) (lf 11007164452) (lf 57729796874249) (lf 57729796874249)) (lf 15906726059) (lf 3441021)) (node (node (lf 128104447402121) (lf 16376291444) (lf 128104447402121) (lf 128104447402121)) (node (lf 132505178595473) (lf 7010555471708161441828) (lf 132505178595473) (lf 132505178595473)) (lf 16846332147) (lf 1116999922052169780))) (node (node (node (lf 756683911430455428) (lf 116560312827956) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64325255864341) (lf 6493992581253686394892) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510321749) (lf 8707908134668730171440) (lf 6510321749) (lf 6510321749)) (lf 1139548161054703836)) (node (node (lf 97317584773257) (lf 1080987063388209180) (lf 97317584773257) (lf 97317584773257)) (node (lf 8523341855) (lf 10738630676) (lf 8523341855) (lf 8523341855)) (lf 15906676933) (lf 3424585)) (node (node (lf 123158188531856) (lf 1004384089891045384) (lf 123158188531856) (lf 123158188531856)) (node (lf 14027415693) (lf 1044928582776586282) (lf 14027415693) (lf 14027415693)) (lf 1135039063399416036) (lf 1144021517400522768)) (node (node (lf 1400875) (lf 792721504474628104) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 114360215797796) (lf 1744981) (lf 1744981)) (lf 136905641320629) (lf 1080987068958376032)))) (node (node (node (node (lf 1204359) (lf 864770297587531792) (lf 1204359) (lf 1204359)) (node (lf 7449485327) (lf 6789194527430081380360) (lf 7449485327) (lf 7449485327)) (node (lf 581655) (lf 6789194546121779052586) (lf 581655) (lf 581655)) (lf 991351)) (node (node (lf 1946296333) (lf 139651399532616) (lf 1946296333) (lf 1946296333)) (node (lf 4228325415) (lf 8707655913298387664908) (lf 4228325415) (lf 4228325415)) (node (lf 1843297) (lf 104465953177656) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 116560313360530) (lf 9372026940224896368670) (lf 116560313360530) (lf 116560313360530)) (node (lf 565315) (lf 9002803822876323872788) (lf 565315) (lf 565315)) (lf 108807751488355205487820840) (lf 3539297)) (node (node (lf 1035920284480454790) (lf 122606553661476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465358) (lf 1044936279357980728) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129856946281) (lf 16912769148))) (node (node (node (lf 4630814725) (lf 16107044892) (lf 4630814725) (lf 4630814725)) (node (lf 4362477585) (lf 134149546344456) (lf 4362477585) (lf 4362477585)) (node (lf 1777753) (lf 8707908131370195288106) (lf 1777753) (lf 1777753)) (lf 136905775554793)) (node (node (lf 113810124955783) (lf 136355548954736) (lf 113810124955783) (lf 113810124955783)) (node (lf 136352328261812) (lf 129751768203276) (lf 136352328261812) (lf 136352328261812)) (node (lf 1925349) (lf 129756331606096) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 1279038238836817932) (lf 8855392017465150701620) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302198343) (lf 129752305074196) (lf 5302198343) (lf 5302198343)) (lf 132506789159081) (lf 3252619)) (node (node (lf 57728185999397) (lf 1004403883784994864) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750363153) (lf 8560036937906308562980) (lf 53331750363153) (lf 53331750363153)) (lf 132507192074417) (lf 139651063988252))) (node (node (node (lf 13355835527) (lf 105564391079976) (lf 13355835527) (lf 13355835527)) (node (lf 11289920812058490978322) (lf 792721504743063564) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 680011) (lf 8707691961886615994416) (lf 680011) (lf 680011)) (lf 2056435)) (node (node (lf 88520417992845) (lf 1116998268757737500) (lf 88520417992845) (lf 88520417992845)) (node (lf 2072757) (lf 101164599672846) (lf 2072757) (lf 2072757)) (lf 7047258181) (lf 3408193)) (node (node (lf 8191210140627843104918) (lf 8855446067257749012544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769540) (lf 828753601639153702) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15772246187) (lf 3359103)) (node (node (lf 101716168319113) (lf 6567671468958578475016) (lf 101716168319113) (lf 101716168319113)) (node (lf 16175079633) (lf 96768029491236) (lf 16175079633) (lf 16175079633)) (lf 2007157) (lf 1008913531800387648))) (node (node (node (lf 900812294115631238) (lf 138550545711156) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12416622771) (lf 8707601870102859120652) (lf 12416622771) (lf 12416622771)) (node (lf 6241820701) (lf 9003074054247129382960) (lf 6241820701) (lf 6241820701)) (lf 14093884496544365527102)) (node (node (lf 7674638256168252850316) (lf 1144046255204073500) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325151) (lf 6789140490831622602772) (lf 17114325151) (lf 17114325151)) (lf 15369543845) (lf 3490127)) (node (node (lf 1351843) (lf 950350790235832332) (lf 1351843) (lf 1351843)) (node (lf 14027366541) (lf 801737501433020464) (lf 14027366541) (lf 14027366541)) (lf 7584211023) (lf 13087522846)) (node (node (lf 3288686629) (lf 1044923083607834632) (lf 3288686629) (lf 3288686629)) (node (lf 102762974726246480931749908) (lf 130852890460196) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 139104933028053) (lf 1144046259834699888)))) (node (node (node (node (lf 1335435) (lf 7084360451406527102992) (lf 1335435) (lf 1335435)) (node (lf 4228210703) (lf 7231925392399170682888) (lf 4228210703) (lf 4228210703)) (node (lf 1827033) (lf 9002803834970951778346) (lf 1827033) (lf 1827033)) (lf 16712130791)) (node (node (lf 79174300680324) (lf 136353267253326) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362543157) (lf 7231925394598193938444) (lf 4362543157) (lf 4362543157)) (node (lf 1585320401457348688) (lf 129754720993336) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375377)) (node (node (lf 253975) (lf 8855247895680004816936) (lf 253975) (lf 253975)) (node (lf 1613893) (lf 9002812830075578630164) (lf 1613893) (lf 1613893)) (lf 108807751488355205353373736) (lf 3342691)) (node (node (lf 31338833174565) (lf 129757338665068) (lf 31338833174565) (lf 31338833174565)) (node (lf 8191291231262545068174) (lf 1062957274937262148) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856913457) (lf 17046683715))) (node (node (node (lf 10000375941) (lf 92369580261406) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446929) (lf 6272559594774731063308) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288969) (lf 130853293113386) (lf 6510288969) (lf 6510288969)) (lf 9187586568371679461560)) (node (node (lf 927828394321764490) (lf 139654620758136) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1564851) (lf 7010429358823966933006) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 129757942218856) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 1279072873654419468) (lf 9371954894725486215220) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503843527) (lf 765702107344224292) (lf 15503843527) (lf 15503843527)) (lf 8855486620552901755048) (lf 3449251)) (node (node (lf 57727649128457) (lf 1062972119552196658) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206735) (lf 6567806592340562624548) (lf 15101206735) (lf 15101206735)) (lf 1085498367919587536) (lf 1008913529518686238))) (node (node (node (lf 9740205152082650513412) (lf 123156577386536) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579237) (lf 882793497290637324) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810635) (lf 9002866888664269963312) (lf 1810635) (lf 1810635)) (lf 1711436586065756252)) (node (node (lf 97317584773263) (lf 1008916274136809500) (lf 97317584773263) (lf 97317584773263)) (node (lf 4362592287) (lf 747685509006147604) (lf 4362592287) (lf 4362592287)) (lf 7852564549) (lf 3522881)) (node (node (lf 106113677910161) (lf 9372081009808703979598) (lf 106113677910161) (lf 106113677910161)) (node (lf 8560262142083443753096) (lf 1062940782262845478) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8389533805) (lf 3473791)) (node (node (lf 128105521225897) (lf 720657313366704136) (lf 128105521225897) (lf 128105521225897)) (node (lf 123709085524113) (lf 97867541135396) (lf 123709085524113) (lf 123709085524113)) (lf 68727597867061) (lf 1144021520621748288))) (node (node (node (lf 9597722763) (lf 116561118134336) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 6494019602851450667020) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980386013) (lf 8707691962986127622194) (lf 16980386013) (lf 16980386013)) (lf 1148555360443547838)) (node (node (lf 10134659219) (lf 8264952079822667284510) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047669808) (lf 9002758786880050085908) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040927463) (lf 3424597)) (node (node (lf 1351717) (lf 1004407179904008204) (lf 1351717) (lf 1351717)) (node (lf 15906611397) (lf 936845490254381104) (lf 15906611397) (lf 15906611397)) (lf 140203907735783) (lf 12886237248)) (node (node (lf 7315218469) (lf 6125057697579801018376) (lf 7315218469) (lf 7315218469)) (node (lf 134705007206549) (lf 6789194543922755797030) (lf 134705007206549) (lf 134705007206549)) (lf 139104664461525) (lf 86871082516496))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116557896908816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315169293) (lf 6494001586253917896712) (lf 7315169293) (lf 7315169293)) (node (lf 9002984002601856041108) (lf 96768163708966) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298276040563618513076)) (node (node (lf 11476787339) (lf 139650862661696) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025317) (lf 8707628891700623392780) (lf 134702591025317) (lf 134702591025317)) (node (lf 778319) (lf 8707746006181656166450) (lf 778319) (lf 778319)) (lf 3285391)) (node (node (lf 29139004465157) (lf 8855301933377975222302) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953575609) (lf 93468420816916) (lf 12953575609) (lf 12953575609)) (lf 15503777959) (lf 3318163)) (node (node (lf 1026913085091496068) (lf 950356288330924052) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 990906280788394124) (lf 828760198708920370) (lf 990906280788394124) (lf 990906280788394124)) (lf 9372026984762366017742) (lf 14228414548))) (node (node (node (lf 1089541) (lf 10603446300) (lf 1089541) (lf 1089541)) (node (lf 532529) (lf 101164197019656) (lf 532529) (lf 532529)) (node (lf 2023635) (lf 97867943788586) (lf 2023635) (lf 2023635)) (lf 66528306077753)) (node (node (lf 5301739535) (lf 136353669906516) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023605) (lf 8707691942095406694412) (lf 66524816023605) (lf 66524816023605)) (node (lf 1013431976714764448) (lf 130854635290686) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326229)) (node (node (lf 2080612379) (lf 9150449850652492824628) (lf 2080612379) (lf 2080612379)) (node (lf 15369576645) (lf 9002866873271107174420) (lf 15369576645) (lf 15369576645)) (lf 128108608430249) (lf 3375473)) (node (node (lf 57727649128487) (lf 1062972118612672548) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 15570567272) (lf 53331750412361) (lf 53331750412361)) (lf 62129454063665) (lf 109964249595932))) (node (node (node (lf 13221798021) (lf 116558836432926) (lf 13221798021) (lf 13221798021)) (node (lf 105564995911824) (lf 8559955859918876213260) (lf 105564995911824) (lf 105564995911824)) (node (lf 16711885013) (lf 8560090987698906873904) (lf 16711885013) (lf 16711885013)) (lf 8389615731)) (node (node (lf 26939175854093) (lf 1116979577059786780) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466523) (lf 792721504877281294) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 134156391448686) (lf 1925315) (lf 1925315)) (lf 3506485)) (node (node (lf 10551960982613777367054) (lf 8855337980866691924032) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729796874309) (lf 882795697656070180) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 3375485)) (node (node (lf 128104447402149) (lf 14966784056) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858284177) (lf 93469494558756) (lf 114912858284177) (lf 114912858284177)) (lf 1085497268139327664) (lf 1144006675268616232))) (node (node (node (lf 92918464454789) (lf 105565196386356) (lf 92918464454789) (lf 92918464454789)) (node (lf 64324987412501) (lf 10738565132) (lf 64324987412501) (lf 64324987412501)) (node (lf 2056347) (lf 8707800048277673082928) (lf 2056347) (lf 2056347)) (lf 16980549869)) (node (node (lf 97317584773261) (lf 1135020364117164060) (lf 97317584773261) (lf 97317584773261)) (node (lf 516127) (lf 1044923084413141012) (lf 516127) (lf 516127)) (lf 15638241477) (lf 3260741)) (node (node (lf 123156108132496) (lf 9298239993616737894484) (lf 123156108132496) (lf 123156108132496)) (node (lf 15772278987) (lf 828755800662409258) (lf 15772278987) (lf 15772278987)) (lf 16175177957) (lf 878307490117713936)) (node (node (lf 8560081976655523119240) (lf 738678308946083848) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1728707) (lf 101166076067876) (lf 1728707) (lf 1728707)) (lf 112434676557187076642734132) (lf 1117009268907638868)))) (node (node (node (node (lf 1335429) (lf 138548129792016) (lf 1335429) (lf 1335429)) (node (lf 3288653839) (lf 6789167505832317108232) (lf 3288653839) (lf 3288653839)) (node (lf 729111) (lf 104464745218086) (lf 729111) (lf 729111)) (lf 9298276040562678857908)) (node (node (lf 1155085) (lf 131954818023496) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 6789194529629104635916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827023) (lf 9003074055346641010738) (lf 1827023) (lf 1827023)) (lf 3514795)) (node (node (lf 117110136283269) (lf 9371846796239801221150) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526433) (lf 7231916391796985692180) (lf 12953526433) (lf 12953526433)) (lf 62129453998121) (lf 3473761)) (node (node (lf 92370185240710) (lf 1062972117538930708) (lf 92370185240710) (lf 92370185240710)) (node (lf 1062970472298741900) (lf 1098976176351641650) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1144046262788341966) (lf 16107724912))) (node (node (node (lf 4630618117) (lf 13825064988) (lf 4630618117) (lf 4630618117)) (node (lf 4362477585) (lf 127552476479496) (lf 4362477585) (lf 4362477585)) (node (lf 1630359) (lf 8707746001783609655338) (lf 1630359) (lf 1630359)) (lf 113643491687329514818043960)) (node (node (lf 87420906365063) (lf 136354475212896) (lf 87420906365063) (lf 87420906365063)) (node (lf 136901614280873) (lf 107761535320076) (lf 136901614280873) (lf 136901614280873)) (node (lf 942183) (lf 8781695128555888640080) (lf 942183) (lf 942183)) (lf 3473693)) (node (node (lf 1302683) (lf 8855337974269622157364) (lf 1302683) (lf 1302683)) (node (lf 15369543813) (lf 114359142055956) (lf 15369543813) (lf 15369543813)) (lf 128108474212521) (lf 3506545)) (node (node (lf 26940786647049) (lf 14161362986) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750412305) (lf 6272640672762163413028) (lf 53331750412305) (lf 53331750412305)) (lf 132507192107241) (lf 131954482479132))) (node (node (node (lf 10134560903) (lf 138549069316126) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 738678309214519308) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 7010591507102250238000) (lf 761931) (lf 761931)) (lf 17114816755)) (node (node (lf 44533509398541) (lf 1135006070465789980) (lf 44533509398541) (lf 44533509398541)) (node (lf 1126004372394033306) (lf 8560090969007209201678) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1597603) (lf 3506487)) (node (node (lf 105014166282383) (lf 9298086860234290741312) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877828) (lf 765703206855852070) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846282987) (lf 3473789)) (node (node (lf 101716705222821) (lf 16376389748) (lf 101716705222821) (lf 101716705222821)) (node (lf 15101206729) (lf 8560081973902582349860) (lf 15101206729) (lf 15101206729)) (lf 16443662515) (lf 1135014320561684532))) (node (node (node (lf 900799099506311300) (lf 123157382692916) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987297813) (lf 6567779557548658819084) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389402717) (lf 8781695110963702595632) (lf 8389402717) (lf 8389402717)) (lf 2089087)) (node (node (lf 114910844690577) (lf 1117015860944044060) (lf 114910844690577) (lf 114910844690577)) (node (lf 12953575583) (lf 6272631656766815633428) (lf 12953575583) (lf 12953575583)) (lf 15906676901) (lf 3359055)) (node (node (lf 303139) (lf 1004400582565707784) (lf 303139) (lf 303139)) (node (lf 15906463941) (lf 1062942981286101034) (lf 15906463941) (lf 15906463941)) (lf 1957999) (lf 1335324)) (node (node (lf 352267) (lf 801728703729385480) (lf 352267) (lf 352267)) (node (lf 64327135043605) (lf 127554355527716) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576213) (lf 1117015865977405536)))) (node (node (node (node (lf 1335431) (lf 1008885487810871312) (lf 1335431) (lf 1335431)) (node (lf 4228210727) (lf 7010555456314998652936) (lf 4228210727) (lf 4228210727)) (node (lf 974871) (lf 7010555475006696325162) (lf 974871) (lf 974871)) (lf 1040503)) (node (node (lf 9887580933094851559428) (lf 116562057658446) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228276263) (lf 9002803818478277361676) (lf 4228276263) (lf 4228276263)) (node (lf 12986944728738600517712) (lf 8707746009480191049784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326217)) (node (node (lf 954862087049461892) (lf 9372080983420424912926) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1614019) (lf 96766955749396) (lf 1614019) (lf 1614019)) (lf 108807456308923179341512744) (lf 3162467)) (node (node (lf 126455045701766) (lf 122607358967856) (lf 126455045701766) (lf 126455045701766)) (node (lf 100949364644900102929432590) (lf 1098979474886524984) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946257) (lf 16913031292))) (node (node (node (lf 9463472261) (lf 16643981340) (lf 9463472261) (lf 9463472261)) (node (lf 7583834161) (lf 720654015100207116) (lf 7583834161) (lf 7583834161)) (node (lf 6510288981) (lf 127554758180906) (lf 6510288981) (lf 6510288981)) (lf 1121531563521933528)) (node (node (lf 711647915559436422) (lf 138554572243056) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 136351858458792) (lf 130851279847436) (lf 136351858458792) (lf 136351858458792)) (node (lf 1990885) (lf 130855843250256) (lf 1990885) (lf 1990885)) (lf 3408159)) (node (node (lf 1279072873654468628) (lf 9150539922645040398388) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13893181639) (lf 130851816718356) (lf 13893181639) (lf 13893181639)) (lf 136904835670185) (lf 3375481)) (node (node (lf 57727112224777) (lf 14161412144) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843385361) (lf 9002758795676143108132) (lf 62127843385361) (lf 62127843385361)) (lf 132507057856721) (lf 756694358199435294))) (node (node (node (lf 11208417415) (lf 109962437656616) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 801728703997820940) (lf 16308936883) (lf 16308936883)) (node (lf 1007691) (lf 9002839867066505691184) (lf 1007691) (lf 1007691)) (lf 2056427)) (node (node (lf 97316511015053) (lf 1135012667535654940) (lf 97316511015053) (lf 97316511015053)) (node (lf 16913006772) (lf 8781505941087655018510) (lf 16913006772) (lf 16913006772)) (lf 7047258149) (lf 3440961)) (node (node (lf 8191210140627843104910) (lf 9298167925027583557696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7969930299079227113608) (lf 855775199403425830) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 3383707)) (node (node (lf 128105521160357) (lf 6789032397843495747592) (lf 128105521160357) (lf 128105521160357)) (node (lf 15101206673) (lf 6789203550022498926628) (lf 15101206673) (lf 15101206673)) (lf 66528306159669) (lf 1080971125838446656))) (node (node (node (lf 900812294115631236) (lf 139650057355316) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 101716973740181) (lf 9002749775282748817420) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389369885) (lf 129754184122416) (lf 8389369885) (lf 8389369885)) (lf 14093884494345342271550)) (node (node (lf 7674638256168252850312) (lf 1135043453861691420) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 139650863194270) (lf 8707601874500905631764) (lf 139650863194270) (lf 139650863194270)) (lf 1892455) (lf 3539279)) (node (node (lf 1368227) (lf 1004393985764278284) (lf 1368227) (lf 1368227)) (node (lf 15906611409) (lf 828759099197292592) (lf 15906611409) (lf 15906611409)) (lf 8523735119) (lf 13087604776)) (node (node (lf 3288686605) (lf 1062937482117349384) (lf 3288686605) (lf 3288686605)) (node (lf 134704738771141) (lf 134151425392676) (lf 134704738771141) (lf 134704738771141)) (lf 136905641205973) (lf 1135043458626453624)))) (node (node (node (node (lf 1597579) (lf 9150395787665754980368) (lf 1597579) (lf 1597579)) (node (lf 7449600043) (lf 8560090965708674318344) (lf 7449600043) (lf 7449600043)) (node (lf 1777863) (lf 96768432144426) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 1171471) (lf 138552290541646) (lf 1171471) (lf 1171471)) (node (lf 3825639465) (lf 8560090967907697573900) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457315920) (lf 134152767569976) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408145)) (node (node (lf 10671546515) (lf 9150395800859894513704) (lf 10671546515) (lf 10671546515)) (node (lf 11953940559313576148996) (lf 97866467393556) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 136905372803303) (lf 3178857)) (node (node (lf 22542605918217) (lf 134155385176180) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297806) (lf 13154648132) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856716849) (lf 17047249022))) (node (node (node (lf 11074117765) (lf 98966650126366) (lf 11074117765) (lf 11074117765)) (node (lf 106114751733905) (lf 6493920523659648335884) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967257) (lf 134151828045866) (lf 8120967257) (lf 8120967257)) (lf 1121531562716496056)) (node (node (lf 927828394321764486) (lf 139654889193596) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1564843) (lf 81373390077966) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 130857453863016) (lf 1990887) (lf 1990887)) (lf 3522847)) (node (node (lf 1302559) (lf 9150666023434607001652) (lf 1302559) (lf 1302559)) (node (lf 13893165191) (lf 792723705108496420) (lf 13893165191) (lf 13893165191)) (lf 9150634525732254580904) (lf 3506553)) (node (node (lf 57728185999369) (lf 14161428530) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948559) (lf 6789167521225479897124) (lf 16174948559) (lf 16174948559)) (lf 1085498367919587504) (lf 810740302842593320))) (node (node (node (lf 9740205152083120300038) (lf 131952670539816) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 31339638579221) (lf 1044923083876270092) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056413) (lf 104465416306736) (lf 2056413) (lf 2056413)) (lf 1711436586065690716)) (node (node (lf 114909770817679) (lf 1117002666804314140) (lf 114909770817679) (lf 114909770817679)) (node (lf 8523358271) (lf 765699907515662356) (lf 8523358271) (lf 8523358271)) (lf 7852564517) (lf 3547567)) (node (node (lf 123705863954577) (lf 9150593983432754987092) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663051) (lf 1098969579281874982) (lf 1663051) (lf 1663051)) (lf 139104396091627) (lf 3506559)) (node (node (lf 128104984289417) (lf 6272559592575707807752) (lf 128104984289417) (lf 128104984289417)) (node (lf 132505178546321) (lf 7010591500505180471332) (lf 132505178546321) (lf 132505178546321)) (lf 66528305913909) (lf 954873085252239432))) (node (node (node (lf 10403029131) (lf 123158187999296) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573461) (lf 6567806579146423091212) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810645) (lf 9002839868166017318962) (lf 1810645) (lf 1810645)) (lf 1148555359906676926)) (node (node (lf 10403094675) (lf 8855247890182446678046) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028280) (lf 6494019607249497178132) (lf 175926223028280) (lf 175926223028280)) (lf 15638257831) (lf 3490133)) (node (node (lf 3557105701) (lf 1062972117002059788) (lf 3557105701) (lf 3557105701)) (node (lf 14832672909) (lf 1044931881311469616) (lf 14832672909) (lf 14832672909)) (lf 132507192058063) (lf 13087801408)) (node (node (lf 7315218445) (lf 6493992579054663139336) (lf 7315218445) (lf 7315218445)) (node (lf 134704470204565) (lf 7010555472807673069606) (lf 134704470204565) (lf 134704470204565)) (lf 139104664461493) (lf 98965710602256))))) (node (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (node (lf 3288686631) (lf 6789149491433807593480) (lf 3288686631) (lf 3288686631)) (node (lf 9003002017000365523092) (lf 8560118003799113007142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9298276040563618382004)) (node (node (lf 13624270987) (lf 113263120072776) (lf 13624270987) (lf 13624270987)) (node (lf 12148056213) (lf 9002776796880513089548) (lf 12148056213) (lf 12148056213)) (node (lf 1040479) (lf 8560226096787239862322) (lf 1040479) (lf 1040479)) (lf 3293443)) (node (node (lf 46732801187861) (lf 9150449838557864919070) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575601) (lf 6567833605142233874452) (lf 12953575601) (lf 12953575601)) (lf 1908841) (lf 3375457)) (node (node (lf 8412526037914533249156) (lf 1004410478975811604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062963874826322060) (lf 936846589766008882) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1144046262788374758) (lf 14228676692))) (node (node (node (lf 872488965) (lf 12080021532) (lf 872488965) (lf 872488965)) (node (lf 401425) (lf 104462731952136) (lf 401425) (lf 401425)) (node (lf 1728663) (lf 8707691958588081111082) (lf 1728663) (lf 1728663)) (lf 13872496543863466164312)) (node (node (lf 5301854223) (lf 138552693194836) (lf 5301854223) (lf 5301854223)) (node (lf 66524279119913) (lf 9002839847275296391180) (lf 66524279119913) (lf 66524279119913)) (node (lf 1013431976714698912) (lf 129755526299716) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375389)) (node (node (lf 1946378259) (lf 9298023803242437673012) (lf 1946378259) (lf 1946378259)) (node (lf 13490495621) (lf 104463537258516) (lf 13490495621) (lf 13490495621)) (lf 136905372803301) (lf 3408241)) (node (node (lf 57728185999399) (lf 14161313828) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434569) (lf 15839002732) (lf 62127843434569) (lf 62127843434569)) (lf 13577312605488510795824) (lf 116559171977244))) (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (node (lf 131954281685160) (lf 8707529812508821061644) (lf 131954281685160) (lf 131954281685160)) (node (lf 15101272265) (lf 8707664940288851722288) (lf 15101272265) (lf 15101272265)) (lf 17114833147)) (node (node (lf 44531361898509) (lf 1144001175226662940) (lf 44531361898509) (lf 44531361898509)) (node (lf 2056371) (lf 828750301896310798) (lf 2056371) (lf 2056371)) (lf 1925283) (lf 3522869)) (node (node (lf 86441664369572064459407374) (lf 9298059838636526469184) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120437257) (lf 1062939682751217700) (lf 44535120437257) (lf 44535120437257)) (lf 16846266603) (lf 3391869)) (node (node (lf 97318121824393) (lf 14161576004) (lf 97318121824393) (lf 97318121824393)) (node (lf 132506252353743) (lf 6567833613938326896676) (lf 132506252353743) (lf 132506252353743)) (lf 7852679219) (lf 954870335466537012))) (node (node (node (lf 110510650499205) (lf 109963242962996) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339638464533) (lf 6125057699778824273932) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956932425629850) (lf 8781587024572645507120) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16980549853)) (node (node (lf 114909770817677) (lf 1144027563506122780) (lf 114909770817677) (lf 114909770817677)) (node (lf 1040447) (lf 1062937482922655764) (lf 1040447) (lf 1040447)) (lf 15638241445) (lf 3293509)) (node (node (lf 123158188531870) (lf 9298276029010826690656) (lf 123158188531870) (lf 123158188531870)) (node (lf 13893197963) (lf 855777398426681386) (lf 13893197963) (lf 13893197963)) (lf 16980517101) (lf 900827137522073616)) (node (node (lf 8560118009301034123400) (lf 747685508200841224) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1990867) (lf 104464611000356) (lf 1990867) (lf 1990867)) (lf 139104933028083) (lf 1135023667417153620)))) (node (node (node (node (lf 1597573) (lf 139647641436176) (lf 1597573) (lf 1597573)) (node (lf 7449485351) (lf 8707628889501600137224) (lf 7449485351) (lf 7449485351)) (node (lf 778263) (lf 129753513033766) (lf 778263) (lf 778263)) (lf 2023543)) (node (node (lf 15944059559947) (lf 136352864600136) (lf 15944059559947) (lf 15944059559947)) (node (lf 9002839869819446395028) (lf 7010555458514021908492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2089183) (lf 129754318340146) (lf 2089183) (lf 2089183)) (lf 3178761)) (node (node (lf 98966046916740) (lf 8265096195010743402526) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953460897) (lf 8560081965106489327636) (lf 12953460897) (lf 12953460897)) (lf 66527500509225) (lf 3490145)) (node (node (lf 126455112851618) (lf 14161182740) (lf 126455112851618) (lf 126455112851618)) (node (lf 100949364644900102929465414) (lf 11946688562) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696983758) (lf 16644333688))) (node (node (node (lf 2483200005) (lf 14227767324) (lf 2483200005) (lf 2483200005)) (node (lf 7583834161) (lf 129751499767816) (lf 7583834161) (lf 7583834161)) (node (lf 2023575) (lf 107763548586026) (lf 2023575) (lf 2023575)) (lf 13872496543862660726840)) (node (node (lf 113809185431687) (lf 138553498501216) (lf 113809185431687) (lf 113809185431687)) (node (lf 136902151184553) (lf 114358605185036) (lf 136902151184553) (lf 136902151184553)) (node (lf 106994141370981130044981282) (lf 127557308317776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 1269907) (lf 9150485879449511854132) (lf 1269907) (lf 1269907)) (node (lf 8412670170696942895236) (lf 8707908119275567382548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136905372803273) (lf 3277173)) (node (node (lf 57727649128485) (lf 14966669354) (lf 57727649128485) (lf 57727649128485)) (node (lf 62127843434513) (lf 6494001601647080685604) (lf 62127843434513) (lf 62127843434513)) (lf 132507192107217) (lf 136352529055772))) (node (node (node (lf 11208302727) (lf 139648580960286) (lf 11208302727) (lf 11208302727)) (node (lf 3557187603) (lf 747685508469276684) (lf 3557187603) (lf 3557187603)) (node (lf 1007709) (lf 7231952435987167510576) (lf 1007709) (lf 1007709)) (lf 17114816747)) (node (node (lf 10035389090457605750796) (lf 954868679756480540) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1581237) (lf 8707664921597154050062) (lf 1581237) (lf 1581237)) (lf 8929278100447367282850) (lf 3350935)) (node (node (lf 87421577519247) (lf 9371873836529263165504) (lf 87421577519247) (lf 87421577519247)) (node (lf 99135754527527676485877768) (lf 792724804620124198) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943819) (lf 3506557)) (node (node (lf 97318121808009) (lf 5460866824533992112136) (lf 97318121808009) (lf 97318121808009)) (node (lf 16174948553) (lf 8707655926492527198244) (lf 16174948553) (lf 16174948553)) (lf 16577880243) (lf 1144021519816441908))) (node (node (node (lf 7379454313395251101828) (lf 131953475846196) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11363716797751741530132) (lf 6789140486433576091660) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510321693) (lf 127555160834096) (lf 6510321693) (lf 6510321693)) (lf 14093884496544902529118)) (node (node (lf 6493974569610265067656) (lf 1144037459110920220) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 17114341567) (lf 6493992585651732906004) (lf 17114341567) (lf 17114341567)) (lf 16443547845) (lf 3440975)) (node (node (lf 352291) (lf 122606285062156) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 1098971778305130538) (lf 13624713357) (lf 13624713357)) (lf 69826572574799) (lf 1597468)) (node (node (lf 876587) (lf 828750301493657608) (lf 876587) (lf 876587)) (node (lf 102762974726248130400632900) (lf 9003074047650059616292) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576181) (lf 1135030264486920288)))) (node (node (node (node (lf 1597575) (lf 7084261372214724771856) (lf 1597575) (lf 1597575)) (node (lf 2886000655) (lf 8560081958509419560968) (lf 2886000655) (lf 2886000655)) (node (lf 103367511432038938879508502) (lf 7231916403891613597738) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712130803)) (node (node (lf 9731940491) (lf 123159127523406) (lf 9731940491) (lf 9731940491)) (node (lf 11437512784544570589206) (lf 96766418878476) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 12986944728738600517712) (lf 127555697705016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195149)) (node (node (lf 954862087049461892) (lf 7379508369780556333096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1630403) (lf 6789203541226405904404) (lf 1630403) (lf 1630403)) (lf 108807751456828358694338600) (lf 3195235)) (node (node (lf 1384489) (lf 122607493185586) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 12349341752) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856946225) (lf 17046683683))) (node (node (node (lf 10000343173) (lf 16912449564) (lf 10000343173) (lf 10000343173)) (node (lf 7583703057) (lf 78074720927756) (lf 7583703057) (lf 7583703057)) (node (lf 5973385289) (lf 9003074050948594499626) (lf 5973385289) (lf 5973385289)) (lf 1121531563521933496)) (node (node (lf 7600770206283894702214) (lf 139654083887216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 136352328261800) (lf 134149814779916) (lf 136352328261800) (lf 136352328261800)) (node (lf 1876163) (lf 134154378182736) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 1279072873654468620) (lf 9150593965840568942644) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15503794375) (lf 134150351650836) (lf 15503794375) (lf 15503794375)) (lf 9150666052579048063176) (lf 3408249)) (node (node (lf 31339370061833) (lf 14966718512) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192721) (lf 91270471270436) (lf 62128917192721) (lf 62128917192721)) (lf 132507057856689) (lf 878307491057238046))) (node (node (node (lf 13356032135) (lf 113260972589096) (lf 13356032135) (lf 13356032135)) (node (lf 1089970077883973778) (lf 828750301762093068) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 614427) (lf 101166881374256) (lf 614427) (lf 614427)) (lf 2072701)) (node (node (lf 114908697059469) (lf 1144019866924613660) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564735) (lf 130851414065166) (lf 1564735) (lf 1564735)) (lf 7852630117) (lf 3473729)) (node (node (lf 8191210140627843072142) (lf 9298239982621621616704) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560226109437932765320) (lf 936839992696242214) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68727060930667) (lf 3408255)) (node (node (lf 128104447385737) (lf 76974940848136) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948497) (lf 8707664933691781955620) (lf 16174948497) (lf 16174948497)) (lf 68727329415221) (lf 1116999922857476160))) (node (node (node (lf 1006739467) (lf 109964048269376) (lf 1006739467) (lf 1006739467)) (node (lf 12148170917) (lf 90169349013516) (lf 12148170917) (lf 12148170917)) (node (lf 15101305045) (lf 130853695766576) (lf 15101305045) (lf 15101305045)) (lf 115457101795695841518534718)) (node (node (lf 7674638256168252833928) (lf 1144050653250650140) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1581121) (lf 9002749779680795328532) (lf 1581121) (lf 1581121)) (lf 7449944167) (lf 3375445)) (node (node (lf 1400995) (lf 1004396184787566604) (lf 1400995) (lf 1400995)) (node (lf 14832771213) (lf 855780696961564720) (lf 14832771213) (lf 14832771213)) (lf 140203907735787) (lf 12080930868)) (node (node (lf 7315267627) (lf 1098966279136378888) (lf 7315267627) (lf 7315267627)) (node (lf 134704738771093) (lf 8707628905994274553894) (lf 134704738771093) (lf 134704738771093)) (lf 136905641205941) (lf 1144052856904466556)))) (node (node (node (node (lf 1335443) (lf 9298023783451228373008) (lf 1335443) (lf 1335443)) (node (lf 7449403407) (lf 8707664918298619166728) (lf 7449403407) (lf 7449403407)) (node (lf 2023641) (lf 7231925411090868355114) (lf 2023641) (lf 2023641)) (lf 17114783975)) (node (node (lf 43431850270727) (lf 139651802185806) (lf 43431850270727) (lf 43431850270727)) (node (lf 8120639541) (lf 8707664920497642422284) (lf 8120639541) (lf 8120639541)) (node (lf 123709622460577) (lf 8781587032269226901566) (lf 123709622460577) (lf 123709622460577)) (lf 3457297)) (node (node (lf 10671546503) (lf 7379562419573154644020) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115941660810297348) (lf 8707691946493453205524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132506789404841) (lf 3211625)) (node (node (lf 57727112241189) (lf 1826976) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125265038) (lf 13959954512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129722695761) (lf 107212987154460))) (node (node (node (lf 13221601413) (lf 105563719991326) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607913) (lf 6567707499954620760076) (lf 132504104607913) (lf 132504104607913)) (node (lf 8120901705) (lf 6789203556619568693296) (lf 8120901705) (lf 8120901705)) (lf 1121530463204868280)) (node (node (lf 927828394254614662) (lf 864777994168942620) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1564827) (lf 738678309348737038) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 134155988795496) (lf 1892547) (lf 1892547)) (lf 3178789)) (node (node (lf 10551960965571011592206) (lf 9298239976024551850036) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8486430125394151096454) (lf 801730904363253796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150666052579047833768) (lf 3539321)) (node (node (lf 97318121824421) (lf 14966734898) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448465) (lf 7010528450110397169700) (lf 14027448465) (lf 14027448465)) (lf 8892402629997261095088) (lf 1008898686447255592))) (node (node (node (lf 9740205152083120300036) (lf 136350717116456) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325255864371) (lf 1062937482385784844) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810587) (lf 8707746005082144538672) (lf 1810587) (lf 1810587)) (lf 1711436585663037532)) (node (node (lf 88520417976457) (lf 1144024264971190300) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362592287) (lf 792721505279934484) (lf 4362592287) (lf 4362592287)) (lf 6778560549) (lf 3178821)) (node (node (lf 123708011454623) (lf 9298167936022699835476) (lf 123708011454623) (lf 123708011454623)) (node (lf 1695947) (lf 11141382182) (lf 1695947) (lf 1695947)) (lf 16175177963) (lf 3539327)) (node (node (lf 128105521160329) (lf 6493920521460625080328) (lf 128105521160329) (lf 128105521160329)) (node (lf 132506252353681) (lf 8560118002699601379364) (lf 132506252353681) (lf 132506252353681)) (lf 68727329169461) (lf 1135017070347386952))) (node (node (node (lf 11476770955) (lf 131954281152576) (lf 11476770955) (lf 11476770955)) (node (lf 12416622757) (lf 6789167508031340363788) (lf 12416622757) (lf 12416622757)) (node (lf 16980353237) (lf 101167015591986) (lf 16980353237) (lf 16980353237)) (lf 1148553160883421374)) (node (node (lf 12013707411) (lf 9371756724247253647390) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 7231889370199221420052) (lf 175926223028272) (lf 175926223028272)) (lf 16040911047) (lf 3539285)) (node (node (lf 88255274414891845003001860) (lf 14161117196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15906414733) (lf 1062946279820984368) (lf 15906414733) (lf 15906414733)) (lf 140203907735759) (lf 13423108168)) (node (node (lf 3288637453) (lf 6789140484234552836104) (lf 3288637453) (lf 3288637453)) (node (lf 9003002018649834406084) (lf 7674638259462424887334) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664330421) (lf 105562780467216))))) (node (node (node (node (node (lf 1138821) (lf 131951059927056) (lf 1138821) (lf 1138821)) (node (lf 4228259883) (lf 8560036922513145774088) (lf 4228259883) (lf 4228259883)) (node (lf 729159) (lf 8707691956389057855526) (lf 729159) (lf 729159)) (lf 9150688575524852891828)) (node (node (lf 13624500363) (lf 116561655005256) (lf 13624500363) (lf 13624500363)) (node (lf 16443154597) (lf 93467883945996) (lf 16443154597) (lf 16443154597)) (node (lf 778271) (lf 8707908135768241799218) (lf 778271) (lf 778271)) (lf 3326211)) (node (node (lf 10182981059645083369476) (lf 9298023791147809767454) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953575585) (lf 6789194534027151147028) (lf 12953575585) (lf 12953575585)) (lf 66528037642313) (lf 3408225)) (node (node (lf 1026919682161262724) (lf 1044957719029415956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062970472298791052) (lf 1044932980823097394) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1080995317913796814) (lf 15033720928))) (node (node (node (lf 1409359877) (lf 12885426204) (lf 1409359877) (lf 1409359877)) (node (lf 925745) (lf 107761266884616) (lf 925745) (lf 925745)) (node (lf 2023647) (lf 101166478721066) (lf 2023647) (lf 2023647)) (lf 13872496543863466164280)) (node (node (lf 87420906365067) (lf 139652204838996) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524816023593) (lf 101164465455116) (lf 66524816023593) (lf 66524816023593)) (node (lf 1013431976446263456) (lf 130855037943876) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391773)) (node (node (lf 10671579283) (lf 9371810779537410097204) (lf 10671579283) (lf 10671579283)) (node (lf 15369674949) (lf 8707745989688981749780) (lf 15369674949) (lf 15369674949)) (lf 132506789388457) (lf 3457393)) (node (node (lf 57727112241161) (lf 14966620196) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535523123217) (lf 15973220462) (lf 44535523123217) (lf 44535523123217)) (lf 13577312605488242360368) (lf 116561319460892))) (node (node (node (lf 1006706695) (lf 131951999451166) (lf 1006706695) (lf 1006706695)) (node (lf 131954281685136) (lf 9002677717688710758412) (lf 131954281685136) (lf 131954281685136)) (node (lf 16711950553) (lf 9002812845468741419056) (lf 16711950553) (lf 16711950553)) (lf 16980599019)) (node (node (lf 26939175854089) (lf 864790088797028380) (lf 26939175854089) (lf 26939175854089)) (node (lf 1400987) (lf 1098966279539032078) (lf 1400987) (lf 1400987)) (lf 1990851) (lf 3359031)) (node (node (lf 88521357615247) (lf 8265069192104676802624) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259970569) (lf 1098968479770247204) (lf 57729259970569) (lf 57729259970569)) (lf 15906726091) (lf 3416479)) (node (node (lf 101716168335497) (lf 15839518828) (lf 101716168335497) (lf 101716168335497)) (node (lf 123709085573265) (lf 6789194542823244169252) (lf 123709085573265) (lf 123709085573265)) (lf 16577896691) (lf 1008913530995081268))) (node (node (node (lf 110512261177481) (lf 113261777895476) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325255864357) (lf 6272631652368769122316) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810525) (lf 114361021104176) (lf 1810525) (lf 1810525)) (lf 16980484317)) (node (node (lf 114910844559501) (lf 1117009263874179100) (lf 114910844559501) (lf 114910844559501)) (node (lf 8523341855) (lf 1098966279941685268) (lf 8523341855) (lf 8523341855)) (lf 16443613413) (lf 3342661)) (node (node (lf 1008911880453079184) (lf 9298276037806919712880) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15906513099) (lf 882798996190953514) (lf 15906513099) (lf 15906513099)) (lf 16980484325) (lf 1080971122617221136)) (node (node (lf 8560118009301034107016) (lf 765699906710355976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1728659) (lf 107763145932836) (lf 1728659) (lf 1728659)) (lf 136905641320661) (lf 1144030866671910996)))) (node (node (node (node (lf 1138823) (lf 711647907975233552) (lf 1138823) (lf 1138823)) (node (lf 4228259855) (lf 6567833598545164107784) (lf 4228259855) (lf 4228259855)) (node (lf 974919) (lf 6567833617236861780010) (lf 974919) (lf 974919)) (lf 8523817079)) (node (node (lf 15944059559941) (lf 138551887888456) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825623079) (lf 7231916387398939181068) (lf 3825623079) (lf 3825623079)) (node (lf 1826975) (lf 134152364916786) (lf 1826975) (lf 1826975)) (lf 3211529)) (node (node (lf 116558232961156) (lf 9371954882630858309662) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194036617376) (lf 8707655917696434176020) (lf 869299194036617376) (lf 869299194036617376)) (lf 108807751488355205487820872) (lf 3514795)) (node (node (lf 1035920284480454790) (lf 14966489108) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100948774286038799349235726) (lf 936849888300892216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1974385) (lf 16644595832))) (node (node (node (lf 4630683653) (lf 15033171996) (lf 4630683653) (lf 4630683653)) (node (lf 7583703057) (lf 130851011411976) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002143725928598) (lf 114360618450986) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496542763149099064)) (node (node (lf 113810124972175) (lf 139653010145376) (lf 113810124972175) (lf 113810124972175)) (node (lf 105565532881064) (lf 127552744914956) (lf 105565532881064) (lf 105565532881064)) (node (lf 1892581) (lf 8781713142954398154832) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 1269899) (lf 8265096207105371308084) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 9003074038853966594068) (lf 1630279) (lf 1630279)) (lf 136905372803241) (lf 3342709)) (node (node (lf 31338833158153) (lf 1004400585250062384) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192777) (lf 6789149506826970382372) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107185) (lf 138551552344092))) (node (node (node (lf 11208351879) (lf 98967321215016) (lf 11208351879) (lf 11208351879)) (node (lf 7717953587) (lf 765699906978791436) (lf 7717953587) (lf 7717953587)) (node (lf 761883) (lf 8560118009296671146032) (lf 761883) (lf 761883)) (lf 2089211)) (node (node (lf 79724190736521) (lf 1008911876090232860) (lf 79724190736521) (lf 79724190736521)) (node (lf 2072769) (lf 8560117990604973473806) (lf 2072769) (lf 2072769)) (lf 7315726437) (lf 3375425)) (node (node (lf 8191075032088930599054) (lf 9150539929242110165056) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595147913) (lf 801732003874881574) (lf 128106595147913) (lf 128106595147913)) (lf 16040943787) (lf 3539325)) (node (node (lf 128104984289445) (lf 720652915320127496) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027399313) (lf 9002803831672416895012) (lf 14027399313) (lf 14027399313)) (lf 9224480056519836713138) (lf 954870336271843392))) (node (node (node (lf 900812293645844612) (lf 136351522422836) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716797751741415444) (lf 7010501415318493364236) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8389369941) (lf 8781713125362212110384) (lf 8389369941) (lf 8389369941)) (lf 14093884496544902398014)) (node (node (lf 7674638247921714299016) (lf 1117024657037197340) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 140200686117023) (lf 6567779561946705330196) (lf 140200686117023) (lf 140200686117023)) (lf 16443547813) (lf 3457359)) (node (node (lf 417827) (lf 1004392886252634124) (lf 417827) (lf 417827)) (node (lf 15906463885) (lf 11409817642) (lf 15906463885) (lf 15906463885)) (lf 8523751535) (lf 10940039198)) (node (node (lf 128654337392778) (lf 936836692550746120) (lf 128654337392778) (lf 128654337392778)) (node (lf 102762974726248130400632852) (lf 129753378816036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104933028069) (lf 1144037463741677664)))) (node (node (node (node (lf 1204363) (lf 9371657637358869921808) (lf 1204363) (lf 1204363)) (node (lf 7449436199) (lf 96766150443016) (lf 7449436199) (lf 7449436199)) (node (lf 1777875) (lf 8707655929791062081578) (lf 1777875) (lf 1777875)) (lf 17114800375)) (node (node (lf 9731940485) (lf 131955220676686) (lf 9731940485) (lf 9731940485)) (node (lf 1515577) (lf 6789203536828359393292) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348696) (lf 9003074058645175894072) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244301)) (node (node (lf 116560313360516) (lf 7822230227550390878248) (lf 116560313360516) (lf 116560313360516)) (node (lf 1663171) (lf 8707664924895688933396) (lf 1663171) (lf 1663171)) (lf 108807751488355205487591464) (lf 3309923)) (node (node (lf 26940786663461) (lf 122607895838776) (lf 26940786663461) (lf 26940786663461)) (node (lf 8781650092566125297862) (lf 12751994942) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129856913489) (lf 17046986878))) (node (node (node (lf 11074084997) (lf 17046683676) (lf 11074084997) (lf 11074084997)) (node (lf 35737416572945) (lf 720657313635139596) (lf 35737416572945) (lf 35737416572945)) (node (lf 8120901717) (lf 129753781469226) (lf 8120901717) (lf 8120901717)) (lf 1121531563521802424)) (node (node (lf 927820697673220230) (lf 138555109113976) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1116998273120764072) (lf 720657313769357326) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1876131) (lf 8781713156148537688168) (lf 1876131) (lf 1876131)) (lf 3473695)) (node (node (lf 10478164980977407000588) (lf 9298167918430513791028) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512007) (lf 747687708834709540) (lf 13490512007) (lf 13490512007)) (lf 9150666052579048063144) (lf 3424633)) (node (node (lf 57728186064937) (lf 1062965522482430002) (lf 57728186064937) (lf 57728186064937)) (node (lf 14027448521) (lf 6494019616045590200356) (lf 14027448521) (lf 14027448521)) (lf 132507057660081) (lf 927831144039825438))) (node (node (node (lf 79791760605864921497911300) (lf 116559507521576) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482805) (lf 855771899526365196) (lf 1482805) (lf 1482805)) (node (lf 1007643) (lf 8560145030894435418160) (lf 1007643) (lf 1007643)) (lf 1711436586065756268)) (node (node (lf 97316511015049) (lf 927851479636181020) (lf 97316511015049) (lf 97316511015049)) (node (lf 532543) (lf 738678309751390228) (lf 532543) (lf 532543)) (lf 7315693637) (lf 3506497)) (node (node (lf 8191210140077751713934) (lf 9298276011418640646208) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443769480) (lf 1044926383753330726) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68727060930661) (lf 3441023)) (node (node (lf 101716705222793) (lf 720654014831771656) (lf 101716705222793) (lf 101716705222793)) (node (lf 132506252353737) (lf 9002812838871671652388) (lf 132506252353737) (lf 132506252353737)) (lf 68727597867093) (lf 1135014321366990912))) (node (node (node (lf 2885787659) (lf 113262583201856) (lf 2885787659) (lf 2885787659)) (node (lf 99517816152213) (lf 91268860657676) (lf 99517816152213) (lf 99517816152213)) (node (lf 1843421) (lf 134152230699056) (lf 1843421) (lf 1843421)) (lf 1148555360443678942)) (node (node (lf 3422724115) (lf 9371702681051725103134) (lf 3422724115) (lf 3422724115)) (node (lf 1441187619047669808) (lf 90169885884436) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7047274535) (lf 3391829)) (node (node (lf 1466531) (lf 950363984375562252) (lf 1466531) (lf 1466531)) (node (lf 15906513037) (lf 882802294725836848) (lf 15906513037) (lf 15906513037)) (lf 132507192090831) (lf 13087703092)) (node (node (lf 2885984269) (lf 10738532360) (lf 2885984269) (lf 2885984269)) (node (lf 121510330671253) (lf 93469628776486) (lf 121510330671253) (lf 121510330671253)) (lf 136905641074869) (lf 9663905808)))) (node (node (node (node (lf 1597587) (lf 9298239956233342550032) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 8781451894593591590920) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 8560090984400371990570) (lf 1777815) (lf 1777815)) (lf 1144050661371822310)) (node (node (lf 2080514063) (lf 123159530176596) (lf 2080514063) (lf 2080514063)) (node (lf 4362543145) (lf 9002812825677532119052) (lf 4362543145) (lf 4362543145)) (node (lf 1013431976714764496) (lf 127556100358206) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3522833)) (node (node (lf 86871553228934) (lf 7600923348458071916596) (lf 86871553228934) (lf 86871553228934)) (node (lf 11953940565910645915652) (lf 9002839851673342902292) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 136904835915977) (lf 3309929)) (node (node (lf 31339370061863) (lf 1004396186398179364) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 1062977066146562152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129722695729) (lf 92369915805724))) (node (node (node (lf 11074183301) (lf 109961766567966) (lf 11074183301) (lf 11074183301)) (node (lf 132503030800529) (lf 6789068428839538032652) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101272277) (lf 7010564485504485965872) (lf 15101272277) (lf 15101272277)) (lf 2056315)) (node (node (lf 1187857) (lf 954849988058529820) (lf 1187857) (lf 1187857)) (node (lf 2056383) (lf 747685508603494414) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 130857722298476) (lf 1892515) (lf 1892515)) (lf 3326245)) (node (node (lf 10551960982613777399830) (lf 7600959383852160712768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 828752502127525924) (lf 1646665) (lf 1646665)) (lf 9150666052578913616040) (lf 3187075)) (node (node (lf 101716168335525) (lf 950363987328352312) (lf 101716168335525) (lf 101716168335525)) (node (lf 123709085573321) (lf 8707628904894762926116) (lf 123709085573321) (lf 123709085573321)) (lf 1085498367919390896) (lf 1116985077504344104))) (node (node (node (lf 92918464454791) (lf 138549740404776) (lf 92918464454791) (lf 92918464454791)) (node (lf 29140480991253) (lf 1071944681640542220) (lf 29140480991253) (lf 29140480991253)) (node (lf 2056395) (lf 107763951239216) (lf 2056395) (lf 2056395)) (lf 16980599029)) (node (node (lf 97316510998665) (lf 1008919572671741980) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523358271) (lf 801728704534691860) (lf 8523358271) (lf 8523358271)) (lf 15906709733) (lf 3195205)) (node (node (lf 123708011454609) (lf 9371954912317672259668) (lf 123708011454609) (lf 123708011454609)) (node (lf 1925323) (lf 792727003643379754) (lf 1925323) (lf 1925323)) (lf 16980484331) (lf 13087408144)) (node (node (lf 6789194545579406164104) (lf 8707529810309797806088) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 696403) (lf 8707691955289546227748) (lf 696403) (lf 696403)) (lf 112434676557187077582389300) (lf 1144024269602144328))) (node (node (node (lf 13624254603) (lf 136352327729216) (lf 13624254603) (lf 13624254603)) (node (lf 12416622741) (lf 7010528436916257636364) (lf 12416622741) (lf 12416622741)) (node (lf 2072797) (lf 7674728338052042227762) (lf 2072797) (lf 2072797)) (lf 9408965512754617893054)) (node (node (lf 1220629) (lf 7822284265248361283614) (lf 1220629) (lf 1220629)) (node (lf 1441187619047669808) (lf 8560054943508725055508) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040911015) (lf 3359063)) (node (node (lf 810740302977712260) (lf 14966423564) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15906611341) (lf 1098975076840013872) (lf 15906611341) (lf 15906611341)) (lf 140203773485263) (lf 13423370312)) (node (node (lf 7315267621) (lf 8560027915313891016712) (lf 7315267621) (lf 7315267621)) (node (lf 8117540287063797563540) (lf 8560081975002093977638) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 134705544077493) (lf 109960827043856))))))
set_option maxRecDepth 524288 in
private def p22489 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xff61f083fc9a470f846914e178e22385636c83009c270b6c17d4e1185ae0bda6c3c4811bae361c6fd47278e521c9a6a0c41f1a81383e23f85650cd1383630c851b0c65382e21786330a5a0cf2704c47f0cd137962408de49c0f11fc23244018be21002702c6cf05fd33961e08ce49bcb37946eb4d39890e34e23a3c6290e8b1d1c3a24d9f890e08ac04f8d9f05f9337e2428cde9c0737b43144d6f890a35ba700c6411a9904260858109004135362ec8d4c9bff0d742324dfd8bd6133269fc43b199a176c69f4dfb85460bea6eac48108d619046ea4df9820a11c42ed8d508e8f1d1c39a4df78d5a1c3c3a64cdf99be04fa6eec48d1bb937d61ef85d707dd37ce09f8d3705fd37c669a82fc9bdf12246e94ded8a2e1cd26f5c5db0c5135763078d5c9a9b120421d846b1a991b1e3a986c69bd335f439946ff8ea61bfc20a4de78c3618742664de59b0e0bfa6f1c4571ae9378624483d7088a127a36cc6db0db1377e3ac86ef8e521bba6eec6450cf1376e16b82fa9b6f121c1738db69bb30b8c6644dd7887611b424b4d61891235826eac66f1afe125a6e9c3dd0949374624782f119a1373e21e8dcd8a0e18b2249c439075e124a6e5c0af19cd37261f284649b8f0f241ce4dc58a4a191c2664dbb890a184c6dd46478ab6191c3344dc389ca06026dfc48f1b7d36de3208db71991370621c83b10929109e213842d1b7f0bac668440188fa10026c9c7530ea235da386c6cf0dae1d4c38786b10e1a364c09f4d1b87c2346a35dc6db0d7536f623b83d3094136ee172866e8d931ce43644db98c3218542664db799ba35d269ccd39027d36d63a387450cb536ce3208d6c9b631b3c36b87530e1e1ac4386813f089e125a6b6c2db1ada35da69acd350ea136be2be83969b5b1234177815108c619e26c6cd8d0d6136ae326864b099936161f2864b0b9d0e2e1f0838a8d731ae46c282fc9b53123432782f10cfd369e05783989b4b0f8423d84009b470f8420043fd86420ff26d0c3bd06ba0e0a6cfc6d71a8e05026cec4df0ad1366e1f083fc9b331c3c386407388e234b2038c071000a01ca6cbc22b05f9352e2928d4a9b2b121c04f81429b27102c24b45f587a2127a2f4c5e90bea13322f7c617091a17942f786451b2535461ef8d509b2719dc6c8c5750af213326c7c481199a1c143a986b11991356e2428d5a9b1b1d4c3824d5b892e1c143a986b10ea2356a6b8c4891ae1362e09480a7029d362666682fb1b0f1c346c2c70f0dad360e224852d0c75360624484471ac135fe3828d7d8ea61d426bdc52d0b8535e63208d77890a184c16d866e9aeb121430982e70cdd35ce157863a9ae3110c23a84a29adf19bc6b6c7510ea61b3c17d4d6b8c260b6c6ae4d698c2635726a9c4891aa5359e11682fc96ef2ddc32c4d658e8e1d126b1c7490df20fba6b0c47709451be639c86f89abf0f7c21983ef0a3233326aec4850c8234c433787450e8e1d526adc13f082619ba6acc6b10ea61c1424b4d578c9e185c6aac48d05da19e26a9c4471a8535461f786f90e721aa40994d4f89f219da6a6c659092e2dde5bb87449a97185c246851b099a19342ba86769a9317942f784cc9a8f1c3c35c4d4599d204ca353c7470d4d350e23c84a29a8310b431b4d3f8c5234f6386870f0e7534ee16c8cd31a730bec69bc6b11a6b1d4c3674d33891a185c33c4d318c821962697c22d170134b60918cd31a5704cc694c6b10ea61a9267dc48919f5349e30b85f71a4b110c31b4d2388f60c841ff450380fa33f2280c5030a0210ba690c54f0b0901560b9850300a91af636086bc9a3f034c04c44ed89da180a679c41b083a33ca68ec4f90b09346e23a84009a33112429986389a2f020c0f7431f86220c7a372c7030dc934561b7837f08c9344e33182d29a2303f4397c03902191a261bd8464866f0cdc010419186220fac18e405580aa064231ec6890e5d18d631a841d0c79343e097812d00411a563a086948d031a040014d0d89d615a2685c31109b20fac18f4d0982e200fc142818686f30de41b584648d831cfc3604d078dc61cb6390872c8d0703dc37186830d42041a682c171007605fa38cc04f031d151e25686890e3115162a2854708c9340e0b884ef0b96061c00482549a0315240f7438b8886100a1c2c38b08b20e12398c6970dc31cc43704cff82e2010c278818299fb153c0f74cfb88ea10fc25040bb8ea61ac205cc0b9001e02ea67cccbd198216446614cf785fe33d639b87390da533ce244849d0cee117c1cb453f891211141ec84a08a7b14fc257853c99e312241f0843f085d27fe0d1819713fd33be2448447094533b624483b906ba0e62672c48b19c933ae03e80988def153c2c3454d8ca619442664359825200821aac35908360d522a5c54d0a96119228cc7070a2f1d1c37b44a98a3212a428b4ce98d4e2dde3a3870696872d0c0e58b768de3292c0e58a508d171a2c378440d882610343374ce789160ccc1ae83b707313396199839c99c7193c33d4ce189120f2c23b849e8b170d741c045898b1612e42c44cdf8cde337635c870f0eb5336e2a8846499b3046c093815699af138429a4cd58abe159c2664cd3890e048c6674cd182560542667c2d919913336240843308d2125a665c87f053221ba664c119027d01ee03d807f08c9331e26284b1007e061a662c0fd04a9) (ReplayFast.packedGroup 6 0x14ac26643238a560c8c1a84ecb81423b2c0be4ef5814204f2779c1ab18a91afe36686be9de3317c1f58b128de719dc33c856b05aa1bcc1c84cc982463322379c6f30d760502767cecf02793bbe04f8140897712ec3014eed9dc233a667484969dd7366424b4ee98b92180a773c64900f53b9603c80989dc70ccc1cb4e4f853a393a736c6a71aca39b2770c12302653b7e6cc84988ab715842ad4edd8aca0f542e14edb865a13a41c34ed988fe159475c458b8776162a76bc6451dab185c33b4ed38c2639c2294c52909993b463088d3e9d9f10441c74ecd8ada0e440be84111d97115409e4ec987a2129239cc43f0e710f5e22283d7094d3b1e18c85d11b353b1621f8e389d8714bc31a4e039c060fba760c38d1bbe19b275fc42d02a13af629782ab0c693aee22f83889d7319243344ea58c82183c7524eb785e23aba75ac06b1d6700440864eb18bee0aac31b4eaf8c9e19e2756c6ef0d6d3aae32484649d5319043364ea7882618a2752c56d0cd93a8e1c0803d06593a8601c80989d3b1bac6be8e9c9d3f38642ed8e0299ab33541af83809d3b0e3474dc4530cd93a6622b84849d2f02ec6be8de39bc633226f0c4771bc13a563208e938c1e19b2748cd7d05ca1212747c01702193a360418cfc9d17183c2424e898ae619ca720c5d11c813a1e3078dd49d0b0cc41c746878a221a1c38e4e8389ce15a2740c35f08c939fe6a381429cfb111c24f4e7b8256055a73cc4690bae333428c83ec9cef19842324e7588da125c09185338e0a02ec09e43c380ce112429983c28e570e446ef86708d171a2c3954e7382360082738c641090939be095814e9cdb387432c460b86ba0e5a302c60b09661812735c455071d39a624a851907dd399e27f81929c27152c2c347018c8a19ea342c6850e01375e2b786729b8f11d421f849e9a4711046914dc1808613c40c34db19a7a126a6d7ce5d0ced357e229865a9aa30d741cc49ff8ade0b94339474186ce119239fc477093d1ce623a84a28e6f0c9c6cd47218a5a1c82394c6130cd91c8619083548e2f11c46a84481890236c2386c4810e191a0e12e86828e2b11a46af47138542384a1e0c3c11b5d1c3e2458dc68e0712046e046db8902375a33ac4d7063d19be0d089fe8283121c0a0449b8902126a128c16f04a10c6e188831a863b0c4418e438f89060e3a1f7c3df07dd0fb61ef83ec87e30f7c1f8449989021262242c4850cdd05162438144827b121c09e4143890e050a338c4850ce119b6242866c872b121433a439389060e521c8c48307250e36241838c82fb120c1c8416b82d605f2362c6db0d891ab638786ac8d0f1d0434346df8e821b7a34ec7290d39105639c84148dcf1ce439b46cd8d9a1b9a348c7030d211a8639086a0895b1cfc25646818e7e1a02256c71309591c0638b84ac8d0f1c5425644158e021052001c6870005124e24084929ccb046409fc487027d1256240849487fb110423d83fc8ce712143394ccf890e333a6a7c48d1a9d36f62448dbc9cc7057c6f74d43891a350a685c02f1a15345e0ba8d168e3305cc38c450382ea140a681c2791a05338e2468ce2830f05c40c3418582e20612196c3130659173e1f285ce830305c40c0418382e2060a0bfc17102fd064e0b98192894b122425244a38912128a250c4890941127e244849e831f05cc0c7418d82e606320c5c173031510161f0840487ff0f841ff440387c2100a1ccc48b0731129e24484a6867b0c5419e41ef82ea07ba1cdc48b07350e5e2458396873b122c1ce439f89160e7a33fc48d0cfd19de24686768cf7123433d425582ee0952662c177198905562478154829f123c0a74cd1891e33420a8c48f02a1054e24781528cf3123433c467d891a19f272cc4451cb134ce3228d329b0b186c6c24ce1888a338266cc48f19b1371631b86351c1a18546e24157891e055a1e1c33307860d5a730c35d070d397e29686329bd337a43144d4f8c3a353a72ec5f90bd636422adc55b1bcd362e2478d8a9cb70d6c04583869ac717746b14e59891211dc1e584a09ca717747294d6387be11cc6b14e578ba218d26b1c659020a358a6f6cded0c55395605380ab004117d623b85f49ca711cc6a844978902125a728c1231bb1393e30886289c9b11dc1dc83809c97048c6db4e498c1e190423985d90e8e1962723c7350c4939161728dd49c8709fc1574dc382e2370a720c0ff1b4538fe36782fc9c7b0ef41c046e98e721ba271dc5611c751abe36d86ae9ba711e46e94e3b8ab613323a9c4791bc11d463a984850ea219ba71cc4891a85356e6ad840b0812337a6e9c48902b6374a6d3c48f06660f0c6d34e37812e008271ac4890946127c1eec3dd02c117d624485f49be7121c6f946b1890e0bfc36786d30ea61ce43588737027e104c3164e338d4e1b42718c0ff0803110c2004d51820a35426acc46d02463562717c6170c6d35662438d59199d38b608281328d0b000c38186849c570a7c17f4e298e0a1d4c3588cd299fb05d467e4cc9890e0b9c6644e2388da048c2438e231c4f1c14712c7530d6237662438dd89c4710ec24b4daf866636ba37dc70f0df51a7e36d869e8dd71d4c3754e218066026270fc4850c1e387a680c1751a01387e2b785a70ce635f43914e1d88ae1134099440187c2100270dc40b08120a5270cc3df086e04142ed847107dd)) (q (ReplayFast.packedGroup 6 0x2ee258ac07b1b5e0262577cb1516322f5c1348aee9633099c1328b18962b31ec58a826b17a51b0e3618a6b03e22a22365c4371bf11b0e0fb81f3178919f653d8c0f03fa2ee209cc4eb030104c6098844f02710aa61a0847b1bb20aa441d8f7710e60bbc6f18f51059e21c423582ad10de184421d87770eea0d0414b86c310da08f433e85270d96125438287090dd61b9c31485d11e0613a46cd864f1eb93c0e2dd85c30ad615f443383d5079a1fec78188648d8711ac21d86c30e121b9c3148dcf0ba20ff44324f7785520ab443782cf10e218443208f771d221c127bbc2a9059e21c46f18f5108d60ab4437843b092d1b0e36184948ac311f42b085f90cd119f67bb867b0cfa18746d54f778aea15e46f38dab1ec1105622884149eeb17441fe4f73807e10127b8c03f00860ffa7b6c4bd0986161a79bc4b70016132408686031b453c2e0c9861d09fe19fa6ecc2a91bc63d44785846b1ee210ec24b870501763db46ec4f2d814a050a365c7750eee1b2c43383a3075621943fd83211e6d1b2e1dd86ca9e170aa416788709cbb0464308843b05ce3cb46e6cf0b092d156e72e855b0b7d36c621d83af1b6237327b8c2a9055a21ba7b7c46b0929378e15682a91bc621ba7b5c6b70dde1ad42438f6e9bc70d047b582a902ba20ec6e3815f0ff604643088de30d6e1bbc35a8487074233841dc886510ce10f47b7c0a106621054228838e9edb048c4124f6b8e720d027b4c45307193d9e725883a9ebf172c7adc4e70c0539166cd8e451b453d6618584a29eaf04ac0b14f559b46366c07e8e4580820432664c2e71c8a33227a8c2a910d53c16215811d07320d94010439d873a0e6c215846102ad39560f7854f0a9216fa6d7c039007a0ffa1accead06b1156e322855b1b5d0d6672a8ead02aa054c08e835880c715cc651405f80c6017c01046cb8afa0d742e083970a3a149c21486ca9aab193c6aa43df80ce03ca1a0c2a9055a0b3c1ef8341052e21bc435886910e23d0430885d71e0a18a2361c493076a0ea443286c30ff53bf60918ed19c4e3332361cdcb10cd109e08c812305ce3bf409f433b8256054a056c33b015a0e621efc6c307be109c14b8ed09e7313043034f3780ce3d421efc3df105937563098dd49d5b049c08d81509c4b177438a46bf8d7e0c6a39ac2eb02a51bd608d8dbe8d870f7c1a0882e87bf1b0c21383df0682048c44f8e191c4a1bd2361c3df08da0d042138f410246389c24b43df87be109e15688a30d863d5415482cf0c0a22dc2ee8b3487bf0a5c1a083df1e8218441758845108611b42ed873487bf0a5c1a0830b07be109a74fc51300ae37b6348871e884f109c7a082cf1bd9109e3278679084e210a739c12708c9380e0828ae89bdb229472488a686830c2c1a04b29886e3a7a39ac1051c051b0e419810511450f5e08e8e7286830aa41568f5506820f5a315c4771ead0f5e451886f07ae177416788b687af0b3c419886f114604147af434186820f5c253c8431b7e107c6b043df820a11c421b82971e710d061a08f591eb60ab415482971bda0f5c450861107be3d9444385070c561cd46b288a1059e229423985590cb90f7e2228e390d850f5e7ac8f5b020a11c421b8ded052e3cda1a0cf5902463d6c7aa82ad05520a5c1eb8ded1eca2ca41a082cf0c9e0bb467183df0cf215ac2be841d094e0e8472988871126046419882e31d593d9621b843d110d2ca66f68e49165137b61678f2a96530b3c1efc605114a041457343418c220f5c24388a7112204641ef84370bb611c40828e191bda1bd437f83310682227479783c508f218145944f599d9220c43088f5b105a176c21b82971eb220dc31487330e6a35f46b28f65104636fc20f8e39106a11bc6984f6585ce375a7b1cebf094636b620e841f1b593afe22e845b05de3afc7b0c2ef0cf13d7e3028ae69ebb0bbc20e86789d9311dc7644f5b9eb60ab415482cf0c0a21c42eb8ba89bdb10dc6f683ee9eb70aa44344f5985da193c33c841d1ac13d5e1e984a49d5b029475681449eab0aa408846c38c0a2ea2136c3ef0d8609b27a9cab518ee07f45f94f518a620f6c1aa4f4f8bb2175c4974f4d83e207f45424f4b807e3d2627781869e8f15bc6514e1f8a0e387a7a0c43b1e813d1622684969aff19cc6bf84949e8704644244f41886e227a79fc46907dd3cf6219843511111d463a884949e7713ac0c34f398bb63cde3088e029bd319046f484849e6b18a4799cd3d09293cc600381ee9e5f0f142524f2d889e113466f46c38df61b0a795c5db0bb22292794ca3313ae03245614f27876a1262674c43b19d13c9616c811909020bea791c5650b153c8608c8de28ea31d443824f1f8a32386208bc47f0aca0e02088c1170012044278ec4491e3714b41a84d4b9a9618d278cc4fb03253c5e1ea80ee9a8f33246a3875b05ce184c6eb4f158d9a000a789c03b01313c463208d629a1b15246864f0f888e17d2756cead07213c3603e81ee9e173a5c3824f0987760e6a783c31708c93c1669e8ccc9b2b0ba46ca4f038662028c1c84f0188d2125277fc57d072d3bf66c68ccc9c8b33743394dbb8c263912326c6411b75192e33c867d1c5e18ec326864b09f213842664de385c63652365cdab0ced15462a8808703dd1b2636586c91a8e1d5c6f14efb89d63be601d81869def183c314452b8a46) (q (ReplayFast.packedGroup 6 0x409e1938caa99eb33d417d50258c0a117c22d8ee9064e139c1c0502388d6125a79ac43b1e691a2e2d3868b0721408616e822d1be5385670a873ca03f407c1d683b31109407e3ff83a510013fa64458897074e201a753c5d905460bec36986e71d4e3fa480ac44f1a713a9e2058ea689db0ffc2768da29e9f37dc09a474b8e4e1d2a1a5c507087a1b9c1a5840f1b9d367e0918d9e9e5f1c1438880bb0d8e1b641508f2e8d571c9c3554f2f8c220b6408c90149d8f10ec1508f248a130a9428445fb8bf63d3c49b45fb84ae3d3c2ed895c8bdb17ec2f684cc9a370f146e343bf888a0efc24f462784460be2284c5090c4d33de67b8628927b08e418049318a9a119234ac43f1a3513fe27f893112790cde18a83368d1f359432b462f8d2a1a3a1a5c6e70dd218bc763834a99e715f41e28f2f19e6127a80ec3c70159406e30882a10c51406626f8534a02f175c32c501582860a5410582fe86af019c1ab44bb895e12ea4b1c4b5098e180a27fc9310bb6258a0f2c4ff03c9187e25e84c70c3e37aa809c4b5097a14d2337c4bd062a130c18b866ea023269c4c7825f137916b62d68676a01f00fc0c24501807e3cea0c6c4191b35062e0c5818d00a61402806cd7d13fd3fc61768ff10945402e2c78509122909ce07e827304a937d621b8df4a01312c42608602a00f02841c749a989de26a27f6c1e11fda079a802c41908c9400e27384e908094006120830e9fff13bc0c24ffd81763c827fdcc9b06162ea27fcc2ed19c53fde79588709feb07c45a44ff381421bca7f8c41d1d5d3fbe27786029263175c2ec89309fdb01340c94f3989623ce27f5c45702813fa617d8d390da2115c6b285d90cb13f9e116860f1f6315bc16f8fb09fcb001400380b29bd70c541f1842e982b2f8c62a81fd154d2f065e08c1503fe07c461a4c1598e207e460c4a9395260fac51d47a78f4e08040f98c2a8f4f31740fd8c148f4b04e40c084ef0cd1017621b8dea80b71e943d380208003016c000805c8c4f189c204862e9fc7186c12a43df87b60f7a7f0c3c70942106c20f83991fbf11840a74d9f85ba367a7e6c2ad1f9927fe30989fe9cd311a47344fdd9e82228a73cc4331cf13ac62218eb09dc311b47704f7d88ee3df25ebc03717ad3f6e2238e2e878312341e04675805619d27dec43f1f793d8e0ae8f629e970a2c7a54d8588f239f2129c2531b093f661508d3a9faf10dc7034fd58ada3da433847cb820a1f2a6adc64105c2356a776c6b9028136ae30e861b1b56364433d438d87460cc41c647478c1e1d1c6984e079ca6115c6b147e58256123c3248e068f9711a42198eec8f8b1f943e285d70f951f962ed85d90fc93f4e6b28d309c9b0c4c18b8e4c995710fc23a8d9a942b0c5c2618315097a0f1c50a453786260c5c23b83d307010f661898315097a12d422283d906a20d4c0338536995332a46308595195528562c28396940f2bbc58f825915e919be2c2839e836707340c141ab836628543378bb10356281a7e8c4851f9f104c09f4fcd847a14bc0f24117801a006c04c83d5022d3f2e12c8fc99f8e30940ff8c109f8f07c40fc8c508e2f10d438b411786260c5c08b4eff87923bfa7e2c313062e11fc2b283889f872a2c55181f514f93bfe18b83151dfd28560d98a151796066c5ff4f1d86260c5478e4fc1839e3eba7dfc44307fd01ce082807286cb2b7c1308ad6815302a41b283989f7b11d41ff45298a4214a2325c4470c2e192a32ec2351f75195e32b844d0cb93eee2ac85a49f7311b46e64f9b82463e6a7dbc005000e02f27dac07d1a013e7e17a8f9e9f67037c1214fb185fe34d43394faf89ca26a601d81829333269c4d681f1136925ee4c8899903fe264a4bac9a912ea07e44bd49a983ee080c4d4499f92de267c0fd89a29f5b26b40fb897e9f5726c410089c084a317141284fa98406271a7d3c9b512fe07cc4d6453b89c214ea7d0c4e503aa00dc0c141c983923e82124c5b504913e9627f818c9f47094c2e744fb89f606327d0c04d09f6063a47bc2e505c623da7cfc99d0912123c0b24f9d88da10e46e64f9b8c82356a4bcc4ff031d25ce4b9820912f13e662cc84f50a253c062198f008e3313fc38c473180560c6c39880929f2f152468b4f958d9a1a4a7c9c5730ce13e4619883a3071d3e3e2b883a902f93e36132825b17893e2e7c5826504b62f527c5cbdf04be31e27c4cae9169209945ca4f87888611f42f88d9a9edf15ec19c83969d3b11ec1ae83bb0ac60c9c1c04bfd88720e8c24a421d842208745fe4dd988723dba501c43906620e8c2b9849b1d3a1c124fdc3fd10e927e60278f0a8ea310e41d7875092331eac28387a2922b24642838914836706cc0d681a3037227e20d9c9fb0366067450149fb9bb227ea7c2c03500dd02060a3808101653e0e00980151bcd3e0627581829cd310cc7344f7f8d3e1c427bec3b9093d3dee277818097db176c5f64f7986820aca7bbc2a905653d766248c5504ba096c12c8c7716263d2c5e84bed9c32041437e86c504dd2f065e08bed03ea2f3a539ca7317da08045e74f5184c22cd2799cbd114ea08045f74f0384b22d226fccc2918b607c40fa81f317ca328477d8aa89bc73ccc3164dd9834e2eb263dc18916a12f5e0e6817e96332c645eb8c4503e22f525ebc1f503f22f125dcc01702292c666108c0f03fe) (ReplayFast.packedGroup 6 0x180a854c2831ffd2f765e38bdd03462eba578caf104c62f82853c2f50542332a14ac61305293b3e37580bb1d9d429623e86450cd1428e59a8c9b04ca2fca850c0fb02190f961f083e50c11427e16f8dd69eef3ddc158440f872205f42078e9a9ebb02bc7ae815b08b211741cc909d8856053a33bc64f0ced426e01284cf21330d1c18d4edf9dbe27fa84bc2db1be235e284ac2d90232424e09186b89c2f08e470b8f269fd711b424b4fe185320bda2f7c5ef20b13f3e1e6852d0aca16e278fc6eb01763c7a7bcc46b09311cde2f984430e6d3dae7bc82b09ebb056c7f0435787b60d5a705ce0d1c152c561f08b149e6f007479b4d5b88d6356a782c2571eb93b2e1d38f6a9b2b046c7824cdf8be20ff213cc2790cff172c304409f85d2027a2c0c48d0b01147e08c8cde813f02ec6ca809f1fd5050605083ab0282126416a87050cfe02ec375856b1d9505061d5849902821c1219ac51f066a0d42792c2991e493d1605d8d7d0ce219cc22b8fce890313bc304440d85c21b3c36b84811afa36647a2840ca1231904847c2991ad936566be80bb05d210346ca40c5818a12626c6cf211b1a1262846c03f030d422e2738608864f3d2419381868ca3194432985290a9a186431c50898c82196a4a1c2e912853f562e88d309f270f9c1f282549cff19cc2078fd49c5f185c71786330a5e0aba4a1c6411f26250c3ad840b1b32408a4a1cf930eb6029473f493f8a961612358c6b1127e250a358c3af0d61337e3098cdea10f156432d4da58886369276fcedf0eb53cfe2198f3e9cd7149431a41418dd602ec050814302821044735502f89160d741dd902f0c15421614e8862a1070a8c439508187c2348c232835d110902261b080889e0f0f8c7834f3f8ba23cfa83fcbc317de07ec53a506d88d634c282fc3e50c0d41161de8f6f86ba0e6a350c6a10dc53c261ae8f0892630f84245835d07763dbc4984dff913a37262458dfe86530ca41ff458b89160d741dd8f6f0b16158c2ae8dc89d9b02847664ee386d21192765cee31d9540de18d8ffd8dbe1c72765c3ab1d953c7e0508ecb1dc710441c845a98ab208d42d443b786ba0edc771458186ba16046e44e9d9ffa1c12498ce9d12613726266854d1b913b3e0508ece87830d741e04e2781ca038c2e14def824611b47138494927f0ebc83646b1875224fa312c339085d156e78f8ccc8a5733740a2452382f62f8a284c62b206e1ac482288630a56048c43d843b08da125c38387090d4e145c3738e1910f2156c43e85090a0e184431245098ef21dec43a89fb0a46174428488508ab71ac482288630a5621ec21d846d092e1c1c28b8e1910f240dc3bc877b0ab6417a312c62d0c4a09a4099455b8ab637ba83ec00b003a043277bc6450ac236aa6f7c6211bdd33562e88ef68a571ac4413452388fe0f3c03383fd064217ac1aa852319aa14aa6d5cdab0cf141de1ae80ac8ab7191411f855aa0db0e8c4a44def856e2e54152c851054a218a6b7cb49032e2d72697cd6f20f20bea673c0fd007e0452358cfd90d61335e6a7901919ae19a2474c20316f91ac66f78ce71a5e087c16e82a105fe1b4c37386b111d218446e746b1887a1ac42838830a0d31c3417e4d2f9bde34bc41848e98c5623a224dc3af093537be1508dee8ab70f542ad8e0e865b13c41964defa06e37bc417906d206e18843228b9520d20ac2358c6b120ee0bfa775ceeb0dad1a2e19883a50d150a9e15182a7109d27de4fb8b4903362d72824c43b209141ee08c82d90285412636786d71afa36648244d3f8c1e34fa83cc6d10d4e387283bc6d7089e3baa83ac56507aa16fa839c2a11fcd37be23c8dee99cf18ac673507185622e5282ecd43083a3772673d05d1d8e20bc09182dd0446339a776c22d1be5339e776809b014a339c44a506f84162d72836ce5d106d0f7e11f83dea0d7026c67350698502383a82ec889208e20a282cc6451c1d41161689037a08a2204315904520b221f482e84370bae21ec81187071aca40da82cd05d208a209c764812307aa10dc2eb846f10f6408c73c870706321a9c6b29059070a154c32b5065815a343a82ed04510f233ec8228827024621ec8328875087a4172833c2e90281419623d90451a4614fc07f887b104e10ec81187070d4e3b82831c67704a63642830c4e909ce366a82fcfb9110541767139022a0b7176472743578852107429883569aa30ef46a85059811604d282ac4b90ad11cee82a873aa0af1b9c31250559b3240c2829c5531f8607ec1008c10a0a30ca41c1504f879e0c841c1504d8a0e20a2825c2fd1c6604d2824cf451d153b6e76d8382903f08ac116881ea08b0a8482490450246412c6f9c2d9023237ca825cf2f1d9208b44594cfb87a633ea824d0491e5e22b2824d045208f38a436d50459e5e20d281ec3d507093cbe7ec903d1e5e20ba193c32708091a3e3478706a0870bcc5cb50418bae406a81ecec9207940fe2b8868aa07b3f6439c8e591eca20c441685d70c220a8416c822d19ed40ee0488134a07308cc18050378ab2195a679c06701e91ae635c813e878b33cc2be83c508b2116c1cb84290ced40d616e80a5045a3bb2819c22b045a201a818c43b204537d62378df4a05f108423243378642110419b806106a540b63868d669e5f10ec797902289430ee4250502b83a23412814cd0f08c9)))) (q (q (ReplayFast.packedGroup 6 0x82c5b38a4f808613c40c384cf84ea2d82105c1070d1a2ce42f081cf16d206f45a584f70416133c0e581950aa6293a5b0c28f16c1293e4f3834700522d8c31e868116da24a631186a38a2a19d638e86df065918f614282870c7a2b6a2f0c1070416279c3468b3919fe2d9c014867516d213948658183007e0a1c56d8b6d0bc2342a33ac68d167219d4341c03f050a05fa33ac20b13ce1a3459c8cff16ce0d1c0148adb0cea293c84d8683001217847bd818116da12cc1f586a30d9b098c12a8b608d4724a4349c47b1ee5178614385e08d0733fc5b3817f21ba17865b683eb0bc119d667f8b6709ae00ec4d4817f0c7b2db41f581910bc309d413e8b610d062d8a083c20b13ce1a3459c855316fa2d7c71581071f5e33fc5b48b67068e06e442941078d1a2ce42a98b7d1c5600ec5af90dd16da135410589e7032a041c68484e509e22da45b383470b3e0cb4372871f1582439c254432d805240fa083c68d1672154c5be8e2b007643745b684d50416279c56d80270cea2d9c196837b07d20c9c12b827504fa2d845b180f70b8a041c351828f0c7a2d2c2f081c321c519d601381950d1a2ce42a98b7d1c5600ec5af90dd16da13541f586750dca1b3438f869315822d8c34189f316c20d1c13a8b691a3f139477c4ac1832a06fc0e98b4b16d213dc1a3859f0a2519d63468b390aa62df4715803b21ba342c5b6420b8d1a2ce42a980370cea2df45af8e2b1a3e07045a5820b158243ce0678ee49a3f00dc86e8b6d19fe05fc5b38275050a09f45b08adb16c62e7e01783eb17331a0c68546758d1a2ce401b8bd70366073427784f116da2d9c5ac8a4f04ea0a1413e867496b3037c5ac4b8983ae090a007c06b001e02625acc16b0131094607b825095cb01e468f49f380b2000402380bf1dca2b02346c1f916dd1a067bd8f4b09de3d2477c81950046010c01b90f316fa27cc86581bd21ee2dac5728b99173e2d640b680770622012402c868d0d0203dc6818b88a1ef07ec5b38b6916960d1c84d804921eb1b343498058a1e706547158a5d14b2273c86581bd09ae296c5268347009228965128058a1e30fac5cd50ef83ae0ada33acadb16c22d8c1f5802b0d0619d24f9c9f303f6279a0d9c0370365092618481d9049143b62608608a1d740dc28a50e9839618d25cfcb9f068e2e62873c62316c543965d48ba39746188c5ca50e38c462da2870ca63170207cc5b750df9ffa12a21f9cd09050e437430490ab07e63dc286ec2871e912df65be820103f62d7a5becb6b03e62df2715ca5114ba07d45274237846e38aa86dc091154d04260918108a0d3048c2369068a1b333fc2014cf7845633da207c6bb0eba1adc37780a10ada103a0cdcb4d1676066c4f44f7380863dca0a2c1190c260b9c0a2439186620e9c1c8472b8ae61caa72bc52d1cad37a62eb860f1bd11ae609186b905fa104c36786d11afa1a9c70e84849d372ff42b987050dd635f474d838c9bcb0a8416b822b1bc90de623e83e10be23e1c1bc8668a1af0594284505d85e2417286ac6171d5d434e0af8ceea1a3057c39c50cf81fe42621a8c32106a142662fb8da4a0ab11dc1dc8382a09f185c68c4f4f88fa11926adc1231ab53bbe2048496866f3d3c69843259cee1262084c2dd1ddd03ee192846108ba0f3c691904f01f6428404a833702110c96230845d079e0c9404b8382a01f13bc807503f89a24262803ca2f19760d1c6534ecb8c1e19ca708c46f0bae3572243c6411be23a2a20ac6b70dde1ad42438331014a10541c94df3824637ca5dbc2a11ad9259e14c8e108f93096464546ff82ee05d41654483814640fa228c4830c22046472787330dd61bfc2289006828b3b2c0a247c58f8a1f22042c085016d258652880c113d11fce0fd8bb68fc712bc82a47c98fc61f242ee87f289ff13fc4b3893b0bba258202ec60f00b9412682482fca19b11fc03d50cb839e370a864c2991a7538b62388e2c8e6b057439a4dfd8ada37f475244a188ee1282843c473210d431e14c82faa18b0bc46994e8788763a1a861c4391dd73bac17e509385ba424a6edc2a11bb543062fa90bf883a3ada85ece81099942ee15090389c3f08b470f4d378c260b6c69742f78c2e3ada0a1c2d705ee34dc0a14e998c2e19da206c6cf081a1c346be84091d313d162b78f44a1730df42024d0789b2341a85bc3450635341e1f581911a0e178a5a3c3eb0322341c2f044db84be098c5a3405380aa063c029842e82d7003c003806c805b136c135802d02d5134e269816a9ebb2e5c1828b808287029408c8142824f049c0a746a1878e3d7218fc1070d420c7a85ad0b504ca097c63e50b59642096458d500b95d2097c5c6427b84f63312318c4e10c62180a7cac011002e02da65fc5990b3e32fa299c1230a6612626f1c43b1bc53dfe3538707093139d621d8e748a7f056c29f4e779efe033264fc2f102563abc671842d1d1a055a512cf950635068e62d8c0b034606840cb8c9f144a2f94495c037030b13940c2491587ce0f8408a46678cce39da286d00b122a143449550b3a16631b42cb8c66a167166c2cc8cac9bfb377c1c8456188fa15846fe8668a01f0a2c80750b1808e00940608056a15f133c27b83490b3a144a856ce19020a1bf435781309e173c2c4fc811d02ad3e4e7c989ba9cd7186430a84cd1a9239aa855c6091f7e) (q (ReplayFast.packedGroup 6 0x1e623d893080db05540a9842d08c63d8202cc3d11b8d013e39c83dd1b8d01362f38d90808b137c2d58568807b0af415f8d14804f13441a1859706363ff4287400f8d1a2d240078b9b007a041c0fa868d1702010c278818704ea33fc0fd81bd004e01141b88a5514a60a3c5264045971e2e141478b54804f33fc0de81cf09e2010c0c38275004e2e1c5c8828f16ad009e67f81bd09e206cc021818704ea095c0ca90dd1a1207ec2ce80270c7a1a8c56c8b5b169e0d24254871b0d820942013c195004e27b402789ea804f0d2402490af0e361c7c3608691004e0a3c57082511725009e56f802700b100f6007810703f607d43468b49007a29643788cfe807b09f477c8d0509e22d0a017c03d05a602641bd8ee6801f041c0fd81f50d1a003c0178b4904fa01145288d1f16f5011613e81cb2196341452d402f8d1a2d24017800f020e07ec0fa804d16f6296c5c880451a120a142598d05037a2d5c662828f170d011601d90dd17422e44014831915c609a41f58045170e09d48728190808b0fac26b8044809b00bc01484d7020e07ec0fa855309ca34240368e2b146e432c12b828704ea29840268a5280db1394684802909ae00ec7d78ef921ba073c12b827515ba2dfc5b8804d87d6011607b831e805f003c08381fb03ea1a3401786df008a27a44e78fc113e101167d0803716f62e4486e8bd717420a1413a8ae3173e2e1a017c06d1676292c4f1830903ae3eca007c10703f607d43468045067e0d1c1a1800f005e0134036c27d00da34140bf8037139d01b60e581d113d1013659d8a4b13c60c2403c8b88801f003c59d8a4b13c601e401c80991dca05ac55e82150c79003e01f804d14a227a45bc80e1001d0136142803f17ae273c03c8e8f013100be0228347067e041c0fd81f50d1a00bc56b89d915c228dc56e81cd006e2f5c06f806d04ea013456f828f15b1013e147863c805f1a345a48045068e135c18c810703f607d42a9802f0d02013c1f581c314a227a45b98d050c4609a40ca81c1169a13dc68586e30dca1cb438f85e30ab214420e1c04f0a0a2f5c4f6862304d206ec31a8932837711ec202419190de0e2c434404f96fe2f5c4fa402f808a0d1c19f810703f607d4143802f16fe27d40278a60805f01141a3833f020e07ec0fa802f13da2dcc52a804f839a00dc5ac402f87d609d4017804506860d1c19f810703f6013c0c88b9914a5064603c8b9f13d60734038407981be039c4f7404f87d600bc08381f517322dc2022c10703f607d4346804f008a2cec528803b1a0a437412b828504fa2dfc56e820b16e5011602781070dbe0c640fd855300f200ec68289a90306095c142827504fa12bc02282cd048501160f5850509ae0c64188816d01be034c07383550426085410c818f008a06444f68b8f15c22e0c01490b701ee3c520c8c19113ea06ec42941918c4606444ec8adf0b8a070a10ccb5115b2082c5ad4213958e2adc562820b8c46064203cc079070a295c182824307aa091203cc213043608645268a5f0e3228ca027c10703f61a340278023005201e431e820b1496278c06f8ee5042a2af2105c0790c7a07ec0fa81cd042a177a03cc1fb03ea2cec4f481c10bc208545a6404f820e07ec0fa868d041612ac27b804f167629445a6803b037e070486e8b7313d22dfc0e1825704d2097477c8add16e212cc662404f8d1a041c0fa81fb0416013c27b863d008e065426b8a24809f013c5a484f7037a29342678abe809f13dc2558b3b14a22b0c2f08b4d02e200ec03c804f0bbe06fc86e8b7316fe070c12b826904ba3be456e8b71096a03f4010420b832a135c08381fb03ea1a34366820b0e3a2cec52885e1169a00ec2ef81bf21ba2dcc4948b7e8e3b082c0ca84d7020e07ec36f86a321d51b7e3468b488d9b135c08381fb03ea1a3410a9037032a135c28a86cd167629445a6803b037e43745b9862316fd1b365a486a3839606f45a88a4d0c4600ec86e8b5a8c7b18f44f281bd13c518f60e281cd166d178659d8a51158600dc879420b832a041c0fd81f50d1a085410585df170207345a445df93c627a44e789d7099f00ec572420b809243d481f4191805e135c0c88d07168e1b942ac84ab0e3e143a0e1c62309ae00a40dd831b0dc61b94396871f0bbe1564254410784162d8c0e18b6709ae041c3468b390aa609f434084cf03a2072c0e989e716be2da433a8ac0899f2db413e817f03020014004803f006e12bc25984e515b6279c5b483eb0d9a133c0d3818f1695133e1fe89168417070c5b384d7020e0cfc3468b390aa6133c2f08b6d041605fc0c0803f006e139456d89e716d209a40dd884e8bc3082c34044cf832a070c5b384d7020e0cfc3468b390aa6082c267868121962f5c0de8b6d16d2279c5a5862309ee1a8a267c68d1672070c5b384d7020e0cfc10581950aa62df45af8e2b007643745b68ef909ca2da42cf862309521c7436f819115b60ff40884191805e0642105c63d050a00bc56d41c38d1a2ce4278804319fe061c1058b630386279c0e084cf1695070e1058b630d1a2ce402181c321ba2db2105c68d1672010c278827d030d070e3468b39008613c467f8195020e0cfc2a9820b169606f40e18b7d16be2da4715859f0c4612a4684871f15b61a4401389f284171a345278b38820f1a3459c81070bc206f40e58b4b16c6) (ReplayFast.packedGroup 6 0x100e3b8840308ce36fc3bd446782ba1dea201c1450c421dc4247861f087e1114201815b093a003400a806b0ee204ac35d81450f36131c31084b50c021e0418984c3097a16342b98a2f198632cc65383450fb5100e0a286210ee2123c30f843f086204ac35d8cd10f260b543cd82a11bd21e121ffc6ed0eae143a1f1c77108ce0f8c20181450f0211ec494864f0efe1844501879a8517366c14583fe8faf258c086840488830fac5244403828a0f8c310894d08820b34189800d003e04344b1840287c70c5c1f187e50f2605143b687850876381c166877688cf1dc43bd84670f361f5c498894d88fa2532498c1450c1e1e0449889d90f5d24c60a282df1d0d1f5e23381450c421e0400684c3098e007c00d84bd096a00543f386010f361f5c4f287af1262016a4f2c60f13b31b6c3828d7d12651f5e3c0814508ce1f9c3cd84c70c4212d430084c3097a1f3c3eb89318bae16342b98cc28fbb0fac59947db8fba1f6a3fac1690675119e3fa864f1252119c0a2843b092e1c4436c89310c9e11ec49449319bb61f3a3fac77b0c9e24a423381450876125c38486e70fce41043c947e7862e0f8c3f247cd8ae63a523afc2df1c2114de26184bd0b0e3fe2122c4771cc61fc20a2c245028a1dc2179c5690a6d05163c789d9088e122417981450ebe24c43ec475f8f1e355c3cd814593b211dc3c789d9088e127c1e981450f020bcc3b180a1002a091400d80b513b21e3c787866b0f02130c25e87d30b0615b456a41458f1e27644e787850eda27643c7814521a61d7a0a2c7810142048c4ec8ce10efe10d40a246bb89120c5c1f184791d550bce3c080a505ea1e3c4ec84c3097a1aec17986170cee3c3c2c342f3802a12f400d8245017a1e04261858d05e628443d846bb8f02029400d8245002a02f416c82f513b21e3c26184bd19a61aec3ae87cd1af21f9c2c682f315a615c44f347e78f1e2764223848912611f363c789d9088e122412287cd1262006c00a80bd0f02130c25e858d05e628443fa47cd802a12f400d8245017a1e3c3c08313001a130c00f8f8705a204544f2858d05e6284455c87e7020a1f324f2c9d90f1e3c3c4f644ab875a103a122c4ab048a1e2218fc2db1af21d7436c8d96848b1e3c1228f0f0f1509163c789e5048a1e0417b879b0ebe08e416d831f1c7d279612289d90ef6006c00a80b71449276625587889287056c6de424589561e3c122815b0f11091612287888a6711dc0ad8cee89571e3c25585330ebd24ce16d8e8889571e3c2998491062e0f8c4d48785086612ac3f28793126605a46ab8dbb0f3524ce18b83e30fca1e4c21985330036005405b812b02a60bdc16a8dd50f3512ae3c083ab13521e14780870501761db43b8812309551ca62b687288fbf029483345338eda24cc24889d9146e1e0429987df0fea1f9c16887cb0f991f7e74b870513c914ce499849113b228dc3c089430fbe04640528532926724cc3b849a98626003400f844308f6366c4d48a4d88f63efa51bc93321aa0b546ab876d0ee21dec4ebc22320d124ce3c084c3097a0bdc2c689330f36184c24889d905ca15cc74d877b0efe0bac4eb83cf193924ce24889d9062e0f8c3f2879313ca24cc3cd4a3398ea03ac6594a2582561cd2508c57305ca2b4a503c15f0c551f862eb87e08fbb175c3ee42ff84720bfa2fec313001a007c7de8cab0bfa0432502cbef156207dc61b49fd82b618aa4fac1f9135927ce0ad8cfa93e33ef47a58caa93df19646b28e468fe3003418b801b08ee17d467083d1087e026476d47df87460ea43ef83db0fe1064617781908e671ccc577825d04c22bc24f6cf6d1dad27ae1d18dee8e371c6c5e48bbd03e629ba4f4c2651705276623487a908e611c44ec446988d611a208bc1171f89279e78787f093cb2ff424c877f13af0e841d48f1d0f1511a6236846913ad278e23c84471c690f6e1ed8f1c8fcf0c4c3f38f870fe9276618987ed1f0e1f824ebc313001a007c00d801500b63e1c3d749cf8626003400f8fbd195626a62fb810c9263185c498494d8c9224a2499c7051afa35e2498ceb7022524ae16d8dd49253123c0958f06922f0574251473395de281c12d825f17c107560ea892a8e5b10d4729471f85d23e6a38ec09700ca03d238dc71b03fa07dc609471b951a07c453f471994da29f40fc8aa28de339dc24a46e58ae22532371c17b178d1b7e23e8d9a8d9b15146ce427989de09e2364c1d12151030e06189ce8d832a2c53681f114f91a8e81184091ce11a467c58b1c8a470a6c291468d8352300a340c1df1e32079a338c22d050d18f611f852f0b850de632483788c4708e416d831f1c09178e1238a948bc3373c39985df9afa427a288c64519ad143e19883a50ada3da474945058332313a278c60f054634ba26fc2df1c3d135e2308380899f057439c44ab82323bd21eec2991c2d0e2e16b90c6852b0464364829486f7111c7be433f888e05746b0431f9afa1bac2b683ad1cfd0c6e0918d38857f19045db42879be219c213dc11115d109162238dbc84373dc47a4421982463b84694813e84270f9c739420b99b60b2a0f5c47f1e4503de23780f6839b172c13d41c38c32146c31d41b3850e3dea0d6ca11140a065c4fe419184820564187416b806a3ad2089c015003e047c6f54107980a06b45fc40f7886a0fba070c0350225))) (q (ReplayFast.packedGroup 6 0x8546044197833e06a40e4819918aa065c604419983321a320cfcbe317a206d40cf8a0103922ed250bc1a917c62f440da8a0083532db451181a9142d2db60d78ef2872f0c5418b839702412dae1568634968b230c79688e095db0c544d18120934326845764b3b87c23d3a578cd6f170103b6682817f006e03b252ecc1b03fe30da528cbc314d22f422e7c6630cc2173a4d1c3c90731173e2e78e3a91d3268c47449e5987a2f4c0ff8c7891d32bc45e341a191d206845a281fd14b923a659d88e914a11fce4f287f296d300dc7d08f490c691b7e23e8dc104361b7a5b1c47d08092bce08288a6952308046074a3995f6080451c4a8598322a141008c34948b29140f981fb161d291651d81f5148927a679d89e793d2279a53cc21b1b3529a60f881f517dd294e0f881fd150d27065b18bd09363150c2d58d1c8fe72a444d882030fe526c653481f914f1268e7e48bbb03ea2f7a4d0caeb03ea2bca4b7c9a1134625ba4d7d0b514a62bda4d1c9a303fe26e412c89c0934726c412c89ae93433eac5b489a3040226825b4c259040626e25b3cb6716d22c1c12f8c3c96d3099412c8b0496cf2f1c7c68aec802f005c004809896c7306c0fb8a9496c331cc5afc20315292d6e674813496b3001c5dc4b5794ea2f440f98bc296ab00d4086451b8a3635225a8c0dd01312d3e1008bde969b428c5a5cb4b04ce09a457b4b4b964209ac5f14b4789ca34225a1c4ef1df12d067828c2703e207d40f98be319323bec5534b39806e05fa59bc1f9161d2bc67e38c1095d72c0457d81ff15d52bbe04890ac95c7087c79981ff03fa2ac256ecba5061a31ca56dce9d20612b663a686ad02612b5623d84431b352b4e14e8e48958f04141f74ac58c9e36aa295c397073215ac04d852b07292b0e1ae8e3c9583056c6a94a9193ca2f3460b81f715212afe17e86cf0dae1a8e6be8d990d45121e11582df090d2af65508bd903ee308a316c2a11c2a18b255cc25904ba2fca55bc1ef0aa204bc2324a9382461b2a547cb3716820a4c59e4a8d8e3207ec1018bba95072a0c5468c4704b22f3a546c26704ba2f12541cc53178e098461e4a7f8892185c72f4529855a14a431a4a7d88e639b2538c30b170129be04180b68bcb17942e7438788fe0e1a533c00f14ba2dac0fb8b4486a711241a94a6189d6342252fc46d1efe04c252dcfdd1e8210cc4554a3d947a2e5a52cc43f1c89295e0028eb294a72f8c12d8bd8949f041443c4a4b800e3a3a523c443148d0e7e18a81210fba02cc2be839e948f138c2f986328e7710ec2ec873b1c9d28f61858c9089c7138c2708d9a8e0711b43814a378c2e111c7ed84e10c7528be21f84ec944b11cc31f845b0d4e35940998e410cb1061601f8184942b0ee41ae8ea31cc10f9e3318e8280af0f841f3827f01c1011e02380c700ad284601c891492c7198c4b14a03882e40124f6c1f51a1228e24f4d0531f8607cc61249e7a0a631424f2c9e503fa08040f98bbe93cb276453881f1150527660fa81ff14cd1f2613387c892c7139c1f24931895e12c42c240b3802a006c05947e987b2059a3f0ca93151d1b0636087e1178e07cc5dd47e183fa07dc6084403846a100a18ec34706391036170840c8e3b0f3c38e406d85de01b22f7c1170bdd09461318250808b150c02246318b8e18c2337c66f02411f7e50a81208d9300dc364473788f61cda3eeceff02411f6e72681208b030484705457f8afe16023c5c47b21011e0632790628eff0eb4766432788f60c9a24dd01f1fd10a9e21c849a854b0a9c1524285850a00fc08647698cda377c1c84767879a35ea10cc123207506b608c8218834b06cc86c41a183fe0804525419b833606840d28b36834306840cf81ac8a0b097c1318bf2865311ec19441b79de231da0d2c1a916a106765ef820114d9041e083819d17ba067c0d28bca820f06dc08381a903622ffa0dbcbaf175a06dc5d8419d832e0674282476585262f4a0a8c48f08ca10940a846bb896243b235acf5115ed187e51f8a4704ba28f229bc42508c9127612f89e888232e9c5ce85931749103e6e8842d1b510f8e1758149815e0cea0a2c4331ac50486090877b028a05247ec876c82431e040a281490eda04843c4811907c509163f087ec824304840a28621098e12d424e860121a2131c09084b5028a188424e860108ea10fc2e882450a6e127c3b68149024604840a2878107420f2c20787650ece1da421e850707fe183c82b440f8f361e2c3c980a11bfa103c2088ef4893b338409081450efe0c4c655849d0c3e1e12179c4c3096a0bca30fc5d70f251276122862120261e2c2838cbc8243045c09043d988f2058425242ff8fbe33744994121828a052424e861f0fb61aec09086210c220b6466782a10d6a02ec37386cf0fba1eac17f8dcf0ec20f643d147dd828a05247ec861e8fb71fa43d487718246046415090208c3f0b3c3bd449d82920514167849d0fa6411c3d5449d859e05240a2843b0f020ea47638def0f41100e04880cc87c7029473a414982920f8c3c441498ee204ac00d80150292187c24e877a829305143b8840302921cd620f8dbc8c3f02dc39a449d828a1dc430f812b0d761272376ccc30fba329a30fc7710806119e2168eb6829310b409586bb0292119c757849d8f260afc3cd44038ee2006c00a840305e2374473d815b016d) (q (ReplayFast.packedGroup 6 0x15f4090428d96ee408a087c177001600740b8810f0519066e30b8eb71d5e0b540cd82970b6128de21988448b633624422419b9d3215f4090861705ea3adc0b285790aea066c31a876f0bd1066e30b8d831d3215f409085790aea3adc292852f0b623e940cd85e90f01066e009800b02e21ecc037819a8ee3125c38886d90ee1288622e814e914b37dc32b469d820a3892084c2f50d3a042417b81611b01042634e82f708e2229421984970e0a1c4405d86d9137e04243c18846937f334c3fc48a5900a211445482392129228e7168e331fc1227e0518f8e912702bc822469d85ee1a7239ac0af1aa11a7634e84710e6a211c42288878866125c3c2c7110db21e0e116877185ae0bf239ac12308461cd239fd0c910d51cd645482d91b1d1b562198d588d3b111c2d2c3d30e7d111636c8d66884708b484a42bf91460afc44f8fd910850afe451889f019a14e415f90c1114d0afe16f82bf114a374c40180911b2e1b3c3688d7d0d4e3a2c22b844d02690e46051839087970bc43fa40cd9142033429c889f11460a843b8884306463f9c453433382463bb2191c12b08f212241788ddd19c61074211861d1efa384a066c0cd11450ad60ad87351ba1033644f8451114214e445280cd057e229a066cfd910860bc4327812b054218443c2878308ee40e411682d70d9e1b4c36a86eb0dce1a743938dcf110e11141e5853f1006033444983b706660d8c2bf89bf06460ad20bec473144103362b883ad014616940be80cd0aa6396a44fc45110f11c962d287230e4a1bac6b28d5f02f921a611690928dc70a6c11086e28e9710f456946f38e0a19366be864c8c1318d430a8608894f028419883a70de511463a58451094e14e23a5c2cf105a14e422884771fe21d2a325c4730bb227ba228c2cf105a12145b68451114a228c6ab864a88a320b429c82cd090a2db4228874b914a192e0918db7114d11460af880305da193c33c8ce1083a3d94452873f1efa0e844498869110e0cc42ec84508a73121444f44bf8ada1d2a035c4470c96185c51b8013097e05cc00581710c7614e403581de8e97421c3a5865c96e715b43b44b7188e6421c6fb903a8907141c117c331045e120a5b6c89f02ba210a592c3b51b19032e065849895db11b47934ad1812208c482546c78d8e386a55cc22d05be0bf436786d71afa36647778dd6951b07e46394a7385be2afa11bc2d703120a7c11b86cf0dae1b1c6cc8e1b092d293e14f8c7a90af088c824471f87aa18f22efc46d0e3d12162ef88570909288e04a8e36944340ec22b908694031c741ac4857905a2294166887910ae0b5c1118abf05fa229c36b82f71b321b6c4514857905a21e4236849102ca210c66982d9024641a469d86b30176087c14f86a70e0a215c09a8feb1ef2022c21c83a10196221c6798802890b04442ef882d114a21a424288792192210c39d90911146268e17b88a6890b21a44528485114e355c39d88a292b340343a144858c82184c2368e4b10860bac1728485164a28f43aa82691fa5177e16885de90a30a8438886d920711f26236870f85b2048c81645df859e20b443c88692192210c38788a10bbe229c86285ab1145177e30982db218e177c367470f90d2432442182990e1e229c86282f11ed61cae16b8c908e1f11b430982db1b0e431c45186cf0dae35f46cc8673092e15ac21c8fcf110d1a061da8ede8c5b024409845cf85d23d122dcc56f1991119e2338dd08b571b6c388857b8db2376a2bbc6110c59146e19886410a3514ee3208d751b6a1d5228dc2e9014a1caa214c56f0ae225621b1c4771b91078e0578f08832f065c4274199949e209a02ac0af07c601541e481a913461f240f18e6f085a107c50085b100be35cc05780550792268c02f819883c703cc01980f080bf06a411f805f01e506661f18055056e288a02ac3e3134602bc0d481e301c608fc16982af0c920d8c2bd85770b5e16c467e80550f4a19a46a482a50e31015616980af00aa0abc3328635054a06621cec1fb14410d8e16980af079208fc15781a9073a0e6c672870f057211641b1841b08520ce42e7851b1d7214ec2dc451b9a9237120f1c3e303c60b4a0cbc29910a1041e0cb810680ab3e9402a870e83c702bc1e481e303de15442bb839a83c70f8c4d180af03520f242d580dd20ee008401d83c920ee146c34082b10a5e07240f1451b815e06a41e48a730af615dc2b282af0c9223a42e182a50a3614946a08e6b099a39ec15c85e494e702bc0d483c914e516ae05783e3134606a41e480ef00be2ce42d58a73873a1c3c15c84290672173c2df45ab855e15ec2bb85ab054a1b022d5cd490c6a16ac3f94a6b960e314c1318c3c934705c40bb83e3134641f45358a73047e0abc4d7877494e705d40b882d30aca1fca535c17102e6038c06e8a6b03c6077c29782b094d70abc83e877502e205dc4d74a23854a2e5238cca8d184a1c640fb8bde934702bc511842b06ba268a511c0af1cdd280605783c907361c3c230909c8f9302bc0108d951fbe02b21f1c15907c50a961528cca8d871b0c34681ff0f911b0e12c825d14e519f633e8c7d17b2099c647468d94d62f141008bd48cfb2ae45f1826119350856361867c840f012427b8e9e8393399c2e041b580be078a0d4c31715d9067e0cf8c0b040e2fda0cfc205041230a20cccc2715a2) (ReplayFast.packedGroup 6 0x62411486cf0d8e3baa21ac39902410cae299832a86f3123c0958378865701cc19582f7042204ac2478109135210d469188af0f2e01e41c5443593521cdc221907d00f222bc1c583fd06420cd42f3854d01f50e2e2368891113a21cc1c58bfc821326a4095848f0bee0ff44578797086a11b4448886108720b5c08444358bee11ec39b844307c214bc15586510c7211941af8db8884f11b424b8439112103ee23d87371352110c1f08d2306420cd483e84cd01f63a021e7c22d08721dc219ac3cf06690cae039812b05ee08441f0847b0656162445788b5113a08b41d4857114662e9a195c48f015e0ef439a8f6f09fa24fa143c5450ad10846242895e814b15942fa841b19c20f4423b81eb19da398450a832b1dc901ce03980a508e208ac5684073814a01cc1438211088a206a108c073050e10d4052821104461ae2108c073086a0fa4088821105ea109c0398848884f332c2134435820a21ba143c287014a01cc5c882e10246190428f4287814a084403984351092202416f86a11ba6226445b85730c82088c143443580e62024052821100e622c442482df045a1a8421a8898884f056c1588ae084a7049c02a421184222efc052421180e622aa052c0a500e622e2084c2291dd501ce1298211021202943628427110e0bd44f182d100e5221e14b82f513c6211436ac2db1b11109e443884c84a7084408480a505ea1b1436a89e305a2094c039c42700e621aa36ac6d5110f01cc16888728dab1b5424882d104a51b16052821102121b123aec29f10711b56787890e8d8b1b1436a8f0f115d1b1610881091e1e02944a18a368c7b10cc5bf42fd85b6412c5cd82fc8c4f0b7c6cb44a984560b6c21ac61307df37c44994001895237b400043958ff61ffc21a8f1084df19043ae410984223c3c1088109014a09bc1ca8ccd0e0a35f438386a705a21c4436c851708660fbc08282db1aee115c2b2864908e2383c2e8813507da365c0458319207a1fea1f7cccd0e0e1a9c3828d7d171d0e563248e0f0ba20b6c30982d113ae21ac08284710446189c45186cf0da2115c6be8517072a0fbc2b58fcf1e7909be16888af10e62e1c14c84330c9211c470785650ba20fbc73486fd07421b14357826f026205ec04888610c7a2032214c08b2079042621480a508e2042416d8887101622b41158bb0910f35e484b875b1b3233341158804821311c44578109101910a605282110852184c16d8b7d115a33343828d7d126619cc44d856b03c510a623888af08660b5c5bf43c7853e2182108c0a50852221c51d89831b0a0bd46a98161078e162407580db07d20b440888ba116262aec1088b32930728ec2148887177a2e841f48111158211e46c282f50c9204ac8198983100d28ee2148887014a28ec6c28d5305ea05841e380eb0b120b445e2822d0ade31d25e2c3e902222e1c1168b12947710a444380a515822ef41168a3b045a11c42228ad10ff528ee5c383e902222b045e249838912091c04889831dc628ea5e2c2f5048e2c4a5dec2d10851221e5de80a5110e22d45dfc43305be11c45bf4bbd910e22a25ddc6131991221e0528887177327fc69a8782910f11c444388ae976310cc7754ba1820a21b25cfc47f1b411b5636a884c8d730b8435c4b8f9c3a35da50ac4771429182e1dc860a88532e3c4598b8f0852029423888bb101608e4568c2db05fa2b445cdc6cf08ae364a5c7c429014a2e3c5cc88b4971f19c45c74ad981222b648434b99a066425a5c7c429014a0b5c406823917120bf25c3c10510e528de16d884b0246363c45649439c9628dc4954785901a22bc0becf2702fa1c1a3aec29f1ad9077e0b9817103bd16e611682df171e41e417e4445820a2e12214c0a5128622ec4598613014a1e1421485b9109510a630982db0d4210a433984450eb9250e3c2894316fb0b6c6bc8b7d0eb9250e0528943014a425411688b49287111c4a1884c8f0b02943c24b85853234da495c845109a24ac42546718ade0b7c32086708f0b1e1416b88b3170a22a23c2cb990f0a2e1a5cccb990f0b1e146664b99915e2e3e2b782df0ce12e1e4568641115d2e162198dd51169259616b8d9687171c4436c838a821310cc08447018bba259235bc57d19c916c614f8d3a872716c4380410985ae08ac77540a582122e145c78b871092334c35b86ef078a2264052864f078a226423b8de10bea223420e83310cee3abc2b5839306b60af45014b8f821222c45c28b8f109221a67a1886897230b4445b4b8f91620c8c45b82b510121e0c5c4c6d102fb1a9c6b2817c970f43045c2c10905ae0fa452d847111562dfe24b871116fb1b6411182fc96f7119c0b48b7981b210b25bbc16908cd2db61788ce295a702bc216ceb705e210b473d49eb85e204ac165419b86d20dd4232410982123c3c0cd45e982d22e52013c4f5004d066e084819b15a60bd409d816507d2044470189eb052e435416a85e893d7193c76a857d0c2e360c79e807310d6219c4f5886495a7066c1f481110c2e0bd475b816515d2041441d49d7853221aa2f4cd8910d5094e1f4811105ea059441d810505322b820cdc1090336094c09d86171d323abc2ba8579073e0b542f489d70f0d094e09d861707d23a6475782530afa0e7c16a8ad3052e0aac6c48859112a08a40a14ad3821e352a0cdc19b02110e7e18b839e8b63))))) (q (q (q (ReplayFast.packedGroup 6 0x94435e802c813b0214236809d0006212438788b0813b000c17a809d02d202e46659070817302f404282d1017102f617a8b77013b021404e846d000622e455c88b0813b0bd4001809d0562332c178872a813b0b4404e40b9800622e445b88b1045a29ca04ec003011e22e445b86711161023e32784671d6e10b45b6861d015e036406885870dee150c4f582750fe5021600188aa80e317c4038404d8a9a082c26640139a1e0422008c5a502c1000e008844700060bd423b85a502c2128a008c013009a0d4400840718886383423e86470aca19242b0404d8006004c03982d1009a01c4042846d080203fc6964085880203fc042808f170a23ea047c40101fe16e2042c05311fa244414c90390dae36641538cdf121501c6029840101fe01c4029810105b2100407f81231a5a113428f407191f22e1448740539f0e0c4c20085f108fa110c30b8d331dae19148528a470c66150c6a782b90bca41f4266404d85a20212009c0730006004c02980710a72023c04e846d02460bd409990d5009a0b5438690c70ee902766cf8804809b110c24686171d3238bc089804c811f14e403882f502ce0bd43fc81030886123430b8e991c5e044c04e857d0bce02e46c88ac901461eda026c09d009901c6038808f017a032e236812319a61acc353813501761c140659094817b43243fd408f8e7e01c642287f908da211c1ee883a80a7000c0098073011e014c33580710a7217dc05e83fd024902f633580bc80e3014c42185f7108619ac42283fd023d014e029853900e211b48678d2c80e322bc2fb84431f3e185c089809d0f0e1e02029c2f502ce210c42685f708860f847cf861714fe044c04e8eb11c1a01c402980fb0f0104068648938813b110c2f985250c65004e001810100220274009810302671cfc0998d5b219221c2099d0c910e5040e426884b212220ea080c01100060274009810102060494099821b0b62217a10dcd5b078e34ea099c3571d61049609288bb1f3a223a092cd5b1c52109a081c84b024a004c3ae8102824b004c7588357023f20fc21c892a820736cc42641018006004404e8013108a02f645681231b6e22ba009c2f502023a642bc857d0fba185c246844307c2059471785e70be636440098019003a02f408f842f067a360c1ef82ae82031f7430b848d08860f842fb86330a4a1e04009801d023e16042be8e9881f705c44fb87b2815311ec10d409d811e000c04e80a908da0402054c73f10890276001808f0022027405487c9219221b2054c09d108e11b4327848d0206179c11682d71dd603ec054410388da08b416b8eeb07fa02a621c883e813b0274422408f811e11b400180a90203040408188bb11660b6c2068d668207048c2368d5b116a0b6481641019096211c338884c8153000c0478011015217dc3e48cd31a7602ec14b829f0e0a216c7f5904f0872222a054c2f502ca17dc054827f213102a622186170c7202a427d8a4f107102a6236904f108e0f3c41f408f811e027621188a8811f000c4224085890a2434864892e802301cc29c400380e60214001837905ee3c3c4538bb91141000e03980a9010a000c0088f0f177222ca008cf0f002102367ca8cd880232e64001c9a3046e0bdc18f88bb00063c3c45a400388e60bdc43987970f2a1e6423a89cf07c204ac223848f0472338444883b312ce1b3c36880110dd61a9c6b2826f01fe040408186950ba2179c32b86590212155c2aa84570c7e190c279813506c6151c046889d000602747424011939e1e5c2398ce111220ecc1f084750e6e0cac43987950f32111c36786d10dd61a9c6b28a7d04de04c470e81330cb6174426a85d5011e023409285550d2a296400880f9085e08a4197833d113a0e3c279809d0d090c7e78785f7046e11d44e783e102560bdc223848f11761e5c39b832b07160a5c18f83c687170bdc45a8b8912790c7e31c86510a423e8c084423785ee2032042c073010a0de429c4085815201cc042831f071604ac24783c310160f343c88793046d0f3616d861308da21c41158b85211e3bac1f780ff0c7e10e43c5423788da04ac247823710be3ac430c861502110f0e5be8084863f201418f88ac87171214401831f12b9065e2be8ed4810b01cc0cb837901090d462f88ed882130f8439b847b0a9a42f2042c073015204240424211879a1c82084c19704220bd40b482f7025626a41a88797021201e47ca838b079a348c5aa872086a326a417b8443025639bc2158797021201e41c5852d079a0d42195c6191b721534740421185ee22ba042c0730152065c042821084df0f8422a835b144a1192114cdc90ca615346dc8624842322bc45a846d0f0a22ea042c2f5079605a41788cd1023a04ac32786ff0c2e36a44d4873708f605442bf8084832f0bdc10840a98a660cac039853906f21114054846d05b609bc0cb887110be0a6411490c684df0b6c309846d04de21c486386cf0dae35f46cc8933092e226c21c83c3111d09be16d846d1b6635ac8488dd5052e174421c8bb910ca21b41ab8d18832f0bd46d9826f032d111605482df0bee11b42218445053e1ae442f8dbb08720ff442946b985be3ac45be8bb911660d5c447822321851116309846d05f636cc69786cf0dae03fc6be8d991b4624cc339849908b2226c2b583a1015e0e6a054cb7d1159015605480548453) (q (ReplayFast.packedGroup 6 0xb4150810b044622a417c86cf1afa3b2c499856b03c6225205ecb7908cd000e001804f005a16ac17a88af05422dec32782f102560bd4785822305ae02f205cc12d009e02e408f88510435047e08f802d100a367c422411f823e00b417a816908ce22ba05cc0b9025b04b410d87110db21c4c027412d809e00b4402809104620a846b6844d05f902e605c812d0172086c38280bb04de26fa096c02d027e211205cc0b9023f00b417a816908ce086c38886d912ca203205cc02d05ea22bc45482d7017100b609f802c80a324c450a402d805a047c028829e82030e94052405180a2013c839802d025a0b4443640a58a0e0402028c051051200b43a9812d10c90146144802d00a2374c05283d1025a1fec4338231074e319c10f802d00a2013c00182bf086e19241158e0e823f047c14f802c823f047c0ad802d20ba013c016811f054e056c35084790a7e36f420f8e6f013609b4448889d045a141c2b8868a854f047c0168dd3053f0b44096883a85130b44016426d908e0c8c45a411f85ae00b4168811e8457174414f411f825a013c00182f505423ddc4398b9519220bc40b0402d805a047c136822b13fa212a115c26d005a08ac0279073116508ae136880b1096013c016860f05be08ac31383ef0d9e2edc0958d7d0c7e226c765856b08ee40ba136c02d009e0144001875f057d00b6016813f85ba048c08c813f01761b3c6ed804e805b0a2401688bb10160ad4425402d8456425401641798ab22294099402d84da05e442580bf2182207c016424b875a120a016c64f05e204ac78590c1017e013c09682f5054221c416b8247005905e61258178853f18441508294851305e4144804e852b385431442898bae10dc039426d82f222ec125c04f086e175c30882a105ae33da0bcc00300a20afa096c12d009e014400182bf086e11c408285db054609b41258bed02f2095c08890ad1ed62c7c33182030d2104b6027805100060afc08285db0546095c08882f50c0a0ac458f410b845a3ec2080c56d0b4e1c8c3758d7d0a1d014608082d100a1040e1168c6c820333841448051087e013c17a82950202042c151812d21061fec091860f0eea17f4324810305fe219a085c2f5087e014414a810105120164027810b10da3f9c439410b85ea10fc0288101053e0bd421f80510202042c0278fe705ea10fc0288101021617f44268797054e22743248102854f048c81a410b80b2211c08588b4853f1fe4085880c852b0a2402789f3052a0a8c3fd42958006013c23a805100b20a244f982f5100e1ffc2838295101a14441588c94852b183c2f04289817e0bd414481611d8a0142144c00305ea0ac402782a1087e11d424f805107c21f941b490da85030c24538427f8402276213ec0d11dc909c6268831c834b1a0c0d2426f9bca013a128c64f13d508de22888cc84371b6c02740038c42000a10cc5790aea15f409084cc834706540d1420d89de0fca099c47304310146028873881873ca44b080c7018504b6151883a823f013c150811e824b348c14483fc823f0b84096405180b20142085c2e1009e0a8c2788dfb063603fc369840b0d2a1b9c66a4073a03615ec39e405180e6014408588b30216013c6708dc7074222ec26f888e8217013c08584871169042e027843f1efa33846e383a1054208e423a843f06021b4c1a588850c462242039c2f500a2044c0b0880b100e013c670843f1efa04ac6e383a108ea1224400880d0ffe15b430786411d4a0cc4760826f0ea9019e6e089f080a30bd4033816100e60bc4095864f08ea0f840288dc9011901ce17a8067009e18840b082f10c9e04ac244847507c211946e4835f011a296425d858716d9019e0ad804f0542019c45983331095019e179804f0542193c7ec88470ede040c42087830da21b4c033883f1a460ff407f85d114f9019e23a843f074a0d2a027c04f00e6000c15f404f809e04940338649017e11d421f848905ea17d458a82310122178a027c003116e000c0338125017e013c085812b0266047c3f8820d0f1a01e2106c1250006226425488b8821704ac23a83e105ea193c1788dc9011a0b4c028c48908ea0f84095864f08ca0d7c1b082f10dfe24a421f810b07ae008473d805119e23e0c2ff9026826704940018239212e22e2092c0031012013c4f98066809f019c17a804f024904b614a8df3041a2eea092c125000621a408f41258006212208fc0031161047627185348217042c1944113887e1692081c3d308ea0f841ae8363203a04b451190511a1d04060088d4281f715cc1c8409d8256193c17886ff129a3bda033c00300ce027445588491172356c45b82d1219221ba04ec003013a22ac03388b902560b7c23680030f1e1e3403982bf04463bac20483ef019701e444c408584462afa033c085013a0bd403381650196000c07d823f109216c442e4067813a0bd416b8067017305a432782f102561fd42078dd101723c2c2be811d16a629bc1028b6480cf027416b808508da000c17a864f05e22dec0958f0b04462fec77580bf0b1e10e4446818910ba019c2988a130002315a07dc0fb0197000c42480cb101103ee2368003109216c40918cd310ba1acc05d86a70e0a04d424b84990872022c1d08cf3111902f6625802d056102e61788b7b16e900b66258bfb050209f4138827f031231645e48c3f1612) (ReplayFast.packedGroup 6 0xd5c2eb8437025611cc32a834d053e0a5c3a1874d021e35f437d83ed0632162c3e68876876723fc00188be86f72054001880e85af190443b837b05ae1c8a136c7fd110621d443b901f04d90eb614e8870873b42146654395907a142443f410f896e1324300810e826704cc35585a8871f0e3c43f439189b62e2c1358b3c85bb0b74372413f87c204fa092c12510e90e3e43a824b10ed08d62ac8235012231441bb8a8a871712ec2c3437b8ada0eb432e436d91060ba41b643518c8201743a2835086db220c4408e1110f10d8e4e9839d14150d5e15f823686a311bc80b434d88de175c21b874684e300a413841278236049a1a5c315062e10d219fc5c71fdd0cf601d8017021a0c9a19bc07d1e250cb61a390df06590cce22e84d6865f06040bf84b11e610cae22d8eba8653000c418431f86da1a2218dc5e71a490c06305841b1ef90bfe01d80430711011e1a3804685fb1b846854075804a01d4858862f0125011e01484d1008e37b47cc42db89a21cc2153c56f054d0ad68268832854f23c42b888e4854312cc260856884df268457581f1166d09b611a80a4826f11c46fa86fd0df21abc3a4813708ae405a10dc8790bae21fa0f1c473066d069623d8e4482f30b04782413fa0c20a1a07dcbd1152a04fc4e0405983fa2d3a008c01110d6078c0bc80fb0022016416788ad08e6086c2a9855904de22a41208767034a114479e8f10834b21640bd87870f12110c0d2826d06160c0c7998be5012e0b9c1ac88448437190410d865a84df154c2ac871f115109b62218859034a148a0f1c0fb059e016400888ab03c622b210dc64d0e8505e6008880500b20bf4008880501f621140bc821b04da0b3c456426d8122004443580fb00b211cc320826d08a2041478882a10bba10c420384091e7a1d0c3a686eb1afa1ab437d866d026e0fc41758dbf067615ac22a83190856026c1db88950e520e3c45483a11e3509b607d805908f6110c32086f51c8a1744309829f1d221d0a10dc01104362012115c10d135d086e008884501f60bac02c830d044a0b9462d4179802220144558179115a0b3c07d417980b20244008886b01f6176414f874d0df6386422885d9053e1d34356813101fe348c3a5888881f7004413740f7877a0d748328dc8819b04c406686a48023016400882cf01f605e42238f0f19c20dec2d2849b0436392c40580f71135086e22385a51e1e0bf4403417982f221c4437864104da048c21f90d10bea1fec5b8886c82f3048c0bc82b508a105e621f90d10bea086c6708dc71efa0e8411580f7113605e444c422b9012202c3ff860f0c820a9a10dc8b3100e22c40bcc5d9045503ee16780fb08a205e42238ce11b023c3c2d2815d05b620ec4258847020a190456c417988a2086c23881791cb20bfc438886f10da2194320860f0bae10dc28389ee85ff11443028111020a0a2459a42db872a202a144c5dd1e5622da10dc15d1076212c7eb884882f317d4764843102ba044e41d8f11109503ee23a90d101f635c473e815d07420ee4787884b0ff2211c42081018c8212fa07dd0d1087e17d407d887110de20ec3fd886d0c82057472c84a110ca031c43340fb887e11d448b884b05122122066c6eb01f5004602c8101043603346a9844702760042066c21b0226048c16d80cd0246000c43f86cb10c5044e089843f0276048c10d82db02f10bf60918e9705fe1a94226903a82f3000c43f887d02c21ff411a817885b7000c3a985f510ea10fc43f886310f2176c38b421b8636086a115c2fd0265086e001887f0436218a080c0590202000c41e8863045621e4088819905b6354c16942db8006218c0ad82db0ffa1abc048874f054222046c2898d14920da43f2422b86f20b4a080c059000620f443f88630c1e0404115887885b7000c0ad813101221ff2080c2d3000621fc0808ec482f33964250817910e9040621f86df02b6371c001843f07c211e4244812b0c92013c23285f519c23df41b3887d10ea21dc571810082f3040443b40598652016445740f78246028420186990d363b3c353844b207501661808059059e22ea02cc30102f2111c16d8873024611cc02c845115e6177409b86a90df203dc670889085b7024416d4059860205e4223887308ea01642e88cab1eaa370418f417986020b3c45c8873060222ec2ec80590c0a2bcc0888b3480b3434402c880d02f222d2194c873115e0c04194833f10990ca6180832908a20c7445c43298602133c426431f9eb219f217fc2e70a3d09b622885d705d209b215ac2ff05690b6e16d880c863b1844115431b9e1e000c7258d4712a90c06001888285ff177471682fd9bee0a7a17cc4ab0ada3bd43bf84130dde1d64754421b91020b9c10d42dd8ade15cc4a442db82be36f216bcd7d0e51031e283843d0766183c5b983ff0662029437480c706990ad636588b6854f10f4283864a8543177414fc4731a610a2623985d91a621d0c3a68d7d0df63a543e68e190ade21042288d1b108d09be001887a84db11cc6ae422b853a2ca210dc4730bb235a20f1c4730bb20b946b4413f9a02080c639412d88ae154c18c84290269047e21e84148217048405781a90cdd02e662683eb18a5013e23d8b14805b0f542b285bc8007013c2d5802d009e0bd40018165017214244224003809e000c16f885700060b7c027860f0172))) (q (ReplayFast.packedGroup 6 0x50e194887c826710cc6dd410f821e21d2096c9592111019e001811e80a3019c0018051023f013c417405180a2019c00182f521aa047c16a8835000611ac31e882c823f185c758811e823b2c3c62e83eb18e1019e1668066811f11ac1464067823a0144033808f104e20f4091811f1da221e208fcd271c864262087caed092a1ff41d48dcb10ed03ee2218632811f0bdc0284067859a0474166888100a2209c03385f710f20bdc77e883c80cf209c30b82ab1a32019c43a8dd90e0a1c2c05d8727011e394441e408f9d7a21f430b8da90ad6089c7dd40678c2e0aac68c8ebd10ea0ebc43e4051859a023c0338051011e0eda028c08f059a013c327810f05e204ac07d895311a611b421d83cb103a026c04882250de20ec41d583b5128a01441e08954821f023c02782cd12a6234c7118906811f043c0478832821f043c08f812b0c9e0bc407d411f859a013c5bb410f859a043c047804f02ca3cbc411410f823e023c166804f021e193c45e82f1025603ee78580bd01f5047e08f808f059a013c0b4881120621c1405d8f2108ce22f208fc08f059a013c46740fb81f6119a047c003011e0b3443f408f859a047c047813302860bc4327812b1e161bfc0278b7b0fba000c24686db0e0a1bac1ea812d07c2049423d807908ca051c43b412d8db61c1c6b286a708e6000c15f821b202e39e4096865681f70bc42168c9f033e034405380fb04a1051e1ad83a3071a08747c84133823e0b3402781691c46119c001883c811f047c1668133011e050e027800302ca0e52099c003009e05a42338e231206031c1bd411f859a000c08ec04f10f503ee13a80fa821f04ec86b410181222d6a066c3a911c1031e239817c816b0c345d440b18ae20ea4392400f801e2e92052c1f3186d02865538c5504023262040c5d71ea501ce14c882480d703fc200819880bb2ba48788ba8809f013c31585a502be111c02e8833000621fa02ec04f0b4a111c315815b02be0f4c6e3806b00ba000c15f883d1526218a02ec06b009e169420e862b02b6057c1e98dc71046209c4168825054601cc02e8837009e169420e8ddd0c8a18ac0af882702b6208c20b8477057a372411181431055017615182e119ea0172039c827104a0a8c41a8ea706a20b54757883680d7013c2d28431083a105c315815b02be0f4c6e3847719c20b440358003107a21d409180730c9e3abc33b82d5057a15ac08c86111cca047c6e4887680e7000c1b6406b904e20b441a85d700e5019e479800312ad014647180031295013e23b8ce1009e111c787849f1efa128c1d0812100a23d640ae830d059e0c1c035806710021ffc3fc880b0a362032033c4470742048403580b1104620dc4158829106220d42b6864101423c7c3b482f90e8618342278fd50c6d014623b804f088e128c0b082f708ee013c22384a302c23df4670806700a2020441387fd10ea21dc441886306f2066404880cc8103111c7be8003105620dc25487f680cf0b44028c477009e111c24f83a11efa3c3c028800311021ff443b887d0202220a028c827106a20dc3fb88310472425a027c04f00a23df420d8ced08ee0ee4252815d1b8e0d746708fe504fa3b6a027c05108ee3384040804f1132223440480b1059e3d8c4248123116e11cc166864f10de129c396861b08a204645178ef501fe34aa027c051059e0204052805101623d8c3fc812319c21ffc23b8489101604cc32787fb0bb20a747f88d5506160c3420e871708a2019c0278c14814b0204028847719c202946e38739087e0f440ae830b061a0b3c18380b1059a193c33c867b0c3a186c08e8a2f1496295c0b580b5018e019c0f389790356213c42d829d0469031e459888f1136212c1d6850706990296040805119c2114406381330222051c052849b1ec6338404890ad10da20ec0878864828f0b3c7b5860510e23fdc1d68105163d04ce1668050818f031c040410f8a0e04ca063c05101631244166801081033384414883300a21fdc4158081106e02941258830814b17d420e8d5481030b3c6708829074e20cc41a8641018e20c42fa83d1087e11442eb8cb5059a1812028c47719c2122404080b1014a0c041dc835d1efa12946e387e9082e106c20e8ced0296051c6ee866700a10296058808119c20294001810f07b205841d08e39083a1ff443e887f10ea21dc41e822f0662048c3228ff2845f000c136410f821e0204052849105a20042052c0a5104d043e04080b1064502960588ce1014a0e8441887f7105220ac15a822e814b02c4040847719c220cc41887f7105220ac24d82b5047232b40528511106d02c604085f5087e02c4413835705a21ff443f8aef10c502c600188330102000c76483d10fd217d4218841d0aca0b4475b86491c12174441b87f7104a183c11882a30529020623b80810162043c1438ce10ffa0e3c43e40b187723df405884a4850f000c419810f00061fdc6708003106220a415a8239087a15da087c0811d9217d4058d0bf02c1020623b8ce109120b5c18083b91efa12946e384170836058467680b10102043c498828714290b5e1e18883021e0f0c44087fd05ae21f2087c3c3104e0f0c1e88dc71d920584440810f10fd0f1e00188368787000c41b8003106a19045db800310650ede0018834869b0284567431993d21b02087c4910022220c3bd84770c42) (q (ReplayFast.packedGroup 6 0x18c0018071025601543fe877b0ef212440b480510d3a21e4221808d08f601e443b83ab1ef21c143838d7d14fa3b4c2e882d51d5a3912046c063000601c402a869d10f21ff407f808d0de63de2046c3b11a4621d2030c0550006018c3fe888300c221f2038c06300060144431406d883a186c27640659d8614bc11e8fed09de061c5b4800503263f32031c05100aa019417590d500da018c36d87070d4e01c4167846d2076115c6a683ad08ce0894186830b18a9018e038805100aa019417590d500c601b4167812b116e22c434e808d08a101c6028805500ca0bac86a806300da193c436867b0afa0a24433406d859e01b2031c12b00ca193c17590d5059e123c03880b1076a018c57687110d3e0a1c0488403053a184452f80a31b6203fc3c540b180e2014416780c710e101c6175805100ca4354167805500db202c3fd873b10110196167806d00ca01c445d873b117101c6032806d0256184c05888b700e222cc18e8451116e1b6c3828d7d0f261e4417286730ae601e412940b18c8205142288e0105ca36ec0ae8439053e3dd4446408d8f1a1e3c14480ca80db0b3c03688bb00aa202c17582e5172e08941868c5a80e301540a3406d80ca01b434e8451011a02c409580710f2e1e6c1448079113901c634e845105d61904095805500a202444d480710ba20a7c047874d087236643568f7902620eac07f8d230efa01e44424071888611ec038801d1c8902c645a821b1b76057421c829f1eea222a046caed0e0e35943828d7d0dd60f84175812b00aa014423689ff0f2e11ec03885d10cb2114c31f889f1bfd01c622183e1025611ec39b89a91c8a046c111808c80db01941758055101a19040a2845100da01c4403409d88860422038cdbb05ca10e40ae8a3d0ffe0a7c14b8e5680db015440686130c8211b417289ff0ea21d543ff8d651eea0a7a032c12b00aa01443fd887310e20194036886d0de61ddc3ba8f79075601e4433406d80a2015403087fa80cb04cc228406188da1a0202ac05515a60154030800300da019443f831d10f201c40a1809d0e762202038c061000621dc036806510fe0c7443c861100a209d423680b1075221d47ba8f3480db0144030815280cb0bdc02a406180a2015403082ef21aa056475682cf0c9e1f7412081911d7e3d840368dad05663dac30d80a713f2391479b8fef0c6206d2030c06100a2015417790d502b23ab4167864f091e0524095840f1ba23c2c20f842500ca114408886051ed6041413f8b1f16460a4457c406588f6152c1c58e4480c7114414685191e010186028805505de4354030886d1eee0642030c05100aa0bbc86a886f08760b3c438815908da0f8c19d886701360ea424a87050e0e1bac6b28f8f08a6421a02ac06102561924087806100aa000c441805110c6018c43b80030c2611b42b982e51d3619cc3aa87570a2e1b9c032887f08760c74727812d10f101962b2864900061dec3bc807100d6382479f887880c3057c02a812b00c6000c3bc877b11062204320814510f2380443f806100f221da030c0550006057c44088830c82051443c877b0ef2018c247818910ea08441fe832100c201942f3826d0025062600180551106184c2368e9a82bf014402a81538006218a02ac15300a2018c0ac805504820b3c236810b05d6068c45d8797113a0d640c488b90876416c69e815e831305646df8425083e0bac120848f20020ab4430818b0312088460141a382b236fc20f86f505d6014402a8241059e11b40d1861305ca094c2b98e9b0ce61d5428b8d65051a06943c88a01111d069669885d10349094e44d8e011131068e0ac8dbf084a107c175833b00a20154120848f20020ab40c581a30ae60b946518e8d1bf1068e42a82e5034501561e482530856046c02a4253815e362c129428d88da12442288a5b04fe2b1a0a9c0510eea21cc3bb806304820564236861305d60f8c1ac88671d361c74432410f88fe1cd42108dc880c7000c031887d110611b414689ff0eaa1d6c6b28d99021e124c21d887510fe054c66f888082a7000c698812d8ba227ea031c2cf00c502c61d785071bc5018e0ac846d02560bac1f181530136162405888b50436018c44b40b18b1204b405888ba825b0b947a340b1844e156409680b11139043e249810e851b11b4001887d10f2220c21989ff05ca184c2b7875b1afe36641d7810e8213070c12581088513028c1d5846d012208941924287818e22da060c58f05b901d6060807484ff0fa4144421d8402087213ec0511a2501ce001807284eb429c1ce41b980a20042023c1b9008d09b6224833484a311441d9424b8c2a0c6a11cc05105a508d6028896284630144508422f80a22f5a114c0511a09088e2458228840f087c361402f80a200ba0d3c1a7040d03b602880ec8417194c105421d93da09fa10dc2e51169051e236880b0d0222ea028c2d100a10496170814680a3049400180511069049602882cd1101047e3d480030fa101460928051023d04960018051009e0b3443d4085918a000c4844051810a01441e382cd010a01444414085824a0b7c042412584360b346dd84390249086e099848482fb3ccc5718b5f15b905ae5718b611e6505864e08a5316ad057e5fe871d112105763a186a30e99056e54382031785052e48080031181051e367840d017635f4227844d1fa1) (ReplayFast.packedGroup 6 0x295c0094133867605440a68cd08243098c5c9401d82422a1400e83eb147104860fa81fb0fc1047e08f812104b6087457d4121952229ea08fca4503ea07ec12d8a88822f2c1c1008a3e8217279c08a825b0215041e083811718f2098c64b4117820e09a412d8c8a822b311454e81f31841044e0fd820102f2306a085ca451601041e5978b1704ba2c72081c68d188a07f454e40d994a20994137406980d21fca06bcb191f962942058c68d15ee096c0ce409f86160682032c3090cf90166541820713ca0164552826114d900763d38a8080170074005877880c72dbc5a481f714c5016e5a48b8d04c22ea200ec0030ed5006628286b480170b3c031801d02e205cc00587bb00320c2c5784019803a002c3dd817102e6041a005c01d0552077c02d800b061e0b540b881750225002e005801916a1016e0b8817502c10076264817502e205cc25b817700c6016c00e80650e36085404f80b10526098415686031e9a3002032c05b00c6132425b80d7055a0d04301806506fe41f485c40d7803a016c031800b00320c3c5a881de803b05c400e800b02ee0c0c11540b182e205cc0f084c9098a05d400584b702ee1fcc10a83190ad20964147825d0a5e180c5d9409f82ea05c40b981770e3608541498bad175607cc532405b82e205cc0bb809f016205ec02d830b151d02c604f804f0f821ef43cf802f0f66177c39d87c321aa1efa04fc063009e0c0c04f80b10f7a0bb4175879f0f86177c3d940b182e21b8a04fc1710dc61f02032c17502e20074005817716322f04131810d04dd018e184830d02e605dc031405b82e205cc0bb817b05362f6c3b28bae803f315461381f5193100562848922801b003416781aa801b00540328313001a007c23d80510fad006e0be830d028d005600a801b04423b2406b87f0802b006c25a8015098615a43ed401b802a08e400d87a90036016c04f80b10ab21eaa058c4c3096a005404f8569098e019425a80150c02330402887c4813f016c00d84c7096a132c04f82191ff1027e22881330f61016e00d80150f5d006e00a80710fda01943f5824508a2131c25a8601001a007c02881150f8e061c70c81050df22bd409b87490406195a00ac0650036016c00180150fd601c43ea401580b6000c00d87e7002a0b3c08f87b50fb21b6c09187050176173c04f90670fa6063c04d81a880b7006c3f3801500ca1ec43d6879d1cba1ea200dc015022e1f7c058401582420b3c06c810305e20e4c00f8015001a006c02d87a9199a1c4436c87a100ca042c3d64121820603643d4801f002a003400d805b059e1e8466687110db201943d6839f021742ec3d54103896a12f409083c500ca042c29a82cf01b2003418a87ab0f5a1e8448c822119da2b9408140d9859e000c090800d062a1f3c23f821b04420ee467680d91dc9086e001811f005e3bf43da410b88f20efa06cc4a501af0394068834a80cb035c08580650242130c25e83bd072e355c2c240d78216019409083bd01ae361417940d78ef6047c0328121077a042c1a583150e6a0c4c00187ab045a086c06c80d7173a0d4c1d787a2843705945c0410b9e1e01943ee879b04460c5409080650fba042c1e4831704aa1ee43e882e9059e086c3f687a902321904091852a84ab088c3b6877b135201c2111c06507b6000c3d1800300ca1f743d8800305ea01943ee810b023e10e4234822280cb01940d5c77b00061db20c7c76100061d8a032c00d096a094c03284c3003607bc25a81ab0ad2063a0d5cd5700ca02c63f380b0831f003400d809900d20952032c4c3003607bc0068099096a019412a823d030601a61868a6680cb01942db85af072d01966ab800d097a12d4166818700d20ab40324069801a12f400a8069031e09cc2d981aa84e7005425e818f001a01a41cb89b1035706ac3b94255801a12d43f9825380a2061a111cdcd0f3908860908313062e415210dc6130fdd08461af85450701049609282e105f5078e8058b48834b087c0d281ae836b02541b0838680c301846308c690b2631aa030c0610b3a165c637406180c2318a0d7cca90b36168465b41a58b32168c65741a3805e00420c9c975133d06467d689a68317269c7d4897e82272d247ae81f116dd028e427853d0146044a0c4c2671751057e6e083d5207a170c2938ef882bb0f8423d80972051054e0fd8c1a8293370453c414796922e941018a6282370b9408d41458bf624d4380895a827b232c03889368263182431d412d939227141f5898c82370b8c40b411397d632540d78a2a82130e641cd83391a41032e5188a2707d62782063cde71d5d031625982548167173413940b1816619ba051c50d123624ec285892c811f0e047da8382811b048c236864120da078c04787430e9a102c05d8d99018a04f203ccb3d04b62cfa038c4511dfa01c40288451005e01e408287150bb62122038c2cf00e101e6017883a80e3355c0288451086600bc089802f170e23f4712891280d73c0c5c64063972a2e341478b5c80c31644632402f80a200bc03182b104ea015424885e8805f0bdc030807109220154001806302d2014424787fd110621fc21d8e010db6183c44087070e121a9c28b86e71c3221e41f08275056218a42e8862d012203fc52a802f16c50186030807109220154001806302d201444418079110201ac1bc827a80f3)))) (q (q (ReplayFast.packedGroup 6 0x185c039806d00a2005440c80610086193c2358141123e065c592886c811302240178e23008500560368089005e013c0b28089005e010c028807300da005477e8920802b0224017804300da01cc0288015015a01b40288053047102b6044802f008601b40398051124e02b406080bf080203fc17381ac81830224017804300da01cc0288014817f01cc03680511242249c04480af886600bc7dc804281130224036c051104a01840218071015e355c167805110de21c481887070d4e3b8407f82ed1aae014423d806d1d5d02be16780ad80a206aa055cdc10711025601788c68127002c2f7408fa19618d2044c07300a2231a039c05100062092030c02f00a2209202ac051059e231a021c051107500ae03988268043082c55b4011802200bc0dc40118042050c008856b11260a9a008c02b0042050c4fe8011008623b446a8055077a02bc7b7835d0e6a369c27e88dd0b0a0ebc2a18559196101560a1822d0b12239463a83a9196603ac5d340438022209c01580210ce2050a015c9fd002200ac0218834805727f403080030042050c02a80bf046601446e0864902560224087808f18362a544d98c5f03f600ac03b87e518e6024c1af850107ce1a5c58982fd18ed023e6e08143017e08bc8658589054e2acc61c8ca71976401c03b82da80c3018400881b9119d02265a18efb1c1101860178011104d015623f85510c921f94212855100a20aec6e08e7b0266036c047401180c2008400880550b1205640a182a7174d01860ac8021077a02bc1ae8735015a04240938089040e10ac510405f80be237c1d288d880bf0ebc1d488d6803b007408e404b8182000c153403b80c206942cf81ae8043012c2b28021005a40f2010c021005b01446e0402187aa012c2b28021012a00ec1148171036a05f402f80dd08fe07ac1c0835f015641640288187095e13942c6802c815702540b88b430506062428e81e5005902562b283d5047e33fc11483848097012c1208238809700841ea81710472056409380f101e6012c02fc3d5004200ec0b8805f029e33fc7c083328113025409480888097012c0d040a7805e21ea02fc3d501e2025402f403b807600dc077405f824e017a021c003005e254a010c0f5004200247c083d519fe060c1c284e501a6170a010c0f5014e02ac1ea817100420684021838500a204e207ac05101e9079628e81e481eb03d411f815e81eb13ac07a803704a503d60558211014e0f5411f8565042a084c1b780f4842b0f5411f856506fe03d607a81590471084e2478213040f05c401081a1040d084627583d504a6117c22d803b040f010c1c141a789a20d1c0d34203954229241318ab483d32c4c624826318ed079e66685dd0d1d050e418814303ce01c40f488b505ce392c72e81ad116638c445841e983ce00bc42341e7809e22a20f0cea104622d6423d807a83bf037c71041b18516052209eccff0272341409e41ab904a21c4439802f1ecd06a652b8f8482bb153c0bb401180a20042006c00d02b9031e00680c6813b003404e40f7801a03da026c00d009906860068a22833b0034294418f801a2b120c4c00d0bd905f600683d682f700342b04179801a15320bbc00d0999008600680208023281c008882e82e70904009c3090025056e502907f03f2056a0a2c12d11d5039e1c480e7070104f619587a4825b095c008410d8d6225044a383a512a101e6086849d00f1043656f8ae104b22b5a054c4e70cfd028e4e189a704b226f2040cb9503122d22022c051009e0512018c01305420144018823509ce3d6c1f3908b0886152423d80a902c20df46d790ab13320df41bb805121420842018c01300a2028c086808106ee04b44368031008a36742a48c1b185e166c61c412d8cfa2d3416182c5058208c44d68d14806302041be8377021a028c00987e300a221b485980310a9204b42b44031984e2f0c6168c2f006230ca096c37d06de0dfc16382c9140641842288173025a1bb42328dc9091a160a040c0a30026014402781610a920b1c16482c11b3a15a433e863509d221b40bb847b08a204f4040893500e223220bbc15102ee05e462a89b318be31b4232803106ce319a0bcc1fd12fa2abc23285a306ce2ab20bbc9a517a22fac23285a306ce2fa20a8c9a712fe07f44da410d8146004c0f4816106fa0dfc3f1805102a200e4118817307fa366c56a810d0832107480c8017007a35541878df902b203740f38a1711ed05ce028811082a307a40b090b908a206dc0f88bf317ce0fac57b40a380260a840288dc11a1a3bec53080a308a206dc0a381f3029b2ad42208aaa828f30ec58183eb185902d64d589b303e625f2009c2a100a20c34009908b016a3704530805d08a102d615080510026422c05a867d198a2d32018c4dd006206c41a186bf09a502d615080510026422c1868ba900a2004c18280b5104904fe5f981f7156902d6028804f00e200442fd90d51269004e150805108f6004c05a9003014615a46e08549026d02d6009847b07c229840a3813f08320fd422186cd061a01445ca80b517462d24133886e827f418409f85690a9206420a3ca6100260b1c09bc30d00c5028e23d8a4d1eb61012009c0511df60df423d82a100263d6c1fe84050072292c086809901fa08ec06f867d0145004e1be847b061a1f8c15080511f7e267400680390016) (q (ReplayFast.packedGroup 6 0x202c0178004822f045408b802f0fed045e3fc80430ff90456027866b021706e440940298192089c0144109827200047614105934a269c2324101802a0316160867c81570054160805a814b154405080aa801305fc0c080090189028668080071e750236273837d011901d61408b94805300a40d3404781fe2da2013c1750211008e1678172800b392c3fc40019e9613bc02890dd03662d0c6e08037014a02dc06183e5000201d424085c9000a011c01389df12d2008c08f40478c42065458781010b1e14bc08d40279e96014405280c300ea09e424084c101420a5c86e80071686005401383e7022d009e05b81b30a5e163c0028621014a06540288dc11e96009c593832d1659009e05b81b30a5e163c00280c300a201d424085c9000213bc1f28621032a37045a18f4b004e0cb44c28a4103e6008c57e4027800a030c02880750902172400084ef07ca2d0c7a5811d130e008a002c0c300a201d424084c104f2029405090dd000e2d0c00a825b000a0f9c0f78114800b06cc86e803701420a5c05b852f0b1e3d2c0288dc1014a030c03a82790902005412d8027020a172426080010c4206540038b4309de049c0f98125058e33f468b8047000a280c09841058c4206546228c410202163c297832d1885009e061807504f2437401b8027141d01d605b80511b823d2c52640278002014427780c307ca029486e8037168609e42408a1d12d627442e481f31412008e163800508c9000606180b70c4202840d9819521ba00dc011800700a237045a180151e9613bc22c808d1f7e042c080852f06ce048c12d80011452283c50d8a1913a2009c0f98a1f19fa2822000c25b0b1e0004621832d188100062c7812703e603240928f971e2e200c082800119023214565834500e900061968001069231fa093ca9b065a2a62092cc1f065a3072091c1b321ba00dc05b8f4b00a2370408581010a5e0d9c2c78621032a001c5a185c119fa046c08e811f065a2bf40f98a40823f276c0f989cc823b2bfc0f98a4282372c344ee832d1615042e061845909de3d2c0288dc1011a029405082971686042c00a4047990e28746418c451912011c56640c3814a028414b8051168600547a586630186340c085c5510215030e332865f0cc60294050805116863d2c6818297002a042c06182c708ca26e412d898a818726dc12d8988816f02940508051016e0cfc11c8d55002a0a74061411783de042a061c015009e051445b8833117211cc017853b109102de0508051059e09d2052c0a50aa602840288b43002a3d2c2778d03023d029616080a100a22d0c7a58015016e080405240b7852e3c1400a40a59542096c52440a1822e08e40618051168606cc05b80a1037e197c33280a518e601445a180c3036602dc05081bf0cbe19940528a9503f6306c0288b43036602dc06180a1037e197c33280a5136a26cc2a88464814b029416080a50576046c65082091819046e08d8021040225c41048976823708044b940a5823208040524119950e07d4558411781420c2c0288b430186043e5318ba504022e02050c0511686030c050410d822e2c72002cf4b00a2370408090dd006e001408681b281873d2c0288dc10202437401b80050366043406141018cc6014408082a1149a422a086c66300a211ec1b98605047214bc0e48fcc8187014433180b71e9608e486e820d0b9213bc6e0808d000e0054680810f059502de86e8037000e00140288dc1168606cc22e846108c60b0c0868663058e08342e382a1070616b41ea83bb023a08e40288dc102320c3c1a081b1016e107c0618155023637e208ec04f1ead046600a8051021f0c0c5a0410da1ba117423082fe821313e40ae410180a2198c80483e681ff074459c40f5809e05a2078c2c70041036e41e88830bbe2202069c991132e09644ca406b80d62e52066c0030086208a060c835002a424441b40bf935e005205dc0150cc60062057cbc3160609ac61d40ad87220d94573409b802a01447c989a504c2272204ac2171769024e4de89a704c2272a048c3730e8102362e590aa80e705e4165401980322f640398c8e81132fa465a826b165501ce1358b1a80db00543e5848480bf0434001805e80cf26444c0825f132901860f1801480ab308c1308c3a80a726444c981fd12d9010e033801505320b640298d890085014e00a829900ce04941e3404380aa000c021882d00a2014a02ac0150532019c76380550006049447a405580aa019c76380150532046416c813b00063c9417d84390d9e02ec83d809b11b61adc5a2405580ce3b1c00188ef00da019c00a82992072018479286cf087202ec02a906b20f501b600a829902320b6480a406180ce3b1c00a8299000640e436b8d99019a126202ac0671d8e000c46d404385ea08e200ac01500a2013c435401580da01cc028809300da014403988c700da01440398043124a11ac044892300c2249c00a8819011a048c2e880af12420ff46d2891d01fe3514381404380a201cc036808912460184493801510320154017846d0122010c09180af026a24843538cdf0e0e1c0c48e4093812a010a030c05100e601b400a881900c2010c0498923015a2b6c49240ad80a201cc03680931246018402180151032015423681230201024e030807300da014400a8819009e02b44928093048e059c1128b80815b) (ReplayFast.packedGroup 6 0x10c06a85bf023d010e00a8ea1015900ee01d8014807300241608015007200ee04f8058807300241608015007601f402182c9058e014401c82311d42295c088847b07fa023c185806f01e6066c1b8818c80df0774037408f80120402021c00905820b3c00a8043011e0c2c00d805900fa389c750408f801202aa021c0090582005401dc733061602b2004c019014e0144004812b061200ec0478e8d0085023e16780510b7604ec0228693064d010e053800906160c2404780ed0085023e01d80a7001201446e081bb0681010e19b810e8013014405382cf05820aec00a808f061e002402180b1168e16ec5258cfc8087010c19b408f814e0b0400a830d009200ee0288cc700750066053805100320334184808e819b029c00c809b058200540668635168e02c2066c0a700320144156832e813701441148d1f16d5006605382c105920b1c00a8051019a0064049809b02d6044418f8ad4819b019400a40a78576020411c8051014e0b240508e0880b70054027816500b5029e16080150cfa01441584081a1aa000a036c01500a226bc33f8b4c805700544dd89a504be2632001c00300560de4036402b8006014402781a3014e00ac14b882f105a1b5441b402b80a204440408003034600ac59040c180a20aba053c003009e029a040c0150332014400181a3009e20bc416883700561b52001c01500a2013c0b28003022204a4574400380060334413403f807e100411c403f809e0594221801500a20302001c443009e059400a80510006020401f80c181823e1c11c403f809e05940288285007e03f45c68f49002a2ea4062825d17022e540df8b5d0412410a040c00300a202040c2900f02590206027801500a202040e682af020502060278165002a0144157808080071004001804f01b621ea096c2af0c69048635d81ee8087014477d8d1f1c4d00960128042818b073c87440c187f60fdc7aa805a817304441fe81a8810b09dc673404982420124573825b1715012612e826915bd001600a8049000a079c410406d80a2068c0608826804b005401280c480870054027802500da010c0a588c3010a34fc128406d81722342012c015000604b40368024825303340cc412197060484570411980a24282089c0511a21029e0538826821b00544b782c10325021e071800e80f704bc03d8465010e056a085c3e120bd041e00a80a3138e269c16089f48207059403540d980a203f415c8fe30cf102e600a804f046e02e446a40d7891e00540278167133626441338996818b0a6414e88d0817334fc46740b1820e02c4100813514d500b60168b66816304c430f407191ce000c4a7403b949607ba014cae30052046401d8ab31d1a0aec51a820f155100a610f820103e630dc00a8001198200a401f82c1021500a610080511b82329410f8001198200540f98c37030e05fc27282c11972323412e8c9901fe06fc5168029181900ee571821f02322ac42ca854100a200540008dc1156a2aac26a831100e2065401d818709ca0b045578aa109ea05bc12e85c5154e1a1c25681d10bb61b7413889d48077005401f803a80e30054341803b8582080a00dc01b047100b603880b0803700ec0048129005a005418580bf01ae04a4004803b0616006c164801500a208c408880a308f603c2038c1fd03fe2a8c12c810280770024094802d04720c2c16088e90fe600540288d1101b10076004801504720c2c062823906160024094802d002a2f04474826714a10026094802d002a01440008dc104720c2c01d813300e2114405c801d001208041608106817300b40948239007604cc038830b00022d1c31a8112803b005400e82c1026a02e40864135826a09a412d8c46826b2c4412e8b04822700540228113198101c601d813300a23704094823906560c1c185802d0002005423d81410712101420e835d06be42345a38679095e160c0a1811315ba32fc65c403b84720c1c0288dc1005a0004094800b1a0a3be425784b1096613940ce8135027e011423d8141067a2b0c20e80e51d5e160c01d4045802a114402285dd0bb601c4479414188f6052209fcdc1028613fc6aa847b083a06c209ac0511df208e4016800109ca04a409d8503026a330209dcff919f2050a09ac00118ee07d461d4133805a04a40998119152904ce11c830b005a000400a82c1156a2a9c12e8aa0826304c454f825b154904c61348263152d04ae0e98dc2801300540f98201001104a611c8127861600c2092c465020a09ac4c64025802a013c4808905117a156c128400984ae30d40048b01211a12cc6e08c2b09b21a0c5a38c31024a009412e8cc5184104966e08c2b01fe0494506400984ae370461584d904d2098c6128c2101fe28340048125832a074c0df81cb18622fd460b834709ee19d411385128247271c4da81ff134d047e7fc84110285047632480f185760b04078411b827e30ea08bc1c302ed045677482ca821732341318b3080ef308c581826318750126027810a805f2fc461c81f7156500b61868238804b279c38c8c25154601dc00a822f005a0d8c6498025062213440178c97036606f4603804909ee05b40f68d0318f209341278684805f00b464984d1002a01442e8802f0d060024083402f868e0054188816d032a06f460384f70cea14542ed85d304e21b740f684ac800b045408b82cf0fee))) (q (ReplayFast.packedGroup 6 0x7e003801500a2003c77d8f890612014a009c00700a2013c0b48013003e3bec007401f802a01447c481e305720204158401380a2292c7504003803e004c0148003002a014401b802b0042037c11c81df020e04bc324807f219a11fc0f0810504ca2632015c01f002600ac06f80dd00a500ae00f80130052000c01982390056198c06b4033803e00a40018033002900de00f80130052000c00380151386309c5f181f903e2326462a80df005600ce13e8b4c8057014411c866103c1007e0098003000e01441178efb003e01440ea8007006e00cc01581f5186500ce02880131df608bc5a18029000600540198f04806f005400980511df608bc5a1803f04ba00a4646803384720b14704402b802a004c0288efb045e2d0c01f826904ba3be425884af0052001c00581f50b3e2c0c6118239058a0214852817b0285004e01480030026001c0288a87154e00ac117803703aa2a541028a7703823ffc31a82a48057004c0018aa7002a014453a826504b2292455080fd16a900a60018013000e01440058015005625fc553802914ea01a41338259156a2af433182c31ebe02a404e8030805300a4015c051006600ac5a1822f1df6011c01f80551e26292c19382cf0089015601580511df6001c06e800e807f001c61d8cc103ea31da015c02b000e00f60108039861a003a015c003005600b600a8b4d022619f2015c37700060144005801509ce08d433180310aba00b401c80a3007a00ac0f08ea108c6409404e8b58805703748004003805600fc0018309009b0c2c0294021800e29440108a5c80070054015804d000600fc02a80dd03c5014e0038b6f00a62d2202ac2b90056013406e80df019e01440408ac917020adc0e3906e809b001c02880f5009a0ae404082b703ae071c0cf8b8080a707c45c0404d805603d401f800300c100fe028902a805700ac01f4035800e0582015c00700a20c2407f81608007000c02882b100a20a5c003830b01fe2dbc7fa8074800701440158003055a02e2001c02b00ae00d4028804d007e1cbc52b8111000603e422186170c6610bc1a7806e807f0144157800703ae07440b0402b8d9200ac15680510222000c04082f1007d00ae3648035000e014400580c106120c0c0b081cd0e5e00ac85081110352005c136873700e50136246800280570fec08840138056022c0038161026e004a021c007023500e60288f5f007619fa016c01500a201b44d7803b1ebd004e01580070116056c13e808b0056001c0b08039048607140ad80130b5e00bc026802d03ee0252009c02b000e022c0ad8161009a00e4009827d005a07dc07a8b488027022c015800702c200e40ad801303ae010a009c243059e004a026c0390056022c003816102b6076c2da82490486010e1678030807300ac045800702c203a4031402d800e2f0c00a805100aa30ec05780fd04ce309c07090ef016603ea015c08b005308bc01b802780a23cec00d4021800e29445348a8c8037001c0148c7302a62a5200cc077040607cc0f4400d836e032c064814c801300544e5810504d6263a003c007001209f40534009800e003400a80510612028400482c1059e1ccc00c80308013001c0288a4b1a01001e00680150582001c053800900c9001e00d82c9058e0aec028855100424374277800719fa07bc67184c10006180c303866514060522010c55100360b2416382bb05820034028800b002a008433280811406009c78684b10972130479c810b009a36bc67580e701c60fec03340278576006c01080810cca154416482c7058201440c58b3b1e7207bc5ac8015202200ac03d40218472006e167800d061a0c24160801500d601445a180a521ba11ec003812080330b040068309061a08f40d9801903de00540288a4b00f1006602882cf09620f9435d800d047a06cc186830905920b0400a80d300f20fe4078400d8036003413e801b000200640b5401b801a029a00cc00d014e006400680510576020479c8f0c80330f8400d80210bf217ac33280191b5e106408e401980fa006404c4021801a08e200dc021004e0b0400d800100c1009e1f080010cc61994091811c80430f8400082c9001a08e416083f90cc60aec16381230041006683a80271db900360068fb5059e00b400c80150582010c02980010072011459a8ffb04b6323a029c019005a0b0405f4043801a00c41608051002a04244d7403b80a2002c01d402d803200342a4805100160b3c018802d0ac6044401dc24b0886045a016c00d007601442808151005900ee00680510a02006430281008033014400c8111001a014400c85010616014c016c00d08f60f841648549156d006600c8341005a00e6006805100021a4c79d4019858200340288139003100b6160801986160182006c00d0072000404f80390002003401d80510016005416782c105760b1c086802d061e044400d83e104960fe422185f303860132006c2bb00760064167807d009e0034187801b0086123c0b180e51ca9010e01d82cf001a0c3c00d82c700861384000805100160274088806c80870b240278e270b76170c0b18e8d06d20dd4247853702ad0036000807d05920144005830b00863a840888a570aa225ec00640438582018201dc039016e05ac01c8051059e4024786403985820054004803901063a3401d804301a20c2c75087328087) (q (ReplayFast.packedGroup 4 0x411c8005000e01446e0800d0022198c1c280eb001d00460028001002208e423f8051027a072c6e08649018a19a42b3855f0a022d8c00b82b90025004605e8010802f005402781650091004e0008051000a002c0638011004900360028001047201446e08b9f0c92000c003800b003602d47d380c3004e159c2af8501001a0b0c15c8091018e03bc0088fb6801b001c00c801480030b3c00280510002003477d80230026158c2ae8017009a0144014803b0221005e009800d0ac60004002802300a23bec04b800700a60c1c1858029005a344485081148027000400680050046014477d812700a50036003803d000a00040038051168608a411d815f003a003a000c007000200e400d4001800a001c028802302c2009c0008dc10a0204e4349801f08a200c40db8147021207cc0228ab4800b000c00380510016004c00b802b061a0c1c18582cf02c2009c00d80010062370428084eb0aa6063c3498451001a0012015c0f5002d007e3498340802f004c00380630026005c0038051047243840078dc12196090c3318501039618d45b1805d21ca01c200bc00700a20b3c870800f00c60c2409c823d0061004e0288013002e1cbc00f80510026005c397830d06160b3c0148b431df60cf404d8045007d00a600a805100422d344d7837f0119) (ReplayFast.packedGroup 3 0x82390c920054028847f0006001c77d836f0cc6001405d82c30012345409289c8800b000c00380010472198c0288efb000a025c32480150462044c08c80931a29001e0028003000208e4324800700a238245a180870041000e0288005000208e4001800b000e00340ad8565001d002e23f864900162e7c020891501ed003e0008239000e056c33180350c92001400780bd01b2016a007c001000e050c2c4804b005d000e00680010472001c0ad8663008615942af8567032200d423f8649000601440058015009e2d2c05d82c305720494063835d06ce0dac0a1808900be0d540ec80c0801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22489 : (runProg 6 (evenMask 217) (s22489,get4 s22489 0) p22489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  intro h12 h16 h22 h23 h27 h64 h76 h78 h87 h93 h94 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u30 := (R u94 Z1519 94)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22489 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4744 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1111 22),(R (R Z6792 u64 64) u128 128),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2204,Z7510,Z2204,Z2204⟩,Z2993⟩,⟨⟨(R u65 Z231 65),(R (R Z5019 u12 12) u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u94 Z1346 94),Z6964,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7713,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3317⟩,⟨⟨Z465,Z5272,Z465,Z465⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z7223,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2616 113),Z3719⟩,⟨⟨(R Z931 u86 86),(R Z6172 u16 16),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u102 Z1990 102),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2830,(R (R Z4096 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4903,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 (R u22 Z1202 22) 23),Z6844,(R u23 (R u22 Z1202 22) 23),(R u23 (R u22 Z1202 22) 23)⟩,⟨(R u107 Z2232 107),Z7584,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3052⟩,⟨⟨Z309,(R (R Z5043 u12 12) u76 76),Z309,Z309⟩,⟨(R u27 Z1420 27),(R (R Z6991 u64 64) u128 128),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨Z2483,(R (R Z7814 u64 64) u128 128),Z2483,Z2483⟩,Z3417⟩,⟨⟨Z618,Z5611,Z618,Z618⟩,⟨(R u102 Z1768 102),(R (R Z7256 u64 64) u128 128),(R u102 Z1768 102),(R u102 Z1768 102)⟩,Z2663,Z3823⟩,⟨⟨Z995,Z6304,Z995,Z995⟩,⟨Z2049,(R Z7390 u16 16),Z2049,Z2049⟩,Z2856,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4930 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1247,Z6910,Z1247,Z1247⟩,⟨(R u107 Z2270 107),Z7636,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z354,(R Z5068 u78 78),Z354,Z354⟩,⟨(R u94 (R u93 Z1497 93) 94),(R Z7055 u16 16),(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,⟨(R u113 Z2515 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3553⟩,⟨⟨(R Z748 u16 16),Z5756,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1843,(R Z7299 u16 16),Z1843,Z1843⟩,(R u49 Z2682 49),Z3868⟩,⟨⟨Z1018,Z6556,Z1018,Z1018⟩,⟨Z2081,Z7421,Z2081,Z2081⟩,(R Z2891 u128 128),Z4306⟩⟩,⟨⟨⟨Z174,(R (R Z4951 u12 12) u76 76),Z174,Z174⟩,⟨Z1316,(R Z6930 u16 16),Z1316,Z1316⟩,⟨(R u109 Z2326 109),Z7673,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u94 Z3193 94)⟩,⟨⟨Z392,(R Z5175 u78 78),Z392,Z392⟩,⟨Z1582,(R Z7178 u16 16),Z1582,Z1582⟩,(R u113 Z2550 113),Z3635⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5857,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R Z7321 u16 16),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,Z2771,(R Z3980 u78 78)⟩,⟨⟨Z1037,(R (R Z6763 u64 64) u128 128),Z1037,Z1037⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7451,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2970,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4748 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1153 23),Z6807,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u43 Z2213 43),(R (R Z7530 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2997⟩,⟨⟨Z244,(R (R Z5024 u12 12) u76 76),Z244,Z244⟩,⟨(R u94 Z1352 94),Z6971,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7727,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3328⟩,⟨⟨Z495,Z5276,Z495,Z495⟩,⟨(R u94 Z1662 94),Z7230,(R u94 Z1662 94),(R u94 Z1662 94)⟩,Z2646,Z3760⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z6218,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u102 Z1994 102),(R Z7349 u16 16),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R Z2837 u87 87),(R (R Z4104 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1206 23),(R (R Z6873 u64 64) u128 128),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u107 Z2238 107),(R (R Z7611 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z330,(R (R Z5047 u12 12) u76 76),Z330,Z330⟩,⟨Z1450,(R (R Z7015 u64 64) u128 128),Z1450,Z1450⟩,⟨(R u49 Z2490 49),Z7833,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩,⟨⟨(R u109 Z659 109),Z5619,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u102 Z1775 102),Z7281,(R u102 Z1775 102),(R u102 Z1775 102)⟩,Z2669,Z3830⟩,⟨⟨Z1000,Z6436,Z1000,Z1000⟩,⟨Z2057,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2057,Z2057⟩,(R Z2866 u64 64),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4934 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1253 u86 86),(R (R Z6916 u64 64) u128 128),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u107 Z2276 107),(R (R Z7642 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z365,(R Z5124 u78 78),Z365,Z365⟩,⟨(R u94 (R u93 Z1501 93) 94),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,(R u113 Z2519 113),Z3575⟩,⟨⟨Z756,Z5770,Z756,Z756⟩,⟨Z1856,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1856,Z1856⟩,(R u113 Z2714 113),Z3876⟩,⟨⟨Z1025,(R (R Z6710 u64 64) u128 128),Z1025,Z1025⟩,⟨Z2085,Z7426,Z2085,Z2085⟩,(R u113 Z2924 113),Z4460⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4985 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1323,Z6934,Z1323,Z1323⟩,⟨(R u45 Z2330 45),Z7678,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z396,(R Z5183 u78 78),Z396,Z396⟩,⟨(R u23 Z1592 23),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2554 113),Z3654⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5964,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u102 Z1973 102),(R Z7327 u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z2782 u86 86),Z4048⟩,⟨⟨Z1042,(R Z6767 u16 16),Z1042,Z1042⟩,⟨Z2155,(R (R Z7478 u64 64) u128 128),Z2155,Z2155⟩,Z2976,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4758 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1158 23),Z6819,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u43 Z2223 43),Z7568,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R u22 Z261 22),(R (R Z5028 u12 12) u76 76),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u27 Z1365 27),Z6978,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2435,(R (R Z7747 u64 64) u128 128),Z2435,Z2435⟩,Z3357⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z5309,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7236,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2650,Z3764⟩,⟨⟨(R Z986 u91 91),(R Z6236 u16 16),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2020,(R Z7357 u16 16),Z2020,Z2020⟩,Z2841,(R (R Z4114 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1215 22),(R (R Z6883 u64 64) u128 128),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2242,Z7623,Z2242,Z2242⟩,Z3080⟩,⟨⟨Z344,(R (R Z5051 u12 12) u76 76),Z344,Z344⟩,⟨(R (R Z1462 u76 76) u91 91),(R (R Z7033 u64 64) u128 128),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u113 Z2507 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3460⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5639,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R (R Z7289 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2673,Z3854⟩,⟨⟨Z1004,Z6456,Z1004,Z1004⟩,⟨Z2067,Z7406,Z2067,Z2067⟩,Z2873,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4942 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1279 u29 29),(R Z6920 u16 16),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u45 Z2306 45),Z7648,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z381,(R Z5154 u78 78),Z381,Z381⟩,⟨(R u94 (R u93 Z1552 93) 94),(R (R Z7136 u64 64) u128 128),(R u94 (R u93 Z1552 93) 94),(R u94 (R u93 Z1552 93) 94)⟩,(R u49 Z2525 49),Z3615⟩,⟨⟨Z773,Z5779,Z773,Z773⟩,⟨Z1884,(R Z7310 u16 16),Z1884,Z1884⟩,(R u113 Z2726 113),Z3880⟩,⟨⟨Z1029,Z6720,Z1029,Z1029⟩,⟨(R u102 Z2089 102),(R (R Z7433 u64 64) u128 128),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2946,Z4572⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z4989 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u94 Z1334 94),Z6942,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u45 Z2336 45),Z7683,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z403,(R Z5189 u78 78),Z403,Z403⟩,⟨(R u93 Z1614 93),Z7192,(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2558 113),Z3686⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6046,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1982 102),(R Z7332 u16 16),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u23 Z2797 23),(R (R Z4056 u12 12) u76 76)⟩,⟨⟨(R u22 Z1096 22),(R Z6774 u16 16),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2180,(R (R Z7487 u64 64) u128 128),Z2180,Z2180⟩,Z2984,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1162 23),Z6832,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2227 107),Z7576,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z5039 u12 12) u76 76),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u27 Z1414 27),Z6985,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7765 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3392⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5348,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1731,Z7246,Z1731,Z1731⟩,Z2654,Z3774⟩,⟨⟨Z991,(R Z6280 u16 16),Z991,Z991⟩,⟨Z2044,(R Z7379 u16 16),Z2044,Z2044⟩,Z2847,(R (R Z4119 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4921 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1221,Z6904,Z1221,Z1221⟩,⟨(R u43 Z2247 43),(R (R Z7631 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3102⟩,⟨⟨(R Z350 u87 87),(R (R Z5055 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 (R u93 Z1493 93) 94),Z7045,(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,⟨(R u113 Z2511 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3465⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5646,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),(R Z7294 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2677,Z3861⟩,⟨⟨Z1008,Z6520,Z1008,Z1008⟩,⟨(R u102 Z2077 102),Z7412,(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R Z2887 u128 128),Z4236⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4947 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1309,(R Z6925 u16 16),Z1309,Z1309⟩,⟨(R u109 Z2315 109),Z7665,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z387,(R Z5160 u78 78),Z387,Z387⟩,⟨(R u27 Z1578 27),(R Z7174 u16 16),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u49 Z2530 49),Z3619⟩,⟨⟨Z811,Z5852,Z811,Z811⟩,⟨Z1889,(R Z7316 u16 16),Z1889,Z1889⟩,(R u22 Z2749 22),Z3884⟩,⟨⟨Z1033,(R Z6748 u16 16),Z1033,Z1033⟩,⟨Z2093,(R (R Z7443 u64 64) u128 128),Z2093,Z2093⟩,Z2959,Z4588⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5015 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,Z6959,Z1342,Z1342⟩,⟨(R u109 Z2358 109),Z7693,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z434 65),Z5242,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1647 u30 30) u64 64),Z7213,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2602 113),Z3710⟩,⟨⟨Z883,Z6072,Z883,Z883⟩,⟨(R u102 Z1986 102),(R Z7337 u16 16),(R u102 Z1986 102),(R u102 Z1986 102)⟩,Z2818,(R (R Z4082 u12 12) u76 76)⟩,⟨⟨(R u22 Z1102 22),Z6779,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2200,Z7502,Z2200,Z2200⟩,Z2989,(R (R Z4734 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4745 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1114 22),Z6794,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2205,(R (R Z7511 u64 64) u128 128),Z2205,Z2205⟩,Z2994⟩,⟨⟨(R u65 Z232 65),(R (R Z5020 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1348,Z6967,Z1348,Z1348⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7714,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3324⟩,⟨⟨Z476,Z5273,Z476,Z476⟩,⟨(R u94 Z1652 94),(R (R Z7226 u64 64) u128 128),(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u113 Z2617 113),Z3756⟩,⟨⟨(R Z932 u86 86),Z6186,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u102 Z1991 102),(R Z7343 u16 16),(R u102 Z1991 102),(R u102 Z1991 102)⟩,Z2834,(R (R Z4098 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4904 u12 12) u76 76) u78 78),Z35,Z35⟩,⟨(R u23 (R u22 Z1203 22) 23),(R (R Z6847 u64 64) u128 128),(R u23 (R u22 Z1203 22) 23),(R u23 (R u22 Z1203 22) 23)⟩,⟨(R u107 Z2233 107),(R (R Z7587 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3067⟩,⟨⟨(R u23 Z310 23),(R (R Z5044 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1426,Z6997,Z1426,Z1426⟩,⟨(R Z2484 u128 128),(R (R Z7816 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3420⟩,⟨⟨(R u45 Z622 45),Z5614,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u102 Z1769 102),Z7270,(R u102 Z1769 102),(R u102 Z1769 102)⟩,Z2664,Z3826⟩,⟨⟨Z996,Z6336,Z996,Z996⟩,⟨Z2054,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2054,Z2054⟩,Z2859,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4931 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1248 u86 86) u87 87),Z6912,(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨(R u107 Z2271 107),Z7638,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u45 Z3111 45)⟩,⟨⟨Z356,(R Z5070 u78 78),Z356,Z356⟩,⟨(R u94 (R u93 Z1498 93) 94),(R Z7056 u16 16),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,⟨(R u113 Z2516 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3569⟩,⟨⟨(R Z749 u16 16),Z5757,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1849,(R Z7300 u16 16),Z1849,Z1849⟩,(R u113 Z2708 113),Z3873⟩,⟨⟨Z1019,(R (R Z6568 u64 64) u128 128),Z1019,Z1019⟩,⟨Z2082,(R (R Z7422 u64 64) u128 128),Z2082,Z2082⟩,(R Z2892 u128 128),Z4310⟩⟩,⟨⟨⟨Z179,(R (R Z4981 u12 12) u76 76),Z179,Z179⟩,⟨Z1317,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1317,Z1317⟩,⟨(R u109 Z2327 109),Z7674,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u94 Z3202 94)⟩,⟨⟨Z393,(R Z5176 u78 78),Z393,Z393⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z7183 u16 16),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u113 Z2551 113),Z3637⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z5858,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u109 Z1930 109),(R Z7322 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u102 Z2772 102),Z4012⟩,⟨⟨Z1038,(R Z6764 u16 16),Z1038,Z1038⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7452 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2972,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4749 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1154 23),Z6808,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u43 Z2214 43),(R (R Z7545 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2998⟩,⟨⟨Z247,(R (R Z5025 u12 12) u76 76),Z247,Z247⟩,⟨Z1353,Z6972,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7728,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3337⟩,⟨⟨Z505,Z5284,Z505,Z505⟩,⟨(R u94 Z1663 94),Z7231,(R u94 Z1663 94),(R u94 Z1663 94)⟩,Z2647,Z3761⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z6220,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u102 Z1995 102),(R Z7351 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R Z2838 u87 87),(R (R Z4108 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1209 23),(R (R Z6877 u64 64) u128 128),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u107 Z2239 107),Z7614,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3076⟩,⟨⟨Z331,(R (R Z5048 u12 12) u76 76),Z331,Z331⟩,⟨Z1454,(R (R Z7021 u64 64) u128 128),Z1454,Z1454⟩,⟨(R u49 Z2496 49),Z7834,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5621,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u102 Z1776 102),(R (R Z7282 u64 64) u128 128),(R u102 Z1776 102),(R u102 Z1776 102)⟩,Z2670,Z3831⟩,⟨⟨Z1001,(R (R Z6446 u64 64) u128 128),Z1001,Z1001⟩,⟨Z2058,Z7398,Z2058,Z2058⟩,Z2867,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4935 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R Z6917 u16 16),Z1254,Z1254⟩,⟨(R u45 Z2299 45),Z7644,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z369,(R Z5125 u78 78),Z369,Z369⟩,⟨(R u93 Z1518 93),Z7123,(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2520 113),Z3578⟩,⟨⟨Z758,Z5772,Z758,Z758⟩,⟨Z1858,(R Z7307 u16 16),Z1858,Z1858⟩,(R u113 Z2718 113),Z3877⟩,⟨⟨Z1026,(R (R Z6712 u64 64) u128 128),Z1026,Z1026⟩,⟨(R u102 Z2086 102),Z7429,(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R u113 Z2928 113),Z4464⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4986 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1327,Z6935,Z1327,Z1327⟩,⟨(R u45 Z2332 45),Z7679,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3211⟩,⟨⟨Z399,(R Z5184 u78 78),Z399,Z399⟩,⟨(R u93 Z1601 93),Z7189,(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u113 Z2555 113),Z3680⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5988,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1975 102),(R Z7328 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,Z2787,(R (R (R Z4050 u12 12) u76 76) u78 78)⟩,⟨⟨(R u23 (R u22 Z1045 22) 23),(R Z6768 u16 16),(R u23 (R u22 Z1045 22) 23),(R u23 (R u22 Z1045 22) 23)⟩,⟨Z2175,(R (R Z7482 u64 64) u128 128),Z2175,Z2175⟩,Z2978,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4763 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1159 23),Z6821,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u43 Z2224 43),Z7570,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z269 u38 38),(R (R Z5036 u12 12) u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u27 Z1371 27),Z6980,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2456 u64 64),Z7750,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3359⟩,⟨⟨(R Z509 u76 76),Z5312,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7237 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2651,Z3765⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z6248 u16 16),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z2021,(R Z7360 u16 16),Z2021,Z2021⟩,Z2843,(R (R Z4116 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1216 22),(R Z6885 u16 16),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2243 43),(R (R Z7626 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z347 u87 87),(R (R Z5052 u12 12) u76 76),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R Z7035 u64 64) u128 128),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u113 Z2508 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5640,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1815 107),(R (R Z7291 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2674,Z3858⟩,⟨⟨Z1005,(R (R Z6490 u64 64) u128 128),Z1005,Z1005⟩,⟨Z2068,Z7409,Z2068,Z2068⟩,Z2878,Z4190⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4943 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R Z6921 u16 16),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2309 45),Z7650,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z382,(R Z5155 u78 78),Z382,Z382⟩,⟨(R u94 (R (R Z1571 u78 78) u86 86) 94),Z7149,(R u94 (R (R Z1571 u78 78) u86 86) 94),(R u94 (R (R Z1571 u78 78) u86 86) 94)⟩,(R u49 Z2526 49),Z3616⟩,⟨⟨Z774,Z5781,Z774,Z774⟩,⟨Z1885,(R Z7312 u16 16),Z1885,Z1885⟩,Z2734,Z3881⟩,⟨⟨Z1030,Z6721,Z1030,Z1030⟩,⟨(R u102 Z2090 102),Z7434,(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2950,Z4576⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z4990 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1336,Z6944,Z1336,Z1336⟩,⟨(R u45 Z2339 45),(R (R Z7684 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z404,(R Z5190 u78 78),Z404,Z404⟩,⟨(R (R Z1623 u87 87) u91 91),Z7198,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,Z2575,Z3688⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6048,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1983 102),(R Z7333 u16 16),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R u23 Z2807 23),(R (R Z4060 u12 12) u76 76)⟩,⟨⟨(R u22 Z1098 22),(R Z6775 u16 16),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2195,(R (R Z7488 u64 64) u128 128),Z2195,Z2195⟩,Z2986,Z4724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1163 23),Z6834,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u107 Z2228 107),(R (R Z7577 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z300,(R (R Z5040 u12 12) u76 76),Z300,Z300⟩,⟨(R u27 Z1415 27),Z6987,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7768 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3393⟩,⟨⟨(R u107 Z551 107),Z5349,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1754 u38 38),(R (R Z7247 u64 64) u128 128),(R Z1754 u38 38),(R Z1754 u38 38)⟩,Z2659,Z3793⟩,⟨⟨Z992,(R Z6288 u16 16),Z992,Z992⟩,⟨Z2046,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2046,Z2046⟩,Z2850,(R (R Z4120 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4924 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1244,Z6905,Z1244,Z1244⟩,⟨(R u43 Z2248 43),(R (R Z7632 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3103 u128 128)⟩,⟨⟨(R Z351 u87 87),(R (R Z5056 u12 12) u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u94 (R u93 Z1494 93) 94),(R (R Z7052 u64 64) u128 128),(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,⟨(R u113 Z2512 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3467⟩,⟨⟨Z724,Z5647,Z724,Z724⟩,⟨(R u107 Z1828 107),(R Z7295 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2678,Z3863⟩,⟨⟨Z1009,(R (R Z6530 u64 64) u128 128),Z1009,Z1009⟩,⟨(R u102 Z2078 102),Z7413,(R u102 Z2078 102),(R u102 Z2078 102)⟩,(R Z2888 u128 128),Z4262⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4948 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1310,(R Z6927 u16 16),Z1310,Z1310⟩,⟨(R u109 Z2316 109),(R (R Z7666 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z388,(R Z5162 u78 78),Z388,Z388⟩,⟨(R u27 Z1579 27),(R Z7175 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u49 Z2531 49),Z3620⟩,⟨⟨Z812,Z5854,Z812,Z812⟩,⟨Z1890,(R Z7318 u16 16),Z1890,Z1890⟩,Z2762,Z3885⟩,⟨⟨Z1034,Z6751,Z1034,Z1034⟩,⟨Z2094,Z7445,Z2094,Z2094⟩,Z2962,Z4600⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5016 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1343,Z6960,Z1343,Z1343⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7695,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z437 65),Z5243,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z7215,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2605 113),Z3713⟩,⟨⟨(R u22 Z894 22),Z6088,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u102 Z1987 102),(R Z7338 u16 16),(R u102 Z1987 102),(R u102 Z1987 102)⟩,Z2819,(R (R Z4084 u12 12) u76 76)⟩,⟨⟨(R u22 Z1105 22),Z6781,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2201,Z7504,Z2201,Z2201⟩,Z2990,(R (R Z4738 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4746 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1149 23),Z6796,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2206,Z7526,Z2206,Z2206⟩,Z2995⟩,⟨⟨(R u65 Z233 65),(R (R Z5022 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1350 94),Z6969,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7718,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3325⟩,⟨⟨Z478,Z5274,Z478,Z478⟩,⟨(R u94 Z1653 94),Z7227,(R u94 Z1653 94),(R u94 Z1653 94)⟩,Z2628,Z3758⟩,⟨⟨Z933,Z6208,Z933,Z933⟩,⟨(R u102 Z1992 102),(R Z7347 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R Z2835 u87 87),(R (R Z4100 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u22 Z1204 22) 23),(R (R Z6862 u64 64) u128 128),(R u23 (R u22 Z1204 22) 23),(R u23 (R u22 Z1204 22) 23)⟩,⟨(R u107 Z2234 107),Z7593,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u23 Z320 23),(R (R Z5045 u12 12) u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1428,Z6999,Z1428,Z1428⟩,⟨(R Z2485 u128 128),(R (R Z7829 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3451⟩,⟨⟨(R u45 Z625 45),Z5615,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u102 Z1770 102),(R (R Z7271 u64 64) u128 128),(R u102 Z1770 102),(R u102 Z1770 102)⟩,Z2665,Z3827⟩,⟨⟨Z998,(R (R Z6346 u64 64) u128 128),Z998,Z998⟩,⟨Z2055,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2055,Z2055⟩,(R Z2864 u64 64),(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4932 u12 12) u76 76),Z88,Z88⟩,⟨(R (R Z1249 u86 86) u87 87),Z6913,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u107 Z2273 107),Z7639,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u109 Z3134 109)⟩,⟨⟨Z357,(R Z5072 u78 78),Z357,Z357⟩,⟨(R u94 (R u93 Z1499 93) 94),(R Z7058 u16 16),(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,(R u113 Z2517 113),Z3570⟩,⟨⟨Z750,Z5759,Z750,Z750⟩,⟨Z1850,(R Z7303 u16 16),Z1850,Z1850⟩,(R u113 Z2712 113),Z3874⟩,⟨⟨Z1021,(R (R Z6650 u64 64) u128 128),Z1021,Z1021⟩,⟨Z2083,Z7423,Z2083,Z2083⟩,(R u49 Z2902 49),Z4448⟩⟩,⟨⟨⟨Z180,(R (R Z4982 u12 12) u76 76),Z180,Z180⟩,⟨Z1321,Z6932,Z1321,Z1321⟩,⟨(R u109 Z2328 109),Z7675,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u94 Z3203 94)⟩,⟨⟨Z394,(R Z5177 u78 78),Z394,Z394⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z7184 u16 16),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u113 Z2552 113),Z3639⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5866,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u109 Z1931 109),(R Z7324 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u102 Z2774 102),Z4016⟩,⟨⟨Z1040,(R Z6765 u16 16),Z1040,Z1040⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7467 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2973,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4750 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1155 23),Z6814,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u43 Z2221 43),(R (R Z7563 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2999⟩,⟨⟨Z249,(R (R Z5026 u12 12) u76 76),Z249,Z249⟩,⟨Z1357,Z6974,Z1357,Z1357⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7729 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3351⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5298,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u94 Z1665 94),Z7233,(R u94 Z1665 94),(R u94 Z1665 94)⟩,Z2648,Z3762⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z6230 u64 64) u128 128),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2017,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2017,Z2017⟩,(R Z2839 u87 87),(R (R Z4110 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1210 23),(R (R Z6880 u64 64) u128 128),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R u107 Z2240 107),(R (R Z7617 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3077 u64 64)⟩,⟨⟨Z333,(R (R Z5049 u12 12) u76 76),Z333,Z333⟩,⟨Z1457,(R (R Z7026 u64 64) u128 128),Z1457,Z1457⟩,⟨(R u49 Z2505 49),(R (R Z7836 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5622,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1781,Z7283,Z1781,Z1781⟩,Z2671,Z3847⟩,⟨⟨Z1002,(R (R Z6448 u64 64) u128 128),Z1002,Z1002⟩,⟨Z2059,Z7399,Z2059,Z2059⟩,Z2869,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4936 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1257 27),(R Z6918 u16 16),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u45 Z2300 45),Z7645,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z377 u16 16),(R Z5151 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u94 (R u93 Z1546 93) 94),Z7124,(R u94 (R u93 Z1546 93) 94),(R u94 (R u93 Z1546 93) 94)⟩,(R u113 Z2521 113),Z3613⟩,⟨⟨Z761,Z5773,Z761,Z761⟩,⟨Z1862,(R Z7308 u16 16),Z1862,Z1862⟩,(R u113 Z2719 113),Z3878⟩,⟨⟨Z1027,Z6714,Z1027,Z1027⟩,⟨(R u102 Z2087 102),Z7430,(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R u113 Z2934 113),Z4468⟩⟩,⟨⟨⟨Z190,(R (R Z4987 u12 12) u76 76),Z190,Z190⟩,⟨(R Z1330 u30 30),Z6936,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2333 45),(R (R Z7681 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z400,(R Z5186 u78 78),Z400,Z400⟩,⟨(R u93 Z1602 93),Z7190,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2556 113),Z3683⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6040 u16 16),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1976 102),(R Z7330 u16 16),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2795,(R (R (R Z4052 u12 12) u76 76) u78 78)⟩,⟨⟨(R u23 (R u22 Z1046 22) 23),(R Z6769 u16 16),(R u23 (R u22 Z1046 22) 23),(R u23 (R u22 Z1046 22) 23)⟩,⟨Z2176,Z7484,Z2176,Z2176⟩,Z2979,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1160 23),Z6824,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2225 43),Z7571,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u102 Z277 102),(R (R Z5037 u12 12) u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u27 Z1385 27),(R (R Z6981 u64 64) u128 128),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R Z2457 u16 16),(R (R Z7762 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3373⟩,⟨⟨(R Z510 u78 78),Z5343,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7238,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2652,Z3767⟩,⟨⟨Z989,(R Z6252 u16 16),Z989,Z989⟩,⟨Z2022,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2022,Z2022⟩,Z2844,(R (R Z4117 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1217 22),(R (R Z6900 u64 64) u128 128),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2244 43),Z7628,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3100 u128 128)⟩,⟨⟨Z348,(R (R Z5053 u12 12) u76 76),Z348,Z348⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R Z7036 u64 64) u128 128),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u113 Z2509 113),(R (R Z7842 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5644,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R (R Z7292 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2675,Z3859⟩,⟨⟨Z1006,(R (R Z6492 u64 64) u128 128),Z1006,Z1006⟩,⟨Z2069,(R (R Z7410 u64 64) u128 128),Z2069,Z2069⟩,Z2879,Z4216⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4945 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1304 u91 91),(R Z6922 u16 16),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2310 45),(R (R Z7651 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3158⟩,⟨⟨Z383,(R Z5156 u78 78),Z383,Z383⟩,⟨Z1572,(R (R Z7171 u64 64) u128 128),Z1572,Z1572⟩,(R u49 Z2527 49),Z3617⟩,⟨⟨Z775,Z5784,Z775,Z775⟩,⟨Z1886,(R Z7314 u16 16),Z1886,Z1886⟩,Z2736,Z3882⟩,⟨⟨Z1031,(R (R Z6730 u64 64) u128 128),Z1031,Z1031⟩,⟨(R u102 Z2091 102),Z7440,(R u102 Z2091 102),(R u102 Z2091 102)⟩,Z2953,Z4580⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5012 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u94 Z1338 94),(R (R Z6945 u64 64) u128 128),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u109 Z2356 109),(R (R Z7686 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3237⟩,⟨⟨Z405,(R Z5191 u78 78),Z405,Z405⟩,⟨Z1625,Z7200,Z1625,Z1625⟩,(R u49 Z2576 49),Z3707⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6052,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1984 102),(R Z7335 u16 16),(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2815,(R (R Z4070 u12 12) u76 76)⟩,⟨⟨(R u22 Z1099 22),(R Z6777 u16 16),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2197,Z7497,Z2197,Z2197⟩,Z2987,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1167 23),Z6835,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u107 Z2229 107),Z7581,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z307,(R (R Z5041 u12 12) u76 76),Z307,Z307⟩,⟨(R u27 Z1417 27),Z6988,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨Z2479,Z7805,Z2479,Z2479⟩,Z3395⟩,⟨⟨(R u107 Z556 107),Z5608,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1755,Z7253,Z1755,Z1755⟩,Z2661,Z3794⟩,⟨⟨Z993,(R (R (R Z6292 u16 16) u64 64) u128 128),Z993,Z993⟩,⟨Z2047,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2047,Z2047⟩,Z2852,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4927 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1245,Z6906,Z1245,Z1245⟩,⟨(R u43 Z2250 43),Z7633,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3104 u128 128)⟩,⟨⟨(R Z352 u87 87),(R Z5063 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 (R u93 Z1495 93) 94),(R Z7053 u16 16),(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,⟨(R u113 Z2513 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3488⟩,⟨⟨(R Z746 u16 16),Z5648,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,(R Z7296 u16 16),Z1833,Z1833⟩,Z2679,Z3864⟩,⟨⟨Z1016,(R (R Z6532 u64 64) u128 128),Z1016,Z1016⟩,⟨(R u102 Z2079 102),Z7415,(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2889,Z4294⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4949 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1311,(R Z6928 u16 16),Z1311,Z1311⟩,⟨(R u109 Z2317 109),Z7669,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z390,(R Z5164 u78 78),Z390,Z390⟩,⟨(R u23 Z1580 23),(R Z7176 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2532 49),Z3632⟩,⟨⟨Z813,Z5855,Z813,Z813⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u102 Z2763 102),Z3886⟩,⟨⟨Z1035,Z6752,Z1035,Z1035⟩,⟨Z2095,Z7448,Z2095,Z2095⟩,Z2965,Z4616⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5017 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 Z1344 94),Z6961,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u109 Z2361 109),(R (R Z7696 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u65 Z440 65),Z5246,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z7220,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2613 113),Z3715⟩,⟨⟨Z907,(R (R Z6098 u64 64) u128 128),Z907,Z907⟩,⟨(R u102 Z1988 102),(R Z7339 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2821,(R (R Z4086 u12 12) u76 76)⟩,⟨⟨(R u22 Z1107 22),Z6783,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2202,Z7506,Z2202,Z2202⟩,Z2991,(R (R Z4741 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4747 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1150 23),Z6801,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u43 Z2212 43),Z7527,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2996⟩,⟨⟨(R u65 Z239 65),(R (R Z5023 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1351 94),(R (R Z6970 u64 64) u128 128),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7723,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3327⟩,⟨⟨(R Z483 u12 12),Z5275,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u94 Z1654 94),Z7228,(R u94 Z1654 94),(R u94 Z1654 94)⟩,Z2645,Z3759⟩,⟨⟨(R Z934 u86 86),Z6216,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u102 Z1993 102),(R Z7348 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R Z2836 u87 87),(R (R Z4102 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u22 Z1205 22) 23),(R (R Z6868 u64 64) u128 128),(R u23 (R u22 Z1205 22) 23),(R u23 (R u22 Z1205 22) 23)⟩,⟨(R u107 Z2236 107),(R (R Z7596 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z328,(R (R Z5046 u12 12) u76 76),Z328,Z328⟩,⟨Z1431,(R (R Z7000 u64 64) u128 128),Z1431,Z1431⟩,⟨(R Z2486 u128 128),(R (R Z7831 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3452⟩,⟨⟨(R u109 Z657 109),Z5616,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u102 Z1774 102),Z7274,(R u102 Z1774 102),(R u102 Z1774 102)⟩,Z2667,Z3829⟩,⟨⟨Z999,(R (R Z6348 u64 64) u128 128),Z999,Z999⟩,⟨Z2056,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2056,Z2056⟩,(R Z2865 u64 64),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4933 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1251 u86 86) u87 87),Z6915,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R u107 Z2274 107),Z7641,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z359,(R Z5117 u78 78),Z359,Z359⟩,⟨(R u94 (R u93 Z1500 93) 94),(R Z7066 u16 16),(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,(R u113 Z2518 113),Z3572⟩,⟨⟨Z752,Z5769,Z752,Z752⟩,⟨Z1853,(R Z7305 u16 16),Z1853,Z1853⟩,(R u113 Z2713 113),Z3875⟩,⟨⟨Z1023,(R (R Z6700 u64 64) u128 128),Z1023,Z1023⟩,⟨Z2084,Z7424,Z2084,Z2084⟩,(R u113 Z2921 113),Z4452⟩⟩,⟨⟨⟨Z186,(R (R Z4984 u12 12) u76 76),Z186,Z186⟩,⟨Z1322,Z6933,Z1322,Z1322⟩,⟨Z2329,(R (R Z7677 u64 64) u128 128),Z2329,Z2329⟩,(R u94 Z3204 94)⟩,⟨⟨Z395,(R Z5180 u78 78),Z395,Z395⟩,⟨(R u27 Z1591 27),(R Z7186 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2553 113),Z3641⟩,⟨⟨(R Z827 u78 78),Z5869,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u102 Z1972 102),(R Z7325 u16 16),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u102 Z2777 102),Z4036⟩,⟨⟨Z1041,(R Z6766 u16 16),Z1041,Z1041⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7473 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2975,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4751 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1156 23),Z6818,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u43 Z2222 43),Z7567,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z258,(R (R Z5027 u12 12) u76 76),Z258,Z258⟩,⟨(R u27 Z1362 27),Z6975,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7732 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3352⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z5306,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1676 u128 128),Z7234,(R Z1676 u128 128),(R Z1676 u128 128)⟩,Z2649,Z3763⟩,⟨⟨(R Z985 u87 87),(R (R Z6232 u64 64) u128 128),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2018,(R Z7356 u16 16),Z2018,Z2018⟩,Z2840,(R (R Z4112 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1211 23),(R (R Z6882 u64 64) u128 128),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2241 107),(R (R Z7622 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3078 u64 64)⟩,⟨⟨Z335,(R (R Z5050 u12 12) u76 76),Z335,Z335⟩,⟨(R (R Z1460 u76 76) u91 91),(R (R Z7030 u64 64) u128 128),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u113 Z2506 113),Z7837,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3458⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5638,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1784,Z7288,Z1784,Z1784⟩,Z2672,Z3849⟩,⟨⟨Z1003,Z6452,Z1003,Z1003⟩,⟨Z2066,Z7401,Z2066,Z2066⟩,Z2870,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4939 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1258 27),(R Z6919 u16 16),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u45 Z2301 45),Z7647,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z380,(R Z5152 u78 78),Z380,Z380⟩,⟨(R u94 (R u93 Z1549 93) 94),Z7132,(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,(R u49 Z2523 49),Z3614⟩,⟨⟨Z772,Z5776,Z772,Z772⟩,⟨Z1873,(R Z7309 u16 16),Z1873,Z1873⟩,(R u113 Z2720 113),Z3879⟩,⟨⟨Z1028,(R Z6715 u16 16),Z1028,Z1028⟩,⟨(R u102 Z2088 102),Z7432,(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2942,Z4568⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4988 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1333 u30 30),Z6938,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2335 45),Z7682,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z402,(R Z5187 u78 78),Z402,Z402⟩,⟨Z1608,Z7191,Z1608,Z1608⟩,(R u113 Z2557 113),Z3684⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6044,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u102 Z1979 102),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R u23 Z2796 23),(R (R Z4054 u12 12) u76 76)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z6773 u16 16),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2178,(R (R Z7485 u64 64) u128 128),Z2178,Z2178⟩,Z2983,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1161 23),(R (R Z6828 u64 64) u128 128),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2226 107),Z7574,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u102 Z286 102),(R (R Z5038 u12 12) u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1413,Z6982,Z1413,Z1413⟩,⟨(R (R Z2458 u16 16) u64 64),Z7764,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3375⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z5346,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7244,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2653,Z3773⟩,⟨⟨Z990,(R Z6256 u16 16),Z990,Z990⟩,⟨Z2043,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2043,Z2043⟩,Z2846,(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1218,(R Z6901 u16 16),Z1218,Z1218⟩,⟨(R u43 Z2245 43),(R (R Z7629 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z349 u87 87),(R (R Z5054 u12 12) u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1465 u76 76),(R Z7037 u16 16),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2510 113),Z7843,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3464⟩,⟨⟨(R Z696 u30 30),Z5645,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1819 107),(R Z7293 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2676,Z3860⟩,⟨⟨Z1007,Z6518,Z1007,Z1007⟩,⟨(R u102 Z2076 102),Z7411,(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2882,Z4226⟩⟩,⟨⟨⟨Z164,(R (R Z4946 u12 12) u76 76),Z164,Z164⟩,⟨Z1307,(R Z6924 u16 16),Z1307,Z1307⟩,⟨(R u45 Z2311 45),Z7662,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z385,(R Z5158 u78 78),Z385,Z385⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z7173 u16 16),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,(R u49 Z2528 49),Z3618⟩,⟨⟨Z776,Z5786,Z776,Z776⟩,⟨Z1888,(R Z7315 u16 16),Z1888,Z1888⟩,Z2745,Z3883⟩,⟨⟨Z1032,(R Z6732 u16 16),Z1032,Z1032⟩,⟨Z2092,Z7442,Z2092,Z2092⟩,Z2958,Z4584⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5014 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1341,(R (R Z6958 u64 64) u128 128),Z1341,Z1341⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7687 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z414 1),Z5207,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z7201 u64 64) u128 128),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u49 Z2579 49),Z3708⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6070,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1985 102),(R Z7336 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,Z2816,(R (R Z4072 u12 12) u76 76)⟩,⟨⟨(R u22 Z1101 22),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2199,(R (R Z7500 u64 64) u128 128),Z2199,Z2199⟩,Z2988,(R (R (R Z4733 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4899,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,Z6836,Z1201,Z1201⟩,⟨(R u107 Z2230 107),Z7583,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u23 Z308 23),(R (R Z5042 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u27 Z1418 27),Z6990,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R Z2482 u128 128),(R (R Z7811 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3399⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z5610,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1756 u38 38),Z7255,(R Z1756 u38 38),(R Z1756 u38 38)⟩,Z2662,Z3799⟩,⟨⟨Z994,Z6300,Z994,Z994⟩,⟨Z2048,(R Z7388 u16 16),Z2048,Z2048⟩,Z2853,(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4928 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1246,Z6907,Z1246,Z1246⟩,⟨(R u107 Z2269 107),Z7635,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3105⟩,⟨⟨Z353,(R Z5067 u78 78),Z353,Z353⟩,⟨(R u94 (R u93 Z1496 93) 94),(R Z7054 u16 16),(R u94 (R u93 Z1496 93) 94),(R u94 (R u93 Z1496 93) 94)⟩,⟨(R u113 Z2514 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3496⟩,⟨⟨(R Z747 u16 16),Z5754,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,(R Z7297 u16 16),Z1837,Z1837⟩,Z2680,Z3866⟩,⟨⟨Z1017,Z6538,Z1017,Z1017⟩,⟨Z2080,Z7419,Z2080,Z2080⟩,(R Z2890 u128 128),Z4302⟩⟩,⟨⟨⟨Z173,(R (R Z4950 u12 12) u76 76),Z173,Z173⟩,⟨Z1315,(R Z6929 u16 16),Z1315,Z1315⟩,⟨(R u109 Z2325 109),(R (R Z7672 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u94 Z3191 94)⟩,⟨⟨Z391,(R Z5173 u78 78),Z391,Z391⟩,⟨(R u23 Z1581 23),(R Z7177 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2549 113),Z3633⟩,⟨⟨Z823,Z5856,Z823,Z823⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7320 u16 16),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u102 Z2768 102),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z1036,Z6760,Z1036,Z1036⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7449,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2968,Z4620⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5018 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1345 94),Z6963,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7712,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3263⟩,⟨⟨Z459,Z5271,Z459,Z459⟩,⟨(R (R Z1650 u16 16) u64 64),Z7222,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2614 113),Z3716⟩,⟨⟨(R Z930 u86 86),(R (R Z6100 u64 64) u128 128),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u102 Z1989 102),(R Z7341 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,Z2827,(R (R Z4088 u12 12) u76 76)⟩,⟨⟨(R u22 Z1108 22),Z6788,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2203,Z7507,Z2203,Z2203⟩,Z2992,(R (R Z4742 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22489 ok22489)
