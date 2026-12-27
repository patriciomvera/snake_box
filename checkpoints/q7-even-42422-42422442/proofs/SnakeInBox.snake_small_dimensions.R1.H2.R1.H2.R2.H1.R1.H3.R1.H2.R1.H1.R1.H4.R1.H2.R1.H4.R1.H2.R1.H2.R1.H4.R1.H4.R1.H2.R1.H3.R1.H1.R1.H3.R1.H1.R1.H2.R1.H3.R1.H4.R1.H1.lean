import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s39635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1139548161054703836) (lf 57349) (lf 57349)) (node (lf 12550627467) (lf 12483584058) (lf 12550627467) (lf 12550627467)) (node (lf 125908377247941) (lf 927853678659469340) (lf 125908377247941) (lf 125908377247941)) (node (lf 1040479) (lf 1004396184787566604) (lf 1040479) (lf 1040479))) (node (node (lf 79790579942186610048679940) (lf 3408153) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15503515783) (lf 1080987068958376032) (lf 15503515783) (lf 15503515783)) (node (lf 100344237589254090412032012) (lf 7527082322370501181480) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 91268592222216) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593089371192508422) (lf 3359055) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 532521) (lf 9298023783451228373008) (lf 532521) (lf 532521)) (node (lf 123709085573325) (lf 113262180548666) (lf 123709085573325) (lf 123709085573325)) (node (lf 1135039063399416036) (lf 97866467393556) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46732801187861) (lf 9663963152) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 9371810764144247308312) (lf 12953526425) (lf 12953526425)) (node (lf 1826967) (lf 7822320312737077985344) (lf 1826967) (lf 1826967)) (node (lf 16980549875) (lf 127554489745446) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1597579) (lf 2089213) (lf 1597579) (lf 1597579)) (node (lf 88521357582479) (lf 16107044899) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486430125394151096454) (lf 8264898036627138740254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8302034753247350751392) (lf 1004393987374891044) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110511187370117) (lf 3522847) (lf 110511187370117) (lf 110511187370117)) (node (lf 3825541129) (lf 9297843639466133225488) (lf 3825541129) (lf 3825541129)) (node (lf 121509793800333) (lf 8265006128515753967656) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145191) (lf 7674485122781442850828) (lf 16175145191) (lf 16175145191))) (node (node (lf 113810124955783) (lf 3375457) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213615283) (lf 10200776728) (lf 133603213615283) (lf 133603213615283)) (node (lf 132506252353681) (lf 123158724870216) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 11409817642) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910035) (lf 1144021517937393688) (lf 1677910035) (lf 1677910035)) (node (lf 855786745484361882) (lf 10603446300) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843417) (lf 8855392024062220468288) (lf 1843417) (lf 1843417)) (node (lf 2023667) (lf 134152364916786) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11074084997) (lf 1843393) (lf 11074084997) (lf 11074084997)) (node (lf 123708011454617) (lf 1080971125435793466) (lf 123708011454617) (lf 123708011454617)) (node (lf 128107668906181) (lf 138549069316126) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 14966833214) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3227955) (lf 2885804043) (lf 2885804043)) (node (lf 1044936279962468488) (lf 8855148803294062952464) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644899552838074382) (lf 102266661453876) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855486620552901755048) (lf 114358605185036) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 79724190736521) (lf 3342697) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 7084306412609045069848) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 138552693194836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722695761) (lf 1062963872007028816) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560988168) (lf 10603749406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114341567) (lf 837768490630152220) (lf 17114341567) (lf 17114341567)) (node (lf 2056413) (lf 8855446071655795523656) (lf 2056413) (lf 2056413)) (node (lf 1777849) (lf 134153170223166) (lf 1777849) (lf 1777849)))) (node (node (node (lf 13355786375) (lf 3260681) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 918844288233209928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893214411) (lf 8855337962174994251806) (lf 13893214411) (lf 13893214411)) (node (lf 15906709733) (lf 76974940848136) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3522881) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315169293) (lf 112159850332176) (lf 7315169293) (lf 7315169293)) (node (lf 62128917192783) (lf 8265006135112823734324) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224444023324234301610) (lf 97866064740366) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (node (lf 35737953542185) (lf 123155503644696) (lf 35737953542185) (lf 35737953542185)) (node (lf 679959) (lf 9298059835337991585850) (lf 679959) (lf 679959)) (node (lf 8255348851) (lf 107763145932836) (lf 8255348851) (lf 8255348851))) (node (node (lf 6789122479188201341064) (lf 864783498371137576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 614467) (lf 17046683676) (lf 614467) (lf 614467)) (node (lf 6510321693) (lf 9372081013107238862932) (lf 6510321693) (lf 6510321693)) (lf 17114816699)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902529118) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1279072873654468628) (lf 12886237248) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670170696942895236) (lf 1144026463994478620) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2089183) (lf 14161133582) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605869320014209030) (lf 3522841) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 1144037463741677664) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323595) (lf 109962437656616) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 8560117987306438590472) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3293521) (lf 9731956875) (lf 9731956875)) (node (lf 925761) (lf 9371846788543219826704) (lf 925761) (lf 925761)) (node (lf 132505178595529) (lf 138550948364346) (lf 132505178595529) (lf 132505178595529)) (node (lf 1135039063399366860) (lf 114359142055956) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 117108257235091) (lf 918841536031588368) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 9298077831044803428376) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076798002143725928598) (lf 9371846814931498893376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980549845) (lf 101166478721066) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1089541) (lf 2089201) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104918) (lf 16912449571) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 7084360459103108497438) (lf 57729259970569) (lf 57729259970569)) (node (lf 876647) (lf 14966620196) (lf 876647) (lf 876647))) (node (node (lf 110512261177481) (lf 3260709) (lf 110512261177481) (lf 110512261177481)) (node (lf 92919941079177) (lf 9663905808) (lf 92919941079177) (lf 92919941079177)) (node (lf 8117504253868195217548) (lf 7527172394363048755240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257833) (lf 10738565132) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 1080947480969052184) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8855446076609772716176) (lf 116561923440716) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203773452495) (lf 12349341752) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563207) (lf 1597468) (lf 2080563207) (lf 2080563207)) (node (lf 1126002723126591642) (lf 1008893184392282140) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777817) (lf 9298167925027583557696) (lf 1777817) (lf 1777817)) (node (lf 17114783975) (lf 127555697705016) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 1008911880453079192) (lf 900827140743299136) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035209) (lf 7527109338470707314718) (lf 128107132035209) (lf 128107132035209)) (node (lf 1597603) (lf 14966980688) (lf 1597603) (lf 1597603))) (node (node (lf 13624254603) (lf 3277113) (lf 13624254603) (lf 13624254603)) (node (lf 15772115115) (lf 7084306408210998558736) (lf 15772115115) (lf 15772115115)) (node (lf 8191291231262545068174) (lf 123157382692916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255299691) (lf 134149814779916) (lf 8255299691) (lf 8255299691))) (node (node (lf 114908697059465) (lf 3375473) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573477) (lf 6862999526919656341528) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206549) (lf 139653010145376) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577312605488510992464) (lf 1071986464424575084) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88520954929289) (lf 878307491057238046) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866527) (lf 927840484519739420) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826971) (lf 8855365009061525962828) (lf 1826971) (lf 1826971)) (node (lf 8523849851) (lf 130855037943876) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 11208417415) (lf 11208417415)) (node (lf 810740302977712260) (lf 1144024267454660680) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893197963) (lf 9298077834343338311710) (lf 13893197963) (lf 13893197963)) (node (lf 16443613413) (lf 720657313366704136) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787531) (lf 3227973) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819193999) (lf 131951059927056) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418185) (lf 7822320306140008218676) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389533805) (lf 129751902421006) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 11511056563710483300376) (lf 7084387477402337886232) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 974871) (lf 9298086856935755857978) (lf 974871) (lf 974871)) (node (lf 16577880243) (lf 130852890460196) (lf 16577880243) (lf 16577880243))) (node (node (lf 7969822190145161576584) (lf 12080930868) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1613893) (lf 1135009369000722460) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 9372081028500401651824) (lf 8389369933) (lf 8389369933)) (lf 2072701)))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 1335429) (lf 1335429)) (node (lf 1302559) (lf 13825761358) (lf 1302559) (lf 1302559)) (node (lf 6912811079) (lf 1144030862041055260) (lf 6912811079) (lf 6912811079)) (node (lf 12986944728738600517712) (lf 14161182740) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3473693) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833174537) (lf 1144052854756982908) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871693) (lf 123156577386536) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 113809185431687) (lf 3473749) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583637521) (lf 8855364976076177129488) (lf 7583637521) (lf 7583637521)) (node (lf 123709085556937) (lf 113262583201856) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438291535) (lf 134150351650836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117110136316053) (lf 13087473688) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178124557991190806554) (lf 9371873814539030609944) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288969) (lf 9298077853035035983936) (lf 6510288969) (lf 6510288969)) (node (lf 16443416757) (lf 127554758180906) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630585349) (lf 17114734785) (lf 4630585349) (lf 4630585349)) (node (lf 88521357598865) (lf 17046683683) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527527676485877768) (lf 102265185058846) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990885) (lf 14966636582) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 3227943) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 1008885487810871312) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 9371846801737359360040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132506789388457) (lf 7674584201973245181964) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1140973577) (lf 3195235) (lf 1140973577) (lf 1140973577)) (node (lf 31339638579221) (lf 7379409281792660979736) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728707) (lf 139651667968076) (lf 1728707) (lf 1728707)) (node (lf 9372026984762366017742) (lf 12751994942) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 116561319460892) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 864783491727163420) (lf 69823350956091) (lf 69823350956091)) (node (lf 679963) (lf 9372081002112122585152) (lf 679963) (lf 679963)) (node (lf 16577798329) (lf 8560226100085774745656) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 7231862348606289805445) (lf 3293443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 954868685058244672) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 7379562407478526738462) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852597349) (lf 15839420524) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476885643) (lf 3506491) (lf 11476885643) (lf 11476885643)) (node (lf 352269) (lf 8855193839290336739344) (lf 352269) (lf 352269)) (node (lf 1712209) (lf 7379535397975390371892) (lf 1712209) (lf 1712209)) (node (lf 16846266603) (lf 720657313769357326) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817677) (lf 3506545) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322458773) (lf 8264952076524132401176) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 7379562422871689527354) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194345) (lf 8560036937906308562980) (lf 16175194345) (lf 16175194345))) (node (node (lf 101715631349909) (lf 1008913529518686238) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592313) (lf 12885426204) (lf 4362592313) (lf 4362592313)) (node (lf 2056395) (lf 9372026965513663807564) (lf 2056395) (lf 2056395)) (node (lf 8523833451) (lf 134154378182736) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 13745036271623) (lf 3326223) (lf 13745036271623) (lf 13745036271623)) (node (lf 1026919682161262724) (lf 1135019269370642508) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 9371873817837565493278) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443547813) (lf 936836692550746120) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 3424585) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583335) (lf 8855274904083629555728) (lf 16040583335) (lf 16040583335)) (node (lf 62127843418129) (lf 8855364995867386429492) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091627) (lf 828750302298963988) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 106115288703145) (lf 8855274908481676066840) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777863) (lf 8855446063959214129210) (lf 1777863) (lf 1777863)) (node (lf 68727329415253) (lf 8707800041680603316260) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946378259) (lf 878307492533633076) (lf 1946378259) (lf 1946378259)) (node (lf 97926681079912863791333380) (lf 1008911876090232860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305037) (lf 1004393985495842824) (lf 15101305037) (lf 15101305037)) (lf 1711436586065756252)))) (node (node (node (node (lf 1335431) (lf 17114783983) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777367054) (lf 14227767363) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 1135039055815114780) (lf 13490512007) (lf 13490512007)) (node (lf 15101305041) (lf 1310803) (lf 15101305041) (lf 15101305041))) (node (node (lf 84122371432581) (lf 3408159) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046766629) (lf 6862873421732043227152) (lf 7046766629) (lf 7046766629)) (node (lf 130306960662733) (lf 9371783751342576058408) (lf 130306960662733) (lf 130306960662733)) (node (lf 13282160193960349040680) (lf 7674701293364533772296) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671480971) (lf 3391835) (lf 10671480971) (lf 10671480971)) (node (lf 11289668610479358230546) (lf 9371954874934276915216) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 123709085556881) (lf 138551351017536) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503584177088541540430) (lf 1062939682751217700) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 954862087250813074) (lf 954870333587488792) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911211163) (lf 9371954879332323426328) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564368585) (lf 8855365002464456196160) (lf 14564368585) (lf 14564368585)) (node (lf 9298262528114529304756) (lf 101167015591986) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630683653) (lf 16980517057) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954577) (lf 864793393975787578) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035271) (lf 113260301500446) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990887) (lf 14966734898) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3244337) (lf 1138699) (lf 1138699)) (node (lf 128105521160329) (lf 6198817656675055681552) (lf 128105521160329) (lf 128105521160329)) (node (lf 100949364644900102929465414) (lf 8855364989270316662824) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175145161) (lf 97865930522636) (lf 16175145161) (lf 16175145161))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 9297870665461944008728) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045637) (lf 138552290541646) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584211053) (lf 15839002732) (lf 7584211053) (lf 7584211053))) (node (node (lf 31337759285257) (lf 139651063988252) (lf 31337759285257) (lf 31337759285257)) (node (lf 1432213955031851066) (lf 1008898681950502940) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 104576584825608356753915930) (lf 8265069196502723313736) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16443580601) (lf 114361960628286) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 1351843) (lf 1135012670153392192) (lf 1351843) (lf 1351843)) (node (lf 5302231115) (lf 8265006123018195828766) (lf 5302231115) (lf 5302231115)) (node (lf 7315693637) (lf 16376291444) (lf 7315693637) (lf 7315693637))) (node (node (lf 1946263563) (lf 3375425) (lf 1946263563) (lf 1946263563)) (node (lf 7315218445) (lf 7084360451406527102992) (lf 7315218445) (lf 7315218445)) (node (lf 44535523155985) (lf 7379562419573154644020) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040943819) (lf 1098966279539032078) (lf 16040943819) (lf 16040943819))) (node (node (lf 936828446616682632) (lf 3252619) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002839869819446395028) (lf 109961363914776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729159) (lf 8265006138411358617658) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 7674674287159932289060) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715631349897) (lf 1144003926154002462) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526433) (lf 14227767324) (lf 12953526433) (lf 12953526433)) (node (lf 1810525) (lf 9371954909019137376334) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 134156257230956) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 22541666230281) (lf 3195157) (lf 22541666230281) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 1008922877850550356) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 9372026940224896368670) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 90169080578056) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3375437) (lf 1171471) (lf 1171471)) (node (lf 130854635782310) (lf 7527136352371890192400) (lf 130854635782310) (lf 130854635782310)) (node (lf 101553901350691461298487312) (lf 9372080995515052818484) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507057823949) (lf 90169885884436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 29139004497941) (lf 3539327) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 7527136356769936703512) (lf 12416622761) (lf 12416622761)) (node (lf 2023635) (lf 9372026955618059157562) (lf 2023635) (lf 2023635)) (node (lf 68727329169461) (lf 8560118003799113007142) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579283) (lf 1135014320561684532) (lf 10671579283) (lf 10671579283)) (node (lf 125907840344261) (lf 918844280247222300) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353229) (lf 1004410478170505224) (lf 16980353229) (lf 16980353229)) (lf 16980599021))))) (node (node (node (node (node (lf 90117) (lf 2089087) (lf 90117) (lf 90117)) (node (lf 837756402512576650) (lf 12482797626) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 117111747289221) (lf 954875276826345500) (lf 117111747289221) (lf 117111747289221)) (node (lf 778271) (lf 14161117196) (lf 778271) (lf 778271))) (node (node (lf 79791760533807327459983364) (lf 3424537) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035920284480454790) (lf 1135030259721961507) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100344827939109294114947084) (lf 8264952085320225423400) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 8560036922513145774088) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961593097067841052682) (lf 3408207) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 335889) (lf 9371810759746200797200) (lf 335889) (lf 335889)) (node (lf 132505178595533) (lf 116560715481146) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080994218402152652) (lf 101165002326036) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 83418980840614172431630340) (lf 10939924496) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416524441) (lf 8855337958876459368472) (lf 12416524441) (lf 12416524441)) (node (lf 2023623) (lf 8265042170506912530496) (lf 2023623) (lf 2023623)) (node (lf 16443662549) (lf 129753513033766) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1335443) (lf 17114833137) (lf 1335443) (lf 1335443)) (node (lf 105014166282383) (lf 16107462768) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 9297915704756752678942) (lf 1646665) (lf 1646665)) (node (lf 843877) (lf 1004396186398179364) (lf 843877) (lf 843877))) (node (node (lf 110512261111941) (lf 3178789) (lf 110512261111941) (lf 110512261111941)) (node (lf 7046897705) (lf 9371630615761105649680) (lf 7046897705) (lf 7046897705)) (node (lf 130305886822541) (lf 8855301938875533361192) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789404873) (lf 81373255860236) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892706439) (lf 3408225) (lf 13892706439) (lf 13892706439)) (node (lf 837768498751226002) (lf 900803493189877784) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855446076609906966728) (lf 131954818023496) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114734831) (lf 1062942981286101034) (lf 17114734831) (lf 17114734831))) (node (node (lf 2080579607) (lf 107212987154460) (lf 2080579607) (lf 2080579607)) (node (lf 1126004372998078634) (lf 864777994168942620) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272217) (lf 9298113881832055013440) (lf 15101272217) (lf 15101272217)) (node (lf 2089207) (lf 104465953177656) (lf 2089207) (lf 2089207)))) (node (node (node (lf 13221568645) (lf 16175079617) (lf 13221568645) (lf 13221568645)) (node (lf 123708011454609) (lf 1135014320964337722) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595131529) (lf 139648580960286) (lf 128106595131529) (lf 128106595131529)) (node (lf 1925283) (lf 14161576004) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3309875) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279962452104) (lf 9297870661063897497616) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405666967695) (lf 105565196386356) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227))) (node (node (lf 88520417992845) (lf 3162479) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716973740197) (lf 7379454317788934766616) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 139652204838996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194665) (lf 1071971071261786192) (lf 7584194665) (lf 7584194665))) (node (node (lf 10330573028832560971784) (lf 13087522846) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140200686117023) (lf 864790088797028380) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810587) (lf 9372026963314640552008) (lf 1810587) (lf 1810587)) (node (lf 15638143161) (lf 114362363281476) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 10134610055) (lf 3293449) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063557) (lf 927851487487967304) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772262603) (lf 9298059819944828796958) (lf 15772262603) (lf 15772262603)) (node (lf 16443580645) (lf 7674476113383164837896) (lf 16443580645) (lf 16443580645))) (node (node (lf 5167521805) (lf 3547567) (lf 5167521805) (lf 5167521805)) (node (lf 12819194023) (lf 113259361976336) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 8855301945472603127860) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941613) (lf 107761669537806) (lf 1941613) (lf 1941613))) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 131951596797976) (lf 35737953542169) (lf 35737953542169)) (node (lf 778263) (lf 9298077849736501100602) (lf 778263) (lf 778263)) (node (lf 7852679219) (lf 114360215797796) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969714099905612644488) (lf 878307491728326696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1614019) (lf 864793387331960860) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 9298240000213807661152) (lf 6241820749) (lf 6241820749)) (lf 16846315707)))) (node (node (node (node (lf 1106053) (lf 14093884496544902398014) (lf 1106053) (lf 1106053)) (node (lf 1279072873654468620) (lf 13087801408) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412670172895966150788) (lf 1008919572671741980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826975) (lf 14966439950) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869320014209028) (lf 3375389) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 3825541159) (lf 1135039060579942512) (lf 3825541159) (lf 3825541159)) (node (lf 114912724082829) (lf 112161460944936) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 104462731952136) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431691) (lf 3342673) (lf 113809185431691) (lf 113809185431691)) (node (lf 925713) (lf 7600977371862391160848) (lf 925713) (lf 925713)) (node (lf 114912858284177) (lf 139650460008506) (lf 114912858284177) (lf 114912858284177)) (node (lf 1957999) (lf 127553281785876) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283283) (lf 1144021517400522768) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751532957909018) (lf 8265069170114444247064) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510288981) (lf 7600977398250670227520) (lf 6510288981) (lf 6510288981)) (node (lf 16980549813) (lf 104465013653546) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 872488965) (lf 2089185) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104910) (lf 16912769148) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874249) (lf 8264952079822667284510) (lf 57729796874249) (lf 57729796874249)) (node (lf 106994141370981130044981282) (lf 1044957720103157796) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402149) (lf 864770297587531792) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707800064226900869260) (lf 7600959370658021179432) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108608430249) (lf 936836692819181580) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376418857106) (lf 6198817661073102192664) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 696403) (lf 123158993305676) (lf 696403) (lf 696403)) (node (lf 17114718439) (lf 936849888300892216) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 107215269134364) (lf 10268893331) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 1134993975837704220) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761931) (lf 9371954901322555981888) (lf 761931) (lf 761931)) (node (lf 2023669) (lf 129754720993336) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074183301) (lf 3227907) (lf 11074183301) (lf 11074183301)) (node (lf 1008911880453079184) (lf 918839882200645667) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560262142083443769540) (lf 8855274911780210950174) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8929278100447367282850) (lf 15570985064) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403045515) (lf 3326265) (lf 10403045515) (lf 10403045515)) (node (lf 15771984011) (lf 7527028265980833103888) (lf 15771984011) (lf 15771984011)) (node (lf 8781650092566125297806) (lf 131953475846196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449960491) (lf 7674701295563557027852) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817679) (lf 3408241) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322573461) (lf 7084360455804573614104) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 138554572243056) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 6789149506826970382372) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 101715631349911) (lf 900827138461597726) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325151) (lf 1008905279020367900) (lf 17114325151) (lf 17114325151)) (node (lf 1728715) (lf 8855446073854818779212) (lf 1728715) (lf 1728715)) (node (lf 8389615723) (lf 127557308317776) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13356032135) (lf 3162383) (lf 13356032135) (lf 13356032135)) (node (lf 1026919682362613922) (lf 1144024269602144328) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8634004080183119200394) (lf 9371864810638310735902) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676933) (lf 81372987424776) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 3260741) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040583339) (lf 138548129792016) (lf 16040583339) (lf 16040583339)) (node (lf 44535388905489) (lf 7822338320538517733428) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584194637) (lf 8707800029585975410702) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013707411) (lf 3506557) (lf 12013707411) (lf 12013707411)) (node (lf 1405158271937314856) (lf 7379535382582227583000) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 103367511432038938879508502) (lf 9371873833230728282170) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846315699) (lf 134151425392676) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969822190145161560200) (lf 12080144436) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 46734412161093) (lf 1144016568389681180) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 116009215262728) (lf 6241755165) (lf 6241755165)) (lf 68727732084845)))) (node (node (node (node (lf 1597573) (lf 17114816759) (lf 1597573) (lf 1597573)) (node (lf 10551960965571011592206) (lf 13826023502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302181895) (lf 1080987063388209180) (lf 5302181895) (lf 5302181895)) (node (lf 1585320401457348696) (lf 14966489108) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92919001325703) (lf 3490077) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241161) (lf 1144052856904466556) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301381) (lf 131952670539816) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731273269289) (lf 129751499767816) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10671497359) (lf 3490133) (lf 10671497359) (lf 10671497359)) (node (lf 7583834129) (lf 9371873810140984098832) (lf 7583834129) (lf 7583834129)) (node (lf 132505178579145) (lf 116561118134336) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541573222) (lf 828752502127525924) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 117110136283269) (lf 878307490654584856) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276715) (lf 8265096191712208519192) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 9371864829330008408128) (lf 6510288921) (lf 6510288921)) (node (lf 139104664461493) (lf 129753781469226) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409392645) (lf 2072817) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910169) (lf 17046986878) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485861384) (lf 105563719991326) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 14161362986) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 3309863) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 1080943082922541072) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 7600977385056530694184) (lf 1695823) (lf 1695823)) (node (lf 15638241481) (lf 8707601870102859120652) (lf 15638241481) (lf 15638241481))) (node (node (lf 44531361898505) (lf 3228003) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864371) (lf 7526983234382605828120) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990867) (lf 116562057658446) (lf 1990867) (lf 1990867)) (node (lf 1974385) (lf 13154648132) (lf 1974385) (lf 1974385))) (node (node (lf 10671546503) (lf 123158389325852) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 900812289282998300) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 7600977402648716738632) (lf 1007691) (lf 1007691)) (node (lf 2007273) (lf 8707800052675719594040) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 954870336271843392) (lf 319523) (lf 319523)) (node (lf 8560262142083443769480) (lf 7527136360068471586846) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258181) (lf 15839518828) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3162431) (lf 13624500363) (lf 13624500363)) (node (lf 892971) (lf 9297915697060171284496) (lf 892971) (lf 892971)) (node (lf 44535523156041) (lf 8855274923874838855732) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726091) (lf 10738581518) (lf 15906726091) (lf 15906726091))) (node (node (lf 114909770817673) (lf 3178869) (lf 114909770817673) (lf 114909770817673)) (node (lf 828761849185206420) (lf 9371756720948718764056) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9002984002601856041108) (lf 7527136375461634375738) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 93469494558756) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307817394325) (lf 1080953531370700830) (lf 119307817394325) (lf 119307817394325)) (node (lf 175926223028280) (lf 13422362652) (lf 175926223028280) (lf 175926223028280)) (node (lf 1663131) (lf 8265096221399022469198) (lf 1663131) (lf 1663131)) (node (lf 8523833403) (lf 129757942218856) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40133852209159) (lf 3522833) (lf 40133852209159) (lf 40133852209159)) (node (lf 1368103) (lf 1144026468625399884) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8855392005370522796062) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 1062937482117349384) (lf 15369543845) (lf 15369543845))) (node (node (lf 112159850864778) (lf 3457353) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040386703) (lf 9297996761853464100880) (lf 16040386703) (lf 16040386703)) (node (lf 62128917192777) (lf 9371873829932193398836) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873101) (lf 10738630676) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 9297996766251510611992) (lf 106115288703129) (lf 106115288703129)) (node (lf 2023641) (lf 9298167921729048674362) (lf 2023641) (lf 2023641)) (node (lf 68727329415221) (lf 93469628776486) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1946378251) (lf 1008905283517022260) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115941660810297348) (lf 1080969471201902620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980386013) (lf 1004403881100640264) (lf 16980386013) (lf 16980386013)) (lf 1711436586065690716)))) (node (node (node (node (lf 1597575) (lf 17114718399) (lf 1597575) (lf 1597575)) (node (lf 88521357615255) (lf 14228676692) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503843527) (lf 92369580261406) (lf 15503843527) (lf 15503843527)) (node (lf 15101304993) (lf 1728672) (lf 15101304993) (lf 15101304993))) (node (node (lf 92918464454789) (lf 3440927) (lf 92918464454789) (lf 92918464454789)) (node (lf 31338833158153) (lf 7084234350616960499728) (lf 31338833158153) (lf 31338833158153)) (node (lf 121510062301325) (lf 7379562412976084877352) (lf 121510062301325) (lf 121510062301325)) (node (lf 108807456308923179341512744) (lf 8560145008904202862600) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113810124955787) (lf 3490139) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920815357093109794) (lf 9298239956233342550032) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 132505178579089) (lf 139650862661696) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192090831) (lf 1098968479770247204) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 954862087049461892) (lf 1008913529116033048) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001528610987) (lf 9298239960631389061144) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777877) (lf 9298086860234290741312) (lf 1777877) (lf 1777877)) (node (lf 2023543) (lf 104465550524466) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 16980385985) (lf 4630814725) (lf 4630814725)) (node (lf 123708011454623) (lf 878307492936286266) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147913) (lf 116558836432926) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892547) (lf 14161477688) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3309873) (lf 1006739467) (lf 1006739467)) (node (lf 828755251310133384) (lf 86871082516496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100948774286038799349235726) (lf 9298113868637915480104) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175145129) (lf 101164465455116) (lf 16175145129) (lf 16175145129))) (node (node (lf 5435957261) (lf 3211625) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 9371657641756916432920) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 139651802185806) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856913489) (lf 15973220462) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330428896601853558792) (lf 878300893987373086) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575611) (lf 1080956277062172700) (lf 12953575611) (lf 12953575611)) (node (lf 1827037) (lf 8855365006862502707272) (lf 1827037) (lf 1827037)) (node (lf 16443449529) (lf 127556100358206) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 9597689991) (lf 9597689991)) (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 8855301933377975222302) (lf 7181295691) (lf 7181295691)) (node (lf 7852564549) (lf 16376389748) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167489035) (lf 3408193) (lf 5167489035) (lf 5167489035)) (node (lf 303117) (lf 102264245534736) (lf 303117) (lf 303117)) (node (lf 53331750412361) (lf 7527136372163099492404) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943787) (lf 90169483231246) (lf 16040943787) (lf 16040943787))) (node (node (lf 936836693155233932) (lf 3449251) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1098977826827436180) (lf 112160387203096) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974937) (lf 8855301948771138011194) (lf 974937) (lf 974937)) (node (lf 16175177937) (lf 8560118002699601379364) (lf 16175177937) (lf 16175177937))) (node (node (lf 119307817394313) (lf 1144021518340046878) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115624272032) (lf 15033171996) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510321749) (lf 9372081009808703979598) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 7674728344649111994430) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 40133852274697) (lf 3277077) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766215) (lf 1080980469741125716) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162573) (lf 9372080983420424912926) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 8560027915313891016712) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789811215) (lf 3391821) (lf 43432789811215) (lf 43432789811215)) (node (lf 130853293572238) (lf 7600923328666862616592) (lf 130853293572238) (lf 130853293572238)) (node (lf 101553901350691461298454544) (lf 105565599039546) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104396091597) (lf 8707601874500905631764) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46731190542357) (lf 1597475) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 7600923333064909127704) (lf 12416622745) (lf 12416622745)) (node (lf 1728663) (lf 9372080998813587701818) (lf 1728663) (lf 1728663)) (node (lf 13724936101522781798452) (lf 104464745218086) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10671579275) (lf 1144013272338382900) (lf 10671579275) (lf 10671579275)) (node (lf 112713432342661) (lf 927851479636181020) (lf 112713432342661) (lf 112713432342661)) (node (lf 1135030266232471756) (lf 1062965519663857672) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 16980549869))))) (node (node (node (node (node (lf 90119) (lf 69827243729007) (lf 90119) (lf 90119)) (node (lf 1279038238836817932) (lf 13087752250) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670172896167502018) (lf 1008918473160097820) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843423) (lf 14966423564) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605864921497911300) (lf 3473689) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 1135030259721961539) (lf 1384489) (lf 1384489)) (node (lf 100344827939107644646129676) (lf 102265856147496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577847527) (lf 93467615510536) (lf 16577847527) (lf 16577847527))) (node (node (lf 9961593097067841052678) (lf 3457359) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 925737) (lf 7527172381168909221904) (lf 925737) (lf 925737)) (node (lf 114912858316945) (lf 123157785346106) (lf 114912858316945) (lf 114912858316945)) (node (lf 1135039063399416012) (lf 104463537258516) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 83418980840616371454885892) (lf 9664225296) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 864792845361676440) (lf 9371846792941266337816) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1630359) (lf 8855337980866691924032) (lf 1630359) (lf 1630359)) (node (lf 16443662517) (lf 130853024677926) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1597587) (lf 17114833121) (lf 1597587) (lf 1597587)) (node (lf 105014032031887) (lf 16107044931) (lf 105014032031887) (lf 105014032031887)) (node (lf 57729796874309) (lf 98966650126366) (lf 57729796874309) (lf 57729796874309)) (node (lf 876645) (lf 1004403882979688484) (lf 876645) (lf 876645))) (node (node (lf 92919001391241) (lf 3195173) (lf 92919001391241) (lf 92919001391241)) (node (lf 7046766601) (lf 756683904920027152) (lf 7046766601) (lf 7046766601)) (node (lf 130306960629901) (lf 9298023796645367906344) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789404841) (lf 7674512144379207122956) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892837519) (lf 3440993) (lf 13892837519) (lf 13892837519)) (node (lf 1089973376486105250) (lf 918817891967795224) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 8855446076609906966672) (lf 138551887888456) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194319) (lf 828760198708920370) (lf 16175194319) (lf 16175194319))) (node (node (lf 1677910023) (lf 92369915805724) (lf 1677910023) (lf 1677910023)) (node (lf 1126004372998078618) (lf 918821190502694940) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777865) (lf 9371900858127027437632) (lf 1777865) (lf 1777865)) (node (lf 2023655) (lf 107764488110136) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10000375941) (lf 1144052859925168320) (lf 10000375941) (lf 10000375941)) (node (lf 864779649745617040) (lf 1144016570873266234) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128107668971721) (lf 7084387480700872769566) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990851) (lf 14966882372) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3326259) (lf 10403029131) (lf 10403029131)) (node (lf 1400875) (lf 9371657637358869921808) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 112162266251316) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976939) (lf 129751768203276) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 3285391) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 8855193843688383250456) (lf 101716973740181) (lf 101716973740181)) (node (lf 134705007206597) (lf 131956428636256) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584194641) (lf 1062977066146562152) (lf 7584194641) (lf 7584194641))) (node (node (lf 88520954929301) (lf 837759151492251678) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325087) (lf 900818886352863260) (lf 12819325087) (lf 12819325087)) (node (lf 1827019) (lf 9372081006510169096264) (lf 1827019) (lf 1827019)) (node (lf 1108019664322756792) (lf 127556503011396) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 11208351879) (lf 11208351879)) (node (lf 125906229469349) (lf 1008916280780783688) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 9371846796239801221150) (lf 13758980235) (lf 13758980235)) (node (lf 15638241477) (lf 720654014831771656) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167620109) (lf 3178821) (lf 5167620109) (lf 5167620109)) (node (lf 11476983951) (lf 116557896908816) (lf 11476983951) (lf 11476983951)) (node (lf 62127843434513) (lf 9298023803242437673012) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194661) (lf 114358739402766) (lf 7584194661) (lf 7584194661))) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638497305) (lf 138548666662936) (lf 31339638497305) (lf 31339638497305)) (node (lf 974919) (lf 9371864826031473524794) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 127554355527716) (lf 16846332147) (lf 16846332147))) (node (node (lf 7969822190145161576596) (lf 1135014319756378152) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1630403) (lf 1008908577555300380) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 9372026976508780085344) (lf 8389369941) (lf 8389369941)) (lf 16846250171)))) (node (node (node (node (lf 1138821) (lf 14093884496544365527102) (lf 1138821) (lf 1138821)) (node (lf 10478164980977407000588) (lf 13423370312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 1135020364117164060) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 116009215361044) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432583) (lf 3391773) (lf 84122371432583) (lf 84122371432583)) (node (lf 2751782921) (lf 1144046257687216240) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871749) (lf 113260972589096) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 107761266884616) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3391829) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362412049) (lf 8265060158517142978576) (lf 4362412049) (lf 4362412049)) (node (lf 123709085573265) (lf 109964048269376) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826572574799) (lf 129752305074196) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516071190661) (lf 107212584484888) (lf 99516071190661) (lf 99516071190661)) (node (lf 11585104751532957843482) (lf 8855364980474223640600) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973385289) (lf 8265060184905422045248) (lf 5973385289) (lf 5973385289)) (node (lf 16443547861) (lf 107763548586026) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409359877) (lf 2089153) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 16912449603) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135754527527676485877828) (lf 8855247890182446678046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892581) (lf 1004403883113906214) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 3162407) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 918813493921284112) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898132620) (lf 8265042157312772997160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145189) (lf 1062937482385784844) (lf 16175145189) (lf 16175145189))) (node (node (lf 1140973581) (lf 3539297) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 86871619387416) (lf 1482805) (lf 1482805)) (node (lf 679955) (lf 131955086458956) (lf 679955) (lf 679955)) (node (lf 16040911055) (lf 1062950677867495480) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671562903) (lf 109964249595932) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 810740295393411100) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 9298239982621621616704) (lf 1007709) (lf 1007709)) (node (lf 2023657) (lf 130854232637496) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 8265006124671624741008) (lf 918839882200670272) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7969930299079227113608) (lf 9297996769550045495326) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876069) (lf 15571083368) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578863022218) (lf 7600815242275805528080) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8781650092566125265038) (lf 138550545711156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7181262891) (lf 7674728317161321299980) (lf 7181262891) (lf 7181262891))) (node (node (lf 88520417976457) (lf 3457393) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973625493) (lf 7379508360984463310872) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406084) (lf 139654083887216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194349) (lf 91270471270436) (lf 16175194349) (lf 16175194349))) (node (node (lf 101715094462601) (lf 918841536971112478) (lf 101715094462601) (lf 101715094462601)) (node (lf 1144019871287689374) (lf 1144013269854748700) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2056403) (lf 9298167931624653324364) (lf 2056403) (lf 2056403)) (node (lf 8389615675) (lf 129756331606096) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 7305658333200028598407) (lf 3244303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1026913085091496068) (lf 927853686511222860) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 8265069173412979130398) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 7674512142180183867400) (lf 15906676901) (lf 15906676901))) (node (node (lf 79174300680324) (lf 3342661) (lf 79174300680324) (lf 79174300680324)) (node (lf 16040419471) (lf 139647641436176) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192781) (lf 8855355988668131672116) (lf 62128917192781) (lf 62128917192781)) (node (lf 8389501029) (lf 8781587005880947834894) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (node (lf 1405154423310975000) (lf 7527109335172172431384) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777875) (lf 9298113878533520130106) (lf 1777875) (lf 1777875)) (node (lf 9224480056519836713138) (lf 8707745998485074772004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269787) (lf 13087703092) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 918839882200645660) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389369885) (lf 122606285029384) (lf 8389369885) (lf 8389369885)) (lf 14020088513050675347548)))) (node (node (node (node (lf 1138823) (lf 17114816751) (lf 1138823) (lf 1138823)) (node (lf 10551960982613777399830) (lf 14227767331) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893181639) (lf 1135030259721961500) (lf 13893181639) (lf 13893181639)) (node (lf 1585320401457348688) (lf 122606553661476) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110511187370119) (lf 3522845) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825541157) (lf 5829855753602429288464) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323589) (lf 138549740404776) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129453998121) (lf 130851011411976) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124972175) (lf 3424599) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369155863667081232) (lf 8855446040869469945872) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 114912724066449) (lf 123158187999296) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503521126143666995278) (lf 11007164452) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 810731505810817156) (lf 900827138058944536) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276699) (lf 8855446045267516456984) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 7822347334334842257472) (lf 5973286937) (lf 5973286937)) (node (lf 139104664330421) (lf 130853293113386) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630618117) (lf 2072801) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954585) (lf 17046683715) (lf 123705863954585) (lf 123705863954585)) (node (lf 128106595147973) (lf 109961766567966) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876131) (lf 14966669354) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 3326247) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160357) (lf 1134986279256293392) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028331806735) (lf 8265060171711282511912) (lf 61028331806735) (lf 61028331806735)) (node (lf 15638241449) (lf 91268860657676) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435957263) (lf 3260771) (lf 5435957263) (lf 5435957263)) (node (lf 29140480991253) (lf 7600770210677578252312) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 123159127523406) (lf 1728659) (lf 1728659)) (node (lf 62129856946281) (lf 13959954512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 711652314142883974) (lf 131954482479132) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 69823216705567) (lf 927833887449874460) (lf 69823216705567) (lf 69823216705567)) (node (lf 614427) (lf 8265060189303468556360) (lf 614427) (lf 614427)) (node (lf 2007257) (lf 8707908139066776682552) (lf 2007257) (lf 2007257)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 2617319431) (lf 2617319431)) (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 8560262142083443753096) (lf 7600923336363444011038) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258149) (lf 15973638254) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3244351) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2885984269) (lf 98965710602256) (lf 2885984269) (lf 2885984269)) (node (lf 53331750412365) (lf 9297996781644673400884) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726059) (lf 882793497424855054) (lf 15906726059) (lf 15906726059))) (node (node (lf 720655664502898824) (lf 3277173) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098979476296319140) (lf 102264782405656) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 7600923351756606799930) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194321) (lf 97867541135396) (lf 16175194321) (lf 16175194321))) (node (node (lf 101715094446217) (lf 1080971123556745246) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575609) (lf 13690830876) (lf 12953575609) (lf 12953575609)) (node (lf 2056347) (lf 8855446074954330406990) (lf 2056347) (lf 2056347)) (node (lf 17114833147) (lf 130857453863016) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13745036271621) (lf 3391763) (lf 13745036271621) (lf 13745036271621)) (node (lf 1324080283297005574) (lf 1008919579315667022) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 59928551710733) (lf 9298167906335885885470) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449944167) (lf 6125057697579801018376) (lf 7449944167) (lf 7449944167))) (node (node (lf 112159649513604) (lf 3539273) (lf 112159649513604) (lf 112159649513604)) (node (lf 16040583311) (lf 9371783738148436525072) (lf 16040583311) (lf 16040583311)) (node (lf 53331750363153) (lf 9298167918430513791028) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639757) (lf 1062937482922655764) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 9371783742546483036184) (lf 12953526453) (lf 12953526453)) (node (lf 1777815) (lf 9371954898024021098554) (lf 1777815) (lf 1777815)) (node (lf 68727329300565) (lf 101166210285606) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3959660571) (lf 1008913530995081268) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 1135012667535654940) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 14832804045) (lf 14161084424) (lf 14832804045) (lf 14832804045)) (lf 1711436585663037532)))) (node (node (node (node (lf 1204363) (lf 140204310388927) (lf 1204363) (lf 1204363)) (node (lf 88521357615247) (lf 15033720928) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893165191) (lf 7379454321087469649950) (lf 13893165191) (lf 13893165191)) (node (lf 15101272225) (lf 1826976) (lf 15101272225) (lf 15101272225))) (node (node (lf 110510650499205) (lf 3473695) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728185999397) (lf 7526956208386795044880) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306155323533) (lf 7527136365566029725736) (lf 130306155323533) (lf 130306155323533)) (node (lf 13282160193960348811304) (lf 720654015100207116) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 13892706443) (lf 3539291) (lf 13892706443) (lf 13892706443)) (node (lf 11289920812058490978322) (lf 9372080975723843518480) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709085524113) (lf 113263120072776) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194347) (lf 11141382182) (lf 16175194347) (lf 16175194347))) (node (node (lf 954862087250813060) (lf 1080971123154092056) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816351084699) (lf 9372026936926361485336) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564368537) (lf 9371873836529263165504) (lf 14564368537) (lf 14564368537)) (node (lf 8523800691) (lf 129754318340146) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 9463472261) (lf 1974497) (lf 9463472261) (lf 9463472261)) (node (lf 106113677861009) (lf 918841538850160698) (lf 106113677861009) (lf 106113677861009)) (node (lf 128107132035269) (lf 123155906297886) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892515) (lf 14966784056) (lf 1892515) (lf 1892515))) (node (node (lf 5033271307) (lf 3162419) (lf 5033271307) (lf 5033271307)) (node (lf 1044936279962468516) (lf 6862900443329807499280) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100949364644900102929465358) (lf 9298167911833444024360) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789159081) (lf 104463000387596) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5435957257) (lf 3228009) (lf 5435957257) (lf 5435957257)) (node (lf 64325255864357) (lf 6641584554839210524696) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 123159530176596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211049) (lf 16375873652) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573011789929414664) (lf 10603487262) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691405471) (lf 1134999473395925020) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810643) (lf 9371873840927309676616) (lf 1810643) (lf 1810643)) (node (lf 1908953) (lf 129755123646526) (lf 1908953) (lf 1908953)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 10134560903) (lf 10134560903)) (node (lf 1400995) (lf 1144019869408149568) (lf 1400995) (lf 1400995)) (node (lf 5302214667) (lf 9298023791147809767454) (lf 5302214667) (lf 5302214667)) (node (lf 7852564517) (lf 5239505895649074839560) (lf 7852564517) (lf 7852564517))) (node (node (lf 15944059559941) (lf 3440961) (lf 15944059559941) (lf 15944059559941)) (node (lf 892965) (lf 105562780467216) (lf 892965) (lf 892965)) (node (lf 62127843434569) (lf 7600923348458071916596) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846250155) (lf 8707601871202370748430) (lf 16846250155) (lf 16846250155))) (node (node (lf 936836693155233928) (lf 3187075) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1098979476296204436) (lf 113259898847256) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 729111) (lf 9298023806540972556346) (lf 729111) (lf 729111)) (node (lf 16175145169) (lf 8707691955289546227748) (lf 16175145169) (lf 16175145169))) (node (node (lf 119309428072601) (lf 11275624488) (lf 119309428072601) (lf 119309428072601)) (node (lf 1597507) (lf 16107044892) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 9371954912317672259668) (lf 6510321741) (lf 6510321741)) (node (lf 17114816755) (lf 8560172060188781084734) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40134926016521) (lf 3293461) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503532199) (lf 1080980471888609364) (lf 15503532199) (lf 15503532199)) (node (lf 59928551661581) (lf 98967321215016) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 8707601867903835865096) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794827) (lf 3457357) (lf 43432789794827) (lf 43432789794827)) (node (lf 130854635782286) (lf 8265006115321614434320) (lf 130854635782286) (lf 130854635782286)) (node (lf 101553901350691461164236816) (lf 109963645616186) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104127590605) (lf 91269397528596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46732801155093) (lf 878285499884830736) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288604825) (lf 8855301930079440338968) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827015) (lf 7527172407557188288576) (lf 1827015) (lf 1827015)) (node (lf 13724904574675183108148) (lf 107763280150566) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12550660251) (lf 1144021519816441908) (lf 12550660251) (lf 12550660251)) (node (lf 125908377215173) (lf 1008916274136809500) (lf 125908377215173) (lf 125908377215173)) (node (lf 794719) (lf 1004380791624548364) (lf 794719) (lf 794719)) (lf 16980549853))))) (node (node (node (node (node (lf 155659) (lf 69826975227967) (lf 155659) (lf 155659)) (node (lf 10478164980977407000588) (lf 12885426211) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412634141899923931268) (lf 1135019264605519900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827023) (lf 1004392886386851854) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869319544422404) (lf 3490073) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 1135030264486920288) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082885) (lf 105564391079976) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 101164197019656) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 3539279) (lf 87420906365067) (lf 87420906365067)) (node (lf 532497) (lf 8855337954478412857360) (lf 532497) (lf 532497)) (node (lf 123709085573321) (lf 131953878499386) (lf 123709085573321) (lf 123709085573321)) (node (lf 1135037413930598604) (lf 107762072190996) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190675) (lf 13087408144) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 8855355973274968883224) (lf 1531963) (lf 1531963)) (node (lf 2023575) (lf 9298059838636526469184) (lf 2023575) (lf 2023575)) (node (lf 139104664576181) (lf 8560226090190170095654) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7158066364012550996100) (lf 17114833089) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 16107724912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 6862999530218191224862) (lf 44535120437257) (lf 44535120437257)) (node (lf 942181) (lf 14161313828) (lf 942181) (lf 942181))) (node (node (lf 110511187435657) (lf 3227941) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335525) (lf 810727101253779472) (lf 101716168335525) (lf 101716168335525)) (node (lf 8707854109071898132676) (lf 9371810772940340330536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257865) (lf 8707529812508821061644) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600770206283894702214) (lf 3473761) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089970077883973778) (lf 1008889885857382424) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8855446076609906933904) (lf 139651399532616) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718443) (lf 11946688562) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563219) (lf 1335324) (lf 2080563219) (lf 2080563219)) (node (lf 1126004372998013082) (lf 954849988058529820) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564270233) (lf 8855446067257749012544) (lf 14564270233) (lf 14564270233)) (node (lf 17114783987) (lf 114361557975096) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 11074117765) (lf 11074117765)) (node (lf 1008894837821472912) (lf 1144021520219095098) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 119311039013001) (lf 7379535385880762466334) (lf 119311039013001) (lf 119311039013001)) (node (lf 1990819) (lf 14161674320) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3178809) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 92368640737296) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 116560312827956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742795) (lf 130851279847436) (lf 7315742795) (lf 7315742795))) (node (node (lf 88520417992841) (lf 3342703) (lf 88520417992841) (lf 88520417992841)) (node (lf 99517816152213) (lf 98966247473176) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 138553498501216) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584161873) (lf 1071984265401319528) (lf 7584161873) (lf 7584161873))) (node (node (lf 84122774184073) (lf 878304192522305566) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325179) (lf 918833285130780700) (lf 17114325179) (lf 17114325179)) (node (lf 2056415) (lf 8265069198701746569292) (lf 2056415) (lf 2056415)) (node (lf 2056315) (lf 129755526299716) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3195149) (lf 13355835527) (lf 13355835527)) (node (lf 125906229436549) (lf 1135017070347386952) (lf 125906229436549) (lf 125906229436549)) (node (lf 15772278987) (lf 8855355976573503766558) (lf 15772278987) (lf 15772278987)) (node (lf 15638241445) (lf 78074452492296) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000833945388945089052676) (lf 3195205) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040419495) (lf 123154966773776) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395977) (lf 9371810779537410097204) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727060930637) (lf 127552879132686) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 139648178307096) (lf 35737953443865) (lf 35737953443865)) (node (lf 581655) (lf 8855364999165921312826) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 129753378816036) (lf 16443662515) (lf 16443662515))) (node (node (lf 7969822186296669536392) (lf 12080021539) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1663171) (lf 1080966172666970140) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 9372081019704308629600) (lf 6241820701) (lf 6241820701)) (lf 9372081034555501134010)))) (node (node (node (node (lf 1204357) (lf 14093884494345342271550) (lf 1204357) (lf 1204357)) (node (lf 1279072873654419468) (lf 13691805772) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 5302198343) (lf 1135023662652096540) (lf 5302198343) (lf 5302198343)) (node (lf 12986944728738600517712) (lf 122606285127700) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92918464454791) (lf 3440925) (lf 92918464454791) (lf 92918464454791)) (node (lf 7046766631) (lf 1144046259834699888) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 116559507521576) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 114358336749576) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956871) (lf 3424597) (lf 9731956871) (lf 9731956871)) (node (lf 7583834153) (lf 8855355968876922372112) (lf 7583834153) (lf 7583834153)) (node (lf 132505178595473) (lf 112163071557696) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826438324303) (lf 130851816718356) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108257235077) (lf 10939990040) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104749883086422042) (lf 9298086838244058185752) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 5973385241) (lf 8855355995265201438784) (lf 5973385241) (lf 5973385241)) (node (lf 16443547829) (lf 114360618450986) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483101701) (lf 17114734817) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 16913031292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135164195684672269221896) (lf 9297969747952281223198) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925349) (lf 14161330214) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 3211559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 927820693310242832) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854107422429315212) (lf 8855337967672552390696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789388489) (lf 90169349013516) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361898509) (lf 3162467) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579237) (lf 6862900447727854010392) (lf 31339638579237) (lf 31339638579237)) (node (lf 1745107) (lf 138552156323916) (lf 1745107) (lf 1745107)) (node (lf 17114718415) (lf 1098979474886524984) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893319) (lf 116559171977244) (lf 10268893319) (lf 10268893319)) (node (lf 35738356244511) (lf 11274616860) (lf 35738356244511) (lf 35738356244511)) (node (lf 761883) (lf 9372026958916594040896) (lf 761883) (lf 761883)) (node (lf 2023609) (lf 134152767569976) (lf 2023609) (lf 2023609)))) (node (node (node (lf 13221798021) (lf 3260675) (lf 13221798021) (lf 13221798021)) (node (lf 1008911880453030032) (lf 918841539252813888) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560226109437932765320) (lf 9371783745845017919518) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315726437) (lf 15838576723) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3391803) (lf 13624270987) (lf 13624270987)) (node (lf 352293) (lf 8264898028930557345808) (lf 352293) (lf 352293)) (node (lf 8781650092016033906830) (lf 139650057355316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960235) (lf 8781587004781436207116) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025317) (lf 7527082313574408159256) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117540287063797563540) (lf 139654889193596) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 7674593222366639472676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520954912905) (lf 954870333990141982) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581121) (lf 12482723868) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 9298239989218691383372) (lf 1728667) (lf 1728667)) (node (lf 8523833459) (lf 130855843250256) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (node (lf 8412526037914533249156) (lf 1080976073842098252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162635) (lf 9298086841542593069086) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443547845) (lf 10738532360) (lf 16443547845) (lf 16443547845))) (node (node (lf 918813498284261508) (lf 3408201) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819161231) (lf 7379535378184181071888) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395921) (lf 9371864822732938641460) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389501005) (lf 738678309751390228) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013723795) (lf 3359103) (lf 12013723795) (lf 12013723795)) (node (lf 11511056563710483300376) (lf 8264979098121896673304) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1827033) (lf 9371900854828492554298) (lf 1827033) (lf 1827033)) (node (lf 2007157) (lf 8560226089090658467876) (lf 2007157) (lf 2007157))) (node (node (lf 2080612379) (lf 864790095440904244) (lf 2080612379) (lf 2080612379)) (node (lf 46734143692805) (lf 954868679756480540) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101305045) (lf 1004392885984198664) (lf 15101305045) (lf 15101305045)) (lf 1711436586065756268)))) (node (node (node (node (lf 1204359) (lf 17114816703) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399822) (lf 14228414548) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15503794375) (lf 1144037459110920220) (lf 15503794375) (lf 15503794375)) (node (lf 1585320401457315920) (lf 122606687879206) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110512261111943) (lf 3359007) (lf 110512261111943) (lf 110512261111943)) (node (lf 2751766537) (lf 83572547584016) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 139649252048936) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282160193960349040712) (lf 7231979435594699227144) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13892722831) (lf 3359067) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 9298167898639304491024) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 131954281152576) (lf 132506252353741) (lf 132506252353741)) (node (lf 13503584177088541573198) (lf 882795697656070180) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 954846693886673028) (lf 918841536568459288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528610995) (lf 9298167903037351002136) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272277) (lf 8265069192104676802624) (lf 15101272277) (lf 15101272277)) (node (lf 134705544077493) (lf 134151828045866) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483200005) (lf 2072769) (lf 2483200005) (lf 2483200005)) (node (lf 106113677910161) (lf 17047249022) (lf 106113677910161) (lf 106113677910161)) (node (lf 110514274869385) (lf 112160789856286) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 14161428530) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 3178801) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 1143993478645252112) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197523471) (lf 8265069178910537269288) (lf 61028197523471) (lf 61028197523471)) (node (lf 128108474212521) (lf 93467883945996) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1140957193) (lf 3309923) (lf 1140957193) (lf 1140957193)) (node (lf 64324987412517) (lf 8855148807692109463576) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 131955220676686) (lf 1744981) (lf 1744981)) (node (lf 62129856946257) (lf 15570567272) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1253401) (lf 138551552344092) (lf 1253401) (lf 1253401)) (node (lf 1432179870104240158) (lf 954855485616750620) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1007643) (lf 8855355999663247949896) (lf 1007643) (lf 1007643)) (node (lf 2007225) (lf 107764890763326) (lf 2007225) (lf 2007225)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 417827) (lf 1080971125838446656) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 7822284265248361283614) (lf 1663051) (lf 1663051)) (node (lf 7852630117) (lf 15973736558) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3350935) (lf 1155085) (lf 1155085)) (node (lf 7315218469) (lf 6862999522521609830416) (lf 7315218469) (lf 7315218469)) (node (lf 62127843434573) (lf 9371783757939645825076) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846282987) (lf 936836692953399310) (lf 16846282987) (lf 16846282987))) (node (node (lf 7674566190327676371080) (lf 3342709) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1098979476296319124) (lf 105563317338136) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 729171) (lf 7822284280641524072506) (lf 729171) (lf 729171)) (node (lf 16175177961) (lf 101166076067876) (lf 16175177961) (lf 16175177961))) (node (node (lf 119307280490633) (lf 1135014319085289502) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953575585) (lf 13825064988) (lf 12953575585) (lf 12953575585)) (node (lf 9224371956932425629850) (lf 9298167932724164952142) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980599027) (lf 130857722298476) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 40133852209157) (lf 3178773) (lf 40133852209157) (lf 40133852209157)) (node (lf 1324114368224616482) (lf 1080977173353726030) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928820162629) (lf 9298239963929923944478) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 6789140484234552836104) (lf 7047274535) (lf 7047274535))) (node (node (lf 112159850864772) (lf 3244363) (lf 112159850864772) (lf 112159850864772)) (node (lf 104465014505614) (lf 7379562399781945344016) (lf 104465014505614) (lf 104465014505614)) (node (lf 62128917192721) (lf 9372026952319524274228) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 1071944682177413140) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190509587) (lf 3506559) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973658265) (lf 7379562404179991855128) (lf 101716973658265) (lf 101716973658265)) (node (lf 1728711) (lf 9298239979323086733370) (lf 1728711) (lf 1728711)) (node (lf 68727329300533) (lf 7674674288259443916838) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3959676955) (lf 1080962877555081268) (lf 3959676955) (lf 3959676955)) (node (lf 117111747322053) (lf 1144019866924613660) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 14966390792) (lf 16980353237) (lf 16980353237)) (lf 16980599029)))) (node (node (node (node (lf 1335435) (lf 9408965512754617893054) (lf 1335435) (lf 1335435)) (node (lf 105014166282395) (lf 15033983072) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503777927) (lf 7527028273677414498334) (lf 15503777927) (lf 15503777927)) (node (lf 15101206689) (lf 127558315409512) (lf 15101206689) (lf 15101206689))) (node (node (lf 92919001325701) (lf 3490079) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112224777) (lf 8855121781696298680336) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306960629957) (lf 7822284270745919422504) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960214593576) (lf 78074720927756) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10671480967) (lf 3318163) (lf 10671480967) (lf 10671480967)) (node (lf 102816485367955) (lf 810731499300290584) (lf 102816485367955) (lf 102816485367955)) (node (lf 132505178546321) (lf 116561655005256) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192058063) (lf 1071947981517602854) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 1135014318682636312) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 9372080980121890029592) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 8265096213702441074752) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 130853829984306) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10000343173) (lf 1974465) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 1008913531397734458) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455598217) (lf 131951999451166) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 1044957721445335096) (lf 1990891) (lf 1990891))) (node (node (lf 1812062219) (lf 3195187) (lf 1812062219) (lf 1812062219)) (node (lf 1044928033423917192) (lf 7600770206279531741200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 9371954888128416448552) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15638012073) (lf 107761535320076) (lf 15638012073) (lf 15638012073))) (node (node (lf 10035389073414974177288) (lf 3309929) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 92369177608216) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 131955623329876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584211025) (lf 936853186835775550) (lf 7584211025) (lf 7584211025))) (node (node (lf 10330573028832560988180) (lf 10940039198) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575583) (lf 12080021532) (lf 12953575583) (lf 12953575583)) (node (lf 1810635) (lf 8265096218100487585864) (lf 1810635) (lf 1810635)) (node (lf 1908921) (lf 130854635290686) (lf 1908921) (lf 1908921)))) (node (node (node (lf 11208302727) (lf 3227913) (lf 11208302727) (lf 11208302727)) (node (lf 1466531) (lf 1144021520621748288) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 7600959365160463040542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6778560549) (lf 720652915320127496) (lf 6778560549) (lf 6778560549))) (node (node (lf 1946296333) (lf 3506497) (lf 1946296333) (lf 1946296333)) (node (lf 892941) (lf 109960827043856) (lf 892941) (lf 892941)) (node (lf 44535523123217) (lf 7822284277342989189172) (lf 44535523123217) (lf 44535523123217)) (node (lf 15772246187) (lf 93468018163726) (lf 15772246187) (lf 15772246187))) (node (node (lf 936836693155217544) (lf 3219847) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1515577) (lf 116558433779736) (lf 1515577) (lf 1515577)) (node (lf 974931) (lf 9371810782835944980538) (lf 974931) (lf 974931)) (node (lf 1085498367919587536) (lf 104464611000356) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 119309428007049) (lf 13087604776) (lf 119309428007049) (lf 119309428007049)) (node (lf 565315) (lf 16912449564) (lf 565315) (lf 565315)) (node (lf 8389402717) (lf 9372026969911710318676) (lf 8389402717) (lf 8389402717)) (node (lf 17114816747) (lf 8560226103384309628990) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774343) (lf 1144030866671910996) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939109294114947140) (lf 7084360464600666636328) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 6789149491433807593480) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961376916589078724614) (lf 3490125) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130854635749518) (lf 8855301925681393827856) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858317001) (lf 112162668904506) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167116) (lf 93468420816916) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46731190509573) (lf 107212047613968) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526441) (lf 9298023787849274884120) (lf 12953526441) (lf 12953526441)) (node (lf 2023647) (lf 7600959383852160712768) (lf 2023647) (lf 2023647)) (node (lf 13724936101521842143284) (lf 114360350015526) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12550627475) (lf 12482723875) (lf 12550627475) (lf 12550627475)) (node (lf 117111478853765) (lf 1135017065582231580) (lf 117111478853765) (lf 117111478853765)) (node (lf 778319) (lf 1004392886252634124) (lf 778319) (lf 778319)) (lf 16980484317))))))
set_option maxRecDepth 524288 in
private def p39635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x457e0bd81bea1cf202c8738612a2bb182c1e48ff08aa306442a8460f8b2213cc307515b822a401a8acc5330bad455e34186c0a2ab3f9c01351538a1e13328a8c1790411453e2b381bca177199c13550a183de1f241da8209214242ea8a6c209214225ba8a3c60b228d452e0fc8026a293164427a8610a28f0ef47f851458bee1542881c117200d43762f090dc9253044c127489791b2237c4b8892b112e24a48818214a11b14bc8465143a1ba068c49682151143238c45051419e523cf419e8f14a27f17c428c8620a27b17842c990dd227706fc89cc9251107256c44151378f4a1e84325513592e242ea4b1c96512c61fca899c8d911be25c44958897125208542d78612a15742ac10a51318c160f147f8510f8c021784887512f8c1644b61e2909ea1e743cc44b512b8fbe1f743255129808a065400e80f4a24f14cc3ee876ca08314bc82051258c121f841e4881ea247045426451218a5e17d42a84fa79f4e0cec7b1511f8a5e15422a6c3f70a99447628284610951446e2ef85fd1242258430a87450fe544663308700a22f14bc2a65115925624a2889c6cf0e964252888c16b0645443e2c990e90c2544360fa8208a21742b4440510983de068c8528214a20f068c8685105836602de20c8588816b02d400580b6a207157430951018f061e3487fc7270e56192a87ec07b085d43ee3c2878f0c9543e60bd90b98a5642e287bc7cd0fe143d62d481e4a1e3180487850f392e2248285dc601217543c6309892112e242ee44b896f2175435e30090d6a17b17b485e50ef92d624ac4498208a1db07ec0838226a1d73fbc874c3d3125224ac46f50e7924243964b8896ea1c724847f750e18f6e0f6a86fc2c90c9542f61d990bca1bb164c30950db901625bc4b888d907a543661d9860321af177c85390bf12c6156c4b289230c25435620a8452a1a725944b150d18c060ebc0fb8214a19f259c4878540a19b248c7f750cb922624ac4b587f0a1931fc4863d0111fdd42de2d48381216d243e4ad890ea18b179c861c52b0b161504860c90d1fdd42fe30087c9214e202c4b1896512e542f630087c9214e258c4b2889912e642ee10a8569101542e62a0890f12b6223c10450b7846606b40f250b58fe2184c808d01112c542ce297878d0dae192a858c76f0fe1227e495889ea15f404c10450ad92ca2232855c3d32153225c4b888d8a14f1f243f850a58412428e44b90a192e2222a84fc1ad1fe11c263028708a13b103c217509b8bea0fdc2a748ad810a1a36456895d10b51a2e346868b0b11255e12d868d12ad426602280f4910f24ac4435097818e03b284ac6610e05424612e9090a1271b54848c0c7059903de06885d681e703cc00680f6a11f16a43d187c48697097c0b5834b207542362f78550a117169435f87c4a1130f7c23e83f4a10f175c7f3848f01e9421682988a2a10703d4840c491094a175a83fc41708a541f60b5907b808a065283cc419004d41de1ef853b07e541d61d78c249fc3097c7f050738b3216224abc06b05051b6602686d890af215c4ab493d9172256449e50718d9e1c02837c20103fe009a433c3bb07410dae1b588ac9093257c433436b9092231c1b54847908e002213bc2530cf609da836c1ff074941ae129831aa0d319b438050678cea419639e8698a0c7011c25180f4a09b413418a440b87c6128c205506187be196c29d83f4a0bf16642a84889893e12342eb485990b2222282ec5d10959019e0338588a0b70f8c205505980d6162282bc67d0d8123ae4758955928a255282ac259008e09a281ac2592069414e4ae88aca0970964027867304dd22c682588ac909b2134458505187ca019c26286870841413e36886d30bad4136456895d116d412e42489390d3141263d982c0a08f09643b3867104e2003c193431982c60c6245ec8bd12ba231a822c3e3009e19cc203504387c6013c3398408a083166c2a9487d84a609da429c18310a621f245fc8af0963257c45f44ab896216fc255503f88ca12b281ec5a708a521a643488e992b223a281dc767065140e612c804f0ce609b2453c959114d40de36f80d3059940d633887670652003c1384933909a24cc31547098bde165c31047058e0a18bc384503392e2225a818cf6506823c2a22ac05508a940be06985d691e7253c479502d8c0a167c28e8620a0570a3c1438e7aa053181428084610991409e30390028883110421a85889f6b1d1c3a28fb4a04b1b5c39850238fca1f8c32550219fea08bc80fc1fb004d115633b8278889f11542b8844e8db30f8c2a5866f08151b5e36c86d70bad40762d381e6a037169c0f4490d92461a7e4b2890c8d3b1a7c311869ca03307ec06a50178bce14fc103890f12b6223a80ac5e1040e1844809c88d20232594491500f88b21202806c469099d402e30485891026175a804c3770322079a2b1c5690ac6202a803c607082a118427f84c8a00b18142839003882a1332800c4151fff181428384c89ffb1f6c4004ffb85da0e9a7fcc5a903d13fde40583a3913e24ac4bb41eb83ea0e2a0f0c1eb0aea07821d0c3a30baa0e827fac1b103f208ba7f9c6f50dfa192a7f8c1fd04511cde39d87371fa53fbe2fe858b0bb6184a7f6c5dd09de12027f5c5dd0bfa13bc7f4c5930c1d3f9e06280c90bad3f9601d80311cf93f8e321862f009609c27f0c16b064d) (ReplayFast.packedGroup 6 0x481e35f845323fb160c3e251f58f8a0fa4348842ca2a711fc2d987f2a2a3118426451498912175a89ec5b5041144ce38684b8a2131afc2275105882a112a87cd13921b943260ba9120a18700fc021854ea16701842c450a18802445a844c5c1222d40ae0ba8552a043012c2a950178fd247f280ac783216540262ff920692e316748fa49658bbe43224afc5ed214125762fe913c92b717f489949598c0644224a7c5e721f1225e2fe8896928f182c81049458a56405a4a1c5fd202925062ed90c2926f17b48a849358c0e454a498c5fd229124be305910492571964844491f851a40aa18cc2570631115614984549023167480442178c06085a13ac25304e9185e2fe8616863b095c18e431b84ae0c6a1f8c3df07e10fce1ef83f287eb0f7c1fa44bb8bfe12ea2a0c52b0a8114f6295853c8a8714ac2a146158bfa1852405c6011015084e30182128433180c10c480d8c022032404c601101113063008810897f17fc26044bd8bfe12fa25cc5ff097109862ff84bc84a3094413048f7925623da449c92b1125212e4ac884a90bf256442f491592be2452473c95f11cd21e64af8878914b257c45248fd929e23f22b5c95b0ad521564b2885482cb25940b248fb92ca23ea43ac97110e923364b888cc91af235c4a3491d91ae2502485c8d7121523b646b88ec9213247c484486f923e21ba431c91f10c523264a288c890f7251443d491992ba2462423c95d108d246e4ae894291a72574469486b92ba21aa315c9350c552466497862a922f24dc3154915926218aa2dcc91d0b7123de48d85b890eb245c2dc4855923216e22b5c9150ad5117e47b845e82cb21d40b2400990aa0022427c84f0011212e4258008a41f19dc13cc25304f1183e2fe860e842b180c10a520d8b2618462fe86108a9b16642fa854ca3df06b4114480f8c02203a89fc605227d472e2d391caa0071424801511184be4442830c03920c140ee12f903aa06b0d2481a50478692411a806c607201909c612c827084df0964137440587c61012204c3e308111db6299876c82e714d40b9426b84b209aa136c25904d909a612c82688507096c14146218c0a18822aac52f0aa9153e297854e8aa714bc2a9446b87ce11aa203c3e3080d132630384c888430f9421042cd84ba0b32265c6070995131e30384c6899b181c26644cf8c0e133a40fc609103d0ca612f83288657097c195432784be0c9a191c25f06450c9612f8324845b182c11642278c16089a7f8c60b1fe108a630582288457182c11551278b3e47ba3d3c7a7224d424e12e9092a06f097481b4ff58c163fd2905c5a50d721f12117c60b045d482620b8588a40f084c2da84baa40b105428584529fd3164c2fe81c122723fa2901c4610959480628a844ca3ff181c20a8588a3fb200c3e488450fe21ae43b787c4a3f71a4421951f9867e0d047ab51f7919e22628fac1e503d206248b250ed8c1643b28f9c43b0b1147c606b83e90dc612aa867c779219d47be30285f10a2218828f6c5ed221942e63bc90b8a3d725ac47fc92b11fd433e29585ed219d47a6489896aa3cf07bc10451e58cce1b028f1c7c90bda1fc285ac5fd2169433e3f88181219d43762fe90dc820f041c0868026a3c31c8c89250b98bda42e28efc1ad22b9184e2fe8612a13f181411a909ea3bb180c0d18214a3b7179c0bd910ca3b3136c8d850bb84b242ea8ebc175223d47563ec87d70c95474e2e185d5100123c64ad88f0a3a344e40dd51cd8dee47328e7c55b21b5238e496910d112b238c44a51cd8de2192a8e5c1ad0462029c0f150038e4a400a8e4c11302b925be4b8860112de202a460c9591181471e2f087d3238b07d41da90f1a1e2470e2ae855b1fed470611881ad0c16044c0ae8227011a02640fc901ea37f08c40d6860b022a143c11385d30e4a132a8dec151094d448e30584150a16448a8ddc60b237515462ce8550a3770f2c11450038c16400a8dcc0eb004d400e09290028a7f14ac29f51b78c160eb4089822ca36b42b446d51b38bce46128d8c40f086145d62f59174a35f08fc81651ad82ea45162cd9144a35709641aa51a9830208228ccc35523320d5a85cc18121712146004891f10a1469e2f081ef2287180c8a145518f2a15428d2c1a3037d468e1d983d2a34311942eb519f814e147c0ae519d8a5605d42a0519b924622364b2888d04154666025826ca32f035c103518b8bd6462a489c92b122521ce4718872920325c448051958cfa1cc20e1c03d01d906ee0e1855d037544b630282352259464e2db85ad0411464619c8208a31f06fc44188dca28b14bc8a2454d8a5e153284dc52f2135463602480ec929b253c4a6518b81c2083a82fc52f0bee1e5482f518982ea07b410451458f1245128afc58f22bd154629785f70aa1461e0d6860b0462089c0f481e5020e061c8b2518582f60822855c6032155460e2978550a30304ac10550a9875e068c1e990a921a145fe2f6817922a245f688581be9fef18047fb50db8c02436a8bdc1930316009a8bcc1f522a145de2fb8800a2eb0384103517388c2175a8b8c5d3095d439e2fe85df0f92439a8b7c893125625aa7fbcff7042945b62e085c3074945ae087815ca2d305d41045167814e406a8b2c099011a009a467c965119d458e3d387a90c95238647188e0a2c325d4482c94f12093fb67f685b50415)) (q (ReplayFast.packedGroup 6 0x3941064205840a16bc1074a9d953a13bc27b8b86953b2a7c2768a9ca7d709849f4c5ab0c214f9e2ee8610a7cb0f0c08353e38bba13b430853e180924a5a7f6c92311f642b42f08feca7bf096c12c82bea7bb012c2aa53db8096013c2a753d98bbe184294fd29f11314f5e2d984b888670fa421953d592ea241489953d38b2e17bc9e6d117279a447a9e8c1fd048d4f3e88f911702d64f360268194a79717042e183a6a793147c35e8452a78f09f434753c581c213ac09f53c39fea4f0c11789470ba6107426453c38b0a06cc26493c188d2009a9dfc4cd099616142e9822ea137166484d53bd8da611aa9ddc0450092153a9dcc08f021e0552083d39f020d4ede33082be820f041c80fd39f045a08ac0d9901ea76b04240878026a767026c0478026a763485c15f53af8fda038c97253ad8b26184a9c2c237270948de47d9236a757174425353a9877a07f41d253a783fa08aa9d2c5750b0a1142088c41d022213229d1c00f064d4dc60549370a7433c9c77983351e2947de8fb838aa73f07e40d88228a73b1de44a0523d8bb648f2910c1f924414e6e1de822aa73306c48a353978d36021449fc863127d494e28f9252a72b248c86e517d82f217848be539383f2175a8bed17d22f14e462618524a71f1164130538d8fb60e929c5c1ff064d4e263b58326a46b06cc91a513389d211642079132a70f044c1155385877e4e0e089822ca7030efc116537f83de47729bdc6e726f54df607085eb04154dee3e687f2a6f318fc381537791ee25aa865d0cb0a814dd616682ed0fbe207a9b9c6ef0fe54dc635e851f089d4db69b682cf05b63ada9b6d36d1ea54dbe16782dd1f254db61688eaea6d7012c9b4c67104e11a062d686128cff1a0433f8588a6cf1cc417d53658bb615029acd3591e794d8e4b78610a6c319b4138535fa2763faa9aec3eb0a7d4d6e88a8610a6b33c9c19b8f14a6af396c71483371c714d560fa85ed04154d4e74e81371cc94d4627b8614a3cf17848f3534f82f225729a6c1f504154d2e441915e92df25bc49050cda15a43320cec5f90df6129a0ccc19d001e06629a4c17b12b94d1e0929006a68b4ad425e53438b4a1ae4225532d8bce4cb47f753418a36056299fc875111524462c6891080130fc44768008a67b011c076533b819a009a22fc93308bd4ce609284cea66f1f2486753358daa41a2999d1ed2663404c86e532f82f6179c86e932d924642b48f3532b8642192a994c50309954c9e1f385d6a64b247400453238bb61842990c77921ed4c7e2c3822ea63b07dc1da87d321e14c6e3369319808e09c298bc0a3004d4c5613282bc8d6f1aac35b864aa62709ec15d53118d9e192a987c6b707f2112a986c7e107494c2e36d864aa55303ec9548260a6130b241d3530781f6084a982c68300160a0a981c66b080d4a9638687c921ca4a9440680f9075a08b2980c1ef04294bfe2108588a5fb222c819890125634ac410952fb883a048c81452f98a7610ca97bd1e725eb404c30952f3a22a184a978c0fb1dad4bbe06180eca5db1f8440f52eb882a131a974d27912454b9e491922fa15a434c91752e58b66120a971c96b222a1852970c093035e4af296fc45910e94b763d0876ca5b7161c0f252d98ba612b296bc0490cde102296ac5db0b16139c1f59238a5a70444013523da47a1502968c22f259f046408f8026a493140c23092488d8f1b1c43a52cd8e4a24d2965c27b00d94b261c192c7814a0782962c0a503d14b0e30585830aee207c10f85d6a58315c42c281e6a57f1ad432552bd8b520e0c0f352bb8d7a147c22782c3009a4ae6339905aa56f161c0f452b5920a249a959c1ad03d14ac62b384baa55f135490a52ad87d21142955c70d097a09842b392a98b6a084a953c4150a494a9687289010f921c34404856509794a8e3678702a543017c15e529fa15a081a389c93912361c4a93cc0e124f14a763858808a537012420351e9a3d21fb294cc725098d4a5e06180f0a52b23c4217514f886610c429d914ea527174425752918b321e341fe9116a51f03e4117528d89064a2e47e8890a5131afc35a8406a50f005c0ca5285920a227205bc063016d4a0e8ea85d6a33b1dbc8ce52818f92202293fc69108a149f6253927b8186463293cc5eb215a23ec10385b5090149de02280eca4eb118c32552738b662022938c5b7101549be16383a6a4db3f9c078526b873e175a934c1fd045d499e01f80aea4cb00740ca52638e5e132a930c59b228a1e240ba9117037a0fa42b3842ea3af1dbc8eb525f882a132292ec4650951496e20784ba922b1a6448a893aa4b315d411752578cd21c0292ac4630bad494e05486bd02be0574227804924a3030c07a524f822e132a926c11702b9492e0d181ef0425492639284caa48f178430981ef248b24848198212a487428c109523f815248fa920c8090ad206f291fc5a50d7e481291ec69f1246184a91dc5d5103d24461f5853f08fe23f448852398a7e1a7c91bc9230c2148d60d88026a4671f24405523187922112917d1930fe148b62d286bf245747f4228522992ce1fc2913c6910f89489623084c6a44716d425d490d8c2224342a05221836205ca48bc851122d487e3328406a43b17b487b521b818e03d243bc84710ed486636d82cca42f013c3398270a42b116425c5213a15a24da908c5e12419) (q (ReplayFast.packedGroup 6 0x514401080c31c160bec25a827d239a523417086070afe18142b787c50ede0d24161814d16262afc69c90d91a692afe30386050c162afc63684f518bd2c4e30386090c0a2c4c6ec84f51b79514671185c70b920ea418f825f291a0b84a2894b7029a050c16194d5298d5146303860b003651440a18126a8a3181ca28547589a2299471182e1079e181c2e485c70b8a16ec83587570d621a94400878728ea0ea4a51825f0c96008400983e3094e03c40a19450a8eb0f3ca46906b0b8e16ec532875710021e1c35286b128d2388c303825d05920ba432594519c1612d45094a65a91a51a471182e1079e171c2bf856f28ea5144a1087c50d521afca2d8e57296e05440a18e0b1c922994a65825d07261b543b6864aa9970f3ca4694750ade15fc3e2945128b60b84a5b814305f60aac53bd4cb1c6929963038605096a299453b84f314c51156305946284a7094c22a54d58afa160496554d380be02b2a68c4a30e0d37b614b8dec9bf310ac2128df8a99f053c0764e23879e182430583cd1c45533612e82cd0c82009aa65c2cf1c51532600880f4a8eb51d4a2854c7808e009aa62c3492987394c16e8e28a97315fc2b7874d29715306715804704da19c4a5a54bf808e29d2a5ec2af0ebd527e3338e01808e09b26fec14d04950b861708e0b1c3a523417083cf28d217242e38dfd293e52ec1a38e009c470f3ca3b4e07874a51da700c6090c160f346ffc2e9075137f66fe82db1c0e0b441748e229bfb37f46ff82cf05d23802170c2e1291b38741e7948ca8ef51dc72054b7879e5132a4dc6050c1652b4125506b8c12181471cc6bb108938c633394b685c33874a4580f928d20b8433683cf289a18143058e311c720104a56826c9c7315fc2b794bb06a21f12718ce3d01f251a4170866d04b20f3c19686090c1652743ab8e5728ea396ca5b8df72936014ca5d8347233238e415587631c620f34a2c8387115e12c483554bb8c0a1604305856f28a552e6a3a87c4a917381416d8e2885c338141e782e128a25134a45875d0cce0564a5bc2b72965522ea28944d0c1218142c0860b0ade52d41a48351079a0924a57948aa96b15fc2b787c4a967010413654b18ebe52461589490a95f171c2e482eb07510b8671482e11ca551a6a348e40a95b029412448ab90c622aaa55c6370e0552a6a268e1ca94f38a414b8df69c4b0bdc34487309c3f1a241414e17850a385414382991c2e524470f4df388b21f24a144def9be60a8414a8dee9be7389414b8df2a94b112405854a38b8e171438e86e0a91b0deca4654a183a20922a4fc14728995276a2d875128a1526e1508df6a93318ec1408026a92f1a0c141549580be016c17d5477a8ee182430594939866346c716c3b519f53886a498e21052a38b2a49c28b050e3892a48c683291f017c1414df19be20a1c1468dee9be337c414b8e20a91b18143058248a9171d7c0a981e6a90b0334a4254898256014c04054878b7615bc1a38349223d5216303860b05ca0aec0a38e3ea9070af4a2d82fea10b4214a3054818c0a182ca3fc377049151f613e82bca8f716446c054778c1651dca3cc3b3076230c2a3bc6090c16342c1d78c42a8eb182430287fb108951ce3e490f0a8e3061c124546f875e32128e2c5ed0f9a4712a36c05528b151462e386090c0a16eca288844a8cf181c30580c328cd51ae829887ca8d30f4471e5467828238faa32c73d0cea1a6aa31c2491c39518602c9458a8bf016413a545da0a609d2a2dc67d0c0e1824367874b0e61516633d8278a8af030c093520f80b2483aa2ac1ef0bc2081aa29c1e704914c8e2c59322a8a31e2c400544fa3361852a26c6050c16092a45cc85f1171512e13c869b123a22d271fc05b024d38ae7158e3f05323892a24c33b1ed538ae14a82a31c55511e1aa854b06a521a601a83f110d2039aa22c8ed10c94e1e1df9386a887168c11f913ea883103c26d84baa70f08dc9c3543f847a0f6aa1ec767064d36ee01e8141252d36de6dd8db709b63722a1dc6630cfa1b6c3c1864a9b6713b46d94db589ae13746da4db389c213cc6d94dbb89aa139c6dd54398d9e1bfaa1bc05d038e5042a1ac59b0bee1e2488b471f8e3e106c26354338bea118428186f90802129a941c5f92505110e221866500861022915c5a5245550c62c884db0c2150be0b480cb004d4f662c893d8a85b164430b542b8ab2159c30890f3042950a6270870d284e20242ad85650c224ad425c542792ea25dc48291150972156430854258b3a02640c781e2a84717848748612a6c716442799362a8431ad43e2541f8f8a079c7d9c0430cca110c2034fb19f661d0c7d8541d8daa19b43814f479e921d0c7a3541b808e03d2a0cc011003e03b2a0bc5830ae6114422581530a4939d614c828f054a39d2a0acf91059e3d92a09cf6505b63b0aa08c03f01654fee1ae816b06550b5ea0893fb1d6e0b5c75753fb85b24feaa08cec51ece0b547c9540f845e091aa06c00d003a065aa05c021002603d2a04c49d0a49501e10185d6a80b3d7c16e8fbc9503010453ac66d04d929965408a6509ba29d2486c58b1219500e1198228a80319c413553ff9ec60b6c76053fd81ca037c57053fb85c23d4a9fccfe724ed4fde0498026a7eb4cc48bc517d8b2645f29f9c01d03354fc67f393bb01d94fbe336826aa7db01140cd420f8bd6) (ReplayFast.packedGroup 6 0x434c47d85e90dde4ebaa68c25906a5532e048844ea98f09941ae54c58ce22002a60d0c303c551e61d78d0a9f6b51e47da8c4ea1ab167c28390d4a9773cc430f8fb8a9734b943f954b7a95e3ce2972c5ad25c952d637387eea95f187c7e653678c7a09743219366a9530b343178270a94f0f942988588a9470c7ca4ec1ab02e54b6e2b992daa597043c20cc4192595526e3ab931b05855266287924ca91b10640364fb5875e3ed2a42c05b007a02c24d8c301192126be4d789b1004d520e4d489a7004d022e0c8948281130224000808aa9070ddc963548186ba0d4c3b3832a823b0474806547f937e270c0135477875e2b6aa3ac3c5274d51c608b925f8a16497a115c22d045615d42e18620a8d30ec45f0535d8a1a18842b885750992174c11345e38bc64d727dac3b118853ec67da8fb0a6f717a49bd5375819a4dd2a33c77912c9512612d94989b6f36cc6db4db589c236d2486c5db121914b619f944882cb14b40b250bd83de42f2989c609262532ce3378cb2a80706b4a01541b818e506a495c035125548e62c585db2471451e0d691469bb3165c6ec536b86a24daaa31c3210f4d4f5e38693d710194cb60c0932ca0d71f241d990f091a30e2c46888cf113e25cc83553c1899a132c20e93c0a28f08cc8a350738a5e41caa29c4db081e12e221bc5850aea1af43aa845280c3018421b8420a8a342e42db90cea89b07f430587db0bf2175aa04c1fd044d4d6e11881ad03d243b48b2534388b25102989c53107ca16a43d18588a57f1f4ca1451e9a3d229c43758a8aa1971de486552bba6b625aa8f4c6ef0dd229ba8e6c5970bde445a882c3e707ca143408b84c8a1e70f8c1f385f10a32129a4c4c0e5131139d63f385d6838f071c2c4491f9cea247c7a882971d05406e9d2901aa0d707dc7cfc3b51ed3202c72dc569042929b603c8fe8833b146c0ce43998732175a531c4d11c460674530ca6109aa139c5314a6194da136c530419d87c60f9c0ce4e2b87c60f9405385a70899388e1f183e5268538862ed919b2645385e0fa87f49c2b166c2a74e0b870243d2703d211202645e26fccf9f1f5a0cbc7b44df1949e0fac5294def821611a42644ded8bca47a42a045098a1244126ecc5ef0a9d32ce2a58408929f1aa495f47f58b1e253a3f7c7ef0b5a1fd262fc0ab0d7e0b0a55fc61521e6085a2ddc409094d115612694c314ee1b5422a86330b761fec331c83f0e0116ee22a83e30026530ca458a772126171c2e4824d18da0e9418f8c5f018e16ec2b7835d222e065ca1f80ec88ab29dca4580c72986115462f824d18da0f6ca42948305ce09ec84985c70b920e94190831f0daa097455f866288ab0934a4594c314ee31b462f83db08aa522ca618a770daa32cc3ab875b107239246f68e4d0afa15bc2258dd91c8932cea618a770daa522c3038609192632cc72b945b0e62393431687470e0612747244ded8cd653426ecc425191132cea61948b0c0e1814649873f1c920544a044c6d8776424a62fc24d07b2387222ac24d08aa388462f8df088ab11541268def07b231b2655c345074931b66f68e1488ab093422a8c5f87b2385a55fc5c90b8e00f4a3382fd018e009c166831f07491156a488e2a849b2afca45824d295238740a694a6849b0b8455f948b049a321a205c0490cd6102a126ce1d1bb2317c22a824d293616042b7944d03d10936302860b049a3872331c2c305761a0c13d864b004e198c022835c88ab0b846ec8df9195631b412f831f08aa282c013445588aa0294170845501d237642c0856f03d205446598e4888ab181422a4df98c0a1604305856f008a026c0f394629957376455f808f262531b66ec8abf18da32ac17182bb2952053470e4dd9a9023872659c6070c0a344468a84d51a1d2afe302860b157e3874a3f8cb299731c8438e864a99672afc70e8cb3293652ea659c347196631b265bc495208932ce6598c5f8c12182c62f4cb386a22afc65985c70b76200483594b499670d1c2e385c9074a52bc2bf83510eda2afc132825905c215f436a82e31416192c354868e995717242e38e0698db17242e386090c160ea462fc3cd28ed2afe2b790390b762afc1a6854f069e0b846898e131cb614ec7224abf98be2afc1364c5f8ce2199ca5a4abf80960104a5d8e1c94cb0d1c1d242e19c3a0f3c302860b0496523455f8e5714ca0b84303857d0c0a15bc0a681510286392470584b518da32dc62f8453089a32ac3ab84a3197213b46594cab85c229940a681510afa15bca468e490286382c55f8e57096a31b462f8453293e530a62fc6070c0a32dc6558c5f09ce40e465984a3298531b66f7949f2981317e30385c50c0a16ec65b8cab09ce13cc6fc8cb31972129c3ab8e4c957f5234a348e23079e52bca4e94b9298a52d2532d48d28d20b841e78a6518da317c1f194b7029a05449b88e49157e395ca4e82f1058131b61e786050c16092c2e38e230b920b8406383a914ca52341e786050b02182c2b7814d02a203a4724824903ce20441a392bb05862afc3a88e5698bf31b4a468e2318be0b841e786050b02182c2b794b7029a050ca6a8027008a514a636ce23079e172430285810c160c7ca38817298bf17242e38b1384be09741d44abfa91a51a41e79475157e0b8ca4d82c0957f299438584d128ea1d7c71182e10b92171c1d4825f0642)))) (q (q (ReplayFast.packedGroup 6 0x1c2caf3495b8ce21e62340c3b311b2237c4ad90e5222a1a042b1562386be1f12b10c2df1d5d587e4908614ac3b199cb0dc04b04e1586613e82c0a27344e40de56178daa1c02b0ac6690f3147de9b491f704e1584e3f187e5129e408c3d287c4ac230f9c1f184aeac1f1f243f9560d8d760b0a750c1371d41582e29a8533064d582639795e6ac0f199c8abc2ab22ad1dee4a9877aa7af203c2b293d6ac0b1f2440655c3858e0352a77c46129dd56beae195af1b09570e27995c2ac07253c16154c786e2531a80bc5a5202d58062cd9120abff1ae42275557a76a056238dc7e50e36555a911c901206603ec10c82170ace488aaabc60708c2140caab9224abfb1cbc68055d786ee575a07ec0fd0e22245aa6cd49705fd1abe28594d88d471abc35155fb808e53ca351c6a30c9557e623280d4a64f14c499355f78bbe1fcaafac1cf05815456a8a8920abe72bdc2718d7eabdb57b457b84f71b0957c67ec82d31f2d57be27a84db15f557b627a84f315fd57ae2ef90a6a9a3097ca6855e9812a4072af3c1170a0a579623084caabc71f34af0c5df2a92577e80887f28a7b176c29e55dd8f9a576e37487f2abb313dc2718d36abaf02ac80e54338a061c7c1f29224a6531184994471f8a5e181c23085030e3e50ca8b9c60722e54ac627180fb120240cc2db85b325615756201854ea55703ec95555cf893a124426352a9ab9e4aa2ae9c69b07e2239c49d52a989c64aa2ae8c0fb2552573e2b384bcab9b24cc46a55cb88c213fc97553e9913a40cc482892127d212eaa9cc6070e3e4562a19d4332a714566325902322b1572622c80fb2561571e10992a90b5e2404490920ca7d72274819890512424faa94ac4db252a50c2ad7c4f32b5d57162828d10a32f4ed48cb52f58bc24bd4a2a55c389c235fa8aac57b035e4552ae0c2730e160beaadfc41b0b114bde2f092f6a9bb13b4a6e52b78ae64ada937d06f24de009a8cbd19702a956f60bd8540ab7705ec8f355a181ae5682adcc01100460652adbcfe701e956d60bd92d4ab67447c2aa8599208956c627984ed1af956be26d8d98a0b719ac82d559fa1b6567c1e94cb3809a32caad6c4f30c2d56ae3398408ab53235c45a55a782ea4432ad2c40f285a248448092aea947061ca5155598b4e063caac55a3a2d2447aad0c15502be03e426884baab3f236c8569192ab3b1784acd5479876651e2acdc89707a556660f790aaab2f1dbc8465595851a51b279fc54d16d9206e40d8f3eab27097c12e83a0a2ef1e548bb52cd822e4b32ac8c17523d9563e088906eab1b1dbcac19120ab17248c85691e6ab1304240ae48f391e646c2ac3c065050556163358669222d560e0ba91e6ab0301140cb4907920e2284109557f837210c2972c66b0e014a2eabd955f25164b92abdc5ed2af555f62c185730d7a5472abdc6ef2abe55e68b787f2a2a314148a855778ede154aabad33126a955ce31b8700aae34ed40aa556f8c861c02865c5e5219555b628a83f7095155ae04d8154aad3445430751438bbe450aab3d4e31241559602d8026aac700bc1284d6d825a082a607cc0f17fe0fac6034d639ac235b46b154a383fe528aab0c5190e11254e48c8952aabf17ac072820aaabb0c5c1c5555b8a3612aa429c16310a51e5e3cb91f7880215520b0c16102c647da8d0ca23144e4684a6d48c386020c1c1848ad090a7214c461552b81be082a3f6c47f2a561fb2aacc3ff21864eec9ed8050a9731b9c2f680e109e2082c448889511fa25b4a5c51f7a3ee4342aabc5770bad55561fb859920f2024422651a1a0de4682aa9c5010c41554628e8708aa9f168c310554d8802473294ad2951249552e32586f30dc3118c16486e0aa93177c3095547875e3422aa2c6ef01c64b94a9f51538bd2454a97ec0fb08b24bf410552ad881a4ab2946c0e1251a4df2aa1c3af1981550622c9532a05f40bc2eb44058cd61012a9fc5e926e51e4e3c987870c9540be3f0902f074e54f636f846aaa7713648075539a046175aa9bc70b25d954d68f58484aa67136425d508d8b2e4232283c59f082a141c226507987ca41e287ec4eb21f954c63358661089535b61f58d6caa5f1c943af552d89e2038c3758482aa570fa43b791ccaa531af43af55278a1a1c22865c17d219554961d98d48aa47094c02a88acaa43135c90a485190a222caa8fc41f0d1d5176a2e885aaa3b02a4229551b9eae3e6419a8f02aa331a2416055178d160a0a9b3c25b26cd39d6322864107ce39d2a8ad0e5101d4ae602792b8aa27012c13755118a1649321c8c25504ae0e42a87c04b26c14fee9fd8354aa1b44449ac550b8c5e18c43f3550982d60ca2a83c6350c861c0aa82d2a1012e0b0a9bcc63126f1540e36a82ccaa0334141da8d48a9ff09f432554fd821e09ec17d521f887a487aa7dc66d04dd53e63b287e69e5b03ec25d4ef580b602b2739cf2d1dea06e473954f78f9a1f246ba456f8ade175aa7ac6690cd61552a79c0c701e14b4e08592d2a9e319c413754ef883a133aa76c50f0e4a493aa75c607082a41caa74c0cd05fd4a8695082c2a9cf404487b54e5882e1a3aa71c8cd07194a8695080aea9c30dc41ed4fe980de3fa2a6fc6ef01c6120aa6ec4d51b31536e5118a27004d4a9e22892a7089d536620a8deea9af045c17f502f8c121f8481783a6a9ab2b4403d8caea75f) (q (ReplayFast.packedGroup 6 0x55b603d8d22aaab5bd42e985c30a2a426cab6955902d258e4074955522f55bd62e985c30a2a0fecb7a56f397ba1784b798612adeb03ac25456f383fa341c4718bdcade3345c1bf8c92addf169422955138ce2544ab2dc6532cb55bb60fe87e107920e9a458c8b104f15bae2fa83f7094d5ba61e58125103e17442ea84cf0b0a08ba45ec333117938e671c87c4adcf06ac0c39270adcb4b3c174939ea3a3474430956e3a072445ab70d0370daa03dc16656df85860b04131827b24dd43a687490dcadbb14942a68526adb7097c12e83aaadb306b411348c391865b5eb6b8ca306162b22b6bc303060a2bfab6ac3af1a0d020e4768865010555ce0d790b2aac718b4ab9465d8cba558ab69c49d0e0945560d59154a6df0ecc0f787c921b642ae2b490aa8e83166c20447378e821cdc7e587351f991d067e78fd50e823f5a7a9d36f1ece0b4c7a956d183f6089ab67c00f065547e61de832a9f5f3ebc7814f999f320ccc19e8f549f333d5c19b8f989f5f47e47d756cd811a029c0e692fea353179c8d451df8462477a891d1230b9647fab65c64b20461e1419092dc917b0db445e96a083bb07740e58588a73708ec9cd56c99202439490a85651011554e2f89552ad8f17b4aed56c589da18529f3d01127cd5b0eb43822ca66705e4999565f8bda597a0f5c7cd03d54bce2ad92f292a70d8c4a9877cad830ec41e948c592e6202a42bc76f23c50d6690e8175062e1dbc1ac43398f9a0ebc0fb90bd12be17b44688f9f02c20ce4b50876312c22314b0788570cae1df2b5fd2550c955af628095e4ad770e0c845527186f643d2340c8d90d02225c872855b24e1470e8e18f9f12414c7e98f881ead7342b4aaf56b7a1a6583ab5ac6f90c954a562c8840f25295ace26a93e72cba2482494c229125208bab58cf3107a23ca2b57c3bb059953d6a7a8555223e128c2cc929aad5b3bcc79e833f1e511dfe32d877ead57199420448eb88ee109c1f8477f8a7641dc475877ead5318dc36056a78d065a964ab828300d21622842d08504a13e867d08ef91ed60ce47aa4fa19f423c0419b8f109f430d0419a8fa0ad47005400680acad431d8c18e40378cba0d0401b8250ad3f0ecc4ac40958b4e41e40138095089944ce0d681e926b63c960a48ef183f2089a4b1cef122223c92481c6e70bda1f24899896312055726480903303de57228b0c50d22c15a760d78231021a089aaacc0a70b4e17d41fb909b0a2a5564226818920f203a492e4b078e8e10ac583569b82d2080ab4cc70d2ce15a5e2ed85dd0bc2300a922c1ef248a1852921d2f50aba490ab4ac25904b60df415d56938bd617b46e6524383de490ca2a5691a15a248c30a4abf83de2afab47c23920595a363298429011251141f8568ba02647b2b44c96b222a4c8ab43c5a907025a160f481e500b600fca17568380825a06333826eacff14d4297819aa70306b41199380a98316740c794c0acfb06b49c2567b835a43b4113815d03f24592a89c3512a2559e6029802b02560212b3bc65304a60fc447388ae9e37138c9114f179e363c5a817c3c903fa1f84304902ea9d353a41664ffb83fa1f847fd91249957299465582bca30716748c1487d851621f2b3ac6dd059959ce7d08f6b065e3ebab38c90121ca49cab37c3a323b959b62f29650ab2f17b485690d323da565c87b566b911625848f6921d2b2f05d4acb56698daa1b441d356679c2a1e62b32c34f29e1598e02f82a9016558867ad828f1e953c6e16e82db1d893c5eb108f669ddf3c6c777853b1e2d598634592feacbf05e44ac49498bba13bc30a45ab9292254448091150c2a185c2d58559097159762ff85dd25bd58e60b48194a1ab1afc05590d4a4e712f4130856524e54d7686e8923215a248446685e10fa60ec40fa838d05a2082a8b0c11526ba08e42df85c30992241e2c2822689831c94af344bf89c657444909639120d086610c82170ace15a42da85b7097e45842604329859a18fc194565b88520fc2b2cc1811d45595e1bd9187a30e07e49ad56558ab642fab29c5e10c2559460bd8958ac6307dc1d78216a9df0eccb184123824653bab27c6b30d4e44aa8e1c1f70fa6470c30b5631a1ca40ccb1855d1920240ccae853eb913a4fac48285590979241e30a86170b56241a911c5df0c293cb691189211e59593649190d32c97177caee50a18f1a166c8504419812e1062965c0a9259551e61b190a89f6b51e47da535d84724d729b2c58b26c914f62c5853caafb147cabe45e38b1a178aa42c141290949862fb9260a29f16548a753f18a5e4fc2835c5df20d550ee12e943aac9340542a652e5a5ca12a2b23c5df126159163969224a9cf177ca739548ac871e242a65641869258fe3b38798ac7b10342b2929d099d58ee2ef95de9f3f07dc87290330fa63e7a942c3b30e1a203a796c0fb09c658bc30b85af0b56156410b92851e5937fe6ff83a4920f157448356398b5e1852483c0fb120e0982b1bc72f2c514aa607d84e32c5e18541d68921103e40cc480870b255158d635687c48887110c02184090cde1f1289ac3b3226958ce2719222ac63085c10c85b70ac558be271861524462482b16c75d0eae12aab15c6a7082e112a9f4c3631a31402627180fb0b2224c4207892127d224048045629878e4bb2b13c4e10c29203e81990e5101a203c2db8e5aac4b) (ReplayFast.packedGroup 6 0x55ea07ec057225a351202bc10b1a9a461c26888c717ba178430a892100ae03e4a778c3f02264bf202bcbdd118e042c6a6924315d203f468396b9187e0ecc0f7805720d6352a07ec10b1a9a2f742f0918709a218544908a23144e3e7c97040578aa234fc9218ae9021635344638bdd0bc2461c268861512461a7c4909033144a2884a5196b9187e07bca1594ef226a085440780570fa21f3c0cf81a70862054c07e81750d2716a41bd81e681fb162c2f090c525ea14fc01a80bb0cb603f4425886d020110c60858d4d17ba07bc46385e1230e134430a8921226a1f3c3e8858b124a23c45118a25144e28842d4837b03d2459c87a806f014a45946918175192602e42178431218a196c1f78693122d5ae60d6823128115a1e3068844acaf06b49afc3c524d13c9679284f51a45461e463918725fb0c1c57451879446289c8c392e1a34230fa922d6f11a0d46862d49656a30f2f7446391871a8a042c6a685e105c2288c51383b303de471c878906b1a0e1f1c6a594a30aa234fc7f78921124653bc40790ad01f21c2c97e85f9248a4f0469b84b523ce391c0ba830123424b846495245a30e35145ee88c7021635340f7906b1a960ecc2a88d3f1fde24848199301033e491297ecd2d17ba07bc46391871a8a042c6a6906b1a96154469f96b91fdd49161bd85a9013206340f35187918e042c6a68bdd1446289c2d1924315d2510c11f8d2d0c4217ac2f98d4b06f65b9c8c38c3f23be035c0ad815f01324ed2921c307118d47fe41a8d4aa3bf07bc1d9820b111640cc87293010ad248ca463cd1706da20664208d4486db0db468b88c7215a434c5ee85e11032042c6a688371a961f243f982df041546ee04f81e6a36f1e448c148c797ba178449188c715d224c469186151e4b13bcaec90071a59231e11e892317ba178430986150b22134469180a702b920665ee81ef03ea30fc8a38d0686db2f7468b810b1a9a0db46838a23144e471c61f81ad04660efcb43940286db345c1b68ae901f22f748a38c3f070216a441b8d4b01be042c6a687c917ba490c0ba88192a92491c490892d033e15a4872887303ce2024037870b027e13d427795d91a46572c696481997ba17842ae85910b1649146918d3f09de5bea394c17522e90db639480f906da2f742f0861517ba07bc2d48381047a24844919033215a084c0cf958303c91ca626887291a46136c08b8d368e5308f45118a270b4e029c1c0916703c216140d5844d009a4ed21b6c113187d042e085882d1a2d04760d6823121da288c513811d014a459464981f92dee089a08ed1cb1a46164411881ad0e522f72085cbdd105635142f0810b035a288c513811d09a2185449190ad060e2ba411891df1a0e44340ba91cb1a4616441b6872983c20d7c8db942286db06b411890ed1e4a459208ecbdd105635142f0811d1a0e1ca430a8923215a2f744158d450bc2047468387290c2a24b4439810b035a0f2493480f923be2ba41b6820502ea0c34649813f00de4af2394c10b23be2ba40d683c924d207f45118a2709ea5764691811b02421ca42778d2c8e5310542d3860908c2572c39388190e5247fc2de853522b2009c1fc80a108990db6085811d1a0e477c0bbc36d15d104760bb811c86db037c5ee417797ba07d44158d450bc217f408581ad0f9a1e8c2d488c706da248449190ad21a64d548f687f3243a035c0ba86e30ede447c69f852b10ea115c23a817686db288caa492231fde164469f8d230a5e47fc69b95d909aa0db457448c79056351408581ad0c1216f42e18589118e2ba411891ba918f10342e185c10796207c117870b01f2131469b95d9268a3c6a43bc1ef01c2136497e410b821620ac6a2410b905a042a0bbc4ad1a59042e3d18bdd187e17840f78a231a2e042c0ba8177075a5b54976872f1a6e21dc5748209215a248c7f78615286234fc26a8d2306db5564696417782ea2f742f081ef0412222c856903312464c042ae95490239042e085811d9042352a085cd170f462f7461f85e103de288c513810b0b1642e47f78ccb1242248c4928901215a434c4788209023a0eb4b6a92ed0e161cac393872f0b520dec87d8d370f8a1a44b6586b31a46103ca2984db0b6610b429d87f0823b28845ee85e11a2e07bc7f78923215a08240bf820b124240cc10b80bb144a05dc98081a9108e231c875858b217206dc180836c8217345c5ee87a3187e178430681ef0c1234fc297859d02162ba41258877112e58bc1e98d3706be0c3439781e121ea324cab985850356027c08e94da90ef2f742f083ad2daa4bb43f0935e821734fcb7e8d3f0b3a2f742f081ef1446225c1e9835f10ee226481990ad1242082cb29922301ae16442688d232ab2029c69692c103ce056426a844d035e06ac69b83ff0216536a43bcbdd0bc207bc44b83d306be34fc2ce81b7144a28849808217033e15740d381a92a92079c49180a5215a324c104820b06c200cc05d887703055bf62ce8bdd03de288c51383ad2daa4bb43978d372202448469684d524462f74b5cd6b912455bee84d8d2cadf302940f356f7861a044c57456f58ede57aa2a0c1bd0a8201ec3b7908b1a455bc60899474a6bf4aa43978d36a54f48b46494a6d86be29b4b784feb9a8a34b45748feb124a220c2c9817526be06f41af806f00f601e46918c930b4a422c35f86d9254d))) (q (ReplayFast.packedGroup 6 0x1ec26f840f085e23bc47a885912664d7a84fc1fd239a423402683e90bde14bc3058ae91446289c445888f1122439447888fd110a34dc4798d2d213e13441e293c2a13f2f7407085eb00ae2d8c24085b308ae175c80087e11a4635342ca807b2c7a10ba84ec05716c6103420a8d230b2a43f2479c5ef0a5e5534b5e917320521a1c8114885912223f444788f100ae2d8c5ee87eb1a5a1534691859500f6137c84e47eb8bd60384a9d454182161dbc5ee805716c62ba469f852b0bce05ec4208d170a8216fc2f985f11a9634b407082051116223c448890f11fa178c69190011a6e17fc26c845909061fac43a81f51a0e17c469685bf17ba015c5b1817b01c20814447890f0bc6348c8008d3709b216844424541821634fc4208d1700ae2d8c2c78bdd02f6179c3b78ae9105620d46a68d4b11e6341c8ed83b11116223c85690e51106243c46d923307a61e6c2b4854091e72ba44158d4d106a352c3e48bdd00ae2d8c0bd85e711e634b40708205112a25b49b94885a13e0d7c1b38885192523ce4798d37205216149af48f39056353441a8d4b0f922f742d0805716c6163c0bd85e7214a23cc1e29269033e457c44090ad0d3e434c102853f23e21fca479c1fd0c16015c5b18a23144e0d7c1b38c93110a137c691908b0af2160c3d287a1261e192cb099254910b015c5b1858f17ba05ec1e292690b0e422c691807b033e161c0de87c5110a1a4447950a58c3e51d284fc05716c62f74447888322be067c9af506b8c02179c29581f523b61f4c99f4f258baa089a085cae91a8a042c69f909f15d23514792906b1a0e2f7402b8b6302f617842c98611124a220c491869f1a2e093ca04819f0b0e457c2a0c35f06ce1504649509f9e4a34fc8358d0717ba015c5b1817b24720fa42f085930c222494441876f077a49a40cf915f037a0d7c037807b00f24a9c691506b97ba015c5b18feb82f617842c988e30c21042e6a28ae91e4a2f7402b8b630bc2164c3088925110623c449190ad0ede042c683811d1a5a1534691807b2c0249840ba91ed1a9504765ee805716c617842c98611124642b40fa937c8217042c68b811d14db20b46a6411d8216345c1de9269036607f4108811c9267067c2ba8bdd00ae2d8c88b911f07d205d40de927900f62346696854d1a45231e2df85d1223e0e9c069917a897345ec88f42b18bee175a08ecd451a2e161c2c2819f0aea0e1c2978ae91e4a2f742f0876f00ae2d8c5118a2714da1f1441b8d4b0f92234415888c70cfa047426484b90bea45cc85090228973015c5b185291fd610f42a9411d80ae04745b142b18d2235145748f2517ba015c5b185e10b26184449288f112424394480876f144a288469b96dd056220242b2879d0f3e0edc25c92af11aa116c69689330a9a196c2168d228563015c5b1870b05fe525c158908b2ada3a3a468c7c91a8a2ba47928bdd00ae2d8c2f085930c222484872880d0e16231cb6e8fb8918f015c5b184cf023b16fc2308feb223d042e6a28ae91e4a2f7402b8b630bc2164c3088923215a0f3c127810b28ea341a085c76f17ba07d4886937d02ea580469640578216231c1e7811d00ae21122d1c1ef20d5015e2d1811d1a96015c66588c7021635345ee823f046a2ba410b8c3e8b4723442d18d3e91a3042c6a6811d1a961f244638bdd0bda015c66590cf0ef2156c85e90bf187e0eb41d8909f1a0d168e463810b1a9a04746a58bdd00ae332c4688d070b464dbc8978c3e8b4717bc2d1811d1a96015c66588c7021635345ee835f06c2324c8528c3f217a085c3b78ae9239a4234a21902d014a013420392b7284142965ee810b1a9a231c02b8ccb023a352c86288d1876259acacb88cd11b607ac1e98331066647b43e7d16f23c5085e2f683b303de4dbc85e91df025a0cfc8528216823b10c45ee811d15d217844688d3f0f9e24c44a48d232c8634b23e7c8d11a7e2f742f087cf124642b48a2817523ce443461f90c5a25e341a3e7c7cf046a35144688d3f17ba04745749435228a0fa40ba90c51a5a252427792e8a18b1f3c11a8d4511a234fc8a281750f1217dc2978bdd0bc20474574854d1a4624c44908923120242b4104910d040a07b42da8d07025a1f6ca2091731a6d23465ee811d15d2015c66588bd9fde060449190ad0fa3037c10247cf918e04741e78835049504765ee88c700ae332c0858d4d106a35142f0811d046230fc1d981ef265a34fc8a2817523ce222c8569033124608542ae8612823b2f7446388351a8a042c6a685e10b52015c665811d187e0ecc340932d07a634fc1af8361228a324c0ba80a523ce07a4445819f20664c0208ecbdd118e20d46a2810b1a9a1784b788d0703ea0ec43e9811d02ea08240b0c88b215a4394491880b0ab6184a07ec1fd035a08c4114405780ae351441a8d4b0216353402b8d4502c2510c6968bdd01fa341c3e981f52af505865ee88c701fa341c0858d4d0fa60ec40fa80571a8a168c5118a2715d21f443e78d4b0bda058461f81ad06f65b9c87a81e902ea063488692cf1116089c46690e503f60e3440694db058a1c2ca4a47d180ae351430f918682c3231c5ee80fd1a0e042c6a687d3076207d40db936f217a257c468830d02c222f207ec8c701fa4bf23e7c057086320d46a240fd97ba03f461f81ef00ae35140858d4d288634b441a8d4b0f92) (q (ReplayFast.packedGroup 6 0x168402b8b6317ba05d40bd8d3f0bde1e4488f417790b2064c2a0411b908203765ee805716c62ba46a29211124642b406e8ccb02f21f4206ec3ed02ee01c402b8b6317ba35142f085932422248c34f95bd1a7e037469685f5124a220c8568ae91446289c4688d07077a234c3c889331fa249a4b6e811b11e5234e6a2805716c62f74908892300e217842c9869f2b7a34fc06e88811a5923465ee85e1114707d4104889182ea22063c8960087db01c402b8b6317ba35142f085932422248c34f95bd1a7e2ba468b888107da332a442c1f52a55220602b8b6317ba48444928883124642b4394c179040a0d8c09b81ba87db015c12780710f223cf20bbc05716c62f746a29211124642b42f08ae9187e04760f7952a81bb015c5b18bdd1a8a484449190ad15d20374085c1ef26f9037602b8b6317ba3514908892315d20384856820501ba01c402b8b6317ba35142f085932422248c34f95bd1a7e2ba40ba81791996417c9d78d4a81bb30fc236805716c62ba4691852900f60374085803d1d1d042e61f80dd0052015c5b18bdd1a8a2ba4691807b08da14a40708eab1cc6093c05a803f008601041e7811d050a3a947668eb11a0e05e41f68251077a228c76588d3076d03765748bdd01c211b4294805716c63514908892d10e6348c03d93c501ba03e45118a2701de48d4755824f023a341c1de926881bb2ba402b8b631a4601ec00a800d015e3a3a038cbdd00ae2d8c5748071187e068c0f780dd02ee042c6a285e1242224844919033215a4604109410b95d2015c5b1817700f6348c03780dd00e230fc3b787291a5a042c893472997ba07bc02b8b6301c21ca469f817b0b1e251403a83e91116141cae48d368e532f7407085eb03de015c5b181a3239a42341f4817524f245d444c8891110a084c47e8d3701f2120422b900082ef03745ee8071187e07bc02b8b6303461dbc57481771a7e1ca469685eb01c223448e6908d07d205d493c9175113223bc4408891110a084c0de88fd1a6e03e42ca8481213a348c22b8ffe91a32ba45ee87291a5a03842f580dd00e230fc0f7805716c635148cd92108e532ba40388c3f01ba05dc69f805716c6068c3b7854d1a46165439481bd10ff05d484f472995d201c461f80dd02ee34fc3b7854d17ba07bc02b8b63034621fc4419033124a4c1c10992111a6e03e46a290290a02423420e92671d1d05de5ee81ef00ae2d8c0d185e702f6163c0de887f1102220c81990ad0d3e2494983807522ea14fc9088d3701ae34b41f48d4508c217c428084a881bb2f740388c3f03de015c5b181a30ede2ba406e81771a7e05ec2c781bd10fe220481990ad042604bc03a417795d21dbc03884d100ae11746a285970bde1884085c841048903765ee81ef00ae2d8c0d1807b027204cc6918213113242b403a8d3f08ba15346a28d2d0e52423203ac5e702f6081a038c76f15d2015c5b180dd1a7e05dc268810b00de01d403d807900e204e46918c9311a2352c3bc8ccb06f2169490348d18862015c5b1858f17ba05ec5128a2109de00249ca41218d7e5bba004c5e7215a1a7c103853f03e207cc32d8008821705dc06e8d3f02162ba40908d1711a2352c536883b1a8929b609295d891a3015c5b1858f17ba05ec4208d4514da1f24268805716c613d427795d92a92348c69684611242249497590e511061c2c920412182ee134402b8b6301ba34fc2c78bdd02f6179c3b78ae90242352c4688d4509ea552469191d112460d7c1b38deb19263534852c7a3211523465ee805716c605ec46881bb110237ac706c82b1a99234602b8b630b1e2f740bd882b1a9a37ac44088d1037937ae5ee805716c6163c0bd85e7215a1a7c86982050a7e583c06b80e107d21b8c2558d2c91a315a44b983d12465048602b8b6301ba34fc5ee817b0bce0484683910d215a248c41a90dd1a8904861e7817717ba015c5b180dd1a7e05ec0858ae9106a351412784ef2bb234b408d812108c2513429a8e0d1bd600fca6d417795d205dc6a28841060e345a0bbc05716c6037469f858f17ba05ec08580f915d228945109323247224b432d887302ee037c468494383e20822468c13f128601d403d807103e207cc004417797ba015c5b18ae901ba34fc9918923215a05ec8c540dd821603e40bb812501b9117627a84ef11a1037602b8b631a8a164c3b78bdd15d228945108d372bb25b749088921124a24b448088f1110621cc8528175217a34b42a68d2300f6510420791b1027e06ec0de845d097a0a8c32886750d3203740d081a5264942f602b8b6317ba48444968873124623ec490890101c211643f59533268604fc1f4840d1a4601bc2cc844ca14b015c5b18bdd2bb2484449188fb1242240469b876f213e34b43f5934307d2348c2cc8552a13f1dbcb0048f3824245ea0bbc76f239a42340ba83e902162f745748177040a22140928d368a83062c967410b8ede042c2a0885995d2216468388f311eb210468b48f3a39a423402683e90b2e23cc445888f215a221487288f111b634dc47a8d2d213a20d46a587cd105635341d8880d24660f4c385879b06be133490f87c491eb288c51396bd0a0220ac41a870b278635346a583ad2c0923ce5ee908d02ea47b48ff4859a11a05d48e683e90bde2f7402b8b6315d2288c51381fd213e08140708d2d0a9a23cc6918d370b2a) (ReplayFast.packedGroup 6 0x45140c9859b0f2a17dc7fe86e31a2e0b8402b8b6317ba43744928883124623ec3ed852f0b2617840388a23144e175c44484571a5a4c0c23f84d51a6e48fc2348c9322f60d9c04881bf240a067c3d6844087df015c5b18bdd0bc20696998910c83431784886400980ae2d8c5ee90f900ae2d8c5ee8009124a4372004c05716c6164c5ee85e100e2243c29f83e9001234dc0d081bd00de069469184150a16081e2d2844c834b2f742f0805716c6164c29f83e902ee01c45118a270bc6109c69692110bf214142308923022212a485680d701d603a41039455004e07d461f8535289a341a0d0c60717ba178402b8b630b2614fc1f4817700e2288c51381a3187e04540d08d230bc634b42fc850508c2132c26481110952129c343857701d603a437e91d52296175a0d0c07100ae2d8c0d18c3f022a15a40cf859317ba142c81396f30e1608bc1d680d91a9a20742d2912281b3545486e40098012345c05fc83702ed00261f78d2317ba178402b8b630b26243c29f83e926ca1dbc004915f037a0d7c1b3806f254d002602b8b6317ba437449190ad0bc2164c487853f001200d4102400980ae2d8c0d281a11246243c9b28bdd0bc2164c29f83e91a4619e432d8a25144202fc00483f111ca03644234243904205da05fc4d5124642b4490890100ae2d8c5ee85670342069495784bb017e090a33cc05716c62f740bb80710b6a115c22c8d2d0bf2145425480d7266201d21f7cbdd0bc2015c5b184db2422248c856913d00ae2d8c5ee84db2422248c85689211202103c2f08593121e14fc1f793650cb6514ca2083ed017e250c12140bf817602fc03a42438a562f742f085fd00e204a402b8b63144a2884425886d04861b2448b87610cf11b262f085fd0d9219e643a81ef01fd090e2c985fd0cf203fc0d1856a82ef01c4094805716c62f745128a211a9617b40bb8d3f02f6163c1218d452a9224844918925120242b434f90d31106464c8f38209040a14fc3f985b503e207cc06b803507d21b8c23e8d2d0956141428a8d371a4651041f685b9909621b407f43ed80a606940de424391ea352c0bb8d3f048617c469683ed1056353402b8b6317ba05ec2f680712d3e30fc8b08d3708b241ac92243ed8c36090e6a580711082345c121823907d9090e5ee8d4b00e2015c5b181771a7e16840bd85ed205a188489f8d2309a214346968d3708b21bbc488417782ee352c03885b9048608e468b83ed987e0fb470648c586c645fa1f6cbdd0bda015c5b1936f2d3e0d8c1f68cca8b7305dc6a588411056345c6a6859700e244fc69687090a1a34dc22c87c90c022f742f6805716c623142af88d31a0e5bc461f81ef076616e445091dc91a717b40fa88752cd523163e485ef0b2e01c402b8b6317ba288c51388d1187e5bc44638d07075a565c46248d1834607bc1d98ff6918f044c08393bb21860552443d1eb0fe505de6a58d4502ee015c5b18bdd0b26552449190d3215a17d46968819aabe16dca9f417780ae2d8c5ee8d451a96164caa4892321a642b42cd81771a0e47b48eb921c82ef015c5b18bdd1a8a352c2c99549124642b40bb8d2d103230fc0f7955e9033166c02b8b6317ba35146a585932a92248c86981770a5e17b40388a23144e182c0fe83c51032175c3e387e1110e1fc43b7911f222e044c0268ff50329221e2cd8791223e064c0838237108920661e281fd0b3601c45118a27110e1e4488f8819002a231a443c05716c62f742c99549124642b46968ccb02f20394102417780ae2d8c6a2859317ba352c2f68a25144205dc22b84611a6e221c665817911a224844918925120242b486988f1126e08148c981f103e6166c3f887f30ede1ddc3b9854d222e348c1f484db081e514c94a842d0d8a01cc0158675122d234602b8b6321ba2f72443c17708ca174c02b8b631a8a164c6a59549124642b44438c3f1102560c5ee488780ae2d8c5ee8d451a96164caa48923215a01c45118a27110205d440c91ed1a0e0ef49184819832645ec91a810d045d1ca60fe85d688bb175449441bb873a49aa0bbc05716c62f746a28d4b0b26552449190ad02ee06ec4489192837705dc4488bdd1a9617b402b8b631a8a164caa4892321a61fc43b7854d1a461fcc37190ad1242240429780711446289c8f682050412479c68380d703da16d461f84af095a182c20185050bae34dc3f09441108a03e41de8237203d05de02b8b631a8a164c5ee852f1a9617b40388ccb02f2552499989231a0e42b486989372326479c0f687f1187e1dbc305859b223e445c2eb84030fc2065442282372731046e2f395bc80e301c45ee805716c606ec665845d1a8a046c69f85e70b1e56f43fa890f0b6e259c3f891fe823706ec665845d1a8a210402b811b09a21c2412285ef0b2e288c513879102ee447a22ec11b00e22f7402b8b6315d217842c990dd12461a7cade8d3f0f2211722a0c90f0b6e48a20ddc11b17ba015c5b18ae902f2150468b8819040a038409c8d2d0376220c49287288377015c5b18bdd02f2046c268807115d206ec1b28c93108235142c984f52bb248f469184151a7e169435f885987ee112a40cc05716c62f7485689230e53437440c454182f20d8c09d8205111e220c09e81ba8237046c68b80dd00e22f7402b8b6315d220d44158d4b1a9a478c4b58893110e1ca466587d107db))))) (q (q (q (ReplayFast.packedGroup 6 0x298c30a943510460e4289dc5e1254d3bde1d78a1312de2a4c69f91c3263a13844dd85db11e934fe3e685df1a7e38ac1d781f721e228da715c013004a008400d947e9a7f4c4c0cf8013004a008400d947f0bbe1f341d781f721a2226446790d316370e3416987f2932b50c44ca8614952706944c8496f834a25bc543c9f5132126564ca84d109c2388c4ce4a7d89aa5974490922292df0694509896f13221f3430585a9035a529c53e8a87124129f62d4860b035a529c3e68fef14fa222c543d0e51a7d29f62d4928f0bbe50c430581ad294e1e6c1f1910d0c2a3c6c0ba84d114fa0ec485f876f0aa6286a53ec98b1c5629aa4b7c96f145d299e2f085db254d298e509943114ce185426884e309c226ec7158b1a92df06944c885a90c1606b4a53879b07c650d451b8a1b0fa60ec44b78fee93eb06b498949bb9426136c2688a631c46299a47ac3e314fa50d454541a593ea069450945638762158c47a8854922b147c7114761881e136c38c81c1085e194c1b389148723138453e43398fa61c3440641a5836e069410883af220e22844bc928f0ec2469c19c8a790ef61f4c30285a11a7e37aa19cc761036e44ec19c927914fd069694781a503ea0e4453c87d313761dec86e85e1124642b44fc820a94f30f8c53f9435152527e649088cd03ea0ec4168838c8ef70f8c53c439187ba28dc3e985ff23b6222c2f3852b03ea21d422d90ad11b6223c48790e5119a163c1d8880d0722202c1e987110f3a145e1b1877a834b145c4dd8013004a008400d948307c617b40d28a1b143e28dc0ba83b113f2435a4ddc1b724f2286a28bc013004a008400d9483002606dc0128537032e1f3486585e50a5619141c386410fd21f9c2ff81f523b605ec44590ad112a439443a892312da116486e87f30dc626ec0d287cd1a7e182c3f4838707c60f9c2988a0f146e17c425383b1101a39d428b870b150d34fe3cd8a370762202a543d2390436002451b89d18e1a3bda4ddc9bb139a274417085f11a7d29e6543943514f14a9e1f18013004a008400d89af286a26da89dc1f7075e450c883889921a642b41f189b323b647b490e8a7902ea27e63b7904093eb27d4415928f02f6179c0d249f594361e8c30483cf07c650d42cd94a7033e20ac953854f0aa64a3c2ec876f0f2227e487b913b12d605e488a90dd13e927e64fc93e9269e2a1a953c82b02ea166c1f181b7002600940ca8791222e17640d2c013004a008400d8a1f034a520a89dca1f13da164c1b1913b2a914a3e00980250042006ca41527987c6004c0128dd9239a49ce3c88194a4d71f6c92050cb8b1e432a930c59b0f22154a851c791214549160ba92438b3a153a920c60b03fa4c9a851c59d214548e630285a1294d48c615b9682a173163485c410ba15a042a8ecc5cd0b8e162238cc59123b11c5e105813f03da4a3a314c7170c521c62914c5e11c0d487e9ed9680a3ff17dc88b51f182a203ca8f5d04f2231197619e865ca33743740bc92e6a33319c4b20518b856659928c3c5df2d124c8222fc4f712211046207841108bd46064b990d30bca577272fc12d1cbd45d6aa4855b2465457e8d59198a29739e41468f4ca26b08dc30581132de24e1c9c291350b9e07ec2ba85872d4a18dc344913d859a0bf289ac23702265bc49c382f705fe07ec90c512f84ba096c08983bf05ed44b60d68944a24708e4b78510b88a6113c1fd9078a1fb0494924488d825a223287cc53b04111dee08d81770cb61dea871c3632b3143162e984a69d973b2c4a450bd81c225248098204a14706442a9480f901e438a84fc191110142760d6823122614236309855d21a108662728218a10f4394480870d09ca4f5a83bc0ab07dd08661d98218a05b135c37387c92c1e1c34b648960a0534ddc9bd5001835a3ffe089822684331c3444e80fb043102fe41e80be9fef4ddc3f94fd1a7b64da27bbc25b04b20af27acd0592cc108560f791e721460852766c53527253b2e809937c9d633ac47bb82871eb13ac614a828b1e9d3a9688581bc9cc700c4b2d4e0d847a4b126f5c01b004a06d4a534d4d85323de26a5c213124215743084d458a2a12b238fc5f50e3d34fe010802504064c9a69bc5e72ca134b60f781a322fd1d2e330874b0e01348e0298429010a24fc34e4d1785a63c82683c497243d332e02490869927199494d4087837200b4043408380a600c432c842711d604cc0414c3f870e0caa601c59d222d2f763188fe096c700e483b48d38bea234a0e6c667263102b602e81cd01592ba6144867700b2512a458c67700b222c2536c6771161289e79082d51e29289631f87989447300c0718ae494433aa41688f2092cf18fc3834945814a0fba4a1d2cf128d24ce1b1934e922f40e42a9480f8766203a488c5e103ea037ca2748f58ac2157c7fb489d914225e444e890501f61c34939456392e622643e9856321a123ce1d8942291a7013c9ee481d849e092c0d692688ec3179c0bd83af12b11b2691a858887df16a41f74679814a0552218c45929bd0fbe1c181e8848717b49b9417782f614fa004c00902ea05dc5ee805716c605ec8a28d3e817f20d40bb400982ee10c402b8b6317ba183405f8d1707de341c1218d4d00e230fc0fe800919960d8c9a7910f0bc7067c234c3ad125101c61d991a6801305dc0048d3f017e0fbc683943507d2) (ReplayFast.packedGroup 6 0x10c44ca83b71426261c271860d07c6004c1f2802108b6293c52d85dd286a294c07789ab0b1603843088923125a23ec43987eb1be229242d2877b0d721144037813f01f20f144bcc81d28e91dee52f8a130c8218ec292873114ae1c34767445b815e10c450989870c1a004c32080210c7603bc22d85250e621dec50784e30c1a038c7558ecf049e1c3402b477b86262a3a22dc833015e0edc5174431876e261c416882910422a2c1898a5a876f284c4c383918bbe138c30a892311f610c4507419d8bba37ca057c0af033a261a057c0af142626541c883b7146e138c79684bf07661c34505883f00ad0ede30687a30fc21dec9544391803600841c88013004a51fa1c8c995228e0c1c50540af93220e4450984e30c1a004c01291c3032e067400d80af076e1ccc2938013004a008400d8a0d2906286c03d817b1cd90ede0098025032e006c05784e30c1a008406e8a0d2906286c03d817b1cd220fc12743919c4600242c98a1309c618344ca839112f21dec30889230d3e2484872819d049e20b41e791c307ce14c4a268211034a28dc8438a2f0e1a164c1ee8013004a008400d87c9250250a43cf879d290625ec50d83b708b6046c3ba95cc92f30e444ca85931426138c3068013004a008400d877b23861844492888312f226cca4149798b4a0f8c1f29131033e06f4037807908a21afc4ef4391932a06743068a1300260094010801b024e1dec8e18247032e26b42d28e23135e268c4e7817b12f2383c1c849af8b26138c306877b0c22248481983e300260094010801b01f644f40d19633260e3b54768870b075a07bc4d789b50a761c3476c89b90f564bb24d6c59309c618444909033002600940cb860d048e006c05789cb03464c1c80481ef1359272e4e589a3139e01ec4e84e238a26388a4e8c17b1cd126560d28a04833b06940ce8a0492f3276c50986410c761cc44e889d4901f1a548d8419d80260094010801b290625e44ca8a1323ba28dc517819d07c6002451788a10e1a50d4505880f143547764bc860d0ef6265450991dd146e1f2400484e10c2a248c86996c6a3bb28dc2d1883f141525e64bc8e2aa3870f8c00980250b3617d488b9273134317d470a4995905a20a40048309141525e6b7883e70a6251340fe860d142608c411b8979132a1e8c3f083c9224a490438585f5125215d40cf89a113e30c2400449a19356264c52d8a5714a613840bd890d269216ac3b7835f0f8a1a443748748932b25e41f38531289a08dcb43497990520f8c118860d0ef60f9c298944d1426470caad86e312f2265449190ad21a628bcb0787f3134227c48c94995a1ba26524bcc60d0ef626dc4bc89b924461f24aef51c38462004c01280210036035c4c8948321ba248c856820502ea05ec0bc89ed1102286a4f8c17913e227f28c2d2131245460629d8f0ca28707f49cd513d834603ec27193eb2b8d352e2f081ef09c603ec9f595d11a9544ee2f09184a25b05d43b78a7ea17f224c8f649bb8bee0f8c00980251376153a814c3c328053fae26c92f094fb08c40d68a7c9def08c473ac1ad22cd381e99891da94ff17b48f6889512da43da4ddc9bb222d29f61e5938294d708c49c14a558f9a29f24ddc795032926663e685ff08b240a24cbc2392ac1262e29082390e1125f66ec936b2399228641b8a2e834b266450981a509c6004c012802100362444a4141a5932e25f450988a10ef606944d0898b151226e40fa89bb2422381c49189fd215a08244f8c3e302ea05ec9308a7e9377136c2708a6b122a2a3a4d9c17b143525e626d84e1135a24544da41a5905a22840d28a5f132e06944c9897d14aa284c4d5877b12f229242d290dd124642b486989b31042296a4d9c3e323da48740ba817b0ede154c529497987c6136c4d992111c0e50d42cd892313e2296c856879112f122860d288a1141526ce7f58a529143228440186410c7620fc3988987070e190401089b31c56044c89e49b380260094010801b136522864508e7492f356442a948a192fa287c1da81f70b26450c8ee9033114224844bc8a1306723fbc30b89bb11e939d64cb89909a7f0f8c322863315270d4cb334a8785060bda533cf992ce526ce1df947e932f06945058997133f20fc004499d907e0db23bdc99d136617b42f3877a932f284c4cb8921133213845339323133d299e4cb89212c4e284a4cfc5df2275265e4be8997143d26664be8a1e932f284c0d28a0b09c226644cb499d8bbe299a4ccd0e506721c341da967101f2004c012802100364e04a3f4997834a282c4168a36931b0efca01497d834a25be4208a0a91ef44fc5074563847244fa1c8c7a31bd506960d28391106a28ba0d2c391034a38ac509838700260094010801b0406520c2f6882b0f9a1fa430281f7070e17fc2988e75146e17c42b18459141d0e461c88a1e834b0e440d2897d12de26344cb8a1e8ac3158447b4997907a015a4c6c99b107a26724bec3b1150e28da4b7c391034a284c2ff896f1336168493c898d133207d429585e7062625f411c913f106a265c4cf84590f9a40a24b7c39112de287a531c231225925be4fa88350b52182c0d694a70f360f8c00980250042006c51b8a2f290648cc2f690bf0ede47348c08a1a872325bc00980250042006ca3f8a1312de2a4c69f83e31dee28dc989819f21a240cc4908fef2276)) (q (ReplayFast.packedGroup 6 0x4e9a2d8c82d1a26060e41489f080af17840fa85b103062b9402b8c3b263a350c3158921124640cc8568d6d2c61015e2d8818315ca07d42f080571a861f4c1d881612a5516c686e89212066441c61d85e1124642b40fa820b0b62350c02bc7a31042350402b877b1a6616ae39796e883072d7c2d58d4303ea178450a8a19100a30ec1d7889707a618ac4908923206642b48689631221a082c0cf81a7035202ec0ba8033109e21ec0c18361191e201e05292bc8c57178430a862b0ac520162d58a7d1a8516ae50b8a1b0fa60ec48e38c3b2342298c6638c8f06c2473c479405795ca044c50b8a1b0f9a20142d58b5f035a0694118822721da0f2c5ec81f91a86459402b45ab8f9a201468985df0b26552449190ad17b207d42d5820a900b044c50b8a1b077e08dc9c3913517b2041c0f6809b02aa55ec0758d288fd70f2c39781252dd2204c98f477b89c624422d5d0dd0b62350c3bd80090b561df6b2690dc8ef743742d887619052350a315c4f709c213b45728d332c1234a22d8c7d313f116ae4108d408ad7469c61d45639052002223fc8211a8508ae11c85190455015e6898a15143216a42ef87c90b4630ec3b080570b6215ac23f89211246439486987f30fe2195c3b7877b0ac6439c40683d30f361e7c3ce86c506be1f1431586bb12aa323c1b0877c8ac7344c3b080570ad611fc49190d3215a248448085a3187616c40d685a90bbe0eb41d88d03034a07f49348ae50b5603e409281e71a6605d485e82091a5216d42b194411a3d1dee3e485df08fe248c86987f10ede248487285b10ab616449198d1f07621ae4681922b03fa16aa3b0c5a3187606b42d4863b03d208c41898ae48c770e0c2dcc30f191d15ae68985a3187615ac1af85b10b565b040fe8d028b63236446f90e5222a45d4aa483ad0b22347c0d2900315ca3c6c699456b9a26168c61d81ad0b5207a41188ae50ad6177c4b5911512623c6c68f90031a6515ae2d48d130b4630ec0d681e702ea15aa2d5c1ad06be0e0c1e98c8f075a0c34117811315c915ae0d68d13142e286c2d481e903ce08c40268ae5217a34a42b195ab08120c3431786312c06323a2b1c5df0c1a144c35c9017096f160cb77447f8b525524911859109a2347c227844d0d72105402b84e11a6510c61c085a904664aca209c58b219d0fce0cd8027035e25c21eec3772df10e462f0919a84c3037c4c44219a22e0d442a741f3868e0d242aa41f182f648f20d2c1ad14d503be2fb926a815f0df4706407380e638ac07780af141503be42080ee815f03bc5098013004a008400d883d29b602bc51b8835145e26a42f683b30e1a1f24406897321a6583c10c902d0dc6261c8798a0e80ef139444e407380e6287c0d28077130e0c4c05f41a592de03be0398a1e80ef01cc0d28a1300ee03bc0f981f1106a20f4b788a41148617a481641f183e6069403981f083e701cc0f940ef81de07ce11c8a1e81df03bc0f8d6f1147d03be2d088f681bb16842b140d9a696237203bc077015f01cc4158a1e80ef01cc0d28a892246291a039c0af01ba03bc0398077105228da03bca0f132a284c26a85dd08b20844094860d146e1e8c41091250fc21c2c92091e92b4a16ac2fd86150a6e2484491890111f6434c9c792af08fe120c20980bb006a03fc43688e907e6194c32d87490fde23d2039c1a5140a02bc06e80ef141e284c21884d503fa177410881290c1a0f744bd909d078a4e1c4948991141626a40cf85930c2a24844918925120242b4478888304c2036438687110e1e12dc004855f0f3a201448a965d141a07c40f9876100e601dc2dc40d987220362218c431100e0e42218c3ad03fa13542ee83e3213a044c4c8822f1352164c906819f1242248c4928901215a098425b84310b6e1f2489d8a2f286a286a25bc5ff096e15ac2d8955e84c3135422c934304c22834386891500111496b38961e872313542ee855b0aca184495a921481df02bc50781a5140a0374077800907221e8c50984d507c60f9441688212c521c2c51786e70a4a16a4ad285ab061229243a480a724fd149637384d50bba0f8c1f286152b4a16ac49089250e9224044418691255e159c2ac8309132629242d2845100de02a40e082a313c50e460048a131c560e4426a85dd0c2a24845059285146d116e053901c872328dc509819d114103be00980250042006ca3f883f1052282c51b80af01ba245450683b3122a2984a16892121ca03bc2b49233106628ba077d42d124240cc00980250042006c980948281bb02bc509898701de03741c889d714e2177443b89b68863177422c94272d922024490855b0c21037641980dc876f24b4439813e81bb284c4c380dd08620edc06e860d0a4a006c01081271426261c27186410c761dec41087311dda1c344ed845b14e51dee30689d514de116e1258fea876f03743068525003600840938a13130e138c0d286410c661bfc1db96870f461f842188eeb08b6275453785dd2551116e271845b1e5a12fc1d6953688b7273437389d6886303ec4ea8313139103763068525003600840938a13130e190431d8837105a1cc406e80fb139a27544ed819d13ad037631986410dfe138c3068eeb1dda1ce406e43b78c66190437f8a3d1486271c52080fb0dce3baa077c0af130e0edc0778431106e0c2c5454431876e20e451740ef815e) (q (ReplayFast.packedGroup 6 0x17b422e876f1056466c682445d905617043f083cf03962f3c54793cd223e059c22e4a8f8bda1f845008a050fba0c943ef85d50f8e17040d68229046a08c46828adb28ce340c2ce87a323b22a3c88f818f03a21f14533894f2d012a3e5008a050ede1e343f8864b12d6105c88a893119f929be0e587dd0fbe1f843e383af140a2f3c50085ed14de0d7c1b0836328de2d544a787a30b5220ac3e28d050ede519c3f88d0312d632ec3c6911519fa192c30a80ab082e1344b774a6f8fc20ebc5e781ef03962a3c5aa8abf19fa42e4681859d197629ba654c5ed0f8e170485690d31952082265dc5ed0f8e17042c89549124642b486991e71953475c3f84abf8fc20ebc5008a050fba1f7c3e385c1157e3414a338d030f46593c94890ff0c96105c414868f001209f4187946e957f1f842e091af105e2c1ca3b4a8f8fc20ebc5e78d2d0b2629be4158d0483972afc1e781cb14de20ac1244a6f8fc21f5440b8ca92a8e3cc20e5c7d50fc229bc0e59547195129be3ee87e10649072e6a68a8f14de072c4148815102e27967dd8fbf0f731cf400441cb8b521f743ef87d50b9a182465d838303a2072c4f287b8997716a43ea85c11a7e09646b69681243e012c65d8181102e3c126b6c7dd0fbe1f54517894e9a7f16a43d187dd0fbe1f542e086091ada34fc0e294a71bd934fe5338d3f1bdb28ac4a74d6d8faa3252537c3611a460a142d487a30fba1f7c2e686091a9a07440e581d903ba529c4ab87b914de205c7bd4a6f850a2a3c3ea85c114de0a4c1448e6b1cf206048258e151a8129be40b8fba8f731ee433f8fa104b229ba6a6c8171e61348e40b8fa299531f5455f8c40960b19b49db4acba5ca1c1255fc3cb157e2a3c3ea85d5160a32a44158d47079e1834565892899531f541188aeb16c720a4583c31300112c163f087d51a112afe3f087d51a12175454787d5157e2b2c40b82289597067c0d68b6506c645f255fc7d51056351a547c7d517bd29267bd8287051e0a347af8fbb1d1601045244a8b83ea2662544c3b314e3396c9194a6b8e7223aa512c3c525a124ae3e983b111cb0f4c86d92f311bd22fe3df82ba90a30de4a10425784ae29aa351c05910a1095e45f82d11c6615dc2bc86a304ae24ac47242578d46095c45f82d11c6615dc2bc88e52072384472a8e4b0cda29cc72180330e7a09b4347804105ca37d470481371a4524ae9e38a728d471a8c472c2df1ca11a8e12b82d11c66097406b85cb0a6614c42de86d514e638c447286a50d461d6481c84a91bea390c723842708f232a2472c2d11c665074236933514e61a0c7188257117e14bc3fd8e2f1bea384472a8e59026e00acaca8055115e22cc473886320c2289212bc2df1ca2095c146828514d62a046fa425784ae38ba423c6d52129095e12b88470d06389c14c8e4a908f095c142828300be389c14b8df484af0a14538948f05a238cc5388a7304ae0b7c6fd425795160b447198a7114e6384415082a50066035c7288e591c76392c1a182e5151238dc7048e4304ae058c05d805307be14ec42388e512552a2e1a78df5054238ea544c5cb0a5e16f495c9043087a12b2539c25d0a6614c436a866d0c9529c63418a71054a392a538cdf50c5a0a14a594a43851e483a45fc8bf14d528960428a431c8522fe512834f06860b44719825d0db629c419682ed05ce38dc72c8e111c96382445f8e2e944b289471d48bf82c60a3c90788bf2d4128961688e3304ba29ac16f85330a6228943388e5119722982512c2d11c66097436d8a6b144a29c629985310cfa29be333864a94d70b6c7134a618d9e19a43fd8700880b14bc2bb856d20b61014021845294b719d432882a320c9088e111824894af15e43e24a5382f62dca527d0532b29292615a96809487108c8214a418ce21f1251fc67d147d273621489cc947f14cc2988661262128f60298131010928961af8a198af215b43e24a15807a14c429a80c32ac915be2b6856e8cf719eca3095a90e29284e02c84b528c222cc4378100941f109c23c8acb0d7a2c12506d0452a26445a296c58f1bd90cf67d7852d1df20cf478843eb9b0e0fac6d1439987360e624fcc8450f6620024f1c16b032d185eb1d861693b707f4986468187661a023bfc0390efd275e09e8b0693a30f247fd49cf846e4f924e6c0312ced272e018968c939300aca4441f18b1607c2475c5ed2c1d19e611e867882ef163c0bb46598cb223aa1fac65f07e9197614d865c8e971b3c3a5411b8b1e046a32dc65b16c5271e020966293731784b4949b7a20a01ca4d9c041231526be069953c935b17d485049ab89ca4aaa4d4c5f52865268e0059504932b17d48fb45e58bca4c824c9c5912b5926262c991a492f702a49e4496f811e45aa4b4c3b31c590fd601d83f491fb17ac47e85b50b6655e49be48fd8bd60384241928d11fa16dc4b487f292ab06b4a128106922b00f49774911807a031ca6748f780960d3413448f58bea5752479c8f3050e0a3c7b748f39f0e0a647a748e991d223cc15182a11d0523ce4748e7f054a3de2474c28b051a0a3c74448dd91ba0a1c145962091bb237414a8d4c91bb3d2c1518f509143182c2eb857b045122763178a2490f713bc48848779e8e1ce439e8f44909f154c2fd43fb895a149c1fd84ae9027044c17f48058bc22afa3bdd15d0b0e4492315c3bd022a) (ReplayFast.packedGroup 6 0x94431186250e29405e1678f8e9ff73c547f5c2cf1e41131e1f283e7098e01ca7e0c2b5293d3efe75d82df1f553ebe18f906c9f370f941f380730a1e4a627c3d50118793cbe0638f2e9ef73d5c1678f889ef30b3c7b94f6f87ca3d3c0394277a09a09da7afc72500e632e27adc14b05fd007e00f94c89c6b3b241688f969c0b38d41688e049d6f3adc7ad82d11d893d6e7c98eb785be0b4c75b4f51803a003c07a42b18a5e0ac27a7c50f0991075e00880230335071e0eb967f038d3d2e00b800b03353d1e967901e9e8b44d4089956a9e5b16747964f2f807a03d2796c5f7242e3f448ff4f23847a2aea78ccfd1222d3c4e1da8d369e2305c41014f05801e05c48414eed8616002233fc68b0cfe2372775c01d001e03b276cc00d27e53b560e7803f03293b4633893189d9f0aac85d4ea1808209a2741c11b16c139fe1bf82c29cdb04f40988ea09cd3005c0b692fe8f530d3ca00472b8e561ea4b14426f9cd209bc8a0834b1cb509be1378e699e523c9c197833306623cf478a95131de539961d09389074d396e7948f1506763bca584c96b11260812137c26f2d5a40ec0078b0884df012ca84863104dd38ee6de8c94968b53545a24e2d847a02640f04e2b835e57a2711c7db24dd383e190876c9c1b17d42cd91169bf70a8414b8f5a9be716843104a898bda2a248ef889921a60b7c4754a8983de2a226f8cdf1075a05848f64df1846606b4b6191ee9b7b36f460d4ded8bbe4dec27692e29b7b36f45d78c91190a47144168c969b7b2ebc6488c85190e17b498e8183192d35b62038552890713c437384828087174c2e180eb0a0a0454254804302ad1f2e1bc80a924591b1e3e586c70fe50ede1db93229a9b439488a917492c70ddc1ab48e38bc2238c7f7433792c63c4c19b8f2e9a7f06644f183549a5b3f9c84c4d2386ee46ea678c1f7075e566a676c5ed245d276e1e489da96130d24a784ad7826a04f473240fb961236f407d8c648d1b0204346946c957f18b4a5549e585262792547c7810ed929be2fc84ac93cb00aca9144418cca11043a0858885ab345c7568f2305aa3c62443c5f522e5214e2cd8588805b0154129842b005a22b23f5c5e12d220812241c5b50b6e221c24147c784b6097417c41cb905a072a389c00b250d104e27b84128dff13b49f3937a882717b430a8ca91245072e414882b13ca29bc2d487d50fd61c4c42981f503961f7c3e38d150826344c00485ed0ba232a449186150c1e13442768d0d0dfe343a537c1cb1986072c5ab81cb1056345438987eb2666214a508cca9272927de006926493cb072c6614853839620b43f08cfa8fd7072c4168bd08e2720b438947b9a0260e22389c1cb0faa346237fd6eb24ae153222ec665094d0fee2f093f48713178449841cb8faa072c666838908ba175440b91ef046a08c40e587e10fba0c943f586ff10522b546648bbf0f8e177c389892321a61fcc37190ad035a17548f78235046207d4886935526fa05d406b949d062601cc2ea85d10b8227dc67683fb25a11c4e2ef8f1b26a233c237fc5d50712117440b91ef0462072c3f08ad710521f841898cd287131f840e58389102e072c40a8fbf0dfe1c4c61287c71992158c88d873f0e7240cc30b855d26011c4e0e58bbe8dff20547df882f29761a6639f800888bb20ac3f081cb079e17546608cc9177e2d1c86e81f51242248c81990ad220e44ec6128cc7079624a42ba8ca8871341d4aa18c268067058c01988532d41072e0e58389102a205c41487bf13c9106e32786c50e261a621c4c7e10fba0c940e58815102e20a46918fbf1f360ccc7e087b30f723eea14fd16503c508a63e292310679072e11481cb08ba1f1c415841b071211743e381cb045220ac20d8181053d106e5ed946717b10e2602b8d3c853f16c42f2939d12d642fc5ed42298f461f840e587dd064a0eb422e8a6f0fbe17542e0859b053e447c88b882b07c60e2420d86ff142206b411481d10f8a299c4a7904a94230eb42cd86ff0b82445c1f1911f157e19cc9ac81d114cd106e2e0911f079e17549e68b2d02ce24a21c4c5c10b3620ac88f83cf039617540db93cd02ce24a45d0933318790a7e3f081cb0fba0c9422e8a6f08360a7c12e898f134e56e40bc8f0107123bfa14fc82b0f1a17043f083cf03961f741928a6f08ba0eb420d8a1122561e8c2ea8abf21fe24a454785850362152c0ca87b70f66012c01f868f274a09f46968fa91f4a3d5c743829f08523222547c78d0b822844895859b0f461f843ee8325079e1f7c2ea90ff125216143db87b30d1e09f45478d2d86c232ee1b18b3e9423009400983e3032a385220dc59b075a20ac37f841b13ea270a37fc5d5134e26fc50e87eb034a07d450889831952248c78d441b8f1a20ac3b7859b0f460eb43ef87d50baa1734304912b157e06b4114823123b219fc1178687082e106c20f88290012149c39b86e30dfe1fbc4b58893023232ec0ba8189031e47b4a414cbba93a23d49674abf8b361f742e88ba1187a43fc2f681f5195220a449180090c2a183c26884e1186a4bac61c4a8f9c2a447ca8d866f29fe412a3ddc19f269d117653783ad03961f845e78c31151e2d541b1845d0b362f3c5aa81790332340c78187790f763c4222ec7e1179e072c1d68a6f18622a3c5aa87c708ba432c681445d8fc2072c5e78a8f16aa)))) (q (q (ReplayFast.packedGroup 6 0x25ac853530f83fa0f14494530d8fe2351c0f88b649d0744544898fef1d0507ae85688cf03d5348e0c68d22a5ff17c42809202845b0f2c116939f00e63d1a116c3cb0b5604942c3822ca5fb3bcc799853b1e794ba69749124a5e70aac978c3cb05fd4bb61e582fca5d30f242c39268a5cf0f240fe83aaa5cb15ec7f352e38916126c2eb52e1802e06ac97f50ff8e5e01cc87f52c795aa4a9c57541eba1a607aa962d5211a551c6638c8100a56b36f465e4c239b7a308a957cd47265a3332956cc3d2557309462092a783024e7294cca97165a20145aa528f86262a5a946d66d1a8d4a1e004831315cd4a16004831315b549863d1878f0f0a43fc40f82ff04fa44aa8a8c11522a148c618b82d9071d489e131960286b337b459b41eb83d60d648f64d03879225e202bcd0300ae34f290ac10b1a2500ce4678032a4271dbc913410b97b2498491891471876484c90a9285021634a2942d261246249fe1c0927882172b944a4810b124549e61dd943ea4e706bc0f44e2d831a38b2932c0a72a2136fe27684e91b7d49864208bd9106e498247ec6e709e223f2930cb5f242634a469e8d412483437491fd239124548f62e885d3074948e686990ad103148c66819213246220dc6a052319a5207d4918523783ea557a918c7cd2af5484e4209212a45f3eac16e8f56a45b2584b63516f8bda5b1c8b7952aa43f45bcb63521388da484c69e5215908234f2909c1c117b148361d88656a3ef0454039456b8bc24d420e0c1c10ad6015a846c5c10ba212a2402c1f50bc20ebc846820b027604b4402508d911642b481989232119476617681588ad720b42b54a1789e6185a2b5c1c1142e15aa6f8c643004d285e41f8837241a2b948ec85e123ee30ec85b8175142e377c6f084f72d2247b250bd0b702ea178450b8a1b1be23502908d0130c1d4836b3e920c8ad715ac02b81c0a41f01ec94a456b9a5207044168b5f21ba248c85681f50bc215ac906920f110a2b92907c237022644bc10580d71e8a056c083850500e5483661d91f7a38e350a2b5c3ad077e15aa8f7d55d06ad47864908923119a42b4019d0d3006547663e987cd1bc1015e02b8d1283832f640e08d028dc3146c8e045b18dc2192a1b6c0e908ca080408495c2838307041b685b11876476468951dd8de65ad28ecd09d23af0c1c57251cf81be04fa8dfc5b52a5546ee35996caa373144c0558120a363286c50b91a1187529063338a408b630db468991a50b6246be6a185a31a81469641989f086db0db40e05135899e01ca4c4c5132a510db64168d43228e30ec41f8837079e17840f7836d1a821f244c48ae509ee347e9118923215a04724c4c5e1047a5b1c4b591151126488c4c9820b09a2347c06b80a702bd23864919652838326244708b5f226a0704681430d8f46207a0e0c5930c1a34a45ec8d1321ba248c49290d3110646940fe83c5125227c40d881b30b0e067c6898a171436070464791e11a82350c8f1876f22d507061b381c1061a01bc8c58ae4a34b2f646898c3b00e2060c6a1518b82264d048bec0e9237145ae2c3857506f21aec3e2513596be350489a882d1a8544d62c995491246434c4cf87c92d8e2f6288dc4cf0b0a49a2807d52b0b6e5b1a315c2370c5523865ec8b5f1312178486e8923215a434c6a08cc711c224dc2db883f2bb600224c4c8371066254e00483091a25238686e89251106248c85685e10c1a344c663836302f24d3c87489890412067c1d68c3b03da24a23cec67d05fd00ce0fa81eb0bda48748f69355232200ca32bc7c90bbe164c86b954921ce2484491892d0f3a1e7c87290d311c22034b0783d30cae1b144a94ed5aa8224d42ac9236926b5504956900e91f323e449a4ce9935e0e6247cd04504311fb638687c90bd21b9c22c96c911f225843f64a0d876a0ce249ad3db141a53c4ad948df8be245ca433c25d04be219a394c60b064e0c8cb05876b0e51119e28781151ede46fc4838ce9126a3b548b588df0e4a045428793290996119c88d88330e0d446e3188669064e3e8246fc50f022a3dbc674893522d6241c46f911b029a1aec9ef511b84ba4db246fc50f022a3dbc674893522d6446c1af91bf120e3b5411b91612766056491f872526524efc26593c1075a16fc0248e15226a237c664516b84b24c6c9d98158a23724d408a8ce91ede143c88d825b2766526c0ac511b857627a49d9493599d2241c8df87250a1e045476a8237070a24d44ab93ef0eae446c63e8385067a32eca1e951a9dab065476a804502b145067d482991ead446e46e88e9008253ea674c907223645048b581150a1e05648be872509963d4c6749036a2fb011cb40516b829a48c478b515d86c6546a8a0c6bb223544f612f82591f4144d65e18b4b19b6338466c95b519bd446e287952ea1e7057401e815a99d73dbc9d9815c99d30f148794cbb9976321a46fc3d311be4454b4b90eb0c2a33a42738ceaa20b04442309064a1e71c949df49dd93ba0d844f449078e4a045428784cb126a174c48350d19ea24fb285cc5c30751428629793bb2b6d405e80b8f62a12b077cb665087847a0df49635083a97e0dc498d5075851e416a832c00b002a03d2830c0550cee4e5a82dd04d241d407e2b885730d1d40763ed83a89edf0f9c7b748a785a23e4238ac42913c9189634195868c4721b443888a711ae) (q (ReplayFast.packedGroup 6 0x16148a88073036206cc1e2836d022607f423687e125d25b6c01384030ec7070469e4403880644047064719a1ca48ca366c073276917fe2ff92de8b633bc4233445b8f764c3a0d3d19d06a903664f8883d01b105fe9968cc081b32c6c0c189f101b205fc41981a7255e0ecc98e93251a8d06a6053851f2ddd069e0d388331881069e3f492ac82ff27c441e817f163603644f881a7035220cc3b141a9a1962c6a0d3c0d902fe2c6c4f881a710661b3462641a7879e05fc06c8183079a069c7da824b1e61069e3f480d9030605fc7da83cf079a1e7c4f88537034e0c0461141a782520dec0db8733050a1aec05282c31f763a2c1c584230852410c7db417f93e220f458d89f101b21e7c2d881ef1066179c0bf81a71a8e3fbc575892112462234a7741a7860e34da0bfc3b303de20cc1bd85e7079e04a486590df1fde43ac5148a2d1242248c492903329de42b4478930123ce082c0cf81a9034e05d40bf80bb161a1a4c22d884b192a01bc692886d05461c6286fc8331a8d432e2f391df151225cc86982df2c1d16c62d88c3d1fde248c86990ad106620666208819186d16c62f38c3d1fde248c86990ad079e432c125883306f616a44e189bf18822aec8f1960f0ede1b8c2d887c525b605d43e850cb8bce30f47f7892321a62484872883306f616a45a9c51b138626fc62087c923c6583c3b786e30b621f143af879b253916c635686a10ea21eb48118e0f0b612c6e4f8883313e220f40c189f101b21e7c8658b531f6a35240f785e71fde24844918d0b1a9e233486987cd1635432e06c818318852d4e4198c4316a620f46a78d49254e4c725a9c83d1a9e310c2f38d490b1607bcaa48923215a082c06b91e702ea28cc51b94a3247204746988aed06da45949a0869301f2067c9234b0d8b520f7412592708f3f27c4419879e950b168c0388b648f3f2a140c180d90f3e2c349888b2c961b3fbc49190d3215a179c0bd80711882583c16f82048f3f18343cf4a85830627c406c8a8513e2036441e8b0d187a4a345b04b0d876630f2542c83d0f3d03664f8883301b12a0e1b08c96936332441b08cc888fb0ec4682438d9ebe0f9c99c807285b3039458640d993e220f40c1847d01b20e3416c8fef124642b468481f52352333216cc58b2a92248c86990ad1242233495385e7199e1f244758cc103ea0ec416c438d9a8e352468283b1264a332206cca8308fa03644f88307150a3fbc49190ad0bce0e344d88aea871b3fbc49190ad0bce26c47f7892321a623ac49087c9215a23342f3890f15b607d416cd34d05b20e32542c3071509233e467911c950b2b9c1bd81ad0b5208c408990ed2dce4acc7b78a1d22c92a0e23e81830bc6353c2c59549124642b406c81830bce26c457688851a1526c60d682310226089c8c492708bc7060c6a4447d88fa178c18392c68bc711f406c81830bc64cfca51965712f23fbc4908923120242b4869936523c60c1c07c8073035a179c5718983259e0634349806f01422b7ca2092950b6a43e24bcc30715cd178e1838aec88fb427406c438b8d3a24fc04440d993e220f44f8883301b1046e06b955a81b3060c06c811b071611f49988fef1246434c47587c9215a24844668b5503ea0ec41c682d926a911f60c189f101b2046c1c593310bce3fbc491869f02ee0fa485691db02f6434c475820508fa035c3718cff2ab6037c56d438b8306036408d85e3172e35cc5428a830715178e5b087c92666341208dd37716cd03664f88183023625e44d88b6503fa351c1e78ccd01b20d8c2f1934e936326c45b092a7168d26c64bc87c90a6e06642f383cf02f6163c8658cc92a92248c856869f21a608140bb88eb01ae0fa423e86e31362093c77949b1aab633124bccd4f12f22d4c9538b9892f3163ca288cce8237060c4f883cf261e06cc2c383c5136225e409280731d06046c1838a969d071aec3a886ad0d421ecca4b87c720460be470790de93630f3c98781b3078a044c4d8811b1d061dbc8b5938386022cfa08dc587033e15d408d8d4703e24e3c9a449b18d764e0a08dc587033e15d408d876f22d61f141af934913614e3e3b79622a7130d9c64b53838ea253629bdc48b01e547de08a96b881b30d8c0bd959f07a615a406c511d83ea1f4c1d8911d221947beb5c91f7234144760ba91eea0d713dc06f87ea921f0ec456d488f835e02340f447f58fb61e841908a8e8a2f17e488e438b83ea476c83583b10fa61fd4445888f215a2334872890f11b60e3428b838aa6ef35247038d0aa6e71f6cb6d878b1c1e0de41d387c50592253a535c7c914d549d625584ad07f249d29b2c30715d546768ce83528237179c08d535f86262baa9acd1370f894d2e06f8b092d8d150609295e482371fd42a0811aa6870ec4660533f824a595a963d2c715cd34de57385a315751e7e69b8c428ec73424366cc41238e351a28bc6cd0ec6163c2f3880b07a61e7c28b533383ea476c1d8888b112a23344b6838d05a623aa89fcc3122c208e4680913f205a33fa545ca8b1a754cc66a38fef124642b45b291db1a1129ae445889521ca25b4535880ca64f096c12c82baa64b179c3bc9655266d4c860cf8932a63b333c66492af8b464aba988c5a316c934de69b932f16cd34dea928d3717314c361e788449d07179c741931112d616dc98653118bce1fd47418b6516ce) (ReplayFast.packedGroup 6 0x1f4c68447f58b8607b4ad14601a34a180423e8d0519921f4c483460188b6351c23e86010bda1f2468281f5111a432c1e987f521b6236446d81750abe21d485690d311024d3447584751a5522362f6879110060f3c1bc84850f3648cc4b990ad119d12161bc87910b3638e20dfc0d90bc612140db845b0b360f3c0df8a1b0bee1e244469144943706fc22d90dd1246434c0db859b079e044c1e2930f1fea067c4998ccd2bd61dbc9e685f5247233120dfc45b037e0d160778344837f116c40181bf036e0f3c98788ff13bf0c0464a41bfa1ba249444189230b26116c4018791036e166c1e783c5261e161c0d988ff037e0d7c1b387c513be3a0c42241bf879e06dc987819f037e05d444083012472322a47fc79122d62112242c0d90bc6121447f845a88cf37bc23348ff836e33240bc859b02260f147fa88ff0bee1e249e648ff8b36351c3e488fe931f200c98648ff861200247988d2b01ca2c24a9f448581b212142f143458f2207f4297860b0fb60d142fb898e890b116c0db8a1d143e1e442cd83cf261e06cc50d8d2b068a03946a387c92af654fc37785b512d6224c47f820502ea154c4dc83e90909286e890836d22f5116e1e7845b00ad241e0bc83630feb436c1e985690ab6463a22dc90708b61fd43ed81fd162647bc50d81fd079e0f1498785750b0e4dcc1808c8e8feb1fd422d890783fa1e7c5af445b836e0f3c69e845b198d1fd63fa8d29042246c46a08d3d24822d7a3fac46d0ec51e7e11890008bc71e7c2f1883d106a458411c882b1a62448c70c8d4f0bd6342c54580088bc71e7c06c81830bc61fa453c8d491a86166c8a281750fea062411885e1200206940f683ad041242b446d892307a6184c1af85911cea29a2235c1ad046243b430581fd0fb647dcb4e85d71be211aa3fac7f5228a05d458d8b668feb45143c485f70b360f3c44683458fb607f4589860b0bee07f429787db0bae4514a1a804d0f12166c3fa8ffd03164c0c8279585226e192c49786a7004e1f1406983452039178e0c1879f01b22e4c6ef85e31a863d3c6a482311c32298c2cd81132002467c2e181ed11f2241c6118cd719f233bc52a8cf29e9f377c86f45e3830603643cf8b931bbe28b42f189b9223a34c43c8918916ce166c1e78b1b02ea447c2a985bf0b860fa47a78929075a4e248744f4f8226067c2c28f4f218634ec64b86b90a3e13541b38fe908a5462688e87910b3626e435d83790f8a55f440a8923215a462c0ba9188a3172c6c8868b74a313154c8aed04506b9377e84e8d491a62353c9208b6697271e7c4dc818301b2377c6a489b91a62166c5c991529bc313b46f0861488b70d8c22d515396ce353c00490dd09da378649190ad11f6434c8154ddf9bc21eec6ee8ddf09da454691f8614a23b06b4118819124e140aea5a876f0dce40ac3f950f9899201ca810d217204143ae27686e70c2e40ae8a9919307d240aa865c36719210ff61fe85528fbf0a9c3e2479f81ba03643cf846d10521f7c3dd4f6fa13644b42a647dfa19617d42cd851b022613047b787df14c608c48e0909f04b2308c4fd47df8fbe437e6a48b671a160fec66747df91021e440ba854d1a9217843ef85e116ea2e445c2910d202650c2865c59b1e61430e5b38d271a76325c03f92949e6317d4089836d078a3dbc9348ff5036634dc01390c3231534de12d825d05ed1e7e06c879f172629f423687bb0b521fa453c9643046245140c48175034a40041d681ed1a92178410490ad11b6248c1e9861306be1644534ca6926b5308e13787b72a1a447a5c9c3cf13e729f4422479f81b21e7c4f9846d10421eec8a2964302ea2e4c5cc8b75173a2e142f0921122192e4e0ba8d49163717843efd0dd124642b43ef49f38bf211b4305882103fa1f6c3dd852f0f12263ea1a88891ff922369e68167261d20562f090dd0c2616445c247dd8a2a58aa3cfc79f0fba2d9c3cf87dd01b211b43dd8d490bc2437449190ad0fbe05d40bc8881199d1f7e8868d0a8fbb11b406c89f3111a044c2fa859b07963fd4b0480730f461f742ea81fb103e1c9c16688150fbe4f3240ac59b0a5e308a3eec59b022617d41e58ff52c1201cc30583cf125206cc3ee81cb279a4c7c3efc98f22011f762fa852f135a28a4b04807311021e440c98e0d17261f7c3ee881516352e4e2fa852f0bae332c232903722f6096416b49f381b227ca586c0d9145927ce51689ad0b360f2c3d189f30bc2437449190ad161a07b42ea81fb0412082c40f817501ae1c9c44088f5132a1c0416682d6961b044c4f990dd124642b42f085f5135a14bc1e783cb1fea582403987a30c1624a451481b3172617d4297859b2c1201cc40a85d708ca40dc58693cd2202096c17b4b0d910205d48bd910d140127ce58685f50b36044c1e58ff52c1201cc3d185d503f6207c39382cd13e6166c29783cb2c121e8c611c11311021e440c9854d05ee01cc305825b246a3d62586c5f5135a14bc1e7811307963fd4b0480730f46182c4948a2903662c345c9c81f0fbe1f740e5888103262c6e3e382ff22fa192c13e826d1e2d2c362fa859b0a5e20542eb9037161a27ce19193cd0f6e3f4488095b922ba27ca586c46511021e448bd8e0d04b2123c16b4a2d879e015a3cfc0d90f3d28a68278700911b07045c9479f879e1e7c42247bb838237723cfc3cf261e))) (q (ReplayFast.packedGroup 6 0x23bc85e892307d205d486988570aa5136e183933f1306136c5718ae10c03135491f922289b717d44d6965701f24cfc03981ad0b3614bc0fe860b11421d84571909b0b122b7c20684db0c01178e0909365024203642018979079e093c987819f060e51d40928073023e04644c18a9721ba24cc4918ad522f6220491c8ae088b707f41e2880a88072b9469e81c11292248c91c8d408793048406c83c90806116c41085e3286a0fa43c4859b15da23bc68587b91a61178e4108d4888b72b9441087bb1bba21ec6b744038792048422d84030bc6166c57689bb03ea3b2c6a78d310f721dbc53f94e702ea164484d8d268f731784890854d02ea349c3dc910c93770f2422d84031a1525564a490bd1d9623bc49181750b6e0fa486995770fe123be0708fed1291233e5cf83fb19f1178e1e4845b1a92100e09085e308061e8c0d68481039620a400483130f460f2c40f8829035a12044fa8adb0b36002457589831bda440457089ad119e4482201c3cf049e20a400483130f4616ac039882900120f2c2cd8adb15d6260c54b81f51bda08b45088ae10806207a2f1cb630bc5233e88887a78f4e43fa240c59b0f220644851837b090121667d987c48bc704845734481a13e507a22dcb0d0793048406c845b0792451424081ad031220840779435228a013457688330626178a405d6db25a1178e0fe8a8d14491206a1a9145009a0d1407783cf2b7227dc23fd235261d0f2606c812108b60f2423f85e3101613bc07085e10b36252485e892302ea42b447d90d326fa16d42db848107d2154c3b787f11a9d202e1e48aec8bc70f242f1965701f22bb40d681fd0c16166c2978a371a9e28cc69889ad0bea120c3b08d3b0b12138c42c45e38792166c0fe860b079e093c51b8d4f15da2d9c5198d3121ba17d449089231202178c986871f28ea34ec07c84e30976496c206880b1a4d11fe22d83c91a9111f629789ad0bea11a681196be8793166c41488cf0792178400484ed0c2a248c85688fb21a640ac9af43c9919e17843d191250e161f840fe83c92db60f3c68180f91052166c297860b08d206b44fa8589081a1314828868708d611f4189847e88fb11f45874469879e093c234830715c1233e41488cf11b717ac0048ae7037e351a467c7a3224a1f840fe83c92db60f3c681859b0a5e182c46781ad13ea1624828868708d634aa467c24f08d234aa450c189031e4b3a42cc40d0c01202e35c851310b118062f086151242180449147618f4a44dc81192548c03240425d85e38a5e16d422b8ca90bad120e8b987e5204644dcadf447f9b9e372478d84e326890ffe1ff855288d30f247f881fd0fc25b6c3d19125238611a223ecb0b09c24d1430a446b8bea5922234c5f511421194201923488b711fc3b0833795ca00246a08d3d0bda07040dfc0e1090652e2090c0d90bc604842d0883d106a03748918337037e08e43849551100626dc8b08211001211a42f6913f0762565c08988db12e60f4c19c936706be44cc5ae41bf81b2178c09080dd22c220d441e81be866f448c06e823922c220d441e85a104220cdcaa8870909a2002422d84699a1234e46978d2507624f5419c445b8bda1f2489f83b12b2e236c477897314d60f4c405880d067244342ad85650e7a55fc68e4337a2c206fe69485eb001235048168d328243178c06c845b0b3606fc090846b0f124514a1a817507c6013423e83370bc2058430081ad14c608c40c490ed140211a44aa8027075a5a741e991b50fe918068a28175066e05840908b54866f11f48a29435009a0f8c0ba87890242166c297860b16c206b453182310312412c876846919922874648833722ca009c086967b02aa341c48f87af05025a9223ed14502ea04842a88b6116aa05861d885e10fa60584886446b88b604842358601035a298c11890ed08fa17844678d09145e11a449548cf8bc206b411890ed284a1f240198a051402041c23483ad11c911f66a382310bda298c2cd847d199226c413783d30f6e236c8008617a15a1fd2300cb6508b62d84090803316a911ae22d8121223a2d8416acb5516ca00ce3e485e1076247840b09175006625ca090c1210c020d148a29435009a182c29781fd0fb617dc2eb80ef035a298c118969d0312412c876846b004e2224247825d05a918060909145286a01341e780ef0fb607f408983c5261e3fd4b6d81b31c4511a61af89dd12e104863008469079e044c1e2909d261e3fd49c18b650f9216142f088030242248c86991e30ede185a090c6130c2a16442688b590152048230bcb650b0a166c9e685f516b64c344bd8b590b22139c37786168c030f3c401911d261e23fc9c14469a13a2d820dfc0d90bc606fc22d8601119e437449190ad0bc245140ba910d232650d41f4859b0f121fd40db83cf137611a486e892511e224848728593221e2034405835f06ce1e6c2b288330f8a321400486910d7e1cfc2168cfc937728048a29435009a05d40db859b13761e24297860b033e161c91a895d06be0d9c3e28c850d521ad494484652505233e30088cf120f437449190ad0bc2279c0bc83630412443c0f6890693cf33044f589e7241a3332483c1b7079e0eb49a193211251233e22d859b0c02178486e8923215a1e443fa892121ca164c0db83cf119e4d741808c84919f200c47f848512521e6c1d6880b21ce) (q (ReplayFast.packedGroup 6 0x23820eec0ef05aa27c40d4824307561584414852f079e1c9c1e68fb51c82180c1c181dd1c76255c5244603836e1ccc094860307170a1405286bb05863a2c7dd838b085610a42118fb91f6e146c8224727890a159a301c5e103de225c1e98a83199d159e1808c96890b166c05283830d760b0c99382c1090a1f1413e87831ebe159c811864b0592411c85c8fd08acf01cc28784c68ac320a46a444858b361e34b1a43ab81de06a416a89f1048620a461e88190b360e0c62183ab18821aec86b876f0f8a1e6cabe90e70b2230d21d5c6bb070602941609327075a3ed413e89c307561e0c3c690230c960b2442b43ab8d760e0c05282c104f60b0c993859b0f8a161c3d0957d03ce06240c78fe1004e41bc1b682c7208a42241d542439052090a1eec4d324b5090e121807180e2202a121c3cf049230f462085e1184a2cb42c9817906c6437449991d11242248c2b3806f120242b4a4c8937040a30e42da95a083530b5407789f110520f3c242819106f6427c85189b907d20f742b081a90486277c2d18d271a62164491f9548848731046218c370f92090a0d4c0a70d724b040d442438dde0394abd82430b6a54d22b0c829213e30f44dc8d472a4a07bc3018d491a561f2454491df12e625dc869889f11d64c0423a856087bb06442cd88ff07b9121616a80ef13e220a448784850e4e1e44493854d0b462d9c9208d30924f1c9c40ac1ef0bc2168c40a8923215a08240ba8881247234c2242c48510330c0460d4485988220a41e78485165a164c3cd881921ce310a40cc82906f2166c7da85e118862cb486e89211246439485690d316a62062487c0ef05aa27c44148c3d11a3243c493952503de42ac4684927a1962d82487c3cf090a1e6c468cd471a922d843e488d0920f1ae40d448e582ea164497b48a38c2a264c2708d1c9123440c61a488d8bc2378243dc18f11e9215e1d0938b074d206e15582f680e3206c0388a85173d01c603881a3126633e240dc5a316ce168c0d18933199d202e5b081a31016379c67a83b321c5202e66495252cbd1eee61683fb166d16565b08cc928f234122acc1ef0f4618242cd8b611bd6287400481a32c524404397870b199234d449b836322fe222c2ac8595120234842a692c48e571e0c3c683c88e4f2d9431dc0711a9d0c3e2d18b670b4617842cd90dd1246454c8568d311122479a170cb2d001217843c8859b21ba248c85687f521a623ec2c982e1079e43ac1878c1b090a1e943d089c3137e11f461b45e38c2a264c2768f3f16d5136e5aa8b59075e47844c941b58012136c17081b5061e2cfa0dac3790369136e3d187910b36164c86e8009124642b447d90d323ce43ac18781752242447c645885109b516e66208b2d0f22166c2c990dd124642b447d90d30b7243ac00445b9a1ba248c85685e11862228c61b444198821e8c1e3872b0b360b846f5879128c61f842dc8379088116e63d183c70e56166c1708deb0f22518c3f081b508830024220830f165511062f0859b0b26437449190ad11f6434c3fa90eb061e5b6c23e8c1e836b166c3d187910f8a58a439787270e5637aca31852f10a242944a784db003200440119117036a108422044db8b8617041e396db097107ae3c8859b0bda2d8468283af220e42a44ac8899219605d4890855306be07ac85290448973518c1e4d0ff2c510ec60778c3c85ab03bc06c83c905a908568f38215215a157447042d581b20b540778057879e015c69e8c3b09722d7c2d480090c760ec43d181c11a8217b4b14870b001213b437386151246249c869894d296a484c3a444b9834624cc66342d581de03641e7805705aa0f264148d3d076346bc61d42d580120f3c42287a32c521cbc039872707620dec2d482d50b72518c3e280a5264e253a1d8c3cf108a1e8cb1483b10e5e01ca1d8c763079200241e788450f4658a412485b907620de46df8f2b07a2206a1e4c009079e21143d196290e5e11b429183b185aa16e41bc90a485ab1e8cb1487270e5643ec1848a7a81df048407741618dd20022090c83d13e103be09080d9079203bc16a83b1145a45140ba816115b645140ba90bd02c2178467f964319fa13d41c487eb1242248c48090ad041216d4096925b1a0243f4583447f906600221d8cae710662c1a16ac0ef0792048406c847f0bc228b42cd82d5035a12e41d88d0903ea05844958ecb062605d41af81e700de34bc004909b134243f469283e9252a34e21d8ca2d0b360ec425c82d5036e00cc3e485e109b628046608a050bea1eec49190ad21a6478c3b7911f0bc605d488888a1075a0814472812d06663b823ddc93126a23c6c67e8009200634022f1c5f5140a28040d685e1223e15340c4818f19fa4b441c490130fe912e616a81b709710b561d8890705a90ec6516859b076206dc851909f07d212e426d88ef1a5d136e3dc803319fd12e656d803315d50ec651683cf049e12e41d88d0903ea05847658175110234ba1d8c59b0bc21ee426d83b102c224ac019888d02ea0d9c4408c8a89b727fc5018a0116aa281467f865711020eb40c9818b1e8d12e65758a97121e26044c2865688ff04844bc44038b361e4425c40ef8242036420187db08fe06b48eb80ef228a06240c7845a88ff0f3c8eb80ef228a50d41a295b913ee013423f44038242036420185e312f2136c9b247b99292) (ReplayFast.packedGroup 6 0x4a9491649798e0a3c324b4c03312d125d600f8f5121a206d24b4c0df01ca2be248ad04f0e0524160748971035606bc8be45699a92210446f4483806620d468c4245806634320dfc5ed03de0844019812900ee06fc1228b7b2aa62de2077c03301de25a467d89151f3e59aa077c1ef006628245058d19001217b40df8d0f00ee34440778d130ef21f3c8d440efa5f614042f885a10c0a14bc2b389ad01de41bc24190230b0a591203bc0770e1a4c1c4d58569120a25d4940407b80f62b2403f8af680f701ec03c8c9a8c2f1dbc30b497782ea05ecb00810a92b30d9464849038066330a3f6c03312062bdc6be91611afe135c3f649038066240c8b08adc920700cc68880331206343a4a6c033132e2b72499c0331a1d24c62c79450925700cc67d411fa16e26349c08431024a047c50e803f00e650ba493c0331a2924560198cfb0bca344a487c77923c523fe0198a0891d700cc68c45e5a66e179438cc55b0e322582470c03316ad237e0198d1a91b73aec16d8f5691a3012425348c7836207e449448c59bda0022170c4610a0a044417048a3ad36175a44fc1fd1449225e16782d11e2a4c6c75442d981be0b62446c0f30bea4fc243dd1cb031241e242cc1d12be9215e890904490a3146c37d875e90331f24b6345eb8bce17ac69448158c3e1132405d1dd094d201620c89428feb131c9e047b98352470214fc0e9053d1e6e3c788508e4f050c977467b85d24dd20d4c3e5035119663f092e68caf0dcc71646458fc6383a31dc7a1151d180e0a089148b731d3453041778bce05da2d1c0310cb116560858bee8acf167443d45618092341a208d3272dbd0f861f084108ab3564c9374509a64e580a26dc3cf133912162c091548883195457443dd84ba5b9208ec5ed02390f4e9a981311cbd0ec683c84528757408c65c954a874707fc83793b504f60bfa1c6c4b50cf50e2e90b897c86cf48d422d4337822634dc463430f832623d2170d17d02b10b561d1937e853f146c81f424388ca426c1fb8513031202520f5c45907b906d60d6823121da0a7a0d4c6330c8a0e32095c3e507ce44d2090d6011ad900ce0908032824741bc23e40efa5f641bc46f40d9847e549a038c0a9221100ce8d2803280af090c5724033835203bc06c81b500ae04ac0198071079e092c41485e103de16a419b82d5100a3b2c0918d4f145e28ac6848d2f07661a04b1783d31a720d7c39289a90a06492491285852d09048e2d18a33146e342c69885f503d60b8469d89a90a06048c912906f0b0a5302170c5e11e36248449192b1215a434cac687f0842f1dbc86441eb8e161c946a58d3a825700cc6a388291a92332410b8ae6806701c461e8c3b0bc216a40db88291576270c62089bf188600cc3dc8c31186e07ac4908923120242b486990a70ede44842a68e0d0fea05d461a83e90e3e082410284f5187216d492d812b252907ae4988f1b186a30e435c83f70a11015e06c80ef035206d403883cf0496015c0f582e1061e4c3219bcaed0b462baa187cb0703961e8c2f085a9036e00244c18aeb130e2234570830f103e58a41d68adb1e76478439f8614861f1784880872f224215340ba958b11450b860d4928680e30c3c170882900e10b861878c3d0bc220a45968c251882310c8cd876f05c10c3e02b81eb061e200c038430f83d60c3c004831303de2a5c5758ad50346164c462430f83d6351c2ca85591a9107ae5838aba836b03bc1e781a9049603640da81eb03ba2b9461d8d3d05ab07bc12141eb83d60c3c16a8a8510062342187c1eb18761e4462082e19876166c4018c3d0bc22cb486e89c3138226f44df8abb1246195c3dc90ad1f6a30dc3fa854d1c1a1c7c61a83e9241e30e20f5c1eb05aa15844148d4f0f2207bc40a854d15da3b2c69842d583de2b9469e82439d9607020f5c829188506d64c780ef079e06a412580d9036a0cdc0eec37b0b521e440c8909f2146078496d8858836b03bc0d480d903ba0cdc0f581b505aa090c31d8b9e85ab551c8d3928f1735090e3d185e10fc258a43978aeb255234e20dac33703d60c3c0da82d506be090a16ac33703d61e442cd87a3036a1f1412182d50d7e36f41b3929885ab1e8c2cd82e105aa469a170c4db153e20145b842d58bc207bc1d683af28ee2d5467e81a314224024afe881e84871784678928483d7351c3c88a1d11a207ac3d184b9135a236c69541dd81de06a406c81dd076231042dc844105c107765728d410ec623f463941a9875603bc16a89f10352090c0ee838b090a0ecc301835f0ace1c9a301c3b30b0e25143cd92db02ea180c2d1959f10ae3332301c1751031121607782d513e220a40d483ab03ba0e2c3018d488717090c414838b101612122b3c5e10d020f4a242c8290ace0e2e1e78383090a0f34b5841dd93e20eac07781a9048607741c588e110170ecc0f7880b0bc2168c44b889e91c3161c4038175076608543cd8819876607bc6a385ed229a48ca1c5c3ab03ba0e2c1af83b303de56741af872687170eac0ee83b313e203bc16a81a9048620a41e78819079a3e8c1c58e3b13620d842d18ccc871706dc39981290715206624283b3103217842d18681113f33341e9885786c2325240cc485101726c4393d36f1a8d07764f8856103ba180e07789f1105206a41d582430ace161cabe880702ea479c69390ad0b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac042425784ae380a4cfce6102763a3a4cec99d1cc204b4733499d826204dc74f498f816202d42d49572931b1b141c6406380c6049a4c3c13d1e69261672c8e430a7638424bcc9791d220a847d44979854a0a8c743497585ba3f4a223c05f007a053c223496792ce39e41528f6492cf0a6414b8e9092b3452c14b82871d01253678a82dd1e7124fe211840690d310a4434493b8846109c6498fc6924f04f40988ee4922b0974811967484f3054479c413380a604cc08040018cee1a6c49c893b20a6239c13c800107e11d4e02f82a91c3d1126224875292270754a0847ed887a41123a9c7530fd923ae3a3905a8e9f1d3c95148698062194c51e893f28c9111e05680b1088e545a404c03d029e5292097c0bb025e1f3a3f6c67d056e47923e7c42508f2194c43447898cd64a6a386c0a926e21af49d846ef97a251a45e745eb9b6a36e42748dc6890717a4b0743af8906364c1d78d6489070ecc1da8d52846b18c431f8700837f1b743f340d9837e0364664883b120503660df80d9036e120c0cc89f70a5e17dca1a87891066166c90b804d279e58e49ab82350bcb3ff440096751ea515a668b8f38846b1fe43358234890703640df8483106a05e40198e111c26451441b88331b3e15a43ff87f90ff6179498d8fe71df23e8478282cf06463bfc193839d21024de22f2c0331b4e0c1465085691b56596407282db05a2363477c8eff0dea485c9b08f070a2e026c6cb8e6b0e1a3c3c39882e70d523bf44e68f0a8ad33c342b482dd05be0b4c2fc8ef90f9e59622b4cf0d05ba0b7c1698ef92cb23bfc0238ed1018e3ff4a54448381b205e40df81b7106a20dc24145439d520b6c78a4235911224520dfc0d9037e08d466442d9807a4a8211ac54301b206fc11a810b1262351a11ac5eb0a8620fc06c81bf036e08d416c870522523ce475486ef0ad10b6641f89ad2c363c5416782dd1e42585c79c423581b206dc2f589f70b36150c41f83d7046a1c1489485e51e2e3adc318878d242e012ca5491171fc245b211ac2d90a8608dc1ec80d9036e17acadc8713107e06fc8e189ad2c3617940a6917d02d6299c7cc87b3058608d44ac91408bd7150c41f80d902f217ac3828f0d05ba0b7c1698ef91d461f3ea0d8efe8ddf1ba43778dca8bd703640bc85431de60f64781836505b208dc2cd81bf135a580447a82710ede1ecc77c823505b60b0c0a68ea28ad303946e642d98a8603640df82d9021620fc4988b170616378a16cc54301b205e40df81b7107e15a44fb92770bd63aa406f82d9162a2c5c4d686e92c363ce4b0b8a268bd727dc93b883f07b217943c689ad0e0a0b647df8f171d92012c199819502d63ae22f2d61b1e2e585c9b645698ad203cc16c8ea28ad3268490b8ef90ad20b6c2518ea28a8703640df8926890700cc57e824f01be3bcc2a18ea8837f21044818841036e06fc0cc8179006620f42f585e5090636944988db08bcb237c06e85e48bd726044bc45e582f200cc2f280df040a22544b68d1900661f2449896c71b4117960198b0112622b920dfc8410bde05e446f85e5107a23ac00487c9269625340df968f0fd9179646f883d090700cc61981ef090624dc3e4921f001115a677c82dd1e1908d665e8c21197e07bc11a454393ee49da11ac7cf126d047e0198c8681b3047c06c8cc8823f047c11a8543107e08f440480d90ad228742f58a63210e02944a28c3d02ea06ac0f79501106e00246a386e90bda1f2450f8d050fe617944b5810b1126063c8cb490f907e223618280089013047c11a927f0a8517ae41f8009060a32422add5e70e1a2e2a107c63112cd047e11a883701b215a4107888d0a86036461e823501b2047a107c0d91a8e0364573820f03de15a43e488090469083e06c8ae70bd6150c11a80d90ad2083c08f8c2a841f037c2f6820f02160604487933712c225ac2ad90e5112648cc10683ad03da500c61e420f81be159c2fa85ff122630f41c085a9035a083c85b8eaf1d7644441978eb89227451c61e488d9a8e07bc3e4957b1a5517ae06c8ae701b2351c2a182350ad203642f581ef0f9220268b7899e8bff167490b8fd1180517ae1198c3c8a8703645b045078a0a1184ac79172846b0364493420f8c1622349778f2481b3210406c40ef81de2e6c3778b8681df1ba43758b8881b315a411a8835006603bc41e8705130203644818033041e368c6c8818101ca3c348688ec4841f17ac0f787c90fe625ac449820e87173d9c1978f9c841f00cc6898d0f0302083a06cc033037e20f44c087051c9e238406c8d1903de00cc2f687c90fe6258468885ff1a1d06fe019883d130903be077944311c103be41e85a1037e00cc4818add11d620f407741bf80662dfc5be81bf153504763e7811c846b15a44708835071600cc11a8c2918ba315c2f687c9266e1de448781810ab616344b0896b18a2439448988090a861c2c1f4883d18b61c3462a850721aa4014ae580a11d4249443828f16846b16840198235288620f44db8705130224cc07289751d8908d6019883d046a261607989690e0a3b144c0c9810dd21bac6c849819b5a1bbc6c74235907a08d42d085f12aa618842688980871720d40198c33071617bc0d6823529821c2441e8985288643b438280f51e2d261626889810a021c140798f16930308d40d68eed00662c0457d8aff0f92) (ReplayFast.packedGroup 6 0x172439a441b8cea106a62fca7b278517ae1c18c5e89a717ac2694869854a21a23eec5a50fb935968828a2c96c7042c5b149b1855226c26a6c5511e591e262518788835319240d4463b8fae18ea6a5d48708a924d62ee8ed48f8f136449a43f387e606521d1c7c707451d862bc87609a9300449134d439a6e49826a0d61124e934f61df8f44941f007478241398272283a114c32d0451090e2b382429a7714d49704d39852641820e3c03f038d1cd629a8e6888371cd420d4d359ef23d32370c1a90dc100b6149802c84df0cb413748b1851e22c2699c5ed2a552a7e1858a9e9a4319144a787c4953f33d454f8aec9707049403992ce953f2a7c67a90dd1246434c40c8aea8fcb1f949844a9f9a42002254eca9f153a13d42718b83268e2e32690c8371a4134ae9b695031e2d349653d90f3020d348667a8d1d952e2fbc5b24d078d4e46ea67ac3bf046e33c2679c37502ea05ec1ae879102152bbe27b84f315dd33c61ba83da998f437449190d30efa2fbc40c8af482232fbc40c8aec80871184282811122e607ec0fc8043004d13fe23084ff200e49f49014805835a575c0c3818d259e201264ac4e31a212a6e86e9013153530ee647823103ea06b42f08613124642b4104817524e12a6e0fa85e1246e08248d68c3a93d748dc61d445f9536117c4f54be98c0e1304966850f29da045c2bb85bf0ba2056c87995b68b5b0ecc2d64a53a38e342251dd16b0ede1e446224a3994a62fa2503cc951a291dd635d875e8d8f12846654475881e308a1f0d09d147228ec8d0411b82f605dc10283e9023502f62d4837b03ea02f484f8add1d96343a05ec1f50bbe17f402b8c8f0a563fbca738ca31242248c49287710eea05d429d8875215a434c47881e70416583c363806f15ba281c68680bd08ea13d41f0842e98af05d462b4c6987c645ea430c8c910c123664b08d4d12d51a062c58cc68b5f170c8b845ad91b21a0481990e50b5e16b47b449778bc207d48e38b39197e437449190ad246e08244bb8c6893d727ac5be4cc782f6328a2f1c5df0bb65b1c085896b0f2244542f14c0d981a31cc0854c0d83ea1e44b25877d2af625ac59988932b2258023f7c7ef1819326685695ba88b7348c22d4c0d8bbe2fac6bc8c4f03de2fbc62d8af51aca33145ba823d181a4b241828c988fdf177c5228a4717d635e43748bef15ea46845ba90dd124642b486992390fe61fbc6b28ca9232533160f793ad124642b48d991e702ea22040e04cbf8ede1e4470b810a997b25dc85f4cb983ea1f342c9957b29ce328c6e88ca98ede25da651d68b2a9130b66168be0992f404440c4b03a13a2c0a64ac03317b5323e2c5947a99171e8c1e487850971196612f825d0cb228e2642c5a90f8a1dbca7345db8bb61ba4aef8fee97cf2f9cadd8c4a98e7431cb254c5d8bbe42d203fc07f09e61a548a743378b8615d419b4c5b8dd20394276928a98af22046874c518b26437449190ad1856314262ac24f1651314661d86ff1b41311686e81f11246368c91c81c0987730ac0e04c2daca6248c869964b001130ae0fa913a9847166c8fa8e0c9843027c0284c1f8066305260dc94920222524277892311f6551260cc5df2c96138495d4c0d82ea06448f390cd02152fbe2f68bee9333064c1ffc59907fd17a62f4899887fb16641fe47978bea1e5a5f7c56b124642b4869900e97c705ec75348758f9a07d443a4bd38f921f4c5f44bbd83ee2f8a5ddcc0d0066366a5d5cdad006630625d3cc5d00662eaa5cdcfb529252e1e0f781a3170d2e4e87b87ef0dd2356a5c5ce2505f92e2628c84aa8b1f163c0bd81bc970f163c8d9817b1d49018603081da96372c6c184830b15552c6e0198b1a96c7315c0198ba696c32aa45afc03315b91b6684586bf0db2406a5aec1ef18892d4e5209318967f0334a664b2b85da4e9a594d39f1e8d2c861da8c3296370c2c56e4b1580662f4a587c033177d2c362c1908a89071b9c2414b0b8c6e18e43f34b0989ca5a62583c03317a9055e089815695d300cc5544ae780660c1c5544ae380662c82570c1350276397256fd2391a1d2ace1088248951f12cc2914a6b824a091a4dec9bd14d52a2e3168a8a951b017ca8b4a8b8c6e1c1a544c18b20bd134e6db8dc11b96134c6ea4a859f1a3bfc29d8f9694d73f2c74784291f8517ae6d985ea94d329a45354a8385a23b0253fc1b11de129ee1f283e721f129ae74f81351d8129a609d812d1dc9298e1cc82fe94c30f1417f4a559c4e0b6c7014a499d463afc29d8ec8946f0a2c1478fa8946750647f980f2944f289c7544a2f84923ce2516c00b002a03b2515cee905a63b7a512d04d2b292876063933c94372acc0198afe931f017485947c3829a3ce23d8c7b10f8602b48f9898e94232c0403e8d86940b170c86249a980aa26a2501d2fd021528062cd85a5208527fe2e0905c93eb170494949eb80662ca24f3c5c325b1277e6518033177527766d380331825270e333905693834fec19249bd937a3f142158e8c937b10942138e90865f0cbc7aa83311df10cbe197833b1e01214e297885283b7076c0e485889373005400680b2933f26e44cf46c98c161b224ddd235045d26e609e81371d81249e4938e8f026a399a4dbc39f0ed60caa16cc2d9058526c602094d2935736f45de4067808e013c2574063819a049c03180669353)) (q (ReplayFast.packedGroup 6 0x6b43d1848110420dec2d483870c161a4ca688443034a1dbc3c7878503da00cc2f095ed191e184449190d3243a1a7c85681f50c1a015c10580d70a7a0fac6c883cb0b5643fc40f852721190696349837b0b520d743e282b7034911ce02181f503da1784019847301321da437391452c8605d42b282088ed3178401995ed0c2a248c85686e72b4e4512373c1f50066330c072805688e7010c23980988bd305d42164565a15a248c56e89491a1d157e30594a71706250c11785cf125d11ce03d855103da07d42f0803300ae3fbc49190ad110a2b7222bc25f235510b62f08209219a015a0d2c37b0b521a4c1ae8357008202c400b832b0a661e84ab940bd817a346204cc1ed2d0d010e03d8a7d03da00cc50485e90066178403d81ed0dce1e7c0fc81e5035a08c48769165013225142d48d1b0012321c0218d0d0f7e182c9028d11257e115c22c8d0f0a2a114c885844f0aee105c0fc83f92505010e0f680331a361f4c03d823103ea17842fe85910c1e13cc34a89211246249487290ad11e206943cf83ad0b86173c2ea81f926c60ce40da85650abe34440ba842d10aa010c10684731a1d07960198a0a813316a411881ad2566079404c876926b607e43cf4769804a0f8ca1a819a8dcf282c8d045e980f607b430689f283db20fc0f64431877e2ca20f6c3bf00f642dc0ba8431280607b400485e1215e15aa1f9c00b002e0fca08ac1ad0c1607e49108227064a045431c87691a7510c603d90b7086200fc11985e9077e4e049cf8983170517a6b3e807a8b6f1e9490444759066346203dc03300f611d42db90dd124642b403f81790fa22b722dbc03300f62d5a23ac77b00f720b403d419f87b20b0a03dc837033e437403d817908ea248c856807f0fa22baa03dc47500f6333223ac83f08e916c65f7800888eb067c86e892321a601fc088c11100110e462db8d32833f067c4188009033e209c03f8d1c836714bc443419f906e2d940cf81b3254e042c2cd8bef107e01fc2f08b9d153a488c49190d32c1e478c3b780df01de43243f541b380fe2a5a072c18111c501fe0d9807f00f603940e585e100661e8c23a817921ba0fec4908923120242b48698cfb03fa208441491251a3200243858391126224dc8c9876f1a2616d43f9852f0dce343c2fa854d22e63434a298d1088cf054c22541b380f601fc481411b8bd2155c37f40e5823620cc072411b8366039403d803308ce16c43f2859321ba248c46f8d19266e344c2cd8f3102351f960d988e08b6301ec0d9890288cf00cc48188e107f633ea0d9c07b01ca119c11b88392de206ca233c07b01ca08dc1028073033e0efc089912f066e3494085851f0a3606045ac92d516b5081628782050b0a06c42334205822a43b42d8419f80f62d1a072c4750b2601fc2f0860d006643744918925215a220c46f800902261dec0bc83fb19f64c3c0cf81bd00de082410291930b6a035c072942902b25714687477b80f6240a23ac8e100ff20dc03f445fa1ba248c85683fb126e35da03fc2372de201fc03d81b3a70e07b486e8923215a17840d99179126e34220d9c9ed1982333419b8681021501fe11b96f100f608dc89783bf022634942688b6516aa26445a39187066e042a03dc1b300fe00cc54f860d261e15d40cf85871066257486e8a3b124601ec08d930f0aea0f14ac981a908bd01ee86e892300f6046e0198adf1a3101ee0198c450ede4374492888312461a7c856859308da07040bd9349037a0d7c3e2920b0eae046c03d445f861e3cc462a440fa5aa34320d9c95d036600cc54f8cfa83672a7c86e8923215a178401981f5246e27ac62b820880ff2a7c306807f03660f1498795930aea161c20789db06421e6c1e4440f836601fc3068a9f261e161c2ba83c52b2607f43f2803314160de4690878b108906ce03f877b153e00cc41083790f4616ac22f81b31b5a35b46ad41b3a1ba24944788923215a164c3d18379006606cc3c890a52b5e11d46ae8d551aa248e42078c231aa511d62c980330efa48dc6cd8d8708ea364222fc7a30b5601cc54f882106f20f2c0198b7d16d22dfc5bd845f1832044c2c88d43214a2dda3bdca9f0ef65a1a54dc78b06f21f5c3ec93fb129e09949ac41b3836600cc6d1877d1aad06ce86e892321a642b4019817b1856464cb638d5c80ff06cc54d8a9f0fb607f4306930f0b0e067c2ba8b13068a1e2c470811f001207f41e287e521ba249444188f10066282c68981f1269201fc1af8d0d1a0e1f1254dc1b3153e1dee3bd895d953e23823bdc033153633ea0d9ca9f03660f2cb4341b3953e00cc68c8033153e18345a090dd124648e40d9835f1ade4c3c0cf895d269205d40e08881193a0c146c741b3968218340198a9f21ba248c91c88c71a1e2e4c98795930aea161c0d988452c5216ac3bd8c8b00e6093c3c78a4122fa1f143a58f169727164caa4892321a600cc2f08b930ede31442cd89ad061e35fc136915f0f8a1da44e04d7f8b3626b42a6830f0d8209b48af8639138131460198c5119f535be01980090efa33ea5a0c033153e2df41828b40953f20fc54f4d6d8bc21f3486e892321a61fcc49088cd0b26328c0ba8c5d0ede55d40fa8b2ba4620d5a19bc237077e4e1419b9386953f20b454f477b8ef62cacb764a9f801220dc54f48758bda21d2223c2ad088d090e1f382428e6b) (q (ReplayFast.packedGroup 6 0x1ec02b933f017a01ec0d285a700ae07b42f08033040a36540e084e308b2252407096571242248c49680f9120223ec439952d027e3684181806f193e1af43e34205840a20cc05e8fef124623ec4908901041a04a403d81a50b4e015c0f685e10066595c07c80df045213bc18583b72dae366403786bf0f8d08a66c58b091b1d081640181ed006602845288fef12461a7c102420d80ae01ec99f846d038202f47f789230d3e081402b85f924d61f6c09481a503fa01ec0f68033041a595c1e280f92db6037c1db806f035a20ccb6b88050d7e17ac1c192bd242e4dac915418183021f42106c1ed00663252102c58b100607b403d85e10066028452c825f04b21f2486789ef06f6069a0d2c05700f64cfc0d48833034907ae03d8057035201ccb2b88a12289069605e81ed025200cc0d285e10c2a248c85689211202015c03d965701f20c2c6cc82051b0906a602b880301420f14ac940bd80ae01ec0f68033213a2b72050c0a1013201ec2d4804303da06b430585e1006602f40d48d5f14be36c467381fd254e36940f28d930e3e17d44d68d9d0ec2138c4298615081a248449196571202434c07c88a1097644842d990b083cb17844aa41a9817a028404c807b0b5207b42f080330352015cb2b933f01f207ac45081e51b36138c30a8921124624b448090ad10e6083435c909b04523642106c1ed00f64cfc0198d9b2cae03e42f08d87040b46fca2041e580f606a402b965703d6228407c933f0e6616a40f685e1006608340f284230d72426c1028d8b1496293427185250c2a1c44387892321a657ac3b787770ee60ffc1fe891912721a5c1389030840b252410288ee83cb04a42f08033034a18544908923120242b486995eb0ede154c89083e911de362c0f28d7c841b01ec0d49657114203e499f85a903da17840198cdd09c618544908923125a24048568873041a1ae484d8cdb0453038409f806f126908360f6807b267e00cc66e965701f2079466c41eb83da00cc0f58ce5117a368a0f5c07b2cae03e499f83c50b5207b40d685e1006608346ca81c109c625240708921124624b448090ad11f621cc0f587171b0201bc35c87c6841b07b401992a7198508161f489230aa6434cb7a41e5a88216d469940bd8142026402181ed00f600cc05e8b031abd02f60d481ed00f600cc02b9657213a2b6458092a715ca228405e933f15f502f603d87c92cae03e484e85a903da178401980bd15ee426c57c811589aa454205ec59128623174490876f120244840f58af8814302f4019807b03da010c1f0809900f60dec0d680a103221e4485181b52bae40e41ae40a183da01ec0d685e10066015ca51965703524cfc44f80f9031a1a4c03780a1191e0694309892d10e6473a05ec03300f607b402183e115b9015e01981ed19f6010e0f680331412015c10280bd008607d40f6807b035a182c765852f0b4e16dc01981e51a1e144c2fa83f70a9a090c3c1880a80af081408a81f50bc2015c7f78923215a221205ec07b03da045405e8b5f0b3a178412285910712248c856910d02ea451401981f51d96343c890876f29ce346205ec0bd022a07b4373420583da04545af41b583220dec3c890a3213e457205ec0bd1052010a05ec03303da010c4198d1b03da00cc08a807b035a02f20d2d5ef2be5045603d804303da04540d281ad046250948768033120e282443d41a580f604540218ef72396147c1bd81d70f71045603d8231008607b40d2911d040a01cc0d694250b3a43b41c388ff022a25c40ba818903aa009c086807b0462010c0fa81ed0bc200cc3dc815509a2035c10690ad124618442c88d0c834b0694114807b0462010c102807303da00cc1c385a906220d0468981ed0066103c4994115846204540da4341846200cc0ba8181022a29440da431180f608c4102846d0382060418881d70dc10c462d48073046206b4305811521ea078c70881b50f5e18f484a4229834a07b448141a583da01ec0198c3a8087010c0fa81ed00f606b42f0803308e61e8c0d2822910420d041888175085a0824a7590ad124618542b584e31b310c4611481a50f4607d40f6803306823b2c18880572136343a188c1ed034a1e8c114834100f600cc2c580e519c63394a73876f2d760c4463f434183da07d403d81ad00662b6457f8b0101ca015c7b794eb15f2046c57d4229834a1e8c0fa81ed0bc200ccaf68615124642b441091690bc200cc0f695ed0c2a248c86990ad00f616a40fa860d04122d7c765822907060fac6718dad01ca43dc1a0805687d707d476585e1006657b430a8923215a082449288f121a618341f58341243a361c6c88ca50b22268434a8a1108650d063b796010aa6336c294904506823d8a1f5c5e10c2a248c85681f50412249447890d30066323c02b818119ca336463f90f70d2a01f497c422983da178430a892511e2248c869807b0b5206b4305803303ce01bc1f58853081a08a43b7921d1b0e36442c8842f07d22682114d6010452336a1f5c5e10c2a248c85681f503da082449288f100f600cc64780570302339466c94e7190a14ec8fd41a580f606b43d181f5090217a40d2807b035a1a4c050837b1c56575ca68931310421e8c24085a903ea07b401980570b160f2c4a3855f023214d4364843b190a2eac58083111949069603d81ad0f4612040fa85e900f6) (ReplayFast.packedGroup 6 0x3dbc09f859102f2248c2b5883f18c105e685690d323da21fc90e40bd905a20fc05e413fa9ce085c65140e580862cb42c98ca31952539a05ec075135a17d405e80e503de05e46bd8d79148a291c57a86e90fde335c09f8b75070217fc11e89051e72585c513417980ea02f40728179034206a47b781a4835317d42ff85670702166c29b8a79163a2a4467c823d111e24141378e5b144e19e40c48b3e834b136c2f0964b12d644543078d26834301d40bc81a11ede233a0d0c1a11bd206945cf8cf909e648a20d0c1a119722e720d0c5e12c961df44b59569170905e623685e1213e1e444408cc50a9a05d45cf8b850b22328a072c0430bc231e46278c7b158a2764b25877d12d62cec88a95590c1e319205ec1a1017a471c03a80e5070205e484d8175042a0eb4a1f8ada82f3294c00491c703de17843e4881921e225ac1d69115287e2bbc30a40e5a38e07bc2f0817901ca426c0ba8209215a2254491896d275a20645b9417996e2117c66940e5a38e07bc2f080e50352183c49190ad21a6479c40c817916e506a65b58d61027f461486e40e599aa2d240f58cd0817b01d402185e1017a2af46268c4b138a20644b5911521ba183c5979559188d02f60d08075017a010c2f0800901ca30d4307892321a604fa072c9bf2ab22aea05ec0430bc202f407288190efa3dbc4b595691661068603a909f0f22153444081750342471c23685e1198a2dcc5b887c90bc5068602181ed008617840d090ad112a248c4b690dd0352592c59b41ed989a312c5978c4703d71f243748593142d01d641f8eed00e9079689b8d20837b471c6a741a5a38e371203ed1c7105a353a03ac10b034a4cb403e807515a901f641f81a502164cb441b807d105a042c0d28fef1246434c85681ef00ea06f411e838103ca33e467b89fd13f6479c62d817519de382c0f0836d035645920f2c009103233320dec10b034a01d47f7892319322d1a0d4cc770c1e318a0d3c0431849069641b80750216010c9554181808200fc1ae417787760d5ca63835d06420c7c1318559276a023c13d841105fe0bdc33e930a82cb010c6204075907e01d40048165106e2baa0b2c10b00ea20b40c08aec80eb05941ba807d021601d493c88371fde248c85695bb16c901d61ba807d24f2059403e8009021620b41968387034a01d2070c2c905ed01d67f789251106248c34f90ad124240cc0f7858b006628c451a8b6702f6469c0d181f1249601d40bb83ed07721dc401a80bb11aa2304070884a834b042c0c0cc971fdd05fe12f8259034d05960218165106e31020b2c10b0b16010c2f086131246434c41680091032310a03ec83f00f903960218b3907f630ba03ec82d00f9038618d8164813323241b4407d80fa0264070817f0215038604c807d0216162c0218c27189e4cdc41b8c4c813301f40858099238e039466740bd80861eea04cc10b00860394612407d821601f405e8adb106e0dd468580a103de3fbc49090e52066342404c8a70817b20dc05e810b0b1630b46a740bd80fa042c02191c70fa63fbc49090e5017a2b0c2ed8ac0817b0dd411e80bd01c2248c8698009238e010c09f40e186ea16a444786572dce471c085858b0086178430884d101c2274c4ea92d3004e1abc63084e718ce45f40ad40e18bc2162c30891c700864f8c27980e0827f592c62040e1912230da05ec009238e010c61c833901330eb4a1f407d906e042c2c5804301c201f404c8fef1242248c49290330d3e220c05e8c4d16e628e40d1924b02ee4bd40de80f901ae01bc0ac85050a16358a05ec10b013202f2050c0431861026602180991fde248c856813f0086471c7038b3881331a043e680990bb62e7204cc7cd0d02010c8e38c0d166d01f60858043013201f40508181189a294c6bd418180863fbc49190ad0b1614ac0c08c4f16ea07bc0bd91932d6506062c5852b008606743e48c4b03de5aca04cc10b0b1614ac02181f5013202847f796b312461f4c3e690ad027f31ecadd8b9e81c3038454c8af3198e2bc2070c04301c22a845618b1d076a469a070c0430d022a548e28aa28143042c02180e101422db49978c4881c3042c05080430bc202f46268cc516e502f63f7810b1fde248c86990ad008620645f38b7081433fbc49190d3215a2484466858b0086381c0508977173d02860fa83750bc21f346519355243a1fcc0ba876f165502667f78921008602643408b351f3e2e4204ccc6f1f3e376a03ecfef1246434c03e8d6b1ad220646b3407d9c0e2e3c6398b8c80f716744088d2327ed015e0f6803301c2346a021c0e103da00cc021882914ba20cc050404380ae07f405e812900f616a40d6804303da182c306803300fa026498988210f46340c32c912510a603e4385840d20a21314343846b027e36b40f28d8e827f00cc27b856b1242240425e8d9b11fa362a04cc07d017a03840f680331b5e02648a2817520d501f602b80bd025207b4306807d1a061e8c4e8407d817a03840f685e1006636946d7858b09ee184449190ad00fa0604673407d83da03840198a5d14be01f402b80bd025207b403d83c5100a230a03ec0e103da00cc04c807b00ae02f46d784f70bc2162c308892511e21f6c2d48d8900fa4cfc6ce407da946297c0d6807d08b6329a03ec07d101d038603d80e10352015c3ed81fd078a4cfcb6d81ea81c3)))) (q (q (ReplayFast.packedGroup 6 0x97412c936d1ea6128c4f487fb227a56e410b81d6824b17049d5408d8026097499d4025a7de09a40238eb680330064046802503c101ce03a8bbe804b004c00a83f280430b04b0e82ba80374fec8af96cf04d9004e13086410c660f8c381940b1e2e10ec01082610c8218cc1f1870328163adc03983e507ce19240098125004a07c426782e714f6006ca66862b2d5e181c136827106fe19e4a70815305821ef43d68dea87c7049403985050c92004c01281f114f509867cd81248433109474d4125887620fc009802101da0f9c3208531004a18cc00d844308b253340928219289a1c0c78b42198c8218cc22f4125888601cc09283bf00360094010801308b25334934857503fa10bc1f1863304e209840cb8a650b820862130c633002609c400d802500421164a66883f088601cc09283bf24d215d48a183e304c20d242a98a1f00ea116a130c83f0c8218cc00d80250042004c22c94cd106e1c042218073024a450c1df80ed085e0f8c9d4916d13ea38548f4810b08b601d41308be31335116e4bf830b1369116641f86410c66116c009802101da3ada221c013004203b42218eb7107e1904319845a888720fc320863308b2110c22dc8370e01116601080130c825abc217863304e209b4a708841048d110e009802101da3c5a217c43b108210ec41b843b0886004c320863308b609c422c842f08bf1c0478b445b87c6004c01280210036428c50f80752905116631986410e0e004c1388f168887004c01080ec8877004c01280210036282c019948288673ca41998f3c885f01cc2818725098d10b60a180c324ee4cf41ad441d9a2e3ce444b8f208827118c82784a6881f322c3c78a4106b9103628f95fe87ff16b48d143fd86f21ad498a43fb86f234821b3c2c706cd0fb64ee86eb07d736340198c0487d300cc60043e193c200cc4d243b981d2119453743b7a916530c53b839321250e26b4d908086d317dc297936d1ea629dc07487fb0ff2124445194f486b30f644a6434192465adc5f543398e9a0c6e0f882fc86233c5c84b8f52861f119c22840d58692035214dd2171e3109be2c985911645091606c8bca84871fec1aa42298c1e4f8c5fc412b82562f8210bc5f51805084e0f7929f26fd08366b98de70fa631d41da8de3141a2034b128dd6840b0fdc3ee41f1822e1b320d0c1a126fd07b6354961883d71adc16189a3262d07a655b8075163107963bc817d0a59077624187190dfd06f635f90770bd602ac95c93a4836b351c03b8bde83673be47b0853b1ed506a60499272834f0d740b58354834b06942c2841d128d069680684cf0ba626ea0d1c5a50b6d06860d1889b1106163a0cec3bf256a01dc4d541938ae216140f441919e6a1d1c79b417980ee03620b2c07501b104ae1da8ba082470d34ad9411b8c620c9a088cc9100ea2eba07dc4e109ee2aba07cd3cf20da4f32077c32714cd02d60c8859d0f2206d407295d70b0e5aea050c077014201d41b983bb016903961ae80e506ad02d6a5181910f2246dc85181b5133217041f18e2b0ab1028641f837500ee0eec30680430142091ca7080fb00de02d403a8599014217843c8854d01de03e40ba891719e503ee30680430142091c03b83bb29c2183402180a1048e01d42f0859b105a1e4407d80ef110226b4187854d02ea09b473791e71e2a42b4491811105363ca2088cb450c1e2d0a077c60d0086091c07740fb8bc24eb449190d3022102861ba80a081df1c140778f3881f3164c0d19139275903561a388570aa5028603b8867077601d4021859b0f22028406a80fb059203e48b68355222e09941f181e481f30eec43380fb05921e442cd8321063e352c4db839d01f20f8c6f585530f5a32aa07cc867077605dc4a78caa81ab1e442cd83bb07b6219c13d80d505ce0b1c16482e5025634848bd94c7226d035613d827d0f22166c9e583a1222e447c190831f1a960d1c1f1804d276a45ec091906f0ab24a242e882c3029a0352050c7910b3602848b696e306a9028605080fb058e1e442cd8321063e352c1ce80e506ba064c07c85f5238626b43b0847d276a1e743e240f98e0a03e207dc7910b364f2c17b9117223e043c0848c6881431e442cd80a105ce0b1c16482e5025603ec440830f135a062ca24932b22bd03ee3c8859b0e0a03ec8b6835522be4a4447c40fb858e1e442cd80e506ba03e684c8f1681cb0d1c48b40a18f22166c29793cb0742445c88f831f1a960f8c0269039276a0bf43448e1f2d4a02844d69137017b1b3c7a940a18e0a419478b407d88f611c47fb4077905a01f4684807d008630c403e8d0b03de01dc3e4957b19fd01f603e81bd02ca01f641f807700fa471c4628d3080fb01dc03e81f51d96010c61b407d80ee20fc02180a1034e0fec004807d1e4607d402180bd18d62b1408d86ff18e216449328c64817b010c61b8abb033a1bfc61c859124ca30d2050c07500860dd46b6807d1e46077203ec04306b22cca03bc82d107e01f4684807d014202f403a8077213615340ba876f23ce33b444a892312da15acaf58d7880ef166c68581ef0bc21f240048cfd0ad6104c03b8591124634040d9861718b901f6072807d0141039605080bd00ea166c8e281ef0252010c7b7813f02f215742c888991246084c2b580f9105a370c92480fa814302840218c41017a039403a859d0086) (q (ReplayFast.packedGroup 6 0x2364b0786ed098a0b4c76f875111623e422f6c51b02261d8412c81fd078a0db4307405d80ba178a137c51b02261d8412c8771068208dc13785ed02b20aa453045ed8226096428d87610ee20d0411b826f047208c40748565261d0d0628d815b01d21c7a137c51b04b2044c3b0877104fe17b41a080e90e3e08e41188bdb0eea1b8c251937104dd0d0628d81130ec21dc42f6827f02b2056c71880a9014a08e43af86e317b609be1378bdf0bbe5524af183408ec3011c02081588bdb010c019851b022609fc3b0846501d240640ac815b058a38c415482390ebe36ac6d48d590dc61bcc3e485ed03ea1fcca748961075a538a3b8ca7504da1da6333875e8ec3146c12c81130e3e08e40218a068e3f29fc675427f8a36044c38f827f0e461d7c979949e84ff03ac07484a509221d3412c866d0de606a453a856502261d8413f88170226146c12c86e7002e023c03692c319d509fe089851b04b2182c154815d043e205c37385d704fe14cc2ed4761a476183a38fc1130a3605640208e310e464bc43af82a914e91c6605490428e2f1a3c04547138066010c6d447118d4a5462387d217094d1bfe75e82d11f151b9e3058ecd04b2009c2f1804f09511b3632984250cea574a364c653085234e235bc75505f51a76ac287068d2f056ca5681588a7b430429e40e58b361e44072835706ba1afc06a46818b9e17242ea80c527f219e60e181e08cc753a417c46598aa60d9a32bca2d01da0f0406383a68c975b4401346498a4a19062db87c48c6b38cc1678e268c6717940638f528c6317cc400462b950a0b4c8c08fc68ab700241828c7c876b38d452482d11dfe14ec7c6436783ca042a083c0eb020d0c8e567804315490b560b8839d29020c8a148c29128d9079652482df1e1a3f1c29d8fd8810f3f3416e8f6281073d4c78b80c7003204a4797909901ea00a4024894d0286054404381e51ec63b6c73c8ef91ec20f6404141e5929a3c5c7a980c701ea01240148f2f01ae07947b68e7d1dba3dc4029842705aa021443188bb06ce3d740dc8b51169e2cf45a684ed1cfe1af40044367879e0dfc6408c8309da0c5216ac2a107b23d72043c94d05ba3a4c7868ee91f9a3f1c1ec829700a6109c32f922f04a222ac0434083810606e4917420d8e2650420fbc6db0115079675991291df50086420801900422e646f38de5182e35d406c94f72d8e32fc65e896a8043079401081f70216210406c81ef110205d41068d731ae217b48778818841b08444208019076a257c5cb82d5041907de1088841003207dc10694f706ce0ed4789880d172a1c2c2ad436783de35c45b7881912d6224c8d941f783de25cc85690d323662e5c40c8b9483cb00844208c1317ca2f4c0f283b5141a2034b128c0a83cb21045f281f7076a0064b378b2680430d9c41f862b03ca008408541e59082305460986e9182e1f2400c8b2703ca33d45e5462b86ce21045d44367908230f467a80d88027004c1b341eb802607aa0d2c013034910c6009843082ef004c0bb407b802601ea30bc01315350fee00983fa8c27004c519461180262452283c0130a0d183e00989ba85c3004c1704469802611a21d1c01307450eae00983aa8bff004c45044038026100a2fdc0130ec111f6009847c8bd7004c6a445e98026350a2f1c01322f9176e00991dc8b6f004c89b45b580264b422d9c013113d16b600993b28b57004caaa4411802610422c7c0130f251596009923487bb004c1ee455f80264682242c0130909156600985588abb004c4e740958026025229fc0132aad14c600996128a5b004c8ac452b802654e2284c0130a111496009894e8a07004c94144cf802650ba1f7c01328750f06009906e820f004c083437d80261ada19bc01323a908f600990fa8453004c8b241dd802645ea0dec013202906a60099162833b004c89541938026408a0bcc013128d02be0098ff28117004c32540278026009a010c013066d006641f8841002606741be823d24fe0f6c1e08837014a064cb4a85a907de06a40d58019004205e432b808b03e255c401381bd02ba03242918503099d00860ce837d047a0f6c00c802117b50066009819d014a08f41f781ab06fa16a40d49695003245f432b9570804306741be823d004249fc1ed83c1106e0eb4057808b199a00245e08bcd03ba2f1a057c19d047a49fc41b908702ea042c0de96970b16002411489230d3e434c29f8c0f2c962f3a010c83f033a0df40529087065a008411e83db05c60bbc33c819d06fa08f41ed8837065a029495b85a916a600643828f528033004c0ce837d047a0064052908700425a5405781ab05de45f433c419d870220dca1f83bb1082243c0ce4503847a0f6c1758705047a15a226dc6352add131e4ba8f64898b0b4c7b944bd82ca2efa095c12b179d12ee174815c890716142ba920086cb0cb406c436199760d841b28b568903314c0198ba488f756bc6c18d9709ba369a08fc11f175d11ce334963e88e3304486c8b6288d716a43e244678ade1f142bc857f2101117e3a3800888b724f434e445985ca0552221c86106dd10ee00486eb0dd234ba217c5490bf50fce41b870487cb48845c14261870609820ebc3e503ae28221f3c7b71f410f9601989a687c7097412c936c84c31aec15e41d783ae190c12e82590c6a198c7a941d79072097412c8f532a0e) (ReplayFast.packedGroup 6 0xdfc1ec83d506b621049b68a8b041e41947a8832b05064f2c69a94f50816044408582891ddd0ce639d863526da29dc7a9833907aa0d541b4883110720e2410783bb27f50e2607486f3072a0e221b4c73b06720f541aa936d008a18d453b8f5311f60da41cac397072a42021b4c01926da011419c83d51a7e3d4c53b863511f61cec1b4823527f50ce639d8cf126da011439d8f5307b2115c0d3833911f10e263c9838891f723f438287f92b6d23e69b68019008a0f6469f88371ea64db447c87048e7700647a988fb1ea64db439d889911ff06cc47ec7ff094a1c1247dd36d2252066447cc4a31c1906ce9b694f526da042c2058a85059e06ca39dc01926da0cb439d88eb87b210723e9c83f106e08d4193473b865a299c83e833c89cb1cec3e940fb91d603ec2728c0a91e314d40b4888891df345c73948eb81f62ac2471c57123f905960b28bac80370b34317863f00352386b3a85d680db15ec2bb853500d900ee01d829d0d99237e3d696a691b303cc07684a5018a3f9c3fc8a2891ab19b4467c04b04d9232636a866d0e0d23165878bc29183042c66f48bd8daa5aba08dc26904d6003c08d48ab893a03ca0f0c03d008a0782451cbdd2c352286012936c913f1d6478b40d9961e03645e1489b961e330a44ccb0f107e330a44bc2e71ea51c6e901871b0a55224e4d793bd1ea51fae27684f709e613845e38aa7178a456c5e445dd8bba5b12298c4570a61191e32387ea8d9b1cec366434588ae0d122f6c6310bd9190622b86408243166c090401384ba004a448c28f11d51b2601886c882ff05fc0eb40a18fd20282405c76b101507de12e81f6816b0dec05a445788ae075a443c25f0ece022a208cfaf08211ec615c87b08bf715fc2fd45eb86f217aa442c535141d220e719887f85a6394243dc19706b521ce12e86370c7e1b546a04861a07229d42554857808e01044cf4855a8d624e2429c2c7004d21465ff80331b0d212e75b950f26d901b60368026904f0d1ca87480f867a299c0cc816b27a52036825905527de12aa2ddd091206e18bc2dd480b873e06fa402c2eb0ebd084e71382dd1ca105ee0bd82128e331c6409a813b1d391fbe56b8ed7026239c23f5c23d0c891f1e73687c71d1d1be674982dd1cf114ae23086f90a551f960b883568ed319b43b447dd80862ec23e9c0310d991f4602a88ad2b290ea61e083a88f8f39b457047bb846a2684b0a41f78cfa07da318c2b31d41081610286310b5611f23dccd1500862f423d2c2ed02b51e7e7f092c88e571e8c395479d870611aa3c9c76b0fcd1df621180b28ef7073c12744efa82250dc85944d99a522b9427784d91ba51dde01981c11b3d1dce24c91488ee32474833471f854a37ea38cceab025a3b5a388c71115fa13c627880088e2313bc2768afe8ddf06a4b1446ed8066010c6a98d93238e1202373c74d0011185e0198bd687d31ccc27684e107d2185a324c47b006601fa318c7830a99185ea6e84e11b1517b60208565948209c22afd04f0cd61c1a218c189004d10660b98026877f1c94a6b43b981d203ac84881fd0c1d09fe12c86710f6e1ecc11e82c1008209c2038c5190be201c20abc66d20e1041e0fe83c5271901c625584a90cda118c380405784b2015c11b83bf0862041c69e405780e2011c0208057047214640ab405780e20174004827f0066015c1dc830519410ee6019826306ca338213fcbd100ba27c203fc07f181613745fe407f89e613845fd407180ba09fc03f85150b4a01c43c583b9207202a41bc920687731454038878b04b20ee43e58a7480e3485c038826886831cc439b427f81ba211203fc27f04b201fc1dc93690bf20d021dcc5f90f160d0640091d3024a27d40a2815101d2089e2b2822680ff09fc1a0825900ba4d842af80090612281c03f8bd0868b15b42998648868317e411c85190c4215d487683410cda1fe4136834512de1b9a1a2c5750ba63ffa1a0c2390a3217e4310857504b212ac25381250c62174c768936b0692089c910810d0bc509fe02e860b208614bc4cb85f5108a09fc23281fb0bae1fe41a083b884ff017482189971402211433982590c16159413f921720720d1406a86170c7645dc05786f5083e09ba1a0c52f090e513424a8a0104b2485c81c861722ed09fe12c90430bea100c90b426f8b6e214a02ec1130a36017437d826f02b2556c4ff9217207245dc38c426f80ba096428d86fb02261d84115826f0ce609fc3eb83370d4a3d7c428427f80ba09bc90b851b0df6044c3b0822b091e09641dc85650bf21b9c8bb8419208509be28d805d0df6044c3b0822b04b20ee42b28341029a17e4253812508c6200412c8ed1069e163c352871110a108ae2fc903904da0494a62405d8226146c12c822b046e29fc0ad815d00ba0d02115c26f04fe010c08985ed05d608ac50345ed84fe146c12c8043022609bc3b085ed0aca1bb450343418a36044c3b082590682089c81c8a7514091bb6089851b0472262c89385f1044e1d3482190c484ff2f7c13f826f0a36044c3b0825905ce17b42b282f10c1e05e42e185d304f640e453a84a68bdb03a40fd95f884ff044c2f6826f04fe1bb407481fb2bf20bac3778ebd0e9a0b7c7de46ed8a360964137871d0bda044c3b0827f0aca0b3417b83ad0dda056c1a08227297e40e450246ed84722f6c5f085df0e66))) (q (ReplayFast.packedGroup 6 0xdce00c85c30ba605c42b9824126da08cc34083730e5115ce2ea85c90b9e170c1ce96e086b3031c92e408386b2020a2b3c7e12ce9020e7a9894f07260e741cf8f17018e084ca618083008a49dc84c80190d8e15567068d3e8107084ca618f17010616fc6658555067a0d7441684bc81070d7419e83db0426530c78b85d70c36159c1228083003216a40798bbf224201d2041c245177e01d402196010105159e1ed861b124a33242b38bbf00ea010c2fa80838106091a2b3cf531e2e031c10994c3003215cc18880f3103e159c971872f00ea03ec043494f9ea63c5c848863f138125267068198928f27dc10b8ed88f4b1e943af494580824d824a1c75523b11c5e17281588aef15dc2998716927b22242af49379d120a6473b446588ca0ac2476c8ed10ca022249ac0a51d4124ce3af8008926300c421495228f4f27dc6a68ed88ddf1bbc0fa8b5c8ddf2ef45d14431839e056a0c7c18f08610ca600a8017065103f63d386ee802703f44638012925f05a42eb492d80560202492c899001123460fe83c51f5e004c1d3445d810e3d4c78b80c7109e00243a287470e7e131c7eb80bd243219f439882eb22da48f4283845d0c21046e153811a85af033406182d690f73b4475b48518e6e00223f3cf331e7639bc79b88691da51a4e65080331771008e1bd86931c620d72008c37b04be0044011887a8f1b1b443f3426f8f22075c3c1878d04de107c045484f84b209747a9478f8f5e4ada351c2a9291d15ce2c38573038649dc0f3447b9e2e0c4446880f287732eec26e885084cf0f1cac9882b0f46322c3c7862f124a0fec41589250f4658a4b1b83c72b26322c3c7882910421f847d7860908f65bb44e882e70026340c934800b04ce15ec2c283b90d463c5c2f18049008a213a351c1fd0d461c121dcc7a313a249a42c2857b1056340cb7682e703fa18bc41095930fc2182481783b91e2e1a8e3a587732a621acc47986a30612277a359c649001111ee41589250f4658dc1e3959319161e3c414824b04920dec8478a410d66198478b8151010e11ec324830113bd24962ba85a9261e0922071c96901c524660239296922f0cbc1a98898922b1f6cb3a47f78fee1f9a071caab01c62fb2077c8eb01de2262377c25d05921bba483ce0129663982482d32901e522865748ac88457011c115487fa07212aa439c35511311f7612586a38fba328232dcfd3139a3f1a2e5c04710750cbe197951a817b1b6c05e44799e0e3c2423c8ea28b7b016c013456d8126009a288c2c901150d463a28008807314443d985770ada0d442298511007214bc95c867304b2172c29985790b7a40e432d82a90d46287443984ad011616e434743518a2221fc1a880390a5e4ae424b825690ff485c01c451190fe1efc01c804f0ce621fc41d852f257215dc2b6921720720ddc159865b08a6386c288824e90ff00e450c85330ce640e435e86ab0d4629cc0fb89168d4714bc71988830816241a32dc5770ada1454a8e45ed85c63ada228cd9107bf00cc60340398af215b42f68039069a0d443e285ed00720d441a6804b0af2199c845826c84ab0aaca4f40398bda196c1a48451114238cc48a887f04b2285412a94bf1c620aa47088e431c9638dc7048e2f00720f7c0b180c10d46290a450c5ed1232095a228c65b0ada15dc3d984508cb739647218915084638444c2865b007223b443289051142054470d490584b214bc2bb856d15ca24142268e47142a04d470449058a5e2b9448c80470bda2414211857b11064a5c181866d297e1d3c7048a3d2bae0bec4d88df492332414a0d491584ae17b62bc856d0bda15b42bb84510d7e42ea482c8a10a2214542e585350aee15e42de856d122a12bc336891908a20104a5989070156025c15982a91c660234539868f120a173c2bd82eb281e0f6a48cc9071c661a9c53949179ca2395439c8008922b228424e8515143a220a487ce33120f0b447014905849e386a450c5770ada1134366ce31089506fe29796e1106206fa01ac0350eb61d5c3a682d111b23e443668f94867f0cb4450837f1d760cfc751490389da13dc556490185a23e3247fcec30e7a3b1a47dc74711f31cf47e748eb86d2069c0b58a6711311b3623c86cc91b32a0c7c7483b84e20dc41364839876a042a40bc17102d20d5a3f2c3c10196133c3f282028e1f3924723904e8cf315dc39d43f3907e0fca2bfc35b1f4222621cbc5790afe1cea1cad3610e1d090641f824087130a0434742419ea609049b687fb0e0a127480b80090f660ce63a3941484833d4c31a833914ee09041ca883f26da0e241cb88d90cc203cc1eb8eeb0dfa03b406288fd1fce19e41ae81cf033e18b49778a2d150d19e60e58e652a150e5e9b688fd008a06ca1cac24107123d4c9b6883f067218d453b81e111b24db4120838903c23d4c41f88fd067218d453b83950ff21bf4936439591fa0e549fc8fe70cf10e561ed88170776542a120c3891ea64db441f88fd067218d453b824107b60e549fc85d5102e1fe439d950b072e0d5420e424186720904123473b91fa413c51487030ff242021cac35d083909067a9883f06724db447e883b0e0a127412084a3239a3bacac081b284830904aa7438986ea23aa1b4c35d067a226219cd36d1ea60ce447f833926da3d4c1b484a503650da67a98757282a20e439d833906ba) (q (ReplayFast.packedGroup 6 0x42ec090804b06ad048635684570d421aec13690bb00963adc09083210a21048609090bb0cce09b4006801b1d6d048635f8121208607941b386bb12a50486333859b02420394810455b83a2093a25ed6a3038512ee38f8936842f065410b819a88cf00f406185bc88cb40dc90b8067095e031ca5444119fea091a1eac6c71c190f0e1248057049d0ef624b804929e503de16694f9206e03da1dbcb1b00110ec641e9334872f19a4b0b4381858209f41618265032610421b2c46300cd0d2e8488f168433086474c8fdb08523f7a10cc2191d2e10ac7ee4219884e086219fc2b32965040e1cc88e0800b040c002810485ab0b7c764420da47a40da086c0c325de043401341f38e8a1d0c7e541d59fa61cf47eb41bf8ff21fec1ab87e508ca07720c5c8a71d8505c647f82d10e7a3e52042c1bf010a05c403a8c6d05aa0f6c0c593a106fe0dd444c855a831706fc042817107e631b425180c724ee00648708949010a06fc0b88c6d19e105c60ea81bf010a031c12e894d1c36011ca0d933d003207cc70e8171067e0f6cb57820d0dba1b7c0c5958102d24b8c25d418b8bea062c1cc9406867f0dfc47b4171837e02144a6941b008e05c41bf85cb207209a43d48797140505c670e81bf010a031c4a6933d2836011c70d81d507b65abc317863f0dba09c419f835707260ba40ae832b02e24b8a19fc1bf129a021406383db2d5e18bc70081d505c64122106c8bd2d5e3f8c4a641d5810a06fc19f894d18da43840df8085067e253463683db069607541f9837f06ea06642a6820c869702140df833f129a31b41ed808327420dfc1a5857f06b6156a1a5c085037e31b4870433f810a06fc16a833f07aa172c31883430c5e19cc848923d22da506c48884a6867f031c1ed96af0c5e38041548e3105aa1b6c43b8f391e6e3c7432782e911623b4a16acc6d21060f6a042c1bf0ad20fcc251849d08da3fac78a8f351e6652fc841828507b6021473782b705523cdc78e8653084a1d1c33b88550d3502161428f35130e00c421382d51e3a0154a2e808485ab0a141558f3709ca0bc479d41bf9442097c2a18837037d097e79c82df1d51067e123856883034ae4893904282ef1d5c3a6951f0bb501d603a81710106067c023825f018a009c2ea83f30302209c98d94bf210628b40f98177040507ce2ae805680eb067c04183f30302209c25294f5094619b4085898503e61cec418884300e907ce302860900eb020c1f98181033e07cc41384a529ea12742488047297e420c33682d5106e20fc0ab8397001241a484586d10e1e15bc03f87c500ea0aac17d82f925de0eec01042d587e6067c24e8491010619b430382d52bca13243a6867885ab011c30192ef028649320f9d31b297e420c413825f21260e7c0bb8a1c833f20dc01ac083006a067c81c804f07e6125424f834704be20fc8348235266a1b44702890f127a05c419582010782013c50088812086025c35f83b083c7032c17e419f81060fcc01a819f068e060408583b5037f20fc99a419f8bea07ca01ac08307e6060490b950f27de4d84142804111a60dfc0cf863f046a0dcc418875b11320b0401a82e50f8e1d84554807506c900d671a833f006a24020cfc08327464d820c0d36b0ece0d243fd895b242e2682041c083033e4db478b86d50ff606020cfc0830ece067c0df87fb0f6e0f6c1db8c6d04820f0c1de91f90f1a22120dfc94d033f20fc0df83f31ea6031c07a804901e647c404187b3033d06fe04181bf1ea6530c10981e3073e0e7436392e3107e1ecc0438f53018e131c0cf81c30df2113c4eb419f898e021c1ec80d71082006411b814d0df2067c227842b0e3e32bc5d98cad168630747d8859303724bd20f1c1bf1ea6031c10994c307b2020c1a592192cea0b5497187b3107e21420dfc0830ff619a425284a3093a06fc8498a770c6a078c8408a29082620c4a7c41e3a12609042dc83d7043a0bf20dfc1bf0ae607f412041bf81061fec1eb9669030320fc92b4111a1260e7c840408381060fcc088852f0bea06041eb81e30c1608dc0df936d094653d402293f9222e4bbc2ea9258837f020c1f981bf0221078e088808307e609040dfce0d0ae61b541f985f50a5e128c24684952916175c3fc839f0ed606fc565407380e63322088c1e3010620dc41f8009046a04440c083d9070209049b682371dd656041ae832687030f6441b8083107e558c41683f30daa15cc405911907021244233438187e62954a45941322e640943b988fa8303020c41b883f046a0e041ed84bd0302090225ec3bd13810e060418837105a0f541ba87d3273e090440585431c3a2212088c08307e61294088854283030f6c1c989c08223020c0f1884107b220b425e83f3094a0f6446d8837093e4db436a8373282620fc11a81991a7e06042f5811083c7210404183f303c61ffc252849f0bea4db436a8373282620b441f8381046a236c4e0839307b612f40e782c302230a8c08844bd867a0d7425e4373ac5a44620f1c1e326da0dcc1cf9675003a26da1b9c08307e60dcc0f1948b14aa1dcc8b9936d0daa522c52a882d106e20fc00491eb2ac6504c39888fa83c7020c1b983f309221a0484980c7073e15bc2bd90810b02078a2bdc57b03c700640e1927703c60f640f3468187e61274251837314ee090431a8413228e40a484087f90f25) (ReplayFast.packedGroup 6 0xbf20cfc46d107e0024182808507ae067c7e987471f9a054424d8497145a3f1c0f484c31dd2081450e82f71c3e0aa47498e63085200c42384205810a20fc0048fd30e8e3f340a8830506160f5410241e9907e0024185808507ae3f4c3a38fcd02a20c141ea8e511ca607a4102c311007a0b0c56341e9943a011c99e92ef018a1b5c5c5419f810a0f5c41f867d033e1cc405e86db008e527c155872705ed067e348870b107e0024042819f09a2054424d84970e92252c4a890d3222a3f1c420883f00120c2c41b87bd0f663f6488b810b03d214e4991960f162d067e420883f010a0f5c1ea8e51033e17042e184a10bea3f1c08587b31fb214ec7868045040a0c449778a1d1036527a102c04508c20064074814324be278c69f83a513860aac90c82f6833f3594230808507ae213c1ea84a70092067c00c80e90286497c26496ab0ae2160c3d98403279e159422e419f88c2129c024884f09fe11ec97796ab143a073462f91b7033d071e1728f8283370b9c7c1418f85aa3f620bbd4a10a8502ce9b5803b26da1b543fd9257107e02ca01ac035010a0f5c8b640b3a6d600ec9b686d50cd21fec383925714aa522c1f1875b0eae063c2118cb3211a02cc2a481c7095205dcb7040b3831e108c659936b00764db436a87fb24ae1d5c3ad86690e0e522c10287ab0f6a26f401f84db016613040cc9615033618e469d42059a5650344de81cf0a85063e9b5803b26da1b543fd92570eb619a4383818f1a5603340e38ed9281a04742189340838f152c2a48358831f4dac01d936d0daa1fec92b87570eb619a4383948b07c6081465981c70a9212a41ac81778ba61edc3d587830f2211f446d889928fa05dc0c741c7840a00ec9b5936d0daa1fec92b875728261edc46d81c701660b0c1518bb30066326a059d36b00761edc102936d0daa1fec92b875714aa522c1f1803f058e1eac3da823d131e51f401394a30165071e01d936b0f6e236c3fd820526da1b5492b8757282619a4383948b033258547a587ab0c72123426d81c709821082246c2c305463222102c7b7040a00ec9b5936d0daa1fec92b87572826236c151848c840b4dac01d936d0daa1fec92b87570eb619a4383948b07c6152c227820509b512369b5803b26da1b543fd92570eae20f43b78175091a10bc26d82c30d26010c4a08bb689b74dac01d936d0daa1fec92b883d0ef6150a246d36b00764db436a8a5529160f8c246803f014e065c0cc8167034608f2246d36b00764db436a87fb24ae1d343ab875b0cd21c1ca4583e32682113c25b82e5009a123424f810f099e5394296447595ca250427e442f8496150a1f0c0c7018a29dc31a908080771fec140804526d600ec38284db24ae5b4c53b8635202e128c25286d108264fe47f38169004e18d453b83ab0f6e1eac3da87b31ef6263ca0a82a305861d1c4ef43618a6618d412e86d501150a069b587fb007629dc31a83e105020d821f0c7fb0da21bcc696883d085d0eae120823701090d863fd803b26d619a438384910c6a129453b8757008a20fc3db8361011608f43b28783125e066a1b0c25b1eee23741f042818c6e18f431c86690e0e1294248936b007618d453b80450f5620a40bb82810fee3f9c2eb8169004d0a069b587570f6e51f401d8f7b0c7a18e43d581770f6a20fc1b0811d0bc6059c14043618c7220f401d936b2c2a22641b080e9018627dcb2b847486c318f40c7c18f06c100ee022936b0cd2097436a83972122031c383883d0946127424884a50eae1d3493b803b0c7220fc3d587b70f6a05dca3e802702ce0a04b0a88991e62063c12483611e510a0629a84550cfe047a01dc46d2122097402283ab110e4dac3db823d0f0622640cd8df903fe14b47248e291c8a393401d8e3c82ef0a040bb429b8bee0ac42b7824d053629da2aec5790aed13960a88ffa88ef05347fd447584963fea219c04725dd0e460e692171f8a4c6c7e9804704d20a141c88fcb086605ac0a1814d1dce26f474880310b4611c6a228a3c88674c6c0e68fd305a628747c84391839a4c6c7e982d31f2228740e681511e6d05ae0238269050a485c0e68ed12636096420e80c71e6e3ccc79c8743124a0e4479a896f08ee009c23886312d5a10cc0b58f2688e33cd4094815d1cde0bb4172893109ca3c7a1c8cf331e6e04a40a2814f0fce39bc17389311e39079e0d7898f03cd04763c8876f107e20f441488330aba04741c88bf5060e2ad21c8c59507220c1c55843918722162c238439198ba1f241838ab6823b20f441f824b105200cc56e80df1d5203cc236877708ea0e4462c811d1b550e467f7858b12463174856839088eb20fc23a455d906615742bd8bde8b2b2fc45fb85950f9225922bdc55d0f2220f441f88290ede281c5f087c918ba162c5ec455d907e00cc41e87b888d70dec2354511849625321ecca6710e50f561ec8084865320fc1948f171ea604843af82eb107a031c90c82ed103a2532194cf171ea6031c10994c324ee03cc775937b0afe126c31988291016175c1ce832b0c7e0b32090c7bf00371a8435686bb0242527c1b488eb008a1eb4a618f530426031c194819b2132006c22b864507550ca635086ad018e184435d949f06d2011422b88eb004e144444c8a6706520e741ea90988a23031c1aa90991c1a1b1c1ce801a82431ab435d8f1704da))))) (q (q (q (ReplayFast.packedGroup 6 0x5447e6802d0e8e10ac78684410d363d9c082c65126d63f62044c089020904ce14680550d19041679c81431d6e3f3403282ed0d323f5a060c03317f101960f48e9300ca3f1c0a48fcd084e00c40a081db0252066c7748159020a3a4c0298fc71f9a109c01887331fa6113c3af82a5147a0bc4173872310b63ef47c98cb110d603040cf83b301fd041602987330ea23f5c25a8421147a216c432886310d6246c48588bb020a04cc31484fb062a03041ff83d104ee3e4a0cdc14903d2050416a83ce829301947e381e91d261d747e987551fae21a4774808982963ce2035c2a5052e3f4ca4f8f6680cb07a47498065029205040ed80890252394c218806b00d210dc22d8f6703363d4a22dd045257212dc839443784f20522218c0491c3e0a0c3af862d0a3e101a032c14103b6525c3ae814900921d447eb8fcd03d23a4c0a0825b03b6005c03287f51dd212d4646842185420a5c7d58fc11ecd0f3e38b8eb683d307a41c5c1531e7107a60f494b1028107a60a082e70f863ada0a0cf8303d23a4c3e181411f8e05260ed90391e2d05067c1838b1fa607a474983cf1dd205040a381490f4a3ada1e7c6530e6622c21c5cf8303d23a4c044838b1ea63cbc78b438b9f0607a47188e9285231efc7d541e9851a076c044829103d2108c1c58fc7208a0f3c7e9842b1f9a09e478b43cf811241146498f1687171ccc09486c9084e3f4c3ae8fcc852300c40178fc720723d9a0f4c12903d2548c7e941e982521f4414841db83b61aec7e941db83b63c5c3e1869103d23ba40ed8f171ea6031c0448e93057e0b9c7eb88691f8e0d6602480f483d3076c16a8f1683b70224399812906b23a4c0ed8fd303d20a9c1b18f8283b70d6474981db1d6e3b14142808902521af415590451f063f1c3ae8fcd02b2109c17689a91fae293c42d41e986b23a4c0ed8eb701121a4416082e51dd2056428f9045128607a21acc1db1d6e3b140448733025202a415482b7208a3e0c7e98fc706b241d477482ed02921d7a1acc0331e72051c0a98ee9025e3f320edc1db0f863a4a0edc3591fa61ccc094838b1f8e1b240ed8f8287170e2c1ac80890e6604a482284231fa60a1422d831483b70d647e983cf028a3ba43aa81da879f00c41ac8fd308520e2c142873302521d7c0cf82f31dd10e2e1ac80890e6604a41b18f83054e3eac1e88f391f7a0544178875e86c701bc7e9828504e619dc364825305823f1c45a9045242e2474211834f0d3619447ec4359850a022409486bd1c620aac6498e931f063f1c02a80310ea21d747eb8fcd2b2a109c45642918ea23f5a0f4cfc703b721a47eb419f862a22e451e4089825220f428d8fcd01123d9c0cf8e93005e076c0f48101036e3d4c14b819b0ea20a4416ac1431e710a467eb87331dd2014c25a80058102216c431905310d6246c45d9461000a18a418a8f83076609de1718fbc83d3022478b41db81123c5c10880891ece067c749802f0a363f34236873302523d4c0ed829702863ba4029819b0ea23f5c99484b5000a21b4438886b0c46213442f890b116e518404084f9062a3e0c1b18043245e0abc5da419b805e3f343998fd30ebe10ac32a8d390335076e28d91c8833f02243e18f168113017441e846d0252076c749808920723f1caad949f02023f4c0db82a5139502260ed8e9300ba146c7e6883d08da04a414281e9020206dc0cf82051f8e109c4e580891fa6216c3a882ab20a63f5caca8f82840b146c12c80eb01d2081484f9042840b262435e8437207a575c0c3907883d3076c28d8eb712861dd20edc05d107a076c052810083b7010428d87c310c1067e0db851b08da04a490b8935101a3f1caad8e93050a272c1c84101813228ba06dc28b04ed028602086a3055218b41364099905a021441f80090132076c05082e71d6e3d4c8f88fcd0e8e09547e940a1813220fc0048305010a0f5c1ea8fab1f06028407991f1028605347e68ee91d261d1ca2f8fd3115e229406d8f670cba1ecc7ec40dba8360bda050c3d5010a076c04c8841107e0024182830b1d8a3adc78b80a105da1b6c0cf8ee901b60164a2f88b310de040425984d70e623f3433e81530a463f4c749842313c9076e04c8841107e0024182830b07aa3eac0428fd703aa1cfc7e691f11d8a3c5c0508e310fda052c7498ee90176014c0ed8f83052222cc431886f135204042118a8e83b73c5c33382ab04da1ef43d9804b0cb1026641f8009010a0f5423680991d8a3adc78b80a1033e3f5c0ea873f0cce3f3428a91570132028441f800907aa02141eb846d1d8a3adc78b819f1fae1cfc7ad8fcc833f0c1418582ed05ce1b6c7748f8301760164a2f88b310de040425987310cfa3f4c3a38fcd02a63a4c16090390cb5028675b8ec5108220fc0048305061602147288e5301420bb417386db1dd23e0c05d805928be22cc431886f020203fc25982110e62091c3428687036e076c4e48e9281433c5c7628841107e0024182830b03aa38c4749819f05563b3c41b8aa5159e0c8c55c80a115a5067e41f80091fae1cfc7e6830b108202141eb830507aa3eac7c182ff00aa0a444598863135224b421181b714d6149a04cc83f00120c1404283d707aa3eac1e7819f1fae1cfc7e68151092e3f1c0f48a1d018e24440418f67071649dc7498fe50cbe094478688a9037202620f4cf530866) (q (ReplayFast.packedGroup 6 0x1a647e64003800e3f3401b802f0e1601647c1873f0052014c0358e932b2a289445988b5121224740018fbd07a23eac15a8fd30ebe0d8c21589d7005a5194236844f07ee194423a4003800600bc02c82e908663ada001c06b1d263e0c02980071f9a1cfc01b8ee9071a284c365800301763e4c0028ec480d73e0c0298029000e3f3439f802f008238c41598fd31f5602b47de808100d63ba2040c08105d23ada056c3d101b50206056802e80a7001c7e6802f00b204ec09a88571d8a4bbc7744029800e3f3439f8037005e016481c8fc7005204ec09a813d1d8a3ba4749890712325214a4f864d08da108c0008fd2805300bc81c8fc7000e3f3439f80370e160164568875f0ed238c41368e930052109c3e8400780a63a4c00381371d8a04c4774802f008e01649774007813200dc02c88a100b2026456e830901320164003875d1435001e0038fab07a23ef40298e9300b23f4c16082ef1dd221a47e385ed092e03ca003c0531d2600dc017870b01020ad41538fd303aa3e0c3649595144a3f1c45788b30066212443c8863025e0d8c90b8ec508da0cb41a6802b1352039c7868423000e410c29b8184810300dc02c80991141014e04c802f00a63adc04080ad80b20104977408180a600bcae080a11f05014e017870b1c623f4c0ea867500a60acc1548fab1f0602047ec8a5b1272414c43e4081805e01047188fd305663eac1548f8300d63ba4066805b011a19d402c936b26d23c3419683491f3a488443e8e3f115e22d417484b30962235c7de862906320f44590406b805e290c45788b50962247452d8fd926d64da4786832d06923e740b1831d0c4e22c2029c70b005e38c40ea8fd30082016413682690c5e19340298ee900d622c47c1406b814200ba029c05b011a3bd417282e9294653a201bc285006e014c0358e9280a700bc01b828500b2014c4d88f83051e0202029c0531f56077c1428059005e00dc02380ad1ca2394c0718fd3051e2a347c140e380a63eac02c802f006e011c7288e530f61014e15182a105163f4c0718e92806f014c74980371f560a8c1458fd301c752447c14037805e014c74980371dd23b1409689b31d8a0a1402c94b311ee40e41808ea103ca2b943cb809901c5014e142802f054a0a347e98f830cce4c141364037806e3a4c14282a5051a3f4c3128f82806f00bc142803704b2119c0298081a93e3f4a029c059050a010477a81ab00b602c42d38e511ca60a3ca8b8f82806f00bc02c80411ca2394c75b82e51f060a3c1458fd30f623eaa017cf6700a6020401782971d26016c78b82851ca2394c4048fd305120a740808f82805f02047a98f17005e2444749402f82363e0c79c805305ae3c5c7a980811ece01647288e53005e565445780ff24ee22947e38f0d006e197c7ec8251065a0cd47ce8a2d028208748f88eeb25c60e7c81d41419e2e0164a2b80990a2214048f8411b80a60b947a9410589a252da07fc49727c1020604080ff1d2502060298f53038e014c78b8f67052e3f3409e802f00b21f44213927b1f8d014e7b38f171ea603fc749802f052e0204002cfcd0e7e3ba409880c70e163944729800502823eac0298f830fa20e3421584270d863f4c7e382cd127612842478a6280a73f3439f8ee9096a04c4385805900a657940794053962252f456640059f9a1cfc25a813100a60012040cee901fe3a4c0988f67052e00bc0298f171ea6031c02c8149036e04cc0408f8310ba22941de81051f8e3eac32f82510676046a0a4cee901fe3a4c0988f67052e00bc0298f171ea6031c02c8a97077a3f1c32f88691fa605047d581051f0651643e89085115e108c47392771f8e0164786817d15ca0fd46ec846d0eba14a20a0c0590372046e93b8f0c820b3ba407f8e931e2e01647a983bd1f8e21a47e981311ece0a5c15781050eba2b42082c0590e660f544614101888e3eaa07fcf17011300f402c831080cb0d0c08d405982023f5c02c8f17020a1cfc13c8fcc80b301947c1805905160a3c7d587bf1fa501660448ee900b204047eb94611166218c43781050e7e07547e68141293e0e2c07f41419f9a0adc13c80ff9d26022477481291d8a055405d89c9013252bc07f81b715650196032810103aa0412032c0651ca2394c15586670d061b042d288de820301940808f830282052415589c30b4a394472988de82933f4c0808f831e720b9c75b81511f9a1d1c08241418202225c7c141019e7202247748059033e054c749828d28ba04040cf81511d6e3c5c3338ec502a63a4c015828d01123ba402c8065025228f4040842313860ad47d581b91e1a586c0a08148833f0404044819f02b238c478b419f833e04140a68e93051a02640808309052209cc1af82bb190d067e0a68e93020207347e08fab020a0c240a4419b888602020a4c32d051a0224774805906d609d2082c065001104060448ee902523f4c5218677051e22d448e81011d6e3d4c79c814d02a23a4c7e6802d08561d1c78681050d3504be7e986c91f8e125c1b1903882033ce47e981011d260224774812902a605347e68ec51e2e2244019812f1f8e19cc19f8fab02830f441758fbc820302247748a43116621bc431828f00b204a40378f3902823b140ac8f17017659e438a89c901fe108c7e381b70422411428c8100828302247748a43116a247414786770252) (ReplayFast.packedGroup 6 0x2eb41418eb080e7042c0418085004201641d080c724ee0d4c1978035105a091c25e82450df2010c58f8bad00f22a9a01ac5a90042451c41f810b0292058c78b86d5010620dc01a80770e020e5cac2835500e5058e0109147029216a408580f3018e49dc07688f501060d4c19780728293042c120413986ea21043d981388217042c41f888d1dda2b1a0a0d03911ee1ea40f2413b908241540344139808e012c03a8356825f52fc2b4410b80b2042a096c489206e3ada095c5850b0e1a3a085c10b10820082085c10b04ca04ac023808504b21c9c50e8657032609f417b410b8256011c90b931b1da2287499e80f32be2251c4ca862b021504ae420802100ea0e8402d86dd00d2099412c85b70fc614940c985c70b9a098c095808507aa091ca5185a9025a079c429412d83a621640e2868a825702141ea825904760084034807500b6099413183a10dba04ac17682e507ca4dac0c987e30a4a407c298412b810a08ec0108075074201a4131823327a20964163860e80b7008412c806906e2099403a83a1074a08041ed93a91f5e098c1e0812d00b61b6c095412d8b5a024c123405b80d2098c12c802100ea0e941e0837107420994164827b05fe016c095c381013314940f685b70c8d01fe1dd802080eb01a41a48343068e008403a8eb700fe099404c80e50b360b24320411b85be3b1a04cc069068e0d2403a883f00423adc1ce807f04c609941a18259021600240f292b90812422c35f85fb0b6e124c36d873680ff40e4820836680d301fc0858837242e008408d809900b201a204cc83f0131046e90b9199114601d40f24099a42e543c99a9069113a0ed203fc07f114601fc90b9047208101fe08d8059106e485c0108069a2da48f425783d51f7e0264034843b113201fc198936b05be3a8a08dd21707e6543c4d041118dd62f52082c2df000104061698f8881ff000407dc74301c503de00082df1d81039e374800081c70b7c7614021907e20dc0108009036a1ba404c40db8e6e24ca044c04b0f4e52a203fcfbf031e0ccc034c2df1d71008603483d500ea01dc41b802080ef0cbc0598a6680d320dc0348021907e19b41f9807f0166002404493191102042c0108077179e31cc5ef402187e6022441680470cda585c0ab805900424bbc17e40898cda585c03f800902ae1ecc0b8818a80ff01d41ea80db011201fc00440898cda585c1f98357242e268441c407f8cda585c06d90690da2055c12c804b11aa039c03f80e3010a08dc03b866d2c2e016446a8175121e381483481571a0a07d4044821d209e1764104889512da0be4aee82a9133e2c5a071c1570cda585c83486d101b6235412c804b01ce01fc03b80590dfe20b47c3407f80b21bfc46c884b121e381404283f301ee038c44480ff244a01fc3e580fa81ff160c40f812a81ef08dc2a080fa81cf243c7028059010a0fcc3b9816901c608dc119821d032e0694b6e40e380b2078cb4d40db8cda585c0ab8075010a4c64216808980b20bf2034c075010a0f5441b83f300d24db41d58241094612947758233011208d406d835520f606ca06dc66901662a4a044c91705020f62034c07507aa20dc1f986d5212601a424c849f27fe0dcca0980890166245c92b408986aa1d1c4924069aa060344849948b14aa40dc36a807507aa175c0348397046a0d540e5878c80d30f5441880f707b101661eb808480230164008405387aa01d4121401180a61e2c7a986fd00d21fe4008808926d900469b680530f163d4c251943501b6004422b40db9ea612740348009106a014c3c586fd0dea16dc06d80e708d6038c1278ffa81c7038c2f140e780a63d4c06d849d00d2002441a87f90f161efc1ae804507c2009c071cd650c92405a06dc6f50dfa16dc2519435093a1fe43c584550bf2036c3df86a706ba02bcac080450a663f9c04a40db8b4a11ac3e2844f08960de401e84bd01d241e2044c4550a6a022439d40bb8a6a07e439d408988aa05a4442835a810307f41e283a680a7014c00480698df63d4a029c83526da3d4c04080eb0e66016403481d70dfa1fec3fc849d094629dc31a90170e76014c2f182171aca0cf432487bf2995020602c8f530df60eda035d36d093a3d4a034c06b00d2249402c936d1ea6127480b8b0f19c213dc56c406b80d2249402c936d1ea6127480b8b0f19c213cc2708ffb19b233740a1900680d30164410860d01b101667a985f90ff60eac3fc936d07c249dc0d94053910a05a47d0403792562f3a017c41f0b1201a4347402da94608a2014c55d0bad001e2b98110800b0a3c1438f648007528c2b640018132000402c8b6080030004774812d1d8a0164079800700023ba40988e9300b202640018fd7000a1d5446182a91f060c2c2248fd3025a3b1424b8fc70ca622c2003c0011dd204b4762813101123a4a000c0031fae0bb4002805900063f5c003875527223adc24b8fc705e63e0c06182f50986149c211846d0132213c0148fd30cb6194c1478e930002119c71f8313036207e49cf892901561f72014c00500b2000c7eb80070eaa4e44245849b0986149c04c8e511ca619f421c84451e72092c10e822120164092003c105000b3f3409d8ec5026a3ba409e8e93109e119c02c8eea8007001400180071f9a00dc017870b00b21d7c71882ab293e3a4c81c8ec52c5a04e47e34005800e))) (q (ReplayFast.packedGroup 6 0x59c345881302ed04ee2508497094608240ce829f027640e40cc8f530c221c841064199a0721284251829f092e19bc33283f9038e171c2e68f53010e17942638567101610ac2bf83d90df21ebc3e0898f122504ee10484a3092e084431786730cde1994200813b1ea61d7c1cf82e70afe09841fe81988423067425084a3053e082424b82111ea6085c3084211894606742508209092e485c50085c70b9a213c35d83790ebe1b5c3208791047a4b5c343897a833b082425184970942084412c92170ce640e41098221066e064c0ce85c70b9a1dd436b94f9046f1aec1bc864084431c841104233823a1902110c21120721a9424b84a30ebd085e390877484272804108c2090946125c194866f06521d944278f53018e18447af820d8d421d7a104c4a30412084c01cc52f0072410a104c4a3091e12842eb8019049a485ca61416b883a253412f816b2bf5080605292c90f1e0e0c36c41f9814e071a0f6c9bd03d7113c0e341e98156071a0f3c30500fd078e2f88df283bf237403f41db9056060a0ebc01916ad07563ad89bc83a7176c07941838306072e00c87b8806f006401b416182c200020e3cb15003234320e2c019049d063600c8d18810700641bd85a90fc20f1c04182671f5e06344478558836b10a476141b3807a010478b41ab80321c4c5fa41a5800a0a647a6419f8b8607f4b704195803217542e885c126da3c5c36a8a55291620cc414874d0eb6202c0c280b307b21f043d78195211a445c5458707281a0664081879b2d4a150c409824e832b20cc9b6882910163c5c0c280b307b21ebc3e087570eb617542e08a552916157c026819506f23c5c0598a5529164db41f1819f032e2e0c2a68a6909de4d044b38322833f00642ea85d10b8200740cf4195803217542e885c113ee06540cfc103118d06162bf87b7122d05f600c82490a8505c63b587650afd059612d936d0c6a29dc07780b3122e0cac0b78f510bb61ed434540efa7f603ba0b1c1431ff504ee78b90911ea504e620f8388823f00646fe411b9b760ab417d410b80322d82070c01917a1030617382c0810b0e4c8cc84731ea5020e3d1840e80ff006408f407980322fb402183ea80eb006468740698aaa0d72033c1af20b1019600c95b109da13cc060405b80321aca010c019140d002e02d867100421ea40328eb70ff61ecc75b81572ac609b400594b3050623a400c818b02e2277a032c05b004219c4135878b00b619c401094b30f524cd43d9801912f203fc4ef405ba6da3c5c3fd83968043008475b87fb0f663adc0ab8059831605c40044035803200d2029c0190496288201ac2491441008600c80210ce20a141f180350ffa211499a87b30f0a200c87f800101c6106c08d4035803200843c88263069e19c41f18035108a4cd43d587b3191619ec81b85e9095e12b41718409087e0b0201ac78b00434dac90b89a126d6485c01080350bf24da4020867107c61fec1b2878101161edc0f6403580324da400686710f32227431c87a1059a09fc42282e72c51008675b87fb0f75006602c80651082008400c805300ea48f41d0916d106e01a401a883f266a35142578067208640e4339883b0f222804298805a80cb20fc1f9805300ca002407f88410032014c0348667027209b2032c053108200640348371004201d41d08259059201941c080790fc6016a03cc01904b21492032c84100420064029807507420b1c0348265006a53841f982590552054c2d6814701520bfc07b8faf0fc618447af872d09a5014e01a884100420eec0428143029a006412c80530cce3f040e6949f0556038404c4053806a20b44208021077602140a181510032011c12c805307e6506c8328f5101ea0c6c44183a127960bdc1e0855900ca1a242e381930ce220fc81288e31bdd014e01a882d108200841dd8085028605440a6801904b2014c81c813b297e38040928faf107e18b431782e106820022029c035108200841dd808502a2053400c804704b20dfc160838104f620fc90b931b0782002409283a705ce1cda00cc84100fe01e40858053004201e408587db1f5e00d400c8f1722ee56041ea808306a5042e042803502163c5c0a882131ea601e406380212b26115401a801907aa020c8b6923d06aa0d4c84c84a7196619bca2395811f5e059c0d181928217042c1ea80830293245c05983d88217042c03c839707aa020c1aa410b875600d203cc021077620b40108079010a00d400c83d5010645b491e807714ce0cbc78b81990a9646f48944079848a00d400c8b47124a2efc66790dd1246434c40c8837199900d642083d5006901ce31796a8806b01cc41b80350042042c43383bb010a020c41f83a1041a45b4b0b82350daa0b1c35a8509057a09ec17282e700f22b2c0a4809f039e07241e0841882931b540a485272236091a0a4c41103d501e601a8073106e00841dd810b01060e8441f96170d6a0e5c1f9849d02c60b642d28b0d2a6101ce01a80210216021478b821329863d4c06383bb0592020c106916d02c64f442eb87e30386142201ac837004200d404293d1107e20b4085805901060e848b683a50b9a171c03988db1e2e0fcc1cb96170cd601dc8f583551c1a504c151816480e7008402c810b01060e8401a883f105a031c93b832f06a6002403983f3093a558c042810b048e28b412280430fd6) (q (ReplayFast.packedGroup 6 0x1d6c00080e3085204dc12f8ebf0c3e0c42129c00101c6193c39984230a3e042c18c86770d3624e48298253063b0b7c73043199d0204dc75a43119e2e40e490b82c106ee0bde0e2825e848707b441e8311062a057c0ac802f023a4db482292b92072485c2cc82c106ee114c09182230b0a00d42e18242823b0564144866b080a1d3406686d50e0e045c48a87fb0ffe26bc17b815905120334a8186d507c612dc08e808b0c8a1db4386826b073a522c2eb431583da00bc0f68297057e411416083790e190c460f6810b124e267c9f0802f03d90c061698e8485ef41140304123869e048a17ace811d2a3a3c4c68e6685e7056c38c810a82ab05541e9810a85c3187440a412f825e3fea16cc757108d0b5e00482a18e8a0a8214bc2d9052e0b5c0a6807f293e25e216cc29705ae05340a887bf207207b2150c7391f9d0a5e16b807f029a259c3df829705420a5473c42979d0e0a5c7ab42d780fe0b5ca5f82d59e2a0b5414e42d780fe000416b8e6f029e3cd43a2800905b21d7c79b829d051e1d4c78e42d980fe527c78a82d5852a0b5216bc07f054b0a941508f3705ab1efc79442d18df2131c2148f608577109c7b042b7946e3e02157d21b1ea50ab67d4828f1ee909163df8ff8834b060c1224005800a06947c042a7a43603d447e8705053f29dc31a87f91fcd0a7678a82991e6d0a6e79a8f33084a3cda0eac75703a90a4628f81c6851b29fc32541818e12060204bc097038d09a61bc960c841b10540e342098b3e071a102c2690412081427b820c85173e347c78427084a3a147c88e310eae3d4a0d4c1a909710666592803303310a263af82ed1d6d006600c83c2850f006414d40d980320362140c0191135004e00c801284ff0064377427d8032114213dc019077109e600c88c484ef00643bd427580325282139c0190d2d09be00c848084d30064388426780320fa2131c0190dd9098600c83ea84b700641f6425180322e9a127c0191735088e00c8222849b00641d7424b8032231a124c0191301091e00c930e848b00644fc4243803224a2120c019049908ee00c824a846f0064124423380320e12110c0191a35085e00c8a08842700646c942118032336a106c0191b1d082600c8d8c840b006457c41af803233720d1c0191a21067e00c8d96833b00646d4419980322de20cac0191701064e00c8bec82ef00645fa417180322fca0b3c0191695052600c8844827700646194121803230a205ac019079901ee00c8d1480ef39e41678e8480c3247c15f807e809b05a4ac0402f803220f401785c30b9e17242ea807700c2128c24a807b26da03440cf85732dc207fc217817d045214fc026818480f70184379866b092a01dc90b90390d7628042db82370e9a1e4411e9043082e41fc154868e80c320a4017883d00c2279c78b8513242e19cc027840900323c5c05a83c304bd0186017883d092e018403d813b0ebe1ecc090405d8032017209dc0191ea6031490c81fd00b901ee017807b027601fc0308f5300ee052417681668293018403d807700921b840a487271299059e2e185d5009212147a980c50b9202f490c82e703fe0f04114891f291a048413796aa82930064030802f1052125c03d807702923d4c062883d0ebe059c0b4969b04520e740ae94a10f660f620b3cf5302ce0e740c2416780322e6ca02414980323d4c2e985c90b9e170c0b8413b80f601847a9813b02ce05220b8c3990799059e0a682e70ea20afa0a4c4970ee904ee030894c80f700bc062918c80c300bc062804901da006481c9217005e031424b804900ee20a42ea85c3107a1dd438e807b21220bb40ff83c119d60f0c24280612596410a03dc0192072485c414883d0ad2053410283c280ef213c25183e280c306bc03d405d84922532017c13b00c2017424a866b0de61d5c1f18077005d04e673082d11d0901de90b8a0106f208dc3c8823d208608cc054907e805f018402e86fb027604e49b68149113220a4405807707ce0e0c01789f72a0500be41e806100ba19ac37986fb02760f8c09c936d02922264414880b00ee0f9c1c187c10b6e1d5c52a849529161d3424f852b03260e6c017817102ce068c7ac82bf05fe499c089817c82e304e440583e7009a0f8c429414982e20e7c0a44171aa0600744db814986f2052208ed01f20fd017600c8171242e017409d80610a36124c01c824d090e175c33992170eba3adc36e8a0106f208ca02ec01902e2018409d883d023a017475b869705da1dd208ec01902e219cc90b8061027620f435d8a01023a0de411b87c508c6160c25685f5208646e4127825e82e304ec78b4061827640e403084951e2d018609d903900c204e6a458f1714aa2222031c5a50e81018600c8061027640e40bb936d07c627fc33585d10b8e17342e0883d02e234ac08186110e360e7c2fd8721027206140a4804d0f82009c0b3868b03460bfc20480630bfe231a0b8d36d13fe1bec41e82c7019a20a43c6880b02e2052400c842f0ab65b640ca4061827601840bbc75713fd018609d83e313fe17342e385c1209e1744a768177001a0074084853f02b640e49b682c707c627fc37d866b0b8e173481c88290b6e1e34585806102e226e41fb940c82ef006481c813b26da0f8c4ff866b0ba2171c2e685c1107a34ac0818611073e17ec3908139030a052402687c1004e) (ReplayFast.packedGroup 6 0x304188403980a6145401180010dd600e4694851d09a2108c015831d1e2e01c402c81e5009609b433380fa80b3008c78b81411f7e000437586e5063a014c094876f00b21ecc4bc405980b232d2038c0010dd61b9428e85150a3e13442118f1702520a143e5876f069e3efc12d80598a7a243401883f1037223b201cc02300021bac37480530a2a00ac2cc879123fe09f2015c0230002014c01580390a3e10f40718743001100e601580231e2e40e475b800100a6056417682a100121af4144402b80463c5c75b800100a64114017802b0a3200240ac82ed054100ae0118f17208a410c2fa802f242e002c8c1825f004b00640c18236804700ac9b68023007232dc01c81c7005600940c58107085204e201cc02b0046014c28f851526da19b43a78059004b008c01287590d7e0222012c0230056014c012814b1441009601580230eb24db4b03866d004a415c17d402580461d64015936d2c0e009433680530d52208417d86cf0e621414951402580461d64015936d0cda243c702805307c61c143a591192ac608d424c85190a0a1b44039904f02920aac3d687bd061a1cd417d80cb044a0f241014023805638149b6805307c605640af8039016e1d5c0119039009e485c15a8025208601c488c86d101ca23c40f84071a6da40e415a810f00e208e4067c18300ad01c69b690431a9a485c0278e0507c601c406a81be80e3165c11b4025804600ac01c936d0d7e40e2011c02b007202dc3ab805302be05649b680cf0046071c3a5908d00e205243df9109040e0c3446a92c10445008e02980b70056033c0e38039106a057c24186bf0ff64db401288d51042008c02b8236816f02dc01c87570e09033e0ee88d8816f00ac46c80b7019e071c0eec139084e041a067c0b7007200ac9b68423019e009446a832d20be1ecc71a83b51a5211e43f4877f020f240475f40cf8d7e00e205bc02b00a605649b683e3009e485c82292b9151207c201cc05302b200ac9b6866d121e38141f181ed009e485c01c9045257212dc2cc907f016e0344083905f099e07740678286820f00ac9b6866d007207b495c90450b3240e490b84530b0a20444878e0500a6056425b80b7050a013c0af87050e0e090c083904f0bde044c11b410787c608741e0803505de20bc12786fe81a3170436883370d3900e60f6802f0056062c22f88d88057014c36a802b01a2041c0f681590cd60b94066810f0e06585ca818915007207440308241242d00e601c8a5483a30f8c4448061009e0f02083c0d100561b5402983e303ce041c24c84950912145400581c703a219b499a87f9049609aca268009060a01fc2db879d046e0c8a135c66d0daa0b34b70800d048209c2125cdf51c8610a472541d180a603440f38107001600ac52a896703a205243d1807f03b61e740be41d1a916122424a84990ff25b843b98399289a018403f817d08b20b9c16183a303a23082083c0d1283a1c143ff948b14aa1fe4b70802b12ce4de402981e700c201fc17182c307060de40be824b064e041a0f3c51902e320d438240d18056014c3ad81ed02b200bc172811c80571d5c01586610daa014c38180d10a320564747800905da1cfc74a40d18daa00ac33087031cc20b6c73c805307c6002c0448df70daa198438191190bf237d43fc96e10d7e16dc3de83fb0a4a1db490b85730a2e1dcc02d8e8e8113079c004402b8cc21b5402983e30056071c044815905ca0334a8182d901a2446435f85b70d4e02bc323826b12b201fa068c2d9005e58b2044c6610eb21454381402b80a600ac0ac81550daa1d6488c87f90cc21c0c28c800b09120f8c3df87bd02e20b340688009060a01fc35483450a06182c2c08241291608dc044880682e319841f186d50b6e1c0c00591190bf20024182807f0a4a1aa41a283fb25ba51342b982370a5a1604a45950f100d00ae029842302e2057c08982ed022e0b9409482930eae00aa149c6d5107a20d488c402b846e016c0db8f7f1f9e3b04015813282e3014c06695030cc21b541f187590296446438185f9122a1464244800900160c1403f85250d524b742b98e1d0a59014e0858053133e1d6c19740538216014c4ce899f1d6e033412f861f02e2002c129814905d2042c4ce8eb705da03342b3830c84a717e448a880082e33adc08581711339014e197810b133a014c75b817185ca0c640008171133e1d74129829301c50cbe00481378616042a029c10b133a267c029936d0daa0b944ac807f00c22c1444f870280a7042c0b8813700a60cd43824137826e380a029c10b133e19b40b8899d065e381419a87030ffe413c08581371d52087430f8052866b1d6c4cf432f8216267c3ad941c82e3267c730831d060e0c2c06f80010eb605c2168ceed025207b407988ab0a2600040e382dd05a60cbc16843318a26071a160c12901e50afe1218297057e0b04004837906610cce16987431f210cc6023936107221d0c00043118e721d0c7ea42438486094c188851f0a360a5c15f904502a20cc2188c31100c10cc60e383239cde3cdc2148f328623090c1298311092e144c0e38323065f0cbc50e8e84865f28747c884291f190c8e121875b05a60002188c25304861d6c00087332bf60c0426282d31f22193c02a8a6c84a7090c3ad8f170002038c12981c7063a10a4188851b05be411475f43118216)))) (q (q (ReplayFast.packedGroup 6 0x3d4407a921b018a032401c8025006256242c285830afa105c21a80d119960ac42f785450a8e083c14b83150fbe0da42bf832b064e16cc1bb823680731c1455f8337050d00c6011802b000e128c0798789081616644bd8296804b1d6c015400780a600ac0118063001201b447e800704b2011c98d866d048200e40a881ed01321cec2ea95b7006208c401240318056014c0318009004600e40a881ed000e096404c931b0482011c03688fd0cda1cec2ea95b7018a174c12a8fc102860a5c0948237036e121402684cb006202540b495d68063016c7478fc31f9e3dfc0188132809b09640ab867d015e01c4413863a807300ac011800726360904336804704b2018c47e8053052e002401c8e6f1e66386c39d85d5018a56dc24e81ed1e6a3f04213873f038e3cec35584830b56055c8b3804d00e100e647e80bb021a057424e96d320ca03d43fc92e50519001e0118053000e07b40a88ffb0046001c0f6805302a2051403082e70fcd001e031802b00e61fec3fc802311fa014c14b80090072097416c849d0132001ca2d8e490e7e395a04cce47147e1cfc72a4007892203ac36a909304ba198400390810732141c07e9195074500e6015866100c601cc01180530c6a29dc008873b2226174c2728073002201b40318009202e00e40e392eb0107099c13084d700ef067c0198c0a80e7014c0118063052e00acb6981ed22121ad40e39617007101b603180530056008c036807303da198441a96170072071c35f829680e7018c0158073004501b6031802b004601b4039c8352da501b6011802b297e07b435485a1004607b412a8fc112fa00ac336931b008e0964302805300c623f43108143047e08e40b880e900da1cec0268071266a41c417d40718ff602bc1ab83211e2100e603b90170072109c1678f6080c7014c01581d5081a071a029c02b00a607b43ab832e80a700ac45580228057008c0298047005628749778001060200ac08581311455014e029802b0216008c7a983bd06160b443ae800880bb1714120839480a7008c015810b124e030c029933d010d014e015810b0046249c061813d267a1be2015c0010046012c015805d0106002415081f30cfa026407580e900a61994b5584a100c601c40e68f53017a0d2c175861107de03e2038c00103e60a8433e86e9109e100c3c88d6500e609ec16980711f1d014e000804b005600240f9805d00a50266015800900960004011874500a9020e01580090046012c015805d0002213c15081f30cfa014c0418c930cca510c3d980730291020e0258023000207cc150884f05a61d140438f8f039a031c041921880e70cdc05b40718db648640d4919480bb012c011802b052e000400486bf03e50156000808705a6506c7c7402b809600ac01781ed00460a5c9b880528057012c011802b00aa1d7c35e829680ab008c02a8f5300560b9c4ac805d26e201fa02ec0c706b10156015804b0046011c02a92b92072485c2cc82850d7a25ec121875f0b0a204441e859912f61614929925101ea08dc06282f1045d01560f69371293d012e025851b0a3e00ae011802b00924114157404b8096000400483110046054414b8285057e0b9c2b4404b8046158403981510002002437486eb0132012c7a88071015a50d40cb404b8046158403980e90a2a146424d80551ea6017402581a4815b066407a80c71ea63f0447740998046011c4a640738046054414b80730a2a0802039c02300020a5c1428073057e002418882e7066501ce011856102a2213c02a8f53018e01cc07585190936012c242824480e7054406380f50f7e078202ac02b0012199c01181cd1f82000439c805502023eb406381f724321ecc3d6864480ab000439c82d30cce008c0e6805300e6054402a81b91e763bcc79081f70db64dac3d6864521210156000830905a6008c0e6832d052e0aac0298073050a04a404c8f8d00aa3dca04cc0010e720c2401181cd065a0a5c155805300e60a140948099018e48647c28fc900ab0154018819a8133199c0e68fc1109e0b2404c40738046054473740538056000402983511d1d014e00081c705ba014c15d808680a7008c0e3800105a600e40638297109e3f040e6866700e6014c150407380560022029c6db01324862025c567122a052201ccf8d084e3e3a015c023052e00ac28d86bb03d900ae39981c700460a5c1428129000200ac3ae875105ba0b4c145803900963f0c7e48f610d8a3f041558fa51efa02b41c68fb705d23b8a025c023084e506c043403985ba0a1473c82ab05ea050c737402b804607b40a281510eaa1f9a011c02300020c740158039038e012c02982df0eba06d475f405380a6008c015800100121ba403989f5001602dc70680c1183e0672060c02300021ba401c86eb00a6071c0158591061205dc0d5825103824bdc0ba81e4816f17e440040738046000400486eb00a601cc184807880e7008c00080090dd21bac038803900a6096c12f81c70b2200ac78b826f046e353469489f103264cb497b821102ea1e2c0f2407187be0922029c04b0056008c00080531712148402cc8350875012e01c81c70056008c000831d01ee109c16f8ebe807300ac01c95ff0046014c01c81591d6e000417682d68073014c28f800900463c5c01c804b217603fa025c0231e2e012c15a80fe8097008c0008eb70d7e) (q (ReplayFast.packedGroup 6 0x3a437d80112a062454018802d00ba14d40ff8e1d21010176074814f003e16b42f182291aca024402f823300fe02ac758402d804a02f400f8007010a004407489150062540c24886fb094600f40a7802d00ba16b42f18d650122017c062878b0f7e01a2062c07f015623ca02ec2410a6a07fc0818fae806303a4a818491007a053ca5f931b00ba023c2d68faf078214d40814011810a1bec05e86fd01d2001c01e814f003e009400894bf2636017401885ad0a6a1fec40b873a810b02f4003803d01ea486c0428e3100624c6c12080c5019200943fc87fb1fce15bc52b4085804a0a7a00fc085003d02f605e825e819702a4a5940bd8a86032c70d80bd1441034605294b2819709044a28006817b02f42a180250fb6001c060c2c70cda0f8c02094b3128a4ee42d683c1063e3ebc6ff815b0ee650745f48ce8817b00943fc96e08177087410f8178816f1e2ca004055822e142c02a40b586924da2056d0430f2a485a055c83500b5021612c825d0021015620a902725461694a9840258ffe17dc2fc80852572015405580ad004a071c04c8425015f041475f4099820a3b0a012c5f900aa02143ff80ab000e02642df85f3015a097c0a38eb709a2170c05480a7004a08dc92f822f0106201400440ad8ffe17e404280070132506c0a685688157021404fce31000d02663ff85f70bf2021495c805509a217cc08580f30132071c17b87fd0b4e027c7188667089a105426c86bf119e079204fc10b0132071c07984d125720bdc2d3844f089602ac2c1846b1d41026627a84eb04c102163ff80550be617e43fe808502160ca410284f1001200cc4818260810b021478b8095829a001a042c7ff129901960e3806509d2098202ac05501ae1ffc78b85f70bf24ae402a87ff010a17cc00387fd012a054c06b825e812b035c9fe8a2303ca09dc12f40858ffe015406b80f68103506c2b44073829e001a02ac7ff0bf217dc2f9805510660024000825b0dd601e413781931a5207bc710405595ce01cc2fc87ff00aa3cbc003405580aa05442b440739066002401980730bf21ffc0888eac80e71ffc025c0f702a6012a038cbdf00660632029c60d0291011615682a3056d00ee30b81a280630acca5f4017a6da005c0b18072802f3d4c317863706c200c4304803b00e61b4405e936d05f60bf497683c700a6011447e873b1fce080c788801702da0a0c4038095046e1072022c00926da3d4c02288252da5014e018863f0c8618dc7a985db0de202da022d0170e8e5054a488006806301cc7a986d3017a18fc321863726da00c40228053001201c4a7e85e3249e1c1441a808480e301cc0298009008a3d4c369863f0c8618dc317807101021b04a3880859ea6052480b80af010501c60298009008a01c4040c339202d01c602986370c5e1b0441a8053006201cc7a986d1017a190c9b6870507c2128c2f180eb224e41e4a4a82e080a701cc05e863f0c8618dc9b68f530bb64194029828302c60bea029c031007601cc31f936d015a0612022c07309ca4db2018cf530c7e190c31b936d002e003c29a809f019600c41e080450182413a022cf530c864db431b863f013e032c0228619029101169b68f530c86005c00786d100620ea425283c1074e0eb418f80810c6e18fc04f80cb00e600ec05e804505f60a0c0a485ef010a186c3cf815d00de046c19e8b0f02ce09e409081a1118101169b68f530da200c400b800f0c860f041d383a9063e05bc04086370c7e027c06580730076180c0a182ef00c205249b685d9075a035c2f780850f7e0cf41228b0f02ce09e4090817b118100c67a9936d0c6e190c31f809f019601cc007801d007602f403885c30176011405a824f05fa05140a4860d0bde102c0188053064a0262022c00f002e06c4022814880e314d47a986d10da601c405a860b272501c67a9936d019618dc321863f013e01cc05e82fd028a050c03840cb8c7e190c31b85db1ea1027e0578f5080e337cc0a4403b807605a404f8070818318140a440bb8c86180c0a682fd044e02d204fcf5326da00ec2528f50808b044c11c828c80774db40228073017a190c31b862f1ea607c418d803b0c120f1c976809f094601ac25280e906c2080c209409f8c6e190c31f803b013e02de7a988290e09027e9b680451ea6208c04f403ba6da01147a9863f0c8618dc01d86f1013f02bc153403b80e6027c9b680451ea6128c05b803b239a510c0cb409f813e3d4c3828f530da202f49b680450c8601cc0f882fb0c7e18dc8328283075202b6193847704d1027e03980bd26da0114321831b016a027c05680b79ea61bcc0a440ad817a4db4022864300e607c417d863f0c6e3d4c056816520ca0a0c08d8006815b4db40228073017a190c18d80b50292027e0398f53107a03743824099ac2a3e8406c409586f20d4a039d36d012a01cc7a940959ea64db436883e10386001a039c0730c7e18dc309870480e718fc321863703a501c67a986d10da618dc317836114ee175a036c2c300fe12ec1518dfb052a39ea031cba1006604ea029c7b30f7e069a026cf410e723d0a024c2bd03bd00e678b8f5300921be40638039038501260378006807305344a64031843207aa015c02f211900962c2857520721b32001c09f0005008e126826e800f008c01580070092128c3c4866b081614bc2cc80f3003e) (ReplayFast.packedGroup 6 0xa9473740f381e60b52072c3dd01c903ce718806881e31fbc06c40b18eae029a034c29d00d20a1407880f3297e19b405882e5067e0552079c0f1050a0c0c18280b105ce097c00480c701b6011c06880f481e33c741478f36819b033400440699e520a8c79b406380d2002202ec06300b9012e2808461107a012c97f407380e601840bc4075817a01d2076c09d000101d610680750999012e367804a81ab03540f5405d80ba0222046c129011903ae09480ec81d304a407840e58252049a071c1290475037e09481c481bb056c08540d982ba042a03cc079021501d603a810a80e701cc08540d58522042a033c06702150186030810a81a707e408540d18a36042a067c51902150336287810a8197143408540c98a42042a062c153021503060a7810a8137026c08540bd822e042a05dc113021502de0a6810a816b042408540b3828e042a058c12f144102b6245812c8063010c01840ab8016585a054c00b02ad029e0059118814b002c38340a380161c0204ec00b0e090256005820e8123002c545408f8016558a046c4230161022622581c6810b0fdc0e340798a2a071a03ac50b038d01ce04e81c680db1af40e340698d72071a033c0a9038d019605181c680c71a9c0e340618122071a02ec417038d016e2d281c680ab2c1c03a405395c6075a028c21300663022025c00b159500c62f0804b00a201c4004805b0e4a014c018811500c100c602580510062158c004805b0e420154038860d0bea00bc1b6851b000e01741d6959300c608dc70e874d1c1a28140de4063a4860624114405d83de178401991a728e60854922819480b7012c02880310ac607bc03885e10066016c02880710096017402980550012018c300806080c714bc2fa802f0a36001c03182f905fe180c0a384ab00563874060854280c700bca48875f1c1a02cc4d04061806601d202ec055009601440188563001207bc038860d0bc200cc30392cd098253b428781170ae216fc2e88057075a0efc4ab90a104e5016e1d68057a8e6088202ac60d0476042c0258051006201c42f0805500a6138c68f4055821601543858009000e037c75486031209015600484bf00a61c9479d40538066068a028c47f0097002c018804b0e66014a025c59b078e20843d195932c6e1cac025854d224223940e3404b83de1ccc30685e10106185449190ad04161c1408240318c1a00a2016c03300f209ba014c0330396018a012c0a50215007e0f9800080230564085400d9f4e3c22005c833001204dc006800b0eae004404440138daa033404682e91f5e0b32008c00d013e002c0068661003e4db436a8703004a522c52a800900221fe43fd96e1002622fc005801f26da522c0128a550ff25b8400686610daa1c0c1f182e50d0605640458489037618ea009c36d14aa0f8c0a980a9057216b4052809b27fe071c0d380130a0e13744078b0f035d00360088095002200b4005800d26da522c0128a55106a1fe4b708029038e504c9ff8425009200c40ac82e5022e043c0e8811d09a5012675f82db1ec100c60088147001a4ffc41a802928264db4018804905ce20cc004805b2bca0192018c00b26da522c0128a550ff25b840e3801103b2004c04d807f10661a54004402980aa1474006802914aa002c9b6948b004a1fe4b7080550a2a0b1c285889300da01842eb81ff0daa012c3358ce90a3e004401894170462169c033855904ea014202ac029001a4db40ac82e500c1012e28a851f0e0500c6014800d26da0094005948b14aa1fe4b7080110dee1bf43358055089e4e94674814b24d205f2014c00d004a002c3fc809d014e20d49b6948b14aa5b84009d36d02fa0f14009400d801619b400680cb000d0036008802d106a002c33683e3002200940068e05121e00a400380412966023c01880350096413c41987028097086c05d4031906a033c01a4029838e002c3368d4d01a2410c4de400d906a0044005802507c61fe400386d50cda251402080d1138e090411b81db00ae003446882cc801b07ec33686d5283a034c3a680288017007c005800d1e2e01a405b401d813e3c5a005c01f1e2e002c00881c7208a02bc025809f01310036005801f1d6e3c5c4278011004a200448a800d006202bc00e81c70096026433383370d5209b2025c4250095007600f8eb7004a200448a800d0fae1f6478b884f00ba0072034c0a9000d0176333837d04d90076008801f1d6e474c0128801122a00342d2884f1e2e002c0188835061e161400e802d82a6001a00eceb7019a0074006884f01ee056401680a7001208dc3af82eb0b6900c63eb87d9004a19cc95c8407242e40e419b812306fa02a4b0c400b803e3adc78b8011004a002c4008ffd0ba21f544fa89ff08ca351402b85192086154411b400b9d6e3c5c42780310dbe0174aad8b89001501760088487015a00bc90b903900161e1c2c780a90c3a0df483f40319e2e00942578d450159007e04a80118022007c2b4402d80ca1abc041401f802202f400f941b1299007e0038011003e00e405e80eb01d2213c0a78e31045616b405482a90ad214d401c822b04ca09044278025122a094c8bb80b50f0e4dac05685bb140a3ebc234817305d604aa00fc0bd01d60044074802d003e094a016c0bd002200947a9887b242e20040398124803f4da44a64011817a009400f8007010a))) (q (ReplayFast.packedGroup 6 0x1ba01bc043000100ce01980368007000c01b4009870e03bc004402f805e002203cc1850011006e00d800880ef0f640044075870200da037c733015501b6475800880d70da400440698eea0022032c73301390176b2b803680b343f400440578e66029a029d62d0011012e2ac8036809344c401b4045873e00da01ac7510011009e35d8008804b1d5c0044023872600da00cc3c5006d005600a80010eb63bb200ac00b00e200640008f17000e06cc00a828104e24da40c78779135a0c1c90a4015800e06cc00c800b00e213440008023004a02b40738009066200bc3aa85af095e17d400a80df04bd005678b81b3004a002c0388eb7058a0f8c0228027002a0b2c04682a90cc60eb418381cb0069009e16680270c5e024ca5940459e2e061ca4e903503ca0112012ceb707c60b1c12f80e301be015ca518b828047002c038883d02c100660038001093a06cc488806b109e006407580150c062444005861f023e037c0d681790796052405086b68033000407580c7093a15a2000c00b009601641f180530092008c00c80d10012033c03c8f370e86000424a8323004a026c116806480b3007c00c4053803203440678148809701fc024802300d1012600c80c5000d00d601b87cd00f609fcab393d88047027c00c80531e2e007e0608006803b076411b4019800e008c00f805d105200bc255883d003a00cc033802500a20064009403380fe2a04a0993ff0092109402380d3048e012a011c01f005e0174255883d003a001c01980b9006a01fc540941327fe012401182991d5d00d602e801f107a00bc2558033016a03740038829003a019c012801900a100ce0038d2b2a062a0415480250e9a0bec05d8034803f002400e801f006602a402c805d0e8e504a02ec007016e004a02cc01d000e4ffc05b819080af0f140fe8d370c1d007600e809f00a719843ab80a30156005a00ec01d013e001c05b894c80a34ffc02484252825013e02d805c8023019c008403380661d1c39f8fd480870c4c021404b846e03ca011c0230f9d01160118bd88087008c070403391f23f2a018c0e31e6900b626f806c8053037c79a40238052008c0188023107a0024067802d0066002c0038071016e1ba4000804309ba0824033808100fd010e00593ff07622362016c03b017a008c41e80cb0066001c05b802d0be2012caf24033804600cc06780c9005900ce0198031004500ce0f18022806320f4016c02300b203b2014c30b017e008e01981cb000e008c01680d303d2038c07c402380ee008c00484f30052010c022800b00e200b400386e9023e0094062800115024ffa011c02900ee008c7f789230d3e010c01685a90b1a002c03894510bce2264120837b02fe0114027807f000e07240e7811f0062095c31694b30cfd013e0168025000d011601680f3000e009403f402980ee010c011858d001601c4a28802d005200cc27a80e31e6a03cc03f8383008a1aec79b8f290eb61d541b780011e76232c3278770808b01dc00585b100e100c60188e3101420112018c35d007208f436a80168047008c016c02900a5008e03b80330046167490a4023806600c4019921503ea178403a8829106601c43e6806f004647b49aa817501ae00b4028892112462334869921d2bee1dbc37190411d6e013c1629191071d01462fe95490c2a155c03e402d805a471c0284023906601c43e681f5070e178402185fd0066222c8568895124625b4aa486152bee155c43a846f005a008c02b407580ea020e005807080eb00241c385e100de02148568923132618542ee856b0106098c3978074810b01bc3e68009070e17848f68175010a154c2a7876f0b7e1fc44b591150c2a17742b584d10106098c05e9262810b01bc3e687e90012178404280012bc21fcc335859112d650e488a86150ad601d404140858fd200cc124404f91323adc78b82c5009e19cc1c7831712c609b2018c03700624852037c031006e04fc2c880851c1a44b44d0402980ee4374491800b000e01c40379239011200dc0188763170e00a2044c00b00e2437449190ad0b264d5416f95e28103020443f8f1681032a049b686d501622a040028957291e0224017808e80cb002c038800906161ba4060800102fa019401a4077806601ea036c4f500ed019633680aa808f15d42c280888057160c044401381f203d404080131ff6150c4a680c700560bb40238007012e019c03280e4808f0834ae7402b80263fec2a180f501f203c403380650099004e04080f501f2011c0098a21000e019c3018f35026a3b4a009c00b266a01b401781eb012e01044a28067009a0bcc0158012809b031c075404781ea03e412f8569008e031c02682ed01e203ac033404d809a036c0368008810303d407c80e90186020412f40c381f203d40748f350016232407f8a2100da0b0403380f101aa030c83140e99ff6150c0638007007a03a403340f581f203ec07e8ffb129a1b5404e80a50d6203d207ec0fb01f203f412f816b0202011c132893e81fb03ec00588c90cda2884023893f020103ee79a800b01f6096407e825f0ad2031c080802f242e06043398009009a486464581488203027c14d40fd81f603fc01780fc81ff0024054873f1e7503f63ab829a81f73fec2a1894d0daa128c058829a81f303cc03f40f58cd60a6a026c04d0e7e1d147a440f381e6) (q (ReplayFast.packedGroup 4 0x2a02001c00100121efc0ec80bf016e0f8c062847f0166000c048809511921b54045866b00a200440028032800702dc062800307c602cc78b81b30132036c159800d05d640e4023807300390016007800500fd003e02f948f0c72013c3be800f007e30fc03c4009816602dc062847f0006006c0048f1703660264006801100b652cc81c802b148100360008f17084a02bc339893e801300043738095001a232436a80a50cd219ac03b806b00da00240288045004600fc030804a801b4db405082fa8007000400588d927fe232407b4001802a00dc0178017000607ac05f8001060601fc0f480df0025000e0418037017e00bc00a80010006001c140830700f613d4b238031124600a486981ad004a012402e81d9039e180c00689450955000e0418037017e005c00a800106060c1c03f821700f613d4b2380311246434c01280191e6a037c02e83770232000c03a4025810600dc05f8001060e01ec2ef802f002a1f3400387f3004a1b8c16984ab009a3e3a012c041007a4ffa00bc001002e02fc01680e301e6009c03f401b804a1ecc00d402d802e016400b8035007202fc00a8001004a010c0168086808700bc0298025002a01a4a4f4035802e00d201cc063002f005c02180071c6200e200bc017013e3d4a00bc057000e38c400b40438cc2) (ReplayFast.packedGroup 2 0xb00e20004001806501cd000e002800308fe01c40008c1b00a9000e002800100aa000c00380cd001203640798f3500fe139c0334009817a001e01d80030012000c00f800680130004005825f144223242a1400789aa3cd2002c0bf0041000e00380b70012000c9b68eb70566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39635 : (runProg 6 (evenMask 217) (s39635,get4 s39635 0) p39635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h22 h24 h27 h30 h64 h78 h87 h88 h91 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3209 u94 94),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z664 109),(R (R Z4470 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1774,(R Z5165 u78 78),Z1774,Z1774⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6052,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z162,Z3433,Z162,Z162⟩,⟨(R u87 Z981 87),Z4696,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1965,Z5344,Z1965,Z1965⟩,⟨(R u113 Z2604 113),(R (R Z6797 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3680,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u24 (R u22 Z1212 22) 24),Z4866,(R u24 (R u22 Z1212 22) 24),(R u24 (R u22 Z1212 22) 24)⟩,⟨Z2077,(R (R Z5656 u27 27) u91 91),Z2077,Z2077⟩,⟨(R Z2782 u86 86),(R (R Z7239 u30 30) u94 94),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z478,(R (R Z4001 u27 27) u91 91),Z478,Z478⟩,⟨(R u124 Z1458 124),Z5020,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2237 107),Z5755,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2973 124),(R (R Z7534 u30 30) u94 94),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R u124 Z3291 124) 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z755,(R (R Z4497 u27 27) u91 91),Z755,Z755⟩,⟨Z1833,Z5203,Z1833,Z1833⟩,⟨Z2483,Z6296,Z2483,Z2483⟩⟩,⟨⟨Z182,Z3467,Z182,Z182⟩,⟨(R u24 Z1006 24),Z4749,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1987,Z5377,Z1987,Z1987⟩,⟨(R u124 Z2659 124),Z6895,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z344,Z3758,Z344,Z344⟩,⟨Z1287,(R (R (R Z4909 u27 27) u78 78) u91 91),Z1287,Z1287⟩,⟨Z2095,(R (R Z5675 u27 27) u91 91),Z2095,Z2095⟩,⟨(R u87 Z2820 87),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u43 Z516 43),Z4120,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1513 u94 94),(R (R (R Z5061 u27 27) u78 78) u91 91),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5775,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7703 u30 30) u94 94),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 (R u124 Z3309 124) 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z822,Z4540,Z822,Z822⟩,⟨Z1877,(R (R Z5256 u27 27) u91 91),Z1877,Z1877⟩,⟨(R u113 Z2516 113),(R (R Z6572 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3557,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1040 u88 88),Z4780,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2022,(R (R Z5587 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2677,(R (R Z7003 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨Z380,Z3800,Z380,Z380⟩,⟨Z1327,Z4942,Z1327,Z1327⟩,⟨Z2178,(R (R Z5696 u27 27) u91 91),Z2178,Z2178⟩,⟨Z2852,(R Z7384 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4207 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1607 87),(R Z5116 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2316 109),Z5807,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3097 124) 128),(R (R Z7774 u30 30) u94 94),(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3355,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z907,Z4592,Z907,Z907⟩,⟨(R u109 Z1918 109),Z5281,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2549 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3619,Z262,Z262⟩,⟨(R u22 Z1114 22),(R (R Z4841 u27 27) u91 91),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2057,Z5612,Z2057,Z2057⟩,⟨Z2731,(R (R Z7119 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1424,(R (R Z4997 u27 27) u91 91),Z1424,Z1424⟩,⟨(R u43 Z2218 43),Z5723,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u49 Z2898 49),(R (R Z7454 u30 30) u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z612,Z4274,Z612,Z612⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2333 45),Z5862,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3232 u64 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4474 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1781,(R Z5171 u78 78),Z1781,Z1781⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6134 u30 30) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z166,Z3439,Z166,Z166⟩,⟨Z993,Z4708,Z993,Z993⟩,⟨Z1972,(R (R Z5354 u27 27) u91 91),Z1972,Z1972⟩,⟨(R u113 Z2614 113),Z6843,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3694,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u24 (R u22 Z1216 22) 24),Z4875,(R u24 (R u22 Z1216 22) 24),(R u24 (R u22 Z1216 22) 24)⟩,⟨Z2081,(R (R Z5661 u27 27) u91 91),Z2081,Z2081⟩,⟨(R Z2786 u86 86),(R (R Z7259 u30 30) u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z489,Z4020,Z489,Z489⟩,⟨Z1477,Z5034,Z1477,Z1477⟩,⟨(R u107 Z2241 107),Z5760,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z2984 124),(R (R Z7588 u30 30) u94 94),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨Z35,(R u128 (R u124 Z3295 124) 128),Z35,Z35⟩,⟨Z773,(R (R Z4505 u27 27) u91 91),Z773,Z773⟩,⟨Z1853,Z5237,Z1853,Z1853⟩,⟨(R u49 Z2495 49),(R (R Z6316 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z186,Z3493,Z186,Z186⟩,⟨Z1018,(R (R (R Z4756 u27 27) u78 78) u91 91),Z1018,Z1018⟩,⟨Z1991,Z5382,Z1991,Z1991⟩,⟨(R u124 Z2663 124),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨Z1305,(R Z4917 u78 78),Z1305,Z1305⟩,⟨Z2101,(R (R Z5681 u27 27) u91 91),Z2101,Z2101⟩,⟨Z2830,(R (R (R Z7353 u16 16) u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1517 u94 94),(R Z5068 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z5781,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u107 Z3042 107),(R (R Z7736 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z826 u78 78),Z4556,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1882,Z5260,Z1882,Z1882⟩,⟨(R u113 Z2520 113),(R (R Z6580 u30 30) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3585,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1083 87),Z4789,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2044,(R (R Z5593 u27 27) u91 91),Z2044,Z2044⟩,⟨(R u49 Z2692 49),(R (R Z7007 u30 30) u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z386,Z3826,Z386,Z386⟩,⟨Z1342,Z4980,Z1342,Z1342⟩,⟨Z2200,(R (R Z5701 u27 27) u91 91),Z2200,Z2200⟩,⟨(R Z2861 u64 64),(R Z7392 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z596,Z4216,Z596,Z596⟩,⟨Z1614,(R Z5120 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2321 109),Z5819,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3108 45),(R (R Z7779 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z930 u86 86),Z4618,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u109 Z1931 109),Z5290,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2553 113),(R Z6748 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z277,Z3635,Z277,Z277⟩,⟨(R u87 Z1188 87),(R (R Z4845 u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2061,Z5619,Z2061,Z2061⟩,⟨(R u22 Z2749 22),(R (R Z7141 u30 30) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z437 65),Z3877,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1434 u27 27),Z5002,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2224 43),Z5736,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2934 113),(R (R Z7458 u30 30) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z616,(R (R Z4422 u27 27) u91 91),Z616,Z616⟩,⟨Z1731,(R Z5146 u78 78),Z1731,Z1731⟩,⟨(R u45 Z2337 45),Z5871,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z724,(R (R Z4486 u27 27) u91 91),Z724,Z724⟩,⟨(R u43 Z1792 43),(R Z5182 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2457 u16 16),(R (R Z6198 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z174,Z3455,Z174,Z174⟩,⟨Z997,Z4730,Z997,Z997⟩,⟨Z1979,(R (R Z5358 u27 27) u91 91),Z1979,Z1979⟩,⟨Z2628,(R (R Z6851 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z333,Z3712,Z333,Z333⟩,⟨(R u24 Z1220 24),Z4885,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2086,(R (R Z5665 u27 27) u91 91),Z2086,Z2086⟩,⟨Z2804,(R (R Z7263 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨Z501,(R (R Z4076 u27 27) u91 91),Z501,Z501⟩,⟨Z1492,Z5041,Z1492,Z1492⟩,⟨(R u43 Z2247 43),Z5766,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2988 124),(R (R Z7600 u30 30) u94 94),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3299 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,(R (R Z4509 u27 27) u91 91),Z808,Z808⟩,⟨Z1862,(R (R Z5247 u27 27) u91 91),Z1862,Z1862⟩,⟨(R u113 Z2508 113),(R (R Z6368 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z3501,Z190,Z190⟩,⟨Z1025,(R Z4763 u78 78),Z1025,Z1025⟩,⟨Z1995,Z5389,Z1995,Z1995⟩,⟨Z2667,Z6940,Z2667,Z2667⟩⟩,⟨⟨(R u24 Z359 24),Z3767,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1310,Z4928,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5686 u27 27) u91 91),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2834,(R (R (R Z7362 u16 16) u30 30) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z551 107),(R Z4168 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1576,(R Z5078 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2308 45),Z5788,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3087 124),Z7754,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨Z87,Z3325,Z87,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),Z4566,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,Z5268,Z1887,Z1887⟩,⟨(R u49 Z2524 49),(R (R Z6586 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3595,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 (R u22 Z1098 22) 24),Z4795,(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,⟨Z2049,Z5599,Z2049,Z2049⟩,⟨(R u113 Z2712 113),(R Z7037 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z394,Z3831,Z394,Z394⟩,⟨Z1353,Z4986,Z1353,Z1353⟩,⟨Z2204,Z5708,Z2204,Z2204⟩,⟨(R u128 Z2871 128),Z7406,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z603,Z4236,Z603,Z603⟩,⟨(R u24 Z1630 24),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u109 Z2325 109),Z5834,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3119 45),(R (R Z7785 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨Z146,Z3390,Z146,Z146⟩,⟨(R Z934 u86 86),Z4644,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1947,Z5297,Z1947,Z1947⟩,⟨(R u113 Z2557 113),(R Z6773 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3654,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1192 87),Z4855,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2065,Z5634,Z2065,Z2065⟩,⟨Z2762,(R Z7178 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1450,Z5008,Z1450,Z1450⟩,⟨(R u107 Z2228 107),Z5743,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2952,Z7475,Z2952,Z2952⟩⟩,⟨⟨(R u45 Z625 45),Z4432,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1754,(R Z5152 u78 78),Z1754,Z1754⟩,⟨(R u109 Z2357 109),Z5976,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3242 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z749 u16 16),(R (R Z4491 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5188 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u128 Z2475 128),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z178,Z3462,Z178,Z178⟩,⟨(R u24 Z1002 24),Z4740,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1983,Z5372,Z1983,Z1983⟩,⟨(R Z2650 u60 60),Z6857,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z340 87),Z3735,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1275 u27 27),Z4897,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2090,(R (R Z5670 u27 27) u91 91),Z2090,Z2090⟩,⟨(R Z2812 u23 23),(R Z7303 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R Z508 u78 78),Z4100,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1506,Z5050,Z1506,Z1506⟩,⟨(R u107 Z2270 107),Z5770,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2997,(R (R Z7688 u30 30) u94 94),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 Z3305 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z812,Z4514,Z812,Z812⟩,⟨Z1869,(R (R Z5251 u27 27) u91 91),Z1869,Z1869⟩,⟨(R u113 Z2512 113),(R (R Z6500 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3547,Z194,Z194⟩,⟨Z1035,Z4768,Z1035,Z1035⟩,⟨Z2017,Z5399,Z2017,Z2017⟩,⟨(R u124 Z2671 124),(R (R Z6983 u30 30) u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨Z1317,Z4935,Z1317,Z1317⟩,⟨Z2172,(R (R Z5691 u27 27) u91 91),Z2172,Z2172⟩,⟨(R u24 Z2844 24),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z579,(R Z4188 u78 78),Z579,Z579⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5083 u78 78),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2312 45),Z5797,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3093 124),(R (R Z7770 u30 30) u94 94),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3339,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4582,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1892 45),Z5272,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2528 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u22 Z255 22),Z3614,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1105 22),Z4828,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2053,Z5608,Z2053,Z2053⟩,⟨(R u113 Z2719 113),(R Z7066 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3854,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1357,(R (R Z4993 u27 27) u91 91),Z1357,Z1357⟩,⟨(R u43 Z2212 43),Z5712,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,Z7447,Z2878,Z2878⟩⟩,⟨⟨Z608,Z4250,Z608,Z608⟩,⟨(R u128 Z1670 128),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨Z2329,Z5846,Z2329,Z2329⟩,⟨(R u109 Z3139 109),(R (R Z7792 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z158,Z3413,Z158,Z158⟩,⟨(R Z960 u27 27),Z4676,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1956,Z5309,Z1956,Z1956⟩,⟨(R u49 Z2586 49),(R (R Z6784 u30 30) u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3671,Z300,Z300⟩,⟨(R (R u87 Z1196 87) u88 88),Z4860,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2073,Z5652,Z2073,Z2073⟩,⟨Z2772,(R (R Z7193 u30 30) u94 94),Z2772,Z2772⟩⟩,⟨⟨Z471,Z3886,Z471,Z471⟩,⟨(R u124 Z1454 124),Z5013,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u107 Z2233 107),Z5749,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2965,Z7526,Z2965,Z2965⟩⟩,⟨⟨(R u109 Z657 109),Z4464,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1769,(R Z5157 u78 78),Z1769,Z1769⟩,⟨(R u109 Z2363 109),Z6004,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3186 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3211,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z665 u78 78),(R (R Z4471 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1775,(R Z5166 u78 78),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6066 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z163,Z3434,Z163,Z163⟩,⟨(R Z986 u91 91),Z4701,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1967,Z5347,Z1967,Z1967⟩,⟨(R u113 Z2605 113),Z6801,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3682,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u24 (R u22 Z1213 22) 24),Z4867,(R u24 (R u22 Z1213 22) 24),(R u24 (R u22 Z1213 22) 24)⟩,⟨Z2078,(R (R Z5657 u27 27) u91 91),Z2078,Z2078⟩,⟨(R Z2783 u86 86),(R (R Z7248 u30 30) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z483,(R (R Z4002 u27 27) u91 91),Z483,Z483⟩,⟨(R u124 Z1459 124),Z5025,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2238 107),Z5756,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2975 124),(R (R Z7535 u30 30) u94 94),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 Z3292 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,(R (R Z4498 u27 27) u91 91),Z758,Z758⟩,⟨Z1837,Z5206,Z1837,Z1837⟩,⟨(R u49 Z2490 49),Z6300,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z183,Z3488,Z183,Z183⟩,⟨(R u24 Z1007 24),Z4750,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1988,Z5378,Z1988,Z1988⟩,⟨Z2660,(R (R Z6908 u30 30) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z345 87),Z3759,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1301 u91 91),(R Z4912 u78 78),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2096,(R (R Z5676 u27 27) u91 91),Z2096,Z2096⟩,⟨(R u87 Z2822 87),(R Z7328 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4124 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1514 u94 94),(R Z5063 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2275 107),Z5777,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7733 u30 30) u94 94),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 Z3310 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z823,Z4548,Z823,Z823⟩,⟨Z1879,(R (R Z5257 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2517 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3560,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1041 u88 88),Z4782,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2032,(R (R Z5588 u27 27) u91 91),Z2032,Z2032⟩,⟨Z2681,(R (R Z7004 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z381,Z3818,Z381,Z381⟩,⟨Z1335,Z4943,Z1335,Z1335⟩,⟨Z2180,(R (R Z5697 u27 27) u91 91),Z2180,Z2180⟩,⟨(R u24 Z2853 24),(R Z7385 u16 16),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4208 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1608,(R Z5117 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2317 109),Z5813,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3098 124),(R (R Z7776 u30 30) u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3357,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z923,Z4596,Z923,Z923⟩,⟨(R u109 Z1924 109),Z5283,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2550 113),Z6725,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3620,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1185 87),(R (R Z4842 u27 27) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,Z5613,Z2058,Z2058⟩,⟨Z2734,(R (R Z7138 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1425,(R (R Z4998 u27 27) u91 91),Z1425,Z1425⟩,⟨(R u43 Z2221 43),Z5730,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2902 49),(R (R Z7455 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z613,Z4276,Z613,Z613⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5138 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2334 45),Z5864,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3234 u64 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4476 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1782,(R Z5173 u78 78),Z1782,Z1782⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6136 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z167,Z3451,Z167,Z167⟩,⟨(R u24 Z994 24),Z4716,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1973,(R (R Z5355 u27 27) u91 91),Z1973,Z1973⟩,⟨(R u113 Z2616 113),(R (R Z6848 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z330,Z3696,Z330,Z330⟩,⟨(R u24 (R u22 Z1217 22) 24),Z4876,(R u24 (R u22 Z1217 22) 24),(R u24 (R u22 Z1217 22) 24)⟩,⟨Z2082,(R (R Z5662 u27 27) u91 91),Z2082,Z2082⟩,⟨Z2787,(R (R Z7260 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z495,Z4048,Z495,Z495⟩,⟨(R Z1489 u30 30),Z5037,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2243 43),Z5761,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2985 124),(R (R Z7597 u30 30) u94 94),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 (R u124 Z3296 124) 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z774,(R (R Z4506 u27 27) u91 91),Z774,Z774⟩,⟨Z1856,Z5242,Z1856,Z1856⟩,⟨(R u49 Z2505 49),Z6332,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,Z3495,Z187,Z187⟩,⟨Z1019,(R Z4758 u78 78),Z1019,Z1019⟩,⟨Z1992,Z5383,Z1992,Z1992⟩,⟨Z2664,(R Z6926 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨(R Z1306 u91 91),Z4921,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5682 u27 27) u91 91),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2831 87),(R Z7356 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4152 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1518,(R Z5071 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2299 45),Z5782,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7737 u30 30) u94 94),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3321,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z827 u78 78),Z4557,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1884,Z5264,Z1884,Z1884⟩,⟨(R u113 Z2521 113),(R (R Z6582 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3587,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1084 87),Z4791,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2046,(R (R Z5594 u27 27) u91 91),Z2046,Z2046⟩,⟨(R u49 Z2694 49),Z7010,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z388,Z3827,Z388,Z388⟩,⟨Z1343,Z4981,Z1343,Z1343⟩,⟨Z2201,(R (R Z5703 u27 27) u91 91),Z2201,Z2201⟩,⟨Z2867,Z7401,Z2867,Z2867⟩⟩,⟨⟨Z597,Z4220,Z597,Z597⟩,⟨(R u87 Z1618 87),(R Z5122 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2322 109),Z5828,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3113 45),(R (R Z7782 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3382,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z931 u86 86),Z4620,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1939,Z5291,Z1939,Z1939⟩,⟨(R u113 Z2554 113),(R (R Z6755 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z3637,Z286,Z286⟩,⟨(R u87 Z1189 87),(R (R Z4847 u27 27) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2062,Z5626,Z2062,Z2062⟩,⟨(R u22 Z2750 22),Z7159,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z440 65),Z3878,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1435 u27 27) u60 60),Z5003,(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u43 Z2225 43),Z5737,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2937 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z617,(R (R Z4423 u27 27) u91 91),Z617,Z617⟩,⟨Z1742,(R Z5147 u78 78),Z1742,Z1742⟩,⟨(R u45 Z2338 45),(R Z5966 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3238 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z746 u16 16),(R (R Z4488 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1802 43),(R Z5183 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6200 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z175,Z3456,Z175,Z175⟩,⟨Z999,Z4732,Z999,Z999⟩,⟨Z1980,(R (R Z5359 u27 27) u91 91),Z1980,Z1980⟩,⟨Z2638,(R (R Z6852 u30 30) u94 94),Z2638,Z2638⟩⟩,⟨⟨(R u87 Z334 87),Z3713,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u24 Z1221 24),Z4888,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2087,(R (R Z5666 u27 27) u91 91),Z2087,Z2087⟩,⟨(R Z2809 u23 23),(R Z7297 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z505,Z4084,Z505,Z505⟩,⟨Z1503,Z5042,Z1503,Z1503⟩,⟨(R u43 Z2249 43),Z5767,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2990,(R (R Z7601 u30 30) u94 94),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R u124 Z3301 124) 128),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z809,(R (R Z4510 u27 27) u91 91),Z809,Z809⟩,⟨Z1863,(R (R Z5248 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u113 Z2509 113),(R (R Z6414 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,Z3505,Z191,Z191⟩,⟨Z1029,(R Z4764 u78 78),Z1029,Z1029⟩,⟨Z1996,Z5390,Z1996,Z1996⟩,⟨(R u124 Z2668 124),Z6942,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z360,Z3769,Z360,Z360⟩,⟨Z1311,Z4929,Z1311,Z1311⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5687 u27 27) u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2840,(R (R (R Z7363 u16 16) u30 30) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z556 107),(R Z4172 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R Z5079 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2309 45),Z5789,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7755,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4568,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1888,Z5269,Z1888,Z1888⟩,⟨(R u49 Z2525 49),(R (R Z6588 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3606,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 (R u22 Z1099 22) 24),Z4797,(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,⟨Z2050,Z5604,Z2050,Z2050⟩,⟨(R u113 Z2713 113),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z397,Z3842,Z397,Z397⟩,⟨(R Z1354 u94 94),Z4990,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2205,Z5709,Z2205,Z2205⟩,⟨Z2872,(R (R Z7414 u30 30) u94 94),Z2872,Z2872⟩⟩,⟨⟨Z604,Z4238,Z604,Z604⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2326 109),Z5838,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3121 45),(R (R Z7787 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z150,Z3399,Z150,Z150⟩,⟨Z936,Z4648,Z936,Z936⟩,⟨Z1950,Z5299,Z1950,Z1950⟩,⟨(R u113 Z2558 113),(R Z6775 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3656,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1193 87),Z4857,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2066,Z5637,Z2066,Z2066⟩,⟨Z2763,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2763,Z2763⟩⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,⟨Z1451,Z5010,Z1451,Z1451⟩,⟨(R u107 Z2229 107),Z5745,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2953,(R (R Z7492 u30 30) u94 94),Z2953,Z2953⟩⟩,⟨⟨(R u45 Z627 45),Z4450,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1755,(R Z5153 u78 78),Z1755,Z1755⟩,⟨(R u109 Z2358 109),Z5992,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3246 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z751,(R (R Z4492 u27 27) u91 91),Z751,Z751⟩,⟨(R u107 Z1827 107),(R (R Z5196 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u128 Z2477 128),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z179,Z3463,Z179,Z179⟩,⟨Z1003,Z4741,Z1003,Z1003⟩,⟨Z1984,Z5373,Z1984,Z1984⟩,⟨Z2651,Z6858,Z2651,Z2651⟩⟩,⟨⟨Z341,Z3739,Z341,Z341⟩,⟨(R Z1276 u27 27),Z4899,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2091,(R (R Z5671 u27 27) u91 91),Z2091,Z2091⟩,⟨Z2816,(R Z7305 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z510 u78 78),Z4104,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1507,Z5052,Z1507,Z1507⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5772,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2999,(R (R Z7697 u30 30) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3306 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z813,Z4516,Z813,Z813⟩,⟨Z1873,(R (R Z5252 u27 27) u91 91),Z1873,Z1873⟩,⟨(R u113 Z2513 113),(R (R Z6534 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3550,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1036 u88 88),(R (R Z4772 u27 27) u91 91),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2018,Z5406,Z2018,Z2018⟩,⟨(R u124 Z2672 124),(R (R Z6992 u30 30) u94 94),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u24 Z369 24),Z3794,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1321,Z4936,Z1321,Z1321⟩,⟨Z2175,(R (R Z5692 u27 27) u91 91),Z2175,Z2175⟩,⟨Z2846,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R Z586 u16 16),Z4204,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u87 Z1600 87),(R Z5084 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2313 109),Z5798,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3094 124),(R (R Z7771 u30 30) u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4584,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1904 45),Z5273,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2530 49),(R (R Z6596 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u22 Z257 22),Z3615,(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R u24 (R u22 Z1107 22) 24),(R (R Z4838 u27 27) u91 91),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,⟨Z2054,Z5609,Z2054,Z2054⟩,⟨(R u113 Z2720 113),(R (R Z7073 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3861,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1358 u94 94),(R (R Z4994 u27 27) u91 91),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2213 43),Z5713,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 Z2880 128),Z7448,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z609,Z4252,Z609,Z609⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R (R Z5133 u27 27) u78 78) u91 91),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 Z2330 45),Z5852,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3141 109),Z7797,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨Z159,Z3417,Z159,Z159⟩,⟨(R u87 Z968 87),Z4678,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1959,Z5312,Z1959,Z1959⟩,⟨(R u49 Z2588 49),Z6788,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z309,Z3672,Z309,Z309⟩,⟨(R (R u87 Z1197 87) u88 88),Z4861,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2074,(R (R Z5653 u27 27) u91 91),Z2074,Z2074⟩,⟨Z2774,Z7198,Z2774,Z2774⟩⟩,⟨⟨Z472,(R (R Z3926 u27 27) u91 91),Z472,Z472⟩,⟨(R u124 Z1455 124),Z5014,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u107 Z2234 107),Z5752,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2968 u60 60),(R (R Z7531 u30 30) u94 94),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 Z659 109),Z4466,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1770,(R Z5158 u78 78),Z1770,Z1770⟩,⟨(R Z2381 u78 78),Z6014,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3222,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4472 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1778,(R Z5167 u78 78),Z1778,Z1778⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6068 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z164,Z3436,Z164,Z164⟩,⟨Z989,Z4703,Z989,Z989⟩,⟨Z1968,(R (R Z5352 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u113 Z2612 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3684,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u24 (R u22 Z1214 22) 24),Z4868,(R u24 (R u22 Z1214 22) 24),(R u24 (R u22 Z1214 22) 24)⟩,⟨Z2079,(R (R Z5658 u27 27) u91 91),Z2079,Z2079⟩,⟨(R Z2784 u86 86),(R (R Z7257 u30 30) u94 94),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z484,(R (R Z4003 u27 27) u91 91),Z484,Z484⟩,⟨(R Z1460 u91 91),Z5028,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u107 Z2239 107),Z5757,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2976 124),(R (R Z7536 u30 30) u94 94),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3293 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z764,(R (R Z4499 u27 27) u91 91),Z764,Z764⟩,⟨Z1849,(R (R Z5235 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u49 Z2491 49),Z6312,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z184,Z3489,Z184,Z184⟩,⟨(R u24 Z1008 24),(R Z4752 u78 78),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1989,Z5380,Z1989,Z1989⟩,⟨Z2661,Z6911,Z2661,Z2661⟩⟩,⟨⟨(R u87 Z346 87),Z3760,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1302 u91 91),(R Z4913 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2099,(R (R Z5678 u27 27) u91 91),Z2099,Z2099⟩,⟨(R u87 Z2823 87),(R Z7343 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4126 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1515 u94 94),(R Z5065 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5778,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7734 u30 30) u94 94),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 Z3314 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z824 u78 78),Z4550,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1880,Z5258,Z1880,Z1880⟩,⟨(R u113 Z2518 113),(R (R Z6576 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3561,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1042,Z4783,Z1042,Z1042⟩,⟨Z2041,(R (R Z5590 u27 27) u91 91),Z2041,Z2041⟩,⟨(R u49 Z2682 49),(R (R Z7005 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,Z3823,Z383,Z383⟩,⟨Z1336,Z4948,Z1336,Z1336⟩,⟨Z2198,(R (R Z5698 u27 27) u91 91),Z2198,Z2198⟩,⟨(R u24 Z2856 24),(R Z7388 u16 16),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z592,Z4210,Z592,Z592⟩,⟨(R u87 Z1612 87),(R Z5118 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2319 109),Z5816,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3102 124),(R (R Z7777 u30 30) u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z924,Z4604,Z924,Z924⟩,⟨(R u109 Z1925 109),Z5284,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2551 113),(R Z6732 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3632,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u87 Z1186 87),(R (R Z4843 u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2059,Z5615,Z2059,Z2059⟩,⟨(R u22 Z2747 22),(R (R Z7139 u30 30) u94 94),(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨Z429,Z3875,Z429,Z429⟩,⟨Z1427,(R (R Z5000 u27 27) u91 91),Z1427,Z1427⟩,⟨(R u43 Z2222 43),Z5731,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z614,Z4308,Z614,Z614⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5143 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2335 45),Z5865,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3235 u64 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z696 u30 30),(R (R Z4480 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1784,(R Z5176 u78 78),Z1784,Z1784⟩,⟨Z2435,(R Z6170 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z172,Z3452,Z172,Z172⟩,⟨(R u24 Z995 24),Z4718,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1975,(R (R Z5356 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u113 Z2617 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3708,Z331,Z331⟩,⟨(R u24 Z1218 24),Z4878,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2084,(R (R Z5663 u27 27) u91 91),Z2084,Z2084⟩,⟨Z2795,(R (R Z7261 u30 30) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z499,(R Z4052 u78 78),Z499,Z499⟩,⟨(R Z1490 u30 30),Z5038,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2244 43),Z5763,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2986 124),(R (R Z7598 u30 30) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R u124 Z3297 124) 128),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z775,(R (R Z4507 u27 27) u91 91),Z775,Z775⟩,⟨Z1858,Z5243,Z1858,Z1858⟩,⟨(R u113 Z2506 113),Z6364,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,Z3498,Z188,Z188⟩,⟨Z1023,(R Z4760 u78 78),Z1023,Z1023⟩,⟨Z1993,Z5385,Z1993,Z1993⟩,⟨(R u124 Z2665 124),(R Z6928 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u24 Z356 24),Z3764,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1307,(R (R Z4925 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5683 u27 27) u91 91),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u87 Z2832 87),(R Z7358 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4156 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,(R Z5075 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2300 45),Z5784,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z7738 u30 30) u94 94),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3322,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z828,Z4559,Z828,Z828⟩,⟨Z1885,Z5266,Z1885,Z1885⟩,⟨Z2522,(R (R Z6584 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1093 u86 86),Z4792,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2047,(R (R Z5596 u27 27) u91 91),Z2047,Z2047⟩,⟨(R u49 Z2700 49),Z7016,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z390,Z3829,Z390,Z390⟩,⟨Z1347,Z4982,Z1347,Z1347⟩,⟨Z2202,(R (R Z5704 u27 27) u91 91),Z2202,Z2202⟩,⟨(R u128 Z2868 128),(R (R Z7402 u30 30) u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z599,Z4224,Z599,Z599⟩,⟨(R Z1621 u91 91),(R Z5126 u78 78),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2323 109),Z5830,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3115 45),(R (R Z7783 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z139,Z3385,Z139,Z139⟩,⟨(R Z932 u86 86),Z4624,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1943,Z5293,Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z6758,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3641,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1190 87),(R (R Z4848 u27 27) u91 91),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2063,Z5628,Z2063,Z2063⟩,⟨(R u22 Z2752 22),Z7160,(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R u65 Z443 65),Z3879,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5004,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u107 Z2226 107),Z5741,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2942,Z7470,Z2942,Z2942⟩⟩,⟨⟨Z618,(R (R Z4424 u27 27) u91 91),Z618,Z618⟩,⟨Z1743,(R Z5149 u78 78),Z1743,Z1743⟩,⟨(R u45 Z2339 45),(R Z5968 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3239 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z747 u16 16),(R (R Z4489 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5185 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6236 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3458,Z176,Z176⟩,⟨(R u24 Z1000 24),Z4734,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1981,(R (R Z5361 u27 27) u91 91),Z1981,Z1981⟩,⟨Z2647,(R (R Z6853 u30 30) u94 94),Z2647,Z2647⟩⟩,⟨⟨Z335,Z3719,Z335,Z335⟩,⟨(R u24 (R Z1226 u23 23) 24),Z4894,(R u24 (R Z1226 u23 23) 24),(R u24 (R Z1226 u23 23) 24)⟩,⟨Z2088,(R (R Z5667 u27 27) u91 91),Z2088,Z2088⟩,⟨(R Z2810 u23 23),(R (R (R Z7298 u16 16) u30 30) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z506 u78 78),Z4088,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1504,Z5047,Z1504,Z1504⟩,⟨(R u43 Z2251 43),Z5768,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2991,(R (R Z7602 u30 30) u94 94),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R u124 Z3302 124) 128),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z810,(R (R Z4511 u27 27) u91 91),Z810,Z810⟩,⟨Z1866,(R (R Z5249 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u113 Z2510 113),(R (R Z6416 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,Z3506,Z192,Z192⟩,⟨Z1030,(R Z4766 u78 78),Z1030,Z1030⟩,⟨Z2006,Z5392,Z2006,Z2006⟩,⟨(R u124 Z2669 124),(R (R Z6950 u30 30) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u24 Z363 24),Z3771,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1315,Z4930,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5688 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2841,(R (R (R Z7364 u16 16) u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R Z559 u91 91),(R Z4176 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1588,(R Z5081 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2310 45),Z5791,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z7759,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4572,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1889,Z5270,Z1889,Z1889⟩,⟨(R u49 Z2526 49),(R (R Z6590 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3609,Z244,Z244⟩,⟨(R u22 Z1101 22),(R (R Z4826 u27 27) u91 91),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2051,Z5606,Z2051,Z2051⟩,⟨(R u113 Z2714 113),(R Z7061 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3847,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1355 u94 94),(R (R Z4991 u27 27) u91 91),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2206,Z5710,Z2206,Z2206⟩,⟨(R u128 Z2874 128),(R (R Z7435 u30 30) u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z605,Z4240,Z605,Z605⟩,⟨(R u128 Z1658 128),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2327 109),Z5843,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3134 109),(R (R Z7788 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z152,Z3403,Z152,Z152⟩,⟨(R (R Z957 u23 23) u27 27),Z4656,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1953,Z5305,Z1953,Z1953⟩,⟨(R u49 Z2576 49),Z6779,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3660,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1194 87),Z4858,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2067,Z5645,Z2067,Z2067⟩,⟨Z2768,(R Z7184 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨(R u124 Z1452 124),Z5011,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u107 Z2230 107),Z5746,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2963,(R (R Z7522 u30 30) u94 94),Z2963,Z2963⟩⟩,⟨⟨(R u45 Z628 45),Z4452,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1756,(R Z5155 u78 78),Z1756,Z1756⟩,⟨(R u109 Z2360 109),(R (R Z5994 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3255,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z752,(R (R Z4494 u27 27) u91 91),Z752,Z752⟩,⟨(R u107 Z1828 107),Z5199,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u128 Z2480 128),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z180,Z3464,Z180,Z180⟩,⟨Z1004,Z4743,Z1004,Z1004⟩,⟨Z1985,Z5374,Z1985,Z1985⟩,⟨(R Z2653 u60 60),(R Z6885 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u87 Z342 87),Z3741,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1278 u27 27),Z4903,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2093,(R (R Z5673 u27 27) u91 91),Z2093,Z2093⟩,⟨(R u87 Z2817 87),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z511 u78 78),Z4108,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1509,Z5053,Z1509,Z1509⟩,⟨(R u107 Z2272 107),Z5773,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3011 43),(R (R Z7701 u30 30) u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R u124 Z3307 124) 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z820,Z4524,Z820,Z820⟩,⟨Z1875,(R (R Z5253 u27 27) u91 91),Z1875,Z1875⟩,⟨(R u113 Z2514 113),(R (R Z6536 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3553,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1037 u88 88),Z4773,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2020,Z5410,Z2020,Z2020⟩,⟨Z2673,(R (R Z7001 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u24 Z372 24),Z3795,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1322,Z4939,Z1322,Z1322⟩,⟨Z2176,(R (R Z5693 u27 27) u91 91),Z2176,Z2176⟩,⟨(R u24 Z2847 24),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4205 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1601,(R Z5086 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2314 109),Z5801,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7772 u30 30) u94 94),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4586,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1905 45),Z5275,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2531 49),Z6713,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z258,Z3616,Z258,Z258⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (R Z4839 u27 27) u91 91),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,⟨Z2055,Z5610,Z2055,Z2055⟩,⟨(R u113 Z2725 113),Z7078,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3866,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1359 u94 94),(R (R Z4995 u27 27) u91 91),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2214 43),Z5715,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2883 128),Z7449,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z610,(R (R Z4266 u27 27) u91 91),Z610,Z610⟩,⟨Z1678,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1678,Z1678⟩,⟨(R u45 Z2331 45),Z5856,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3143 109),Z7798,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z160,Z3418,Z160,Z160⟩,⟨(R u87 Z969 87),Z4680,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1962,(R (R Z5340 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u113 Z2602 113),Z6789,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z315,Z3675,Z315,Z315⟩,⟨(R (R u87 Z1198 87) u88 88),Z4863,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2075,(R (R Z5654 u27 27) u91 91),Z2075,Z2075⟩,⟨Z2777,(R (R Z7206 u30 30) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z475,Z3976,Z475,Z475⟩,⟨Z1456,Z5017,Z1456,Z1456⟩,⟨(R u107 Z2235 107),Z5753,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2970 u60 60),(R (R Z7532 u30 30) u94 94),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 Z660 109),Z4468,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1771,(R Z5160 u78 78),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6032,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3229,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z693 u16 16),(R (R Z4473 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1780,(R Z5170 u78 78),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6112,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z165,Z3437,Z165,Z165⟩,⟨(R u24 Z990 24),Z4704,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1970,(R (R Z5353 u27 27) u91 91),Z1970,Z1970⟩,⟨(R u113 Z2613 113),(R (R Z6839 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,Z3688,Z328,Z328⟩,⟨(R u24 (R u22 Z1215 22) 24),Z4872,(R u24 (R u22 Z1215 22) 24),(R u24 (R u22 Z1215 22) 24)⟩,⟨Z2080,(R (R Z5659 u27 27) u91 91),Z2080,Z2080⟩,⟨(R Z2785 u86 86),(R (R Z7258 u30 30) u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z488,(R (R Z4004 u27 27) u91 91),Z488,Z488⟩,⟨Z1466,Z5032,Z1466,Z1466⟩,⟨(R u107 Z2240 107),Z5759,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2979,Z7552,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3294 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z772,(R (R Z4500 u27 27) u91 91),Z772,Z772⟩,⟨Z1850,Z5236,Z1850,Z1850⟩,⟨(R u49 Z2492 49),(R (R Z6314 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z185,Z3491,Z185,Z185⟩,⟨Z1017,(R Z4755 u78 78),Z1017,Z1017⟩,⟨Z1990,Z5381,Z1990,Z1990⟩,⟨(R u124 Z2662 124),Z6913,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z348,Z3761,Z348,Z348⟩,⟨(R Z1304 u91 91),(R Z4916 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2100,(R (R Z5679 u27 27) u91 91),Z2100,Z2100⟩,⟨(R u87 Z2828 87),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1516 u94 94),(R Z5067 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2277 107),Z5779,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3037 107),(R (R Z7735 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z825 u78 78),Z4552,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1881,Z5259,Z1881,Z1881⟩,⟨(R u113 Z2519 113),(R (R Z6578 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3581,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1082 87),(R (R Z4787 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2043,(R (R Z5592 u27 27) u91 91),Z2043,Z2043⟩,⟨(R u49 Z2687 49),(R (R Z7006 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z384,Z3825,Z384,Z384⟩,⟨Z1341,(R (R Z4979 u27 27) u91 91),Z1341,Z1341⟩,⟨Z2199,(R (R Z5700 u27 27) u91 91),Z2199,Z2199⟩,⟨(R u24 Z2859 24),(R Z7389 u16 16),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z593,Z4212,Z593,Z593⟩,⟨(R u87 Z1613 87),(R Z5119 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2320 109),Z5818,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3105,(R (R Z7778 u30 30) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z929,Z4616,Z929,Z929⟩,⟨(R u109 Z1930 109),Z5288,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2552 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z269,Z3633,Z269,Z269⟩,⟨(R u87 Z1187 87),(R (R Z4844 u27 27) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2060,Z5616,Z2060,Z2060⟩,⟨Z2748,(R (R Z7140 u30 30) u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),Z3876,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1430,(R (R Z5001 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u43 Z2223 43),Z5734,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z615,(R (R Z4421 u27 27) u91 91),Z615,Z615⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5144 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2336 45),Z5868,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3153⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3236 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4484 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R Z5181 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2456 u64 64),(R Z6172 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z173,Z3454,Z173,Z173⟩,⟨(R u24 Z996 24),Z4720,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1976,(R (R Z5357 u27 27) u91 91),Z1976,Z1976⟩,⟨Z2626,(R (R Z6850 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z332 87),Z3710,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u24 Z1219 24),Z4879,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2085,(R (R Z5664 u27 27) u91 91),Z2085,Z2085⟩,⟨Z2801,(R (R Z7262 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z500,(R (R Z4074 u27 27) u91 91),Z500,Z500⟩,⟨(R Z1491 u30 30),Z5040,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2246 43),Z5764,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2987 124),(R (R Z7599 u30 30) u94 94),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 Z3298 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z776,(R (R Z4508 u27 27) u91 91),Z776,Z776⟩,⟨Z1859,Z5245,Z1859,Z1859⟩,⟨(R u113 Z2507 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z3500,Z189,Z189⟩,⟨Z1024,(R Z4761 u78 78),Z1024,Z1024⟩,⟨Z1994,Z5386,Z1994,Z1994⟩,⟨Z2666,(R (R Z6937 u30 30) u94 94),Z2666,Z2666⟩⟩,⟨⟨Z357,Z3765,Z357,Z357⟩,⟨Z1309,Z4926,Z1309,Z1309⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5685 u27 27) u91 91),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u87 Z2833 87),(R Z7360 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4166 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1575,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1575,Z1575⟩,⟨(R u45 Z2301 45),Z5785,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z7739 u30 30) u94 94),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3323,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z829 u78 78),Z4560,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1886,Z5267,Z1886,Z1886⟩,⟨(R u49 Z2523 49),(R (R Z6585 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 (R u22 Z1096 22) 24),Z4794,(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,⟨Z2048,(R (R Z5597 u27 27) u91 91),Z2048,Z2048⟩,⟨(R u113 Z2708 113),Z7024,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨Z1348,Z4983,Z1348,Z1348⟩,⟨Z2203,(R (R Z5707 u27 27) u91 91),Z2203,Z2203⟩,⟨Z2869,Z7405,Z2869,Z2869⟩⟩,⟨⟨Z602,Z4232,Z602,Z602⟩,⟨Z1625,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1625,Z1625⟩,⟨(R u109 Z2324 109),Z5833,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3117 45),(R (R Z7784 u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z141,Z3388,Z141,Z141⟩,⟨Z933,Z4636,Z933,Z933⟩,⟨Z1946,Z5296,Z1946,Z1946⟩,⟨(R u113 Z2556 113),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3653,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1191 87),Z4850,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,Z5631,Z2064,Z2064⟩,⟨(R u22 Z2754 22),(R Z7173 u16 16),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3880,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1439 u60 60),Z5007,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u107 Z2227 107),Z5742,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2946,Z7474,Z2946,Z2946⟩⟩,⟨⟨(R u45 Z622 45),Z4430,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1746,(R Z5151 u78 78),Z1746,Z1746⟩,⟨(R u109 Z2356 109),Z5972,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3241 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z748 u16 16),(R (R Z4490 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1818 107),(R Z5186 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6240 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3460,Z177,Z177⟩,⟨(R u24 Z1001 24),(R (R Z4739 u27 27) u91 91),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1982,(R (R Z5362 u27 27) u91 91),Z1982,Z1982⟩,⟨(R Z2649 u60 60),Z6856,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u87 Z336 87),Z3733,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1254,Z4896,Z1254,Z1254⟩,⟨Z2089,(R (R Z5668 u27 27) u91 91),Z2089,Z2089⟩,⟨(R Z2811 u23 23),(R Z7300 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R Z507 u78 78),Z4092,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1505,Z5049,Z1505,Z1505⟩,⟨(R u107 Z2269 107),Z5769,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2992,(R (R Z7603 u30 30) u94 94),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u124 Z3303 124) 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,(R (R Z4512 u27 27) u91 91),Z811,Z811⟩,⟨Z1867,(R (R Z5250 u27 27) u91 91),Z1867,Z1867⟩,⟨(R u113 Z2511 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,Z3545,Z193,Z193⟩,⟨Z1031,(R Z4767 u78 78),Z1031,Z1031⟩,⟨Z2015,Z5398,Z2015,Z2015⟩,⟨Z2670,(R (R Z6962 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u24 Z365 24),Z3773,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1316,Z4933,Z1316,Z1316⟩,⟨Z2155,(R (R Z5689 u27 27) u91 91),Z2155,Z2155⟩,⟨Z2843,(R (R (R Z7365 u16 16) u30 30) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z565,(R Z4184 u78 78),Z565,Z565⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5082 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2311 45),Z5792,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z7769 u30 30) u94 94),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4576,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1890,Z5271,Z1890,Z1890⟩,⟨(R u49 Z2527 49),(R (R Z6592 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3613,Z247,Z247⟩,⟨(R u22 Z1102 22),Z4827,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2052,Z5607,Z2052,Z2052⟩,⟨(R u113 Z2718 113),(R Z7062 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z401,Z3849,Z401,Z401⟩,⟨(R Z1356 u94 94),(R (R Z4992 u27 27) u91 91),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2210 43),Z5711,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 Z2877 128),(R (R Z7444 u30 30) u94 94),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z606,Z4248,Z606,Z606⟩,⟨(R u128 Z1661 128),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2328 109),Z5845,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3137 109),(R (R Z7791 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z156,Z3412,Z156,Z156⟩,⟨(R (R Z958 u23 23) u27 27),Z4660,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1955,Z5308,Z1955,Z1955⟩,⟨(R u49 Z2579 49),Z6783,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3665,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4859,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2069,Z5649,Z2069,Z2069⟩,⟨Z2771,(R Z7185 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z466,Z3885,Z466,Z466⟩,⟨Z1453,Z5012,Z1453,Z1453⟩,⟨(R u107 Z2232 107),Z5748,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2964,Z7525,Z2964,Z2964⟩⟩,⟨⟨(R u45 Z634 45),Z4454,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1768,(R Z5156 u78 78),Z1768,Z1768⟩,⟨(R u109 Z2361 109),(R (R Z5996 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3263,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z753,(R (R Z4496 u27 27) u91 91),Z753,Z753⟩,⟨(R u107 Z1830 107),Z5200,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u128 Z2481 128),(R Z6276 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z181,Z3465,Z181,Z181⟩,⟨Z1005,Z4747,Z1005,Z1005⟩,⟨Z1986,Z5376,Z1986,Z1986⟩,⟨(R Z2654 u60 60),(R (R Z6892 u30 30) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z3756,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1286,(R Z4908 u78 78),Z1286,Z1286⟩,⟨Z2094,(R (R Z5674 u27 27) u91 91),Z2094,Z2094⟩,⟨Z2819,(R Z7317 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,⟨Z1510,Z5056,Z1510,Z1510⟩,⟨(R u107 Z2273 107),Z5774,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3016 43),(R (R Z7702 u30 30) u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 (R u124 Z3308 124) 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z821,Z4536,Z821,Z821⟩,⟨Z1876,(R (R Z5254 u27 27) u91 91),Z1876,Z1876⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z205 1),Z3555,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z1038 u88 88),Z4777,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2021,Z5411,Z2021,Z2021⟩,⟨(R u124 Z2674 124),(R (R Z7002 u30 30) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z375 u16 16),Z3799,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1323,(R (R Z4940 u27 27) u91 91),Z1323,Z1323⟩,⟨Z2177,(R (R Z5694 u27 27) u91 91),Z2177,Z2177⟩,⟨(R u24 Z2850 24),(R Z7371 u16 16),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4206 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u87 Z1606 87),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2315 109),Z5802,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u124 Z3096 124) 128),(R (R Z7773 u30 30) u94 94),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3353,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4588,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1913,Z5278,Z1913,Z1913⟩,⟨(R u49 Z2532 49),(R Z6715 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3618,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u24 (R u22 Z1111 22) 24),(R (R Z4840 u27 27) u91 91),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,⟨Z2056,Z5611,Z2056,Z2056⟩,⟨(R u113 Z2726 113),(R (R Z7098 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3868,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1413,(R (R Z4996 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u43 Z2217 43),Z5716,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2889 u88 88),(R (R Z7453 u30 30) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z611,(R (R Z4268 u27 27) u91 91),Z611,Z611⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2332 45),Z5859,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3145 109),Z7803,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z161,Z3432,Z161,Z161⟩,⟨Z972,Z4692,Z972,Z972⟩,⟨Z1964,Z5342,Z1964,Z1964⟩,⟨(R u113 Z2603 113),Z6796,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3677,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4864,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2076,(R (R Z5655 u27 27) u91 91),Z2076,Z2076⟩,⟨Z2781,(R (R Z7218 u30 30) u94 94),Z2781,Z2781⟩⟩,⟨⟨Z477,(R Z3980 u78 78),Z477,Z477⟩,⟨(R u124 Z1457 124),Z5019,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u107 Z2236 107),Z5754,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2972 u60 60),(R (R Z7533 u30 30) u94 94),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4469 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1772,(R Z5163 u78 78),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6044,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 Z3198 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39635 ok39635)
