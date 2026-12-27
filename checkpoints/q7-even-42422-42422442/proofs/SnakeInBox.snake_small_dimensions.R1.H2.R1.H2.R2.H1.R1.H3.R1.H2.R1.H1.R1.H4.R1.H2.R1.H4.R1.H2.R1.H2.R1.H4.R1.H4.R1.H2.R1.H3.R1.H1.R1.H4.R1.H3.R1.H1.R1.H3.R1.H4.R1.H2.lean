import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s16400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009265485086804) (lf 57349) (lf 57349)) (lf 855786745484361882) (lf 7852597349) (lf 3375437)) (node (node (lf 5704425491) (lf 864793394579767354) (lf 5704425491) (lf 5704425491)) (lf 15503794375) (lf 132507057873069) (lf 102264245608506)) (node (node (lf 1400995) (lf 9298086860234290741312) (lf 1400995) (lf 1400995)) (lf 132505178595473) (lf 139104933028053) (lf 138550009159804)) (node (node (lf 1417361) (lf 140753058922600) (lf 1417361) (lf 1417361)) (lf 1007691) (lf 17249050849) (lf 819742003264143390))) (node (node (node (lf 1597587) (lf 7379517371482252951582) (lf 1597587) (lf 1597587)) (lf 12953575611) (lf 16443547813) (lf 3375457)) (node (node (lf 12282224791) (lf 1117004869317623884) (lf 12282224791) (lf 12282224791)) (lf 1663051) (lf 62129856897103) (lf 123156242235488)) (node (node (lf 100616656707719) (lf 9298113888429124780108) (lf 100616656707719) (lf 100616656707719)) (lf 1728707) (lf 2023655) (lf 918841538850160698)) (node (node (lf 11289920815357227327522) (lf 8560054953404329705510) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 8389369941) (lf 3219847) (lf 1134999474738790440))) (node (node (node (lf 4899020807) (lf 1008900885806055464) (lf 4899020807) (lf 4899020807)) (lf 1581121) (lf 108807751456828358694338600) (lf 3375473)) (node (node (lf 12550660251) (lf 9150449851752004452406) (lf 12550660251) (lf 12550660251)) (lf 1062963875027697860) (lf 1657386792662171728) (lf 900809546275553310)) (node (node (lf 1342130966965346338) (lf 7674611221371986198536) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 974919) (lf 8255266875) (lf 1116999922857476160)) (node (node (lf 1499191) (lf 140749434224690) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 3490079) (lf 1080963975791640630))) (node (node (node (lf 87420906365063) (lf 9150449844055423057960) (lf 87420906365063) (lf 87420906365063)) (lf 55531042086981) (lf 1925227) (lf 3441021)) (node (node (lf 855771350710796430) (lf 7600959380553625829434) (lf 855771350710796430) (lf 855771350710796430)) (lf 53331750412361) (lf 7852679219) (lf 1080971124227833896)) (node (node (lf 1958055) (lf 855777398426681386) (lf 1958055) (lf 1958055)) (lf 729173) (lf 1153060609606975708) (lf 954876383787122766)) (node (node (lf 991287) (lf 8560226106682844512324) (lf 991287) (lf 991287)) (lf 942187) (lf 3359035) (lf 1135012668878323776)))) (node (node (node (node (lf 155655) (lf 1135030261064368224) (lf 155655) (lf 155655)) (lf 1126002723126591642) (lf 7315693605) (lf 3490125)) (node (node (lf 14295408787) (lf 1135009372222488634) (lf 14295408787) (lf 14295408787)) (lf 40136939708425) (lf 139104127590605) (lf 105562780491840)) (node (node (lf 1315106069458231330) (lf 9298167925027583557696) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 132505178579089) (lf 16980549861) (lf 878307492667850806)) (node (node (lf 1581201) (lf 8560036937906308562980) (lf 1581201) (lf 1581201)) (lf 2056413) (lf 17249018049) (lf 1008893187614048286))) (node (node (node (lf 2483134469) (lf 8855337962174994251806) (lf 2483134469) (lf 2483134469)) (lf 1581247) (lf 7449927719) (lf 3490145)) (node (node (lf 1261056275651919880) (lf 1135023665873649748) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 13758980235) (lf 16175194319) (lf 131954482741360)) (node (node (lf 2751782949) (lf 17181179987) (lf 2751782949) (lf 2751782949)) (lf 64327135043605) (lf 13872496543863466164312) (lf 1080971125435793466)) (node (node (lf 12282388627) (lf 140748628918310) (lf 12282388627) (lf 12282388627)) (lf 16980386013) (lf 3350935) (lf 109962706681928))) (node (node (node (lf 900799099506311300) (lf 6863008542915004121128) (lf 900799099506311300) (lf 900799099506311300)) (lf 17248559265) (lf 136905372803301) (lf 3178869)) (node (node (lf 14765260954) (lf 9298059833138968330294) (lf 14765260954) (lf 14765260954)) (lf 100949364644900102929465414) (lf 141303419363565) (lf 1008913529518686238)) (node (node (lf 12550774955) (lf 7674701293364533772296) (lf 12550774955) (lf 12550774955)) (lf 2023641) (lf 2056427) (lf 954873085252239432)) (node (node (lf 7986470967) (lf 936853181466918972) (lf 7986470967) (lf 7986470967)) (lf 123709622460577) (lf 3211559) (lf 900822189719748666))) (node (node (node (lf 10671480971) (lf 8855446054063609479208) (lf 10671480971) (lf 10671480971)) (lf 117111747322053) (lf 16040960235) (lf 107214866432035)) (node (node (lf 106113677910161) (lf 7822338323837052616762) (lf 106113677910161) (lf 106113677910161)) (lf 62127843418185) (lf 66528306159701) (lf 107214867365946)) (node (node (lf 12819194023) (lf 114359947362364) (lf 12819194023) (lf 12819194023)) (lf 8120901705) (lf 17249034487) (lf 1008922877850550356)) (node (node (lf 1405189058732671016) (lf 1153055658179723332) (lf 1405189058732671016) (lf 1405189058732671016)) (lf 1990885) (lf 3244349) (lf 1008916277358231624)))) (node (node (node (node (lf 1335429) (lf 774711505487986718) (lf 1335429) (lf 1335429)) (lf 173731159212093) (lf 15906709733) (lf 3424597)) (node (node (lf 1237015) (lf 954868685662224448) (lf 1237015) (lf 1237015)) (lf 99135754527527676485877768) (lf 9298240007368016167116) (lf 109964250185800)) (node (node (lf 11611185285) (lf 9150512912042392404040) (lf 11611185285) (lf 11611185285)) (lf 132506252353681) (lf 2023543) (lf 927848737836482614)) (node (node (lf 11611218065) (lf 801730897652367396) (lf 11611218065) (lf 11611218065)) (lf 1663131) (lf 141304224751841) (lf 819747500822282280))) (node (node (node (lf 11074084997) (lf 8855446048566051340318) (lf 11074084997) (lf 11074084997)) (lf 12819325111) (lf 15503777959) (lf 3309923)) (node (node (lf 3959644179) (lf 1135043457082949752) (lf 3959644179) (lf 3959644179)) (lf 59928820162635) (lf 1958123) (lf 138549405024380)) (node (node (lf 57727112224777) (lf 7674485120582419595272) (lf 57727112224777) (lf 57727112224777)) (lf 134704470204565) (lf 1153058410315284712) (lf 918841539252813888)) (node (node (lf 12013838485) (lf 8560090984400371990570) (lf 12013838485) (lf 12013838485)) (lf 1810645) (lf 3424531) (lf 131952939237488))) (node (node (node (lf 2885804043) (lf 9150404808059149271080) (lf 2885804043) (lf 2885804043)) (lf 581699) (lf 136905372803241) (lf 3408249)) (node (node (lf 34636696870927) (lf 8855446061760190873654) (lf 34636696870927) (lf 34636696870927)) (lf 1071971074416656582) (lf 16175177961) (lf 94569275613224)) (node (node (lf 15906218149) (lf 8707800026287440527368) (lf 15906218149) (lf 15906218149)) (lf 2023623) (lf 14020088513050675347548) (lf 1117002671837872200)) (node (node (lf 1107989974220161190) (lf 1098986069003108412) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1013430876934635680) (lf 3195179) (lf 1135009370343440442))) (node (node (node (lf 13892837519) (lf 900819992575541302) (lf 13892837519) (lf 13892837519)) (lf 7822338331541218279556) (lf 16040943787) (lf 86871082819614)) (node (node (lf 15101075617) (lf 8265042170506912530496) (lf 15101075617) (lf 15101075617)) (lf 123709085573325) (lf 13724936103172250681444) (lf 113262785298510)) (node (node (lf 16040583339) (lf 936856485370658884) (lf 16040583339) (lf 16040583339)) (lf 14564368585) (lf 16577847487) (lf 1080987068958376032)) (node (node (lf 34638710399003) (lf 9003074085033454960744) (lf 34638710399003) (lf 34638710399003)) (lf 1892547) (lf 3522881) (lf 954875280852942924)))) (node (node (node (node (lf 1597575) (lf 954857689606422558) (lf 1597575) (lf 1597575)) (lf 35738356211743) (lf 16443613413) (lf 3424599)) (node (node (lf 3691241495) (lf 1135012670757371968) (lf 3691241495) (lf 3691241495)) (lf 8560262142083443769540) (lf 9298226494919463764140) (lf 113259361976387)) (node (node (lf 10847144904496058220550) (lf 9298239987019668127816) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 680003) (lf 16712130791) (lf 1080971125167358006)) (node (node (lf 16174817425) (lf 8560226089090658467876) (lf 16174817425) (lf 16174817425)) (lf 6510321749) (lf 141303956119745) (lf 954855489643642920))) (node (node (node (lf 13221798021) (lf 900814494748966952) (lf 13221798021) (lf 13221798021)) (lf 12819292319) (lf 62129453998121) (lf 3178861)) (node (node (lf 1269899) (lf 9150422830154240180278) (lf 1269899) (lf 1269899)) (lf 100344827939109294114947140) (lf 1974385) (lf 819744752982736926)) (node (node (lf 15637749925) (lf 140748226887688) (lf 15637749925) (lf 15637749925)) (lf 9003002017000365523092) (lf 1153058410180968664) (lf 1080969471201902627)) (node (node (lf 16376021156) (lf 8560145027595900534826) (lf 16376021156) (lf 16376021156)) (lf 778319) (lf 3408153) (lf 864791193677463606))) (node (node (node (lf 1171471) (lf 7527136365566029725736) (lf 1171471) (lf 1171471)) (lf 1663171) (lf 8855486620552901755048) (lf 3219847)) (node (node (lf 720663361889681550) (lf 7600923351756606799930) (lf 720663361889681550) (lf 720663361889681550)) (lf 1712209) (lf 141303419314385) (lf 878304193193394216)) (node (node (lf 1400975) (lf 1153049057083326472) (lf 1400975) (lf 1400975)) (lf 1777753) (lf 14020088509751603462204) (lf 1008918479804039244)) (node (node (lf 9076653868811560468630) (lf 1099008059235991612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 876645) (lf 3195187) (lf 954868683783176256))) (node (node (node (lf 82814444134824463330082835) (lf 1008906383632629814) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 5302198343) (lf 68727060930637) (lf 13087637648)) (node (node (lf 352291) (lf 8265060184905422045248) (lf 352291) (lf 352291)) (lf 132505178595529) (lf 16712114419) (lf 131952939393136)) (node (node (lf 16040386703) (lf 140750643003460) (lf 16040386703) (lf 16040386703)) (lf 16711885001) (lf 140753999085758) (lf 1135039060579942512)) (node (lf 34638576115755) (lf 1597603) (lf 3408201) (lf 954876380364570702))))) (node (node (node (node (node (lf 90117) (lf 1135023663994601556) (lf 90117) (lf 90117)) (lf 1126004372998078634) (lf 7047258149) (lf 3391821)) (node (node (lf 5704425477) (lf 954865387127341114) (lf 5704425477) (lf 5704425477)) (lf 13490512007) (lf 139104127639725) (lf 107214867136570)) (node (node (lf 1466531) (lf 8855392024062220468288) (lf 1466531) (lf 1466531)) (lf 123709085556937) (lf 16980582645) (lf 138551552737404)) (node (node (lf 1974445) (lf 1099008062188847212) (lf 1974445) (lf 1974445)) (lf 1007643) (lf 17249050817) (lf 864777999537930270))) (node (node (node (lf 7158066364012550996100) (lf 8855256897381701435422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 106115691372703) (lf 15369543845) (lf 3408225)) (node (node (lf 12282159239) (lf 1135019267827138636) (lf 12282159239) (lf 12282159239)) (lf 5302231115) (lf 1648379043718709350) (lf 123154966773827)) (node (node (lf 12282290311) (lf 9150666047623862812768) (lf 12282290311) (lf 12282290311)) (lf 1990867) (lf 2023607) (lf 927848738104918074)) (node (node (lf 11289920813158002606098) (lf 8560090982201348735014) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 8389369933) (lf 3252619) (lf 100067102031926))) (node (node (node (lf 4899282953) (lf 1080958479844114472) (lf 4899282953) (lf 4899282953)) (lf 4362592317) (lf 136905372803303) (lf 3457393)) (node (node (lf 10738679956) (lf 9298023804341949300790) (lf 10738679956) (lf 10738679956)) (lf 1062970472298815690) (lf 1657386792662138960) (lf 900827138461597726)) (node (node (lf 1342130965958639626) (lf 7674647250169005228040) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 581655) (lf 2072827) (lf 1135014321366990912)) (node (node (lf 4228309043) (lf 8560145031993947045938) (lf 4228309043) (lf 4228309043)) (lf 1585320401457348696) (lf 3178789) (lf 1116992772810670134))) (node (node (node (lf 10671497359) (lf 9298023796645367906344) (lf 10671497359) (lf 10671497359)) (lf 97926681079912863791333380) (lf 7449976939) (lf 3506557)) (node (node (lf 10805829777) (lf 8855337977568157040698) (lf 10805829777) (lf 10805829777)) (lf 62127843434569) (lf 16443662515) (lf 100067102187574)) (node (node (lf 1564815) (lf 140748898172970) (lf 1564815) (lf 1564815)) (lf 6510288969) (lf 1153060609606910172) (lf 1008919579315667022)) (node (node (lf 532521) (lf 1153035866970128452) (lf 532521) (lf 532521)) (lf 106994141370981130044981282) (lf 3391803) (lf 918844284810657864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117024658647875696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 68723839311931) (lf 7852564549) (lf 3359055)) (node (node (lf 1220741) (lf 900825490133680192) (lf 1220741) (lf 1220741)) (lf 57729259970569) (lf 139104127590573) (lf 107215269789760)) (node (node (lf 1315106069256880132) (lf 9298239982621621616704) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 132506252353737) (lf 16980549845) (lf 900819991971561526)) (node (node (lf 1974465) (lf 1153012775078117412) (lf 1974465) (lf 1974465)) (lf 1810587) (lf 17248952545) (lf 1116979578671136798))) (node (node (node (lf 4630618117) (lf 9150485867354883948574) (lf 4630618117) (lf 4630618117)) (lf 12953575583) (lf 16040927463) (lf 3514795)) (node (node (lf 1269787) (lf 1080987067414872160) (lf 1269787) (lf 1269787)) (lf 13893197963) (lf 1974511) (lf 136350381768824)) (node (node (lf 22542605918217) (lf 116012436029500) (lf 22542605918217) (lf 22542605918217)) (lf 102762974726248130400632900) (lf 136905775554793) (lf 1116999922454822970)) (node (node (lf 16308953267) (lf 8560172046994641551398) (lf 16308953267) (lf 16308953267)) (lf 1843421) (lf 3178765) (lf 113261241565262))) (node (node (node (lf 900812294115631238) (lf 7084369471799921393704) (lf 900812294115631238) (lf 900812294115631238)) (lf 140750441922720) (lf 136904835899593) (lf 3195253)) (node (node (lf 14765211796) (lf 8855355989767643299894) (lf 14765211796) (lf 14765211796)) (lf 100948774286038799349235726) (lf 16175194349) (lf 1080971123556745246)) (node (node (lf 8633913990596238000266) (lf 7674728314962298044424) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1777815) (lf 2056379) (lf 1008916280780783688)) (node (node (lf 34638307680295) (lf 1044939574134423612) (lf 34638307680295) (lf 34638307680295)) (lf 141302345441441) (lf 3227943) (lf 954865385248292922))) (node (node (node (lf 113810124955787) (lf 9298239969427482083368) (lf 113810124955787) (lf 113810124955787)) (lf 125908377215173) (lf 15906726059) (lf 107215269134371)) (node (node (lf 123708011454623) (lf 8855446063959214129210) (lf 123708011454623) (lf 123708011454623)) (lf 62128917192781) (lf 68727329415253) (lf 105564660326464)) (node (node (lf 11476983951) (lf 17181179964) (lf 11476983951) (lf 11476983951)) (lf 729161) (lf 17249034479) (lf 1080980471888609364)) (node (node (lf 1531963) (lf 8707908152260916215888) (lf 1531963) (lf 1531963)) (lf 1876163) (lf 3375425) (lf 1080973871396290632)))) (node (node (node (node (lf 1597573) (lf 7379454321087469649950) (lf 1597573) (lf 1597573)) (lf 1564735) (lf 16443580645) (lf 3473749)) (node (node (lf 253975) (lf 1008911881190768704) (lf 253975) (lf 253975)) (lf 99135754527527676485861384) (lf 9298240007368016167084) (lf 112161125957708)) (node (node (lf 8412490009117514285188) (lf 9298086864632337252424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8855446076609906933904) (lf 8121147447) (lf 954870335600754742)) (node (node (lf 12953428113) (lf 7010564478907416199204) (lf 12953428113) (lf 12953428113)) (lf 2056347) (lf 141304224686305) (lf 837761899331797032))) (node (node (node (lf 13221568645) (lf 819749701456150568) (lf 13221568645) (lf 13221568645)) (lf 12819325087) (lf 1908841) (lf 3342691)) (node (node (lf 3959644171) (lf 7379535399074901999670) (lf 3959644171) (lf 3959644171)) (lf 59928551710789) (lf 16040911055) (lf 138548129792067)) (node (node (lf 7046766601) (lf 7674512142180183867400) (lf 7046766601) (lf 7046766601)) (lf 9003002018649834406084) (lf 1153058410315284696) (lf 927848738507571264)) (node (node (lf 16443138213) (lf 1153019372550635562) (lf 16443138213) (lf 16443138213)) (lf 1810637) (lf 3178773) (lf 136350985748600))) (node (node (node (lf 5033287691) (lf 7084387486198430908456) (lf 5033287691) (lf 5033287691)) (lf 614467) (lf 136904835670185) (lf 3424633)) (node (node (lf 10551960965571011592206) (lf 9150666024534118629430) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 936862535504150670) (lf 141303419347153) (lf 107213927809064)) (node (node (lf 129753983303844) (lf 8781587002582412951560) (lf 129753983303844) (lf 129753983303844)) (lf 1630359) (lf 14020088513050675347516) (lf 1135017070347386952)) (node (node (lf 1107989974220161174) (lf 140751447654460) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1153045214430691488) (lf 3244331) (lf 900825488254632000))) (node (node (node (lf 114908697059465) (lf 918834391085056054) (lf 114908697059465) (lf 114908697059465)) (lf 8412634141899923931268) (lf 1941613) (lf 107212988088350)) (node (node (lf 1008911880453079184) (lf 8855337980866691924032) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 132505178595533) (lf 13724918087124272316500) (lf 116561320181844)) (node (node (lf 16040419471) (lf 1044942876427747396) (lf 16040419471) (lf 16040419471)) (lf 16711885013) (lf 140754267586798) (lf 1117015865977405536)) (node (node (lf 33539064487979) (lf 1153051262549065832) (lf 33539064487979) (lf 33539064487979)) (lf 1990891) (lf 3547567) (lf 1008918476381487180)))) (node (node (node (node (lf 1204363) (lf 1008900885134966814) (lf 1204363) (lf 1204363)) (lf 34638576148511) (lf 15906676933) (lf 3359067)) (node (node (lf 10671546515) (lf 1008916279237279816) (lf 10671546515) (lf 10671546515)) (lf 7969930299079227113608) (lf 9298240007367613317292) (lf 113262785069134)) (node (node (lf 88859811120682653817520134) (lf 9298276015816687157320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 942163) (lf 16712130743) (lf 1135014320695902262)) (node (node (lf 1466419) (lf 765703200144965670) (lf 1466419) (lf 1466419)) (lf 6510321741) (lf 141303419248833) (lf 1008898685172187176))) (node (node (node (lf 2617368583) (lf 918828893258481704) (lf 2617368583) (lf 2617368583)) (lf 1564855) (lf 66527500509225) (lf 3309933)) (node (node (lf 1532059) (lf 7379562420672666271798) (lf 1532059) (lf 1532059)) (lf 100344827939109294114947084) (lf 62129856946281) (lf 878301993499017246)) (node (node (lf 1044928033423917192) (lf 7674584199774221926408) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 729159) (lf 2056315) (lf 1080969474624847936)) (node (node (lf 16376021140) (lf 1153025969620500522) (lf 16376021140) (lf 16376021140)) (lf 778271) (lf 3424537) (lf 900819990696493110))) (node (node (node (lf 43432789794827) (lf 7822284270745919422504) (lf 43432789794827) (lf 43432789794827)) (lf 1613893) (lf 9150634525732254580904) (lf 3375485)) (node (node (lf 855771900802187414) (lf 7822284280641524072506) (lf 855771900802187414) (lf 855771900802187414)) (lf 44535523156041) (lf 17248952553) (lf 864783498371137576)) (node (node (lf 1958059) (lf 1153055654153191432) (lf 1958059) (lf 1958059)) (lf 6510288981) (lf 141304224719085) (lf 1080976073842098252)) (node (node (lf 532535) (lf 140753326932028) (lf 532535) (lf 532535)) (lf 942181) (lf 3227955) (lf 1008911879311720512))) (node (node (node (lf 12013707411) (lf 1080963977670688822) (lf 12013707411) (lf 12013707411)) (lf 6912860231) (lf 13429788193594314408036) (lf 100065222352950)) (node (node (lf 417827) (lf 8855355995265201438784) (lf 417827) (lf 417827)) (lf 114912858284177) (lf 16980549875) (lf 131954482970736)) (node (node (lf 1071961176328683662) (lf 1044949473497514064) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1117015867454554312) (lf 137455464202430) (lf 1135043458626453624)) (node (lf 94905178124558541550665754) (lf 8929278100447367282850) (lf 3424585) (lf 1117005966950203470))))) (node (node (node (node (node (lf 155653) (lf 1080987065535823968) (lf 155653) (lf 155653)) (lf 1126004372998078618) (lf 7852630117) (lf 3440973)) (node (node (lf 1243039678052057092) (lf 1008908582655885370) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 15503843527) (lf 139104396091621) (lf 105562780467235)) (node (node (lf 55528088969221) (lf 9298113881832055013440) (lf 55528088969221) (lf 55528088969221)) (lf 114912724066449) (lf 16712114405) (lf 837769597188259894)) (node (node (lf 1581225) (lf 140753864228980) (lf 1581225) (lf 1581225)) (lf 104576584825608356753915930) (lf 17249018097) (lf 900806796556959774))) (node (node (node (lf 1089541) (lf 8855301933377975222302) (lf 1089541) (lf 1089541)) (lf 12953575607) (lf 7449944167) (lf 3440993)) (node (node (lf 819742003734659206) (lf 1008922876307046484) (lf 819742003734659206) (lf 819742003734659206)) (lf 99740291179273090748661770) (lf 16175194347) (lf 123158389719136)) (node (node (lf 8486322021408760414342) (lf 9298240000213807661152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1728659) (lf 2039929) (lf 954870335869190202)) (node (node (lf 11289920815357025861650) (lf 855775192826740774) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 15101305045) (lf 3293443) (lf 102266125287482))) (node (node (node (lf 110512261177481) (lf 1116987276863143976) (lf 110512261177481) (lf 110512261177481)) (lf 175926223028284) (lf 136904835915977) (lf 3482023)) (node (node (lf 120957017735316) (lf 7600959378354602573878) (lf 120957017735316) (lf 120957017735316)) (lf 1062970472097464516) (lf 1657386792527921232) (lf 918841536971112478)) (node (node (lf 10994736881380117200906) (lf 8560090965708674318344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 103367511432038938879508502) (lf 16980598971) (lf 918844288233209928)) (node (node (lf 3691405351) (lf 8707718984583891894322) (lf 3691405351) (lf 3691405351)) (lf 1585320401457348688) (lf 3227941) (lf 1135007171320184886))) (node (node (node (lf 113810124972175) (lf 8265042157312772997160) (lf 113810124972175) (lf 113810124972175)) (lf 97926681115941660810297348) (lf 7315742763) (lf 3383707)) (node (node (lf 12953329823) (lf 9150485882748046737466) (lf 12953329823) (lf 12953329823)) (lf 62128917192783) (lf 9224480056519836713138) (lf 107214598930486)) (node (node (lf 1958079) (lf 104464342564924) (lf 1958079) (lf 1958079)) (lf 8120967257) (lf 1139548161054703836) (lf 1117005970372755534)) (node (node (lf 991297) (lf 1153049061109858372) (lf 991297) (lf 991297)) (lf 1892581) (lf 3178813) (lf 927851484065415240)))) (node (node (node (node (lf 1106053) (lf 1135039057157390448) (lf 1106053) (lf 1106053)) (lf 173727132655674) (lf 7852564517) (lf 3375445)) (node (node (lf 14295408773) (lf 918839888643194944) (lf 14295408773) (lf 14295408773)) (lf 99135754527527676485877828) (lf 130307497500845) (lf 109962102702152)) (node (node (lf 11611218085) (lf 7822347338732888768584) (lf 11611218085) (lf 11611218085)) (lf 123709085524113) (lf 16443547861) (lf 900827140072210486)) (node (node (lf 1974417) (lf 6567806592340562624548) (lf 1974417) (lf 1974417)) (lf 2056403) (lf 17248952513) (lf 1134993977180651550))) (node (node (node (lf 4630683653) (lf 9298059819944828796958) (lf 4630683653) (lf 4630683653)) (lf 12819325111) (lf 15638257831) (lf 3539297)) (node (node (lf 2080595979) (lf 1117015864433901664) (lf 2080595979) (lf 2080595979)) (lf 8634004080183119200394) (lf 16175194319) (lf 136349106503747)) (node (node (lf 57727112241189) (lf 1062957271447396420) (lf 57727112241189) (lf 57727112241189)) (lf 102762089264516544363790356) (lf 141303956283625) (lf 1135014320964337722)) (node (node (lf 16308986035) (lf 8560226090190170095654) (lf 16308986035) (lf 16308986035)) (lf 14832804045) (lf 3244301) (lf 116559776448596))) (node (node (node (lf 900812294115631236) (lf 7379517376979811090472) (lf 900812294115631236) (lf 900812294115631236)) (lf 1597507) (lf 136904835899561) (lf 3228021)) (node (node (lf 14765260948) (lf 8855364996966898057270) (lf 14765260948) (lf 14765260948)) (lf 100949364644900102929465358) (lf 141303419363561) (lf 1134996726899245086)) (node (node (lf 11611234469) (lf 1153029265873731592) (lf 11611234469) (lf 11611234469)) (lf 1728711) (lf 2072701) (lf 1080973872671359048)) (node (node (lf 100617327796375) (lf 140750239547452) (lf 100617327796375) (lf 100617327796375)) (lf 141302345375905) (lf 3260711) (lf 1008908580776837178))) (node (node (node (lf 10671480967) (lf 837769597792239670) (lf 10671480967) (lf 10671480967)) (lf 117111478853765) (lf 16846282987) (lf 138551552344099)) (node (node (lf 12953329809) (lf 7527172407557188288576) (lf 12953329809) (lf 12953329809)) (lf 62128917192777) (lf 68727597867093) (lf 107215270019136)) (node (node (lf 16040419495) (lf 1071961175657136190) (lf 16040419495) (lf 16040419495)) (lf 991321) (lf 17248936127) (lf 1117009268907638868)) (node (node (lf 34638710399027) (lf 1153049061915164752) (lf 34638710399027) (lf 34638710399027)) (lf 1925351) (lf 3408193) (lf 1117002668415320136)))) (node (node (node (node (lf 1138823) (lf 819749700785061918) (lf 1138823) (lf 1138823)) (lf 35738356244535) (lf 15638241477) (lf 3490133)) (node (node (lf 450583) (lf 1080969475228827712) (lf 450583) (lf 450583)) (lf 128106595147973) (lf 8855504637150434525356) (lf 112159850332227)) (node (node (lf 10846928731713944436742) (lf 9298113886230101524552) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 8855446076609772716176) (lf 7986798647) (lf 1008913531129298998)) (node (node (lf 16174817453) (lf 8560145024297365651492) (lf 16174817453) (lf 16174817453)) (lf 1126020867216195738) (lf 141304224555201) (lf 864783497096069160))) (node (node (node (lf 11074183301) (lf 837764099965665320) (lf 11074183301) (lf 11074183301)) (lf 1564859) (lf 66528037642313) (lf 3178857)) (node (node (lf 1302683) (lf 8264979114614571089974) (lf 1302683) (lf 1302683)) (lf 59928551710733) (lf 1958119) (lf 138551552508028)) (node (node (lf 11342766245) (lf 87970057519112) (lf 11342766245) (lf 11342766245)) (lf 8117540287063797563540) (lf 1121531563521933528) (lf 954870336271843392)) (node (node (lf 16443138197) (lf 1044928579018129450) (lf 16443138197) (lf 16443138197)) (lf 2072797) (lf 3195157) (lf 138550009004156))) (node (node (node (lf 147335430619140) (lf 8264979106917989695528) (lf 147335430619140) (lf 147335430619140)) (lf 1614019) (lf 9150666052579048063176) (lf 3449251)) (node (node (lf 10551960982613777399830) (lf 9298239977124063477814) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1071971074416623758) (lf 17248952557) (lf 819747502097350696)) (node (node (lf 1400999) (lf 9002947931467330224136) (lf 1400999) (lf 1400999)) (lf 2023575) (lf 14020088513050675216444) (lf 954875282128011340)) (node (node (lf 1107986125593821334) (lf 1062977062656868412) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1153045214430625952) (lf 3260715) (lf 918839886764146752))) (node (node (node (lf 936836693155233928) (lf 927841590339813430) (lf 936836693155233928) (lf 936836693155233928)) (lf 8412670170696942895236) (lf 68727060930667) (lf 107213659177000)) (node (node (lf 303139) (lf 9298059838636526469184) (lf 303139) (lf 303139)) (lf 114912858316945) (lf 13724936103172250566740) (lf 123156846370912)) (node (node (lf 12819161231) (lf 1062957274937262148) (lf 12819161231) (lf 12819161231)) (lf 15101272265) (lf 140754267586750) (lf 1135030264486920288)) (node (node (lf 33539064487963) (lf 1153055660595642472) (lf 33539064487963) (lf 33539064487963)) (lf 1925315) (lf 3178821) (lf 1080976070419546188)))) (node (node (node (node (lf 1335435) (lf 1116987276192055326) (lf 1335435) (lf 1335435)) (lf 12953575611) (lf 15906676901) (lf 3391835)) (node (node (lf 12282159251) (lf 954875282731991116) (lf 12282159251) (lf 12282159251)) (lf 8560262138234951729288) (lf 1957999) (lf 116559172468820)) (node (node (lf 10847144912192639614982) (lf 8265096220299510841420) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 679955) (lf 2023667) (lf 878307492936286266)) (node (node (lf 32439284424723) (lf 7010528451209908797478) (lf 32439284424723) (lf 32439284424723)) (lf 8389402717) (lf 9482761497348356702400) (lf 1080956279210246184))) (node (node (node (lf 11208417415) (lf 927836092513239080) (lf 11208417415) (lf 11208417415)) (lf 12819292319) (lf 108807751488355205487820840) (lf 3162479)) (node (node (lf 10671579283) (lf 7822284278442500816950) (lf 10671579283) (lf 10671579283)) (lf 8707854109071898132676) (lf 62129856946257) (lf 878304192522305566)) (node (node (lf 1400875) (lf 6567788562548890320904) (lf 1400875) (lf 1400875)) (lf 680007) (lf 8389615675) (lf 1080969471201927232)) (node (node (lf 134152365310100) (lf 1153051258388316202) (lf 134152365310100) (lf 134152365310100)) (lf 1843297) (lf 3359007) (lf 954863186225037366))) (node (node (node (lf 43432789794823) (lf 8265006128515753967656) (lf 43432789794823) (lf 43432789794823)) (lf 46734412161093) (lf 9150666052579047833768) (lf 3391869)) (node (node (lf 855771900802187406) (lf 8855301948771138011194) (lf 855771900802187406) (lf 855771900802187406)) (lf 53331750412365) (lf 16175145169) (lf 878307491728326696)) (node (node (lf 1564839) (lf 936856480001851404) (lf 1564839) (lf 1564839)) (lf 5973385289) (lf 141304224653533) (lf 1117004870861127756)) (node (node (lf 8120705079) (lf 8560172060188781084734) (lf 8120705079) (lf 8120705079)) (lf 876647) (lf 3277107) (lf 1080969473349779520))) (node (node (node (lf 7748434236364146507923) (lf 1116992774689718326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 5302181895) (lf 13429788191944845590604) (lf 107214598701110)) (node (node (lf 1351843) (lf 9298077853035035983936) (lf 1351843) (lf 1351843)) (lf 132506252353743) (lf 16443662549) (lf 136350985904248)) (node (node (lf 1417385) (lf 1098992669026058320) (lf 1417385) (lf 1417385)) (lf 761931) (lf 17249050873) (lf 756691608480841758)) (node (lf 94905178124558541550600218) (lf 1876069) (lf 3457353) (lf 1008922874427998292))))) (node (node (node (node (node (lf 90119) (lf 1117015862554853472) (lf 90119) (lf 90119)) (lf 1126004372998013082) (lf 7315693637) (lf 3457357)) (node (node (lf 1220755) (lf 1116994973712973882) (lf 1220755) (lf 1220755)) (lf 1646665) (lf 139104396091565) (lf 105564056191040)) (node (node (lf 1315073083908046852) (lf 8855446067257749012544) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 123709085556881) (lf 16712114389) (lf 878304194132918326)) (node (node (lf 1384593) (lf 6272640672762163413028) (lf 1384593) (lf 1384593)) (lf 1810635) (lf 17249018081) (lf 954849992085504030))) (node (node (node (lf 1409392645) (lf 7600959365160463040542) (lf 1409392645) (lf 1409392645)) (lf 12953575583) (lf 7047274535) (lf 3473761)) (node (node (lf 172041) (lf 1117009267364134996) (lf 172041) (lf 172041)) (lf 13893214411) (lf 16175194343) (lf 131951059927107)) (node (node (lf 1384489) (lf 950373879711924232) (lf 1384489) (lf 1384489)) (lf 1744981) (lf 8121131113) (lf 1008913531397734458)) (node (node (lf 12550856883) (lf 1044926379994873894) (lf 12550856883) (lf 12550856883)) (lf 15101305037) (lf 3326211) (lf 105564660170816))) (node (node (node (lf 756683911430455428) (lf 1135001675372658728) (lf 756683911430455428) (lf 756683911430455428)) (lf 12953575585) (lf 136904835915945) (lf 3506545)) (node (node (lf 120957017735316) (lf 9150485880549023481910) (lf 120957017735316) (lf 120957017735316)) (lf 1062970472298815684) (lf 132507192107241) (lf 927848736225869854)) (node (node (lf 10994736881380117200906) (lf 936823494652952584) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 1777863) (lf 2056435) (lf 927851485340483656)) (node (node (lf 4228309031) (lf 1153025970157371442) (lf 4228309031) (lf 4228309031)) (lf 1585320401457315920) (lf 3162407) (lf 864793392700719162))) (node (node (node (lf 13892722831) (lf 8265096200508301541416) (lf 13892722831) (lf 13892722831)) (lf 97926681115943859833552900) (lf 7449960491) (lf 10939924547)) (node (node (lf 15100813471) (lf 9298059835337991585850) (lf 15100813471) (lf 15100813471)) (lf 53331750395977) (lf 2007157) (lf 102266125443130)) (node (node (lf 1958031) (lf 107762877497404) (lf 1958031) (lf 1958031)) (lf 794713) (lf 1153060609204256988) (lf 1135020368882270286)) (node (node (lf 991273) (lf 1153051260133146692) (lf 991273) (lf 991273)) (lf 1925349) (lf 3195197) (lf 954873081829687368)))) (node (node (node (node (lf 1138821) (lf 1135043455203901560) (lf 1138821) (lf 1138821)) (lf 1423205656265465914) (lf 6778560549) (lf 3391829)) (node (node (lf 1745045) (lf 927847087897952320) (lf 1745045) (lf 1745045)) (lf 99135164195684672269221896) (lf 139104127393965) (lf 109960827043907)) (node (node (lf 15369314469) (lf 8265069196502723313736) (lf 15369314469) (lf 15369314469)) (lf 132505178546321) (lf 9298276040563618513108) (lf 918841538581725238)) (node (node (lf 12953428137) (lf 765702100633337892) (lf 12953428137) (lf 12953428137)) (lf 2056395) (lf 17248821441) (lf 94569275457576))) (node (node (node (lf 4630814725) (lf 7822338308443889827870) (lf 4630814725) (lf 4630814725)) (lf 105015911309471) (lf 16577781927) (lf 3162467)) (node (node (lf 3959676955) (lf 1135030262943416416) (lf 3959676955) (lf 3959676955)) (lf 1679437) (lf 16040943823) (lf 136352529252472)) (node (node (lf 7046766631) (lf 936823494652559368) (lf 7046766631) (lf 7046766631)) (lf 102762974726248130400632852) (lf 9445854497302812360920) (lf 900827140743299136)) (node (node (lf 8929061901273685835922) (lf 9003074048749571244070) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16980353237) (lf 3293453) (lf 123156846215264))) (node (node (node (lf 2885787659) (lf 8264961092519480180776) (lf 2885787659) (lf 2885787659)) (lf 565315) (lf 136905372803273) (lf 3252619)) (node (node (lf 1302559) (lf 8855392018564662329398) (lf 1302559) (lf 1302559)) (lf 131405532684431) (lf 141303419363537) (lf 1135014319085289502)) (node (node (lf 15906218155) (lf 8560226073697495678984) (lf 15906218155) (lf 15906218155)) (lf 2023635) (lf 68727329366077) (lf 1080973874818842696)) (node (node (lf 855784546461073558) (lf 1062957271447273532) (lf 855784546461073558) (lf 855784546461073558)) (lf 1153045214430691536) (lf 3162411) (lf 1116994971833925690))) (node (node (node (lf 113810124955783) (lf 864791195556511798) (lf 113810124955783) (lf 113810124955783)) (lf 8412670172896167502018) (lf 16040943819) (lf 89620802043934)) (node (node (lf 15100813457) (lf 7600959383852160712768) (lf 15100813457) (lf 15100813457)) (lf 114912858317001) (lf 68727329300565) (lf 112163273670732)) (node (node (lf 12819193999) (lf 140750240350270) (lf 12819193999) (lf 12819193999)) (lf 15101272277) (lf 16846282943) (lf 1135023667417153620)) (node (node (lf 34638710399019) (lf 1153051260938453072) (lf 34638710399019) (lf 34638710399019)) (lf 1990887) (lf 3506497) (lf 1135017066924834888)))) (node (node (node (node (lf 1335431) (lf 864785697058848798) (lf 1335431) (lf 1335431)) (lf 35738356244511) (lf 15638241445) (lf 3359063)) (node (node (lf 3691175955) (lf 1116998272247857216) (lf 3691175955) (lf 3691175955)) (lf 128107668906181) (lf 9298240007368015970476) (lf 112163273441356)) (node (node (lf 10847144912192706764834) (lf 9150666034429723279432) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 696403) (lf 2040055) (lf 1080963977066709046)) (node (node (lf 16174817449) (lf 1153025969217847332) (lf 16174817449) (lf 16174817449)) (lf 1810525) (lf 141303956250849) (lf 900812294115098664))) (node (node (node (lf 13221666949) (lf 864785697729937448) (lf 13221666949) (lf 13221666949)) (lf 12819325087) (lf 66528037642281) (lf 3211625)) (node (node (lf 1269907) (lf 8855274924974350483510) (lf 1269907) (lf 1269907)) (lf 59928551661581) (lf 1958095) (lf 878294296917508126)) (node (node (lf 15637749927) (lf 936836692550746120) (lf 15637749927) (lf 15637749927)) (lf 9003002018649834406036) (lf 1153058410315186392) (lf 1008913531800387648)) (node (node (lf 16443023509) (lf 140748897353770) (lf 16443023509) (lf 16443023509)) (lf 794719) (lf 3375385) (lf 837769595913191478))) (node (node (node (lf 1207006482449645572) (lf 7379562412976084877352) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 1630403) (lf 9150666052579048063144) (lf 3187075)) (node (node (lf 10551960982613777399822) (lf 7379562422871689527354) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 1071970524325265550) (lf 16175177937) (lf 878301994170105896)) (node (node (lf 1564843) (lf 1153035862943596552) (lf 1564843) (lf 1564843)) (lf 1108004269683425430) (lf 14020088513050138345532) (lf 954875284275494988)) (node (node (lf 1107989974220062870) (lf 1099005860212703292) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 843877) (lf 3162419) (lf 927847086018904128))) (node (node (node (lf 3422724115) (lf 954863188104085558) (lf 3422724115) (lf 3422724115)) (lf 8412670172895966150788) (lf 68727060930661) (lf 11544060048)) (node (node (lf 319523) (lf 7822338327135587500096) (lf 319523) (lf 319523)) (lf 123709085573321) (lf 139104933028083) (lf 123158389948512)) (node (node (lf 16040583335) (lf 1071964474192019524) (lf 16040583335) (lf 16040583335)) (lf 16711950553) (lf 140754267521214) (lf 1117024662070427760)) (node (node (lf 67624059232307) (lf 1153055660864077932) (lf 67624059232307) (lf 67624059232307)) (lf 1990851) (lf 3227973) (lf 1117004867438575692)))) (node (node (node (node (lf 1597579) (lf 1135001674701570078) (lf 1597579) (lf 1597579)) (lf 106115691405471) (lf 16443547845) (lf 3318163)) (node (node (lf 10671546503) (lf 1008918478260535372) (lf 10671546503) (lf 10671546503)) (lf 8560262142083443769480) (lf 62129856929871) (lf 116561319952468)) (node (node (lf 12282306727) (lf 9150539935839179931724) (lf 12282306727) (lf 12282306727)) (lf 1745107) (lf 16577880247) (lf 900827140340645946)) (node (node (lf 11289668611578869858322) (lf 7231889380094826070054) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 6241820749) (lf 3187075) (lf 1116985076229275688))) (node (node (node (lf 1122313) (lf 954857690277511208) (lf 1122313) (lf 1122313)) (lf 1564831) (lf 108807456308923179341512744) (lf 3285391)) (node (node (lf 10671579275) (lf 8855301946572114755638) (lf 10671579275) (lf 10671579275)) (lf 990906280989769924) (lf 13577312605488510992464) (lf 878307491057238046)) (node (node (lf 1342104577679573002) (lf 7674593206973476683784) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 778311) (lf 8255332411) (lf 1080971125838446656)) (node (node (lf 16375906452) (lf 1044932977064640562) (lf 16375906452) (lf 16375906452)) (lf 12986944728738600517712) (lf 3408159) (lf 1008906381753581622))) (node (node (node (lf 87420906365067) (lf 8855301938875533361192) (lf 87420906365067) (lf 87420906365067)) (lf 46734143692805) (lf 9150666052578913616040) (lf 3416479)) (node (node (lf 855771900802154638) (lf 9298023806540972556346) (lf 855771900802154638) (lf 855771900802154638)) (lf 62127843434573) (lf 9445818464107210014928) (lf 900827139132686376)) (node (node (lf 1368207) (lf 93469226270762) (lf 1368207) (lf 1368207)) (lf 8120901717) (lf 1153060609606975724) (lf 1135019269370642508)) (node (node (lf 450601) (lf 1153051259730493502) (lf 450601) (lf 450601)) (lf 942183) (lf 3211577) (lf 1116998270368809024))) (node (node (node (lf 1220629) (lf 1135007173199233078) (lf 1220629) (lf 1220629)) (lf 13893181639) (lf 139104396091627) (lf 102265521307706)) (node (node (lf 1368227) (lf 8855365002464456196160) (lf 1368227) (lf 1368227)) (lf 123709085573265) (lf 139104933028069) (lf 136352529481848)) (node (node (lf 1581229) (lf 140751448309840) (lf 1581229) (lf 1581229)) (lf 1007709) (lf 17249050865) (lf 94568604368926)) (node (lf 102816351084699) (lf 7315726437) (lf 3162443) (lf 1080980468466057300))))))
set_option maxRecDepth 524288 in
private def p16400 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x170c000893b005203d4201810a836f14c41a48538836707cc4a3416f88ce254a08bc0f7022e04640e5803b129205bc49841a381ee071c08b8115085200ec4a981731261067e231842508f60f8c31c86570c5d05362af83890acd046e12a8276810b151c27240579436050a01cc6570b8d00d61f185a90c65009e2ad8956804b172432c85d0800300041638001006a009c012403581f20022013c00903de251a012c001125e251c1218155004e2502004c155128100064a38025129200044aa803503da002201ac93f004a252401a89410486071c07b815b02b2254c4988429007604742e3859f0bca083201ac0251292090c49f80f703de24bc013c04f041a04fc0d885e4804b24fc07b8035126602144a8894702ae25040138025007224bc4a5804f080e0adc2d68057128616ac03b81c503e6167c2eb819e804f00044aa894702ae2504210893f01ee00d4499802701fa044c09381390366253c4a1842700ee07140f9819f0bb216842e48116810b24fc000895512ae108407b802709aa156c249846108d211ac4a989410852058c49880510076050c2e885a10b9204740e280098366250a000c93f01ee009c07e8001038e2524004894f0272105c0898025125e055c0b2894112a6119c0278055028606c42d54009804e071c4a4894701ee109c09780090a9a153c4a88957083a1354249846108d625040b1893100a217f42e485a10ba2050a004c527080200d4499812f084e02142208287023613d432685a30bd2002209ac2550072108c139411b864e0ca44a582550072108c13a40858c6e16842f38009928e076c1084001927e03dc01a8933026a049c09c894f0802149c2138001064e0ca44a582550072108c13a82870882053431a4001927e04d409c894f084e149c200812709ce00d44998927010a252c12a80390846000421e844109720a1c13a8273075a0cdc1b9836f001207a42ef85a10c9613d42a68957126e09242ce4009897224fc4a784270a4e100407b824112ae16742a681a309e9000607b86350c6e167c2d085c70b6a046c0008008810b04d409c894f084e149c200812701ee00d4499802d036e12e421e86350c6e167c2d085c70b6a046c004c009010906de01a8933005a04d409c894f084e009c293812701ee053412784010bea18d43248267087a13d415784790a9a099209ac0351266009c50f894b049e102c0168329026a253c2938427025e06dc27a854d03fe171c2cf85f50c6a099c21e82af097211e4132c3e712a107fe097842701ee045a0dbc12f084e03dc0d1c649029b167c2e38116826b00d44998027143e252c194840b026a250c27380fd082e044c007892f029a255c0ff81a3036e25042a6804f09360abc2d641ff925e252c4938951028a0adc44e83b1067106de0138a1f129600d44998329082e04d44a180fd022624bc0a68957001e102c07b81a31282013c2d682af092a0fb423084570a4a13d40a186490363195c2e741a388d6124c0a5855d03fe032a0a6c947125e252c27384d109b625440a2854f056e228c44e83b10acd04d607b80351266009c03b84e1038a068c2eb859f0bea192409a8a1f1296093c205802d065213cc13285250a4e0a1c4a7895709b60f9209ac1c501ee138401a893300ee068c2ec85a10b92049c09c894f084e045a01ac02701fa00d40a68951083a044c0938135027206c40db893f129e251c4a1895501ee109c0e2840109c20b042a6895709aa124c235894103e6045c0d084058b9219642ec42c782ba2522160c4e101f60b1a0a6c92f029a250401a8027036206dc4a3894312aa153c07d84e1080a0b0450f82c7824e04d409c893f129e071429384f10c92167c2e385d7023600240d142c192aa250c239802701fa252c0a282b70582044c09a8139127e253c0e2852710e6228428d81d5069614d2160c027082e043c4a7883b025e055449f414d809e288c4a34145858e0e1c16041119432032a013ca211296108c0a88951128e24bc0a689410222013c2328a23126605144a181b312aa10144aa854f1266009c0278465124e16cc23e80570c7616be30f85ae8b670954157827304ee0dc41d88336828b009c12a804f01f207cc03b81450b9e167c2d585b300ae0214157832704ed288e23280f9036206dc4a1895503e610142a784e1028a173c2e9859f0b46179432485db041e13c40ee81a0944324bc0a68941009e05444a8846501f2251c20382b7005616b44a181f3028a286e2e7859f143516b6015824f036206cc49989550652015c13385ad0bef193c2fb4a1f81fa00e42118112943b193c2e24a1b8b56015a24bc3a506de0f421f3c49707ce126a2fec0f90076046222fc6650b790f2e088808b037d0f261e583c90ae60e3c168445d8c8a17f2186c375061a0f4214bc061052d0f9622f83e508b90a5e05a80d8852b0a5c14a8356817b02f4070846f817e008a08dc42702350cc612a8331083e09da236c46f08da0e5250cc0b70172008a50bc623142b197c3074a138cbe188a508c27f054e0bbc1694a0f8292081a506c27f05ee0b4a505c54b0aed080e291854b0af605cc103420184060e4c10040bd813602f40704a0988261152244c48907f5281e241848b07f5281606080da940708644fe4a01876e0d6c1cc83c293ff02d406d49fd813203524fdc367077d27e607c81ef0281) (q (ReplayFast.packedGroup 6 0x8dc41a81e98a7a082c2aa41c7838620dc4b2820b106a05662a580c1040e056406e41c38b1208ac12541a3876a158a0a1c117028614ec1c183b70a7a20d405d8507107e280431086650b7a27f4419823102af069c102414382ae145c27386d10da60c5c0a1835b038602ac05788350346152c4238a010c4613e4282865f0c1e1974197855100fe031c1d9883b08f2210c2c28573038b129425383fa83870edc50081bd8c4219942de81b3812603520d1c5170da21b4c2a1857d076a158c2b98469096a01420d0c6650c4105ee11180a101b505de04f829682eb20fc2808846817f02fc02f80d882e303bc3c7416f8c5617ba0b4c379089e14da093c377024d057611780a11409049e078812682af141c41f415586ce0f0a0a1c3a10732211c027884082830eac1e9413f84fe0a7a09bc65f0cb904a61dd8217015e0352093c3ab0b320f4a08ec60f0cbe17e208bc503108d045632a861082170c5c1ad832f142e2802084c60f0cbe16e2083c2350ae904162a585170b1208842ba404f86ee013a07aca130cb901de28b844307f61524252857280af069c0e9405189ee13fc1fd404f875216441e94031837a14d4018803d882e044a01dc37107620cd2014c3ad04d20cd2013c431085e0d5a012c54b0013148c2ba40078822115a000c03d129200244a180570012250c012895509c2000449d840d01ea009c4a08007127e057c082893100a2051c2e9864f0b8a176c02781a4800f009c4a08009128600944aa84e1000224ec01e894901ea072c0d085dd0c7e17342ea80291262059c4a984670852001a014c05100760a540a340278012250c012895509c2000449d803d129203d40ac815502b624c449f8953039600ec21481a1080a0472012c0011276041c01483fd0812100c4a8894f09a200940a7846b004e124a012c107005200f44a480091286000449d894103f20094498815f127e04240e585d30c9e01da084c03d129200244a181f9000224ec08380f5028101de1ed80f500ed009601e8025000224ec08380290806253c204895100b205ec09b8142804b041c01483d7007a25240048943000224ec07a815b02c2059c4a0893f126207e40e5803b00a204740128146820f00f44a480091286000449d80f507ba041449f81cb020e254c0ad8167128224c40fc803b00a204742e486590ba204fa083c009128600f44a48057000224ec07a8105127e0f740048943007a25240e5846712820564498803b023a172432c85d907c20682082c15502c205bc4a04029807a252400489430052070c01e89490012250c000893b01ea04144a9815b02c2059c4a0893f126207e401d8051028e174c32785cb02520452082c3df007a25240048943000224ec07a8429127e05540af8941126207e402881470ba6193c03bc5db0341015e0f68946809f0014085402983d2251c0048943000224ec01e894903da03d408585c30cae171c2e781410052250449f8159039609cc4984007823a001c0a3403d82ae2504027864f0ba600f2027c04f0b8a000449d80f503d2042a027c5db0012250c000893b01ea0f6c027893300ee06cc0d2404f800224ec2068955081e252c083810507b203d401b8331055e24bc0278056820f000449d80f5021224fc0b4817702ea25044a9893104ee174c32785c5020d042608489410002099c49d41098012250c0b889530852045c1f685c6801300240ab8941024e000449d815d02c6042449f403d82ca05bc000893b01ea058c01e41278012000449d812902ba24fa014c15503fe2502004c1c7129200a40938009128e090c43781df106d00260d38008826f14b44ab4127801207ac000893b01ea049c0d18941026e24fc1f681c4826f049c0d18941001207ac000893b01ea04dc4a7840302c208444a943ed8cae170c08340098012071e49b824912ad00264a38949048600a444081ef1282002409381a38346041a004c0290486000449d8837110204a40f78009127d050e2688411085a04dc22b403d828624c2014c001127603d401e8029128100f6000893b007a071c49f403d800224ec4a380f502be0574498894900a207bc09f85cf0cae00f4497427788ce050a083c001127603d408341c78252071c133c163021324c401d80f504ce04641eb83dd021209dc0a1426781ea171c2e486570cb2170c2e8810907b2050a0e3c001127604a407a8949038e251c13386570b86041e0f4810687930d1c1a483c8864f150c2b0414380a2050a163c51b05830de422985348053053c4a8892f081200a408581a38b86195c2e38001127605540ab893f129204a40d142b7876a1582133c5c70b9e099a0ffc001127603d40ff429587ba047213bc1b10b8507fe0ff8277027d0a0e07a810a84ef01444a98167126109ce01d811c84cf07bc0a0813f07ba001c08e419f8976067a132c2830045084623381410ba6193c2e2810883ff119c4fc41e9800224ec014892e838b173c2e38141027e0f740038118807b013c000893b005203d42e1803d02860f64085403d8b86000449d802901ea174c2d185db007a24fc0948106807b170c000893b005225240e2894f03d2250c21680ff000224ec07a89270216041c1fe8409081a103c093895112aa252c271825507f6120422b84590a560a540e6803d024907a62e18001127600a407a81f902160f6c0e181a0838b) (ReplayFast.packedGroup 6 0x223c446827f054e0ecc16182d1057e106c25784928003024c50086250caa16ec311865f0cba183c30186210cca16f41cc889506ce015c09980a903be01fc4378001060a0bec446888f08f20a8c15c83290aa20e0c29d853d0366220410981568003145c1cc837906ce1bac3768027088a112c296803d071a220405781b3042600042bd8031096206ac1fd40278a2e0c5c1bc86eb0dda14d4273850509f20cac12d829906a60d34140838d004d04ce44a832d00ae2804314862b0c8e2254182888d08f204cc262432d80ae2804314862b0c8e188c32f860f07320c5c1b380a702660cb4262825b08e611e40a2888c8b8b0ecc06245c385460ae219bc507066d1706227852e8b730ed428185430afa15822dac063018208cc07180dc866308f419845b38826143c1f784568acf159c23f85628b5b0ec4064447b87620c7c047847a8b57225c0f3805688ff11fc2184567890a14242b345a984fe0d5a181c3a706060f422d2c25d1119168e331862b0c1113de27b86628b43145c2c28106823b14cc29b84f900ed041e2a5810680c30474146405f80be018401143c3876e0f0a15ec3a705e20af20d9c3bb0365167e32a85fa8b3315fc2a1822e89e7150c11f84f28b23193c2ed455f847615ea0b6c27f05f605b2004c23d0011157611f80da8ab70c5c196453988d210c2298c5170a6514ae005861f0b4905561dd8154893708b424d44ff84fe0ff227bc62b0c2913d6332860a878b0c7c1e24029863e00a2279c57f09e312ac2bb44e38c8a190a270c34b06aa14ca26dc57d0a2e15d226ac50d07f513461538394897b152c25dc4010af5055e05d8156880312ac2ce41d18b1e092a0e7c1cf06aa074202bc40100ad129e2918422894b02ec0d382058a96081224dc54502ad108e2c1842289030e241c5820488fb0c5c276832e88f7142c19b405780ae21140f28836804b08c4012446b8176031a233c0bb019111961d583dd0b1e0d2c1e944618cbe178a224c31704ba0caa221c4b10861110613c843d8cca185c1a244318a3a14841fd442f8ac2158c234841909290c9e1da8326885b0c2c1ba83ce884f17cc2f8442586120b0a211c5430ae90ebe28583af0ac1108618883d4882f1654203440d886a11e44ea44098b02101e1d483d2807b069c0dd81b9011600f2202c0e707d910060c4878e82f702d40bd43bf86c60bb41df43ed814208e44ff43df86020b520dec343015105560de815486670e9c18383d0838f19542dd411788f227da02bc1170a2e015c41b8589020a20d4199883b0a660d1c1a5837306ee0de441f884110720e6420081c7076e0f7c1f68811015e024c06a81a113f5100616c82ed05c2210c41e82a707fb12a416843ed87be2044109821b0af205c441943df8456036c1c9857487bb08ac4ff41a1834216f2199c057106e049c420839b0b12145c08b86d10da608a419985750af220e425a8379071a112c297438d8a92151c1fd408586460212199c057106e162428b8117045215d42bc8389071a150c24e84ab096e211c421883d08f20ba41dc82a304f20b2430586650c020ae412d825d107e0dcc199416f8b8205bc12242678a9608dc2bd416d80ca0b4a02bc51700ae1e3c13385871082038c40880930afa211c1ce82950c4219942de8129106a152c11a816d0af50f6e05d83d78766032a139c31f066d015e133857d0b0e21042c2878f0a2e015c13943c584d20cca139c27307890a561db815484e7211c14a820b04e50bd61d982f5054e0afa14ac273042608ec41983d70cca16f414a809902510f5e2f58244878b210c423857b0a76152c41a820b07ae0e741db896d048a17b42f7865f0c5619743148557097a0f1202bc2670afa211c2b5856d00ae082c41a80bb0423056c103405784ce161c4208585108615b425b883d05ca1274133858710820edc2be8847073a0f14314862b0c8e17bc2c288430f1e145c08b8245098610cc29a834b042220440ed82171066015c41a43d7842e0854408883306630284108429f863e0cca133c517022e099c29942978c5618a213bc0ef07a5099e28b878f06960dcc41f83771082280431086650b7a099c13b8295847e204213bc093025209ce11a883484cf15d42a5883504222044111c0930251084607189fe809b08fc025c4ab0af10036025800d009905d611f857480ef112403b417182c2075a013c23b0af6075c01384b107f5050e25884b507f5045e08b884102e2050a08bc11707320e740ba411786ce0edc1e186230cbe197408b8211106e145c273822303d220d411a857b09ce084441b822303d220d411a86d10da602ec1038471096a090e27c850507f505b60ed8833034e07440b68200845f12ac2b942238a76152c2aa820b106908460a181c781da1e3a0a1c143108205061bb85870281050e28b84e7076e050c10981c71022084441b8217043220d4419854b004a15ec2be8585093a12dc4238843107a0e7417283c50c42188c332865f0c161974121855512d215641c08479059220ec3c78279060a20e2108c1430426162412541c78286084c28b81c7106e16242ba85790726059c06e41c7838e050c109851709ce140c2838847107e0e7450086230cbe19742aa853b0a7a15ec41a816703ff030406e41c78486050e0a18811038620dc27385030a0e211c41f839d1402188c32f865d038e))) (q (q (ReplayFast.packedGroup 6 0x4041a78431089b09641ca411d823a00040168453000203b429182250f621634025411d800200b408e82250a2e16242bc834181da12ac3d8411d8002186c01683410c3a000430a800101da04721bdc399066d047618b83bb020a145c30c87b50cee19e430f87a90f621e941cc853d015e17842df845f07821884150833705b20b843d5811d09520d1c168434181da0d020d0c1a114010d062c4851702d21ec2016c00101e211d401641b7889a06da016c02d0c320002016c001005a0d041bd84c306960d242c4822502e215e2261c001005a0d04261837a8a6714dc2ba85790a0a10ac1c6445986aa03821a0c45900021854000861b005a03b450086230c4a285426d859f038e0e643da87a909da0bb419780a70681116601680010bee185c11285230972162429b85330af210ac209818508b117de0008617098703b408284c28beb12d41c64539871a15ca261c6150c3a187c3d28a01043602bc310845f069900b6016800106f20d2c1a48539044a075c00084c30c2d14e6000837908a7114c30f402d805a11d623a80008987079c08f805688eb10cc042847488ef10cc2a18583076a158c20c84230a7215da23ac61f0a06114e0f086168867160c19342a5845215d2016c001005a1852088c5890a6100b6000802d01da1ed2007c00f02210a1e1d98394805b186c0008619005a185c131c1e7041b061402b405387660b12016c0010c3a024c500862709c6188c09b8a150c42117c1db83a1062e0a1c229861f0a3617dc299853709ce10cc195832f049e00b411285750af214ec24e8551041a11e423b8475015e098c1c280d30bea014c26182e5054917de2c48000841b04dc50a83a106560cbc2aa8551005a083423c84770bd217dc131445383be015c22985170b1214da30fc0ed0f45187607680e50efd186e1b083671149186607687ae8c2f03b43d9461581da1eb2228c451036d184633085508c1f196c2a8460b8a7a0e12304c5870a61181e2a5857a8c0709fc168448589b6167c146438188f20e0415c447f890a11fa300c2a3070917fe1c882c28bfb09e429a45fb87320d6c173825d0b9d17462e8832e8bf30ecc17a82a70be709d420d82c28be303842f7c06900da008a2f6c3b301990f7e25683de8bd715f42a185e78a2e15ca2f1c2dd0a69178610d80af0699177e21984c480a312d4258805089ef0d4416b449b8a8615fc24d430b89ee1542149c3ab01910a4618583ab06ea0f4206dc0a101b50426084832e837b0a4c148832903790e061c085508bbb148c11e857a82eb150c0ba45b1847e147e2a58574860708e42d841ab8a3e06ac18145db86de11ea2ecc5810a86126e291823b0ae90fbe05d849a813b104c50483ef0a1d01f604e807c868711dc2a8400180021e9a1a0c367086a0a4c1488343068202a419485288baf0dc423d42a985520afa2e3c45f0b8d080e05182028b2f0ddc2cb83ce8bab0e642768a010ba7285c19545d1942a188c1e1411187660442272c25d0ab60ae427286128b9f156c50a8623066d01861cf825d00c2156a2e6c0b50191031605a80c48b97026c01144ff86ce046214ec37908a613fc14e407d835201f206dc23d01b5172615182ca8b8f016406945bd866e285c1974135826a0ab20fbc1f7070916ee2a185768a5714ac1e24109821202a22d8c11f03ad0a362948341051916ae22f86210231169e1b681188b4b150c2b9453585460b22296c1a7039d13fe1a88534882b047c0e743c7882a09ba17cc51b0a6904d609a81be8003061c0004203813a008a08ec585023901de2c2807682170e6408541a5845a080a0a3c2f909fd035e1dd80d682330edc1e340fb81f6069207bc0f7023103e607c814684c7093c13142cb87720b2a197c317065d0cae18b832a81a70eec06942c987720b22166c3b9059913963228606868b19541a240798caa01e226dc6550ca50f0632f83c0894f197c30143858cca0e121f1c6650bc10a9632b82a487bb195c31e43c58c620f8a1c2c61b07090f0630e8384868b18641a242a58bfe0a9203cc5b100f1002e2d3800a877f0edc1df434d813203561dd80d486730d9c19bc3b707810cd61b883ad07890cb61dd8a02862303941ee403b863e00ea137c25504dd09d612a827486070c8c272407d864a01f2089c0fd0225049607f8124855b0c7c19c4281863e0cd2138c259055906ee12a8270829704040a541af820606ba0bdc3750605055e072817a8267150c26d4085844a129a039c51d01090006039800081b30eac07783110b160f52039c5ab0f4e00f61bb83ab0b0e09da000c5ab00021e9a018c0a104720382000c8930002222c0188057007a225402183670732280431086230c4a199432f86550c1e16ec0ab81df10de146c0998817016a038c05080d912720194039888f05c225fa099c5bd00ae010c04980a900fe04cc44080af0366084c025415780ae00f42c2889482670c5c05d81a70376032c27383b30b4a0caa01ec04306ce0edc1768439078e189432a85fb05220a4c13c825b111e0bd4446825d00632244013c3730061000602b83790002113c2c285370a36009a000c00106f21bac37685170a6614dc209844504860e34258857280030de4000889100630ec418f808f066d000602b8001102e0cc4013c1df10dd0006000857d1131000644a88930a9a000416c82e505d6) (ReplayFast.packedGroup 6 0x752243c235097a041a242c317073e0f02240c0af0c15065e1af819688ff1ae435d802288ef1b343678022880f08cc0ff4175880e0d240ba447180fe030a232c3b10176023c063444f8756113a16ac067096e0b52227c36f011e09ca214c39f0b1910961d1862a80c30d740304423873216f220fc35b0ba910761d9842480f30c7403c419f8756067a154c3b30551104611884a4881f0ddc304430d86b60e642e741ad87560c32075c0eb08c905de071817680e706b40394403877e0bb431384e309890ffe170827905910c36077830c87fb09541d88281811e0a021f0c2a302590f66105862a875f038c05a863086ff02d409240038452000a022c25504ae0fc41f5837100890dee1d980c886170c2c381430987ea0fac141849304aa09641d98309057d0d061da80c8867f0dcc14f430b8dde11e437d428387660a0a15ec0530eb10a6e12a82590579011614c829b008a115a0cbc4ed032d0a0e12a82590589089e18282be841f0e4c0634209876a096419080bb0a8a0e52100c54304b20c841da80b5072907de18081f584b2095c1fe41cb84aa095c22741b38142075a0d8c10d0371068e2c285e6833f0bfc07783d4832f0e84185832e832b0ddc2c385170a6618220c9c55306fe15620b0c37f07060552003c0070371053e0438022829b040c0808208829702bc0d9413183ea07da07bc42901ed04be1ad837a824b089c092412d84f20b84165412581d218c208dc411083214ba07dc363023101ee1ff819e808f0cf419f853f015e0e12002c369086a1212001c58301f6000c002847709e20fd41f5817f092900462a18583075d000e2a18583000a11dc21183eb0aee123c001834f0249000e247800508ee108c010851d010a000c1a781ae8007001423b80030b06080437489b3138207bc4e340058b06150c2bb800509560042002c193084614842c18133031e065432480048023061437c81330dfa000c21185210b06192402b84370259001600181010206080407e801700222644002811a802f05fc02b4011802203fc0818017008e01ea096c101020608044df89c3136207bc08dc17f0dcd03e620d841f029901ee03d8131025a24f203dc9a302562512017c1bf000f01ec0d74005932607bc4c640038b06150c2bb800502b6001c0cd85430b0615dc001811b08d2056c10084cb0846148428e812f092a142420e81b8800f0584107899d03da266a002c5830a86000c0cd84230aee021401780050ac605342408509024a12c40e5864d0e0a1c1c2184005884614842c185430aee04cc0028185000d00162c185430aee11a401781cb0006066c21185210a3a021407c8197000a056c10084950c9a1c14383848881f3108c00185830a8615dc01781cb033604cc042815b040203e4325886c81f3072c32688490e0a1c1c45c847f086e22da017c02f01f2046a003c4c7000d03e62c185430aee1534120815b02960d0420e841b01f226e20a5c4230b06150c2bb84690336080400185210a3a04cc2658495025e192c0c28006825f1b9c3748488824b0404238864f0295046e2c180fb8a86068a017c003030a04bc02b4005821e14240dc40038b06150c1da8563029e0214211851d0a42160c2a183b50ac6063c07d8133090e001c2b081510916123c285857708d2190c08d854d0482000c00289a1133a266c4c3802f133d00160cd82010ac600144dd81cb024a07b44c7812d0daa1b5c5034005833608044dc864b07b1000e0cd8201010a108c28e85210b06150c1da8563031e03ec0998487000e15840a8848b091e142c2bb84690c86046c2a68241000a0f8400180f981f22652001c54d036207cc0018645024906c61f089cc800b06c4002420f83e607e44d241b19352262c001c403000500164d589a7000a262207cc9cb13ba0016207800383e6083c00285e90bca28740d88283000603e21f0c1f907b3072c092c7050e0e281a07dc0ff024a0064503400587c20f640f9820f0bd228742c88283000a03ea017c1ed041e100c01785e9143a0a0a327c01f086116f61ad85bc8c9b07e40f689b68c97192c0fc81ed1369192e4e581f3137119261a0845689e3160c2a184f08c8b265c0e5898a8c8700440098430874b0e941b783d28b9b03942e6463f8aee15e4290838c8c7b0e6c19b446f8456017a037c39b05d60cda035c06f00d6008a14fc3b1053d0aee05d80ca81bf10c41fd84b50ae5027e15d862281370e241c5820680530dc4014405f8136017c04d80df01ba027c23740cd886215e2061c0c3071603322aac53d0aa9110e05a80c2869b15d42218576834306841a6417382e603822e8c3990ba1026e04d89fe891311a4244463b85ba18e615182cc8c6f121c2b14633871e15da2e5c09f0b9518c603180dc8c5f0e9c317444187721102317c30707a918ae23c853d0aad18a601f829a8c3f09744bc4271816e09c41ca461b845215e230cc8cb0546233230bc39f065d18561cc832e8577129c15d434188260d022fbc2ef057d163612e855a89cb0bf41ea4277875609da10ec21d141d09b61ba83d2840b02ec102408d84da023401d445388a60a62227c379089e0a62261c35d09c911d6205852a868310440a6411d80e20b5a016c00101e200b4000811d0452150c2c183410aed114e019811a869f10cc1da85830a86158c20c80bb0442282c103842308d2)) (q (ReplayFast.packedGroup 6 0x25c41e3897a822b0acc3f040058556001408a87c707560d0404980af07461f643ee831709da002c23c85bf0a5e034c15082a300b228343eb41158f8e0db41d5853d07461f64158831709da183408a82ad0cc20a8c2a887d708f21f742c584a905fa13941e483ce85630e8c3ec87d309da1122002c2ab074606b406c82b111b6235c46e84ed04ba0ba400286050cc20e02158c1e701b203bc0d682af0002030c0dd807f05620d7a155c2b30f8e113c140850d09fa078415984e7011e14f412d825506de0c7c1d183ab0f72148c15a808d06821f7423c85510b460aaa15ac68704b609541d183ab0fa6032c1c982b50fba11e426580050c210ad60e2858b0ae50aae1d583410d0e1ee43ee82ab0fae0a8c16f82b8856703bc10842b18746092430683170a7a0ab40cb82a305660ad4158847911fe0bfc4ae435f8322216a155c523075616a413f82f70146080c1e78a1905560e542b582d08683162c216433d8a4608ec2bc426d876a09b2148c5650356281a137c1e504dd09ce1c4851c84df001c0f3885d030e1f6a136c57f0ace1662123c50909f6050a110c4bb0ae9084604780c28333131c000418f8a8615fc31b4151854613d41c2833d0a6904e61f583f108ad00361f583f108a9002e1dd80af0a7a1562003c007001604e40018189001a0eac078858f04da12e4292818507ca1e8421b8980801b03c41578151082e16541ba80f9030a062400681990ffe1fac0c7879c83330eac1ea84d7016d05460c28199101a0eac078859b05220f5400684dd0f4205443f741998332079c435418f84ba010c4a641518876010c4ac40f981f209ba05cc0b9068104e600180070312202206dc10d037d00be01781b880fb0ec4065400b874a023c1d88007055e002c2a988088017142c139400780fa036c09c818f01e20eac003858f044216341e94007875603c4276800b08f212e42928185000e06242c7826d07ca10c43cc4007801612e4157854d07d203c4273858f049605441128006831f036c09c84ed0422036c2768139031e229206dc139048e036c2c780f11309036e0c283ab01e2002c23c84b90a9a0abc29280db0b66163c136824b13e6089421a843703c22132124c35f08f9091e09c807d0016092403f8479048e14f426a84110961092612481390482063c0164249801611e4124898300fa01fc0058139030a11e4123853d09aa12e42a682af098e0f9a152c0bb0a96081a124c22900fa002c23c8185027206d403f820509aa14f4123c1970423079c4334139811e01f2005c2410016031e078813881070d2c1a481d50912020a03ec07d01e20eac06383930b1e0a9209cc58f006901f61088241001611e403e84810a9a0abc12481bf02a227dc276852713e6079c09c886682a305441f3421180fa120406180ed0482002c124824709e202ec505854b042113c629282af0a9a036c273853288db048c0eb40db87d2036a218c43713e501f603e83a581e2163c1d2407d84920904005855307620c7c24082af04e6139c28680c309e214cc05d824700fa152c102851f08da0e540818259086114ce23c89db074614cc3e689df03de26f40bf83f302b6150629185788a67084c11285330a7a154432d845f029514ce0f088b48a5f14f4156860e89e315340bf83e68493092406144d583ce21521f9c1e110f10fa61f483f3092112c60f081e7109d120612084b9001603c41d580c70726090425c800b075603c42cd82a587a60d2415242ad87761202135c2dd0c79002e0c5800a81b7106428740b78a86158a041c121004502061d882ac80fb08845054047816e01f201dc229009500d6114824a8017002c01a803b03c222fa01dc00b016a036c005803501c61f7201ac03502ae13c201ac157006a00ec0ab80e5016a031c047853280770ec42994035806a0ed42e6403582ae00d40f088d4806b0d941cd80e50786188c50a847108f9002e2978907104a00ec48581e1117e122c31084f508be188c2a18523082223740a582130af6127425b88ff0546002c1ff89030bae23ca005c5430a46117c20888dd0296084c2bd84b5076a0d9439f873b0016139c0d58565140e0002005ca150736185c19580810106098427a845f01260e6c1db87390e7a150c291841111ba02bc0a580d3042615ec24e84b711fe0a8c16e805b00ba14d42428047001609ec2a08034826b01fc15d403b8a5e209448385250a9a1674245862108be078445f873f0e760abc2918411007623742bb814b1206084c1d8808f0af215d409a84b1096a151c26a403b8916188422f81e1117e1cfc39d8523082223742bb814b1206084c047803b0af215d413585f48b1b0d2428f4559826e28541d1835f09da0cac2ac84848b070b9c12e85d3066d15de1d1836507860c5c20f84ed0aed14be0c4817f0f6109ce29782728aef188c09b862107760e8c057853d070a156615985508aa703b40614545876214fe04782ba8a670784467452f86e204d2296c2e70fd5148650c83408a3b0e4c06544f183c22342245c39b052906ee25e81ba827f0dd417b813e890725941e689c881bf0eac2c085430ac60adc241848b09f6037a116c22d0a590a061d5836f0501132e17487d28277177c09d44c7846a152c262c0bb141d12f604580c2894b02e4064427184ae0c841ab401b80360c94138420f8712083a244c10301fe) (ReplayFast.packedGroup 6 0xccc17f8618892f12540f288be892b06243e0448d815e0552162c3b3052a0b12019c517006611120e7c10301fe073a103c0c10a9608dc103447d85c6001a03bc07709bd0d4e11f80710af60e3c1c982d706a60382236c20b110d11660f2877687f7079437f43bf8f06001c3ea40d981c605dc06c438585d60ce21bec3fb0cc50aae0b887d902fe1eb20b8c46d02e21a7c34e87ad076a0a420b8c4590ffe12343fe8803073a0aac3e5846d0a7a082c291823b070a0df43c380a10476148c0b883be86fb188422f80af042e04a4048837c877f08ec29180a1060e057c0eb438586720efc1c282eb0fce12dc0a687f088b31164255847c891b11b434f869d03ca0654400448185fa165a083c5170b0e041a1e9c3ab01ce0f4a23ec58503e608ec236407780ee151c0d1446d83b61ef20cac23b032911a611d813288b3079440044578142115a1e3c23908d10e46050811e82eb039c0ba41f988b215ea0f9c5170af107b60f9896503da07e44af41f383da07cc4b043078142117413fc39301c1091e1238220806f0c1c13f837b01860e4401b82be84ff0f1c13f4469814201c41f1c0b501c1027e15182dd08f2027c19c4173846e030428f8a0b06aa05ca1e7c0b506d10df631083e303f6066c0e9433b86ee0eac1e742218a86088214bc6410c8e13d414b833902320df419d82c888cf0ee41cd860088bb148c2bd445781ce27fa229c54b0ae511161bb858707a5035e057821701ad0cae1d9832a871b112c222838c889f0e7419c44438b56052a0bac58102e910a61ad861485ab0d6c16a436b86ba10a20dec36b03790f66071844282130d8408442a987460f6201dc5170b1200ea134c4f70af10456134808d00520dc4154807f0112045431480a8889b08d409944498a2e106a1c2c33914020e12218c517096e106a216c36306b62432210c49d083708d430344178a3214da146c0cf077a0a3412080f303c6131c0c3c18700ad0fee14b8340851b131c146802c87d3145424f852a878b13ac27783c487cb0d9c1a042918a86018412384b505210f7e04580ca813b0bec04e407d811e01f21eac4110fa10e1617287f882a7123c0a9436986421132153c3690fa505161628145054e0c4a1b4c2ed0fb90cae247856485c70cac0c082e28657005c15b42ef8a7a0e741a080f50aad0b8e06783bd002e03ca16ac39906550ade0f28000851b0ecc29f42038406075a107c1e70f4106b624e84c0802f079c0c28016808f021c023414d854e0bbc301412b929e266409589ac800b061c00240b981760532002c20f000a12f410883b50972079405c83bd035a001c13f88ed0b020f9205cc1e5051a079405c81e710b902e62918411000a12f410881e503ce216c36e86db10a6280405c80d90406188422f814b042611b213fc1ad04fd083e0f2820f051b079c0f0884a841f079410781e710bd09fe183837b07220f22124c2ed023108862c082b6841f126c00240fb84f203ec31084f50bc506361d48593084105ee2c0862e81b312f4290409d84fe0b5203ac06707bd00ce1c48574800b0794019818d12120014199834b03c2079c461811f10c5001601981e5031a242400288fc8067083c0f2822104920364107830703ca01d41af84ed0066237203ac4ed07420db404980af0bda01fc084847d007e18342e3807480670ccc1b7830702f60e9c29288d7086a0f5404e803305c6022c2fc88d884930ccc1b7834b03c2079c45e811f10b508860f2820f03ce0924002885881b30364107418d83ca0fa41468525077a06342ce822106d2148c109857507260dea110c3e903ca0884146c1e1118508861f481e511fa088420888de8443122c310845f07360ef40f28525077617840a580af1186084c29182210a7606342ce89290af20e1425b828c87d30ef410743e58a4a0f944c084350876217a1f3c21b02a90a561c880c884eb0d2c08f420f8312083a0aac39d02a9083e0f381e5041e2174124c1910001083e1ce82950c46285410881e703ca083c2388248841f061c42d403386660d241838497035a0eac2e2820f01b20e4415f82c30836124c13a8469006615ec0b18074829313b40a443d5818612f4064808f07220b0c15f848d04e90f262f982be878f0c1c24b43a5833607ea1cfc3a109da07a20b7c5230476088204ec97d013a25ea06ac16f01a90b6e16d85fc823f047c291823b03ad09261d082488703016c2954375874207a21b4c23b12dd0d7e05d837a86830e741e1431f896e018215ac21704df08ec4b2414985d209ba04dc14901350ace16e85c8856312a411842ab898e1eb2146c2a3120109be1cf825d033310d40cc426d8a8609b2118c5230462181a0ccc3690331099612e89d0845b142427d83fa800f001c002826e836b0dd417b83ce83330cac3098a1508ba1944146413f898e21ea002c1e50009045612b8264800b066400240f9823e08b2041c3ab01de119a002c1e50009006e17b827f06ea114c09f4005800a006c0f082aa80370eac2c085430ac214242b185db03c2079c15781ad01de03640cf827701f20d242b984690036125408a84bd094a06d41af861f0e5e22ec0418856855717643dc400583ca001208ac0ef01850186291855e8097148c11d804a800b001408a87e1120a0abc0d680ef01b223d4485825d05d210d415582ff120209e423880608557)))) (q (q (ReplayFast.packedGroup 6 0x129c15c81370c42117c334824d065a1c1c030853b012606842a880d306360c74205805d0701034627a8517077208a42c483690aea277c31c853b01a205421aec09b00760c3c28b817b089a106c24e835d009711e416e804a86bb131c02f430f82f6013439482dd0a2e106c24e80fb0e9e0de4208835c852f013435e8449052e05ec362849d0a2e0b7407d86c305b70de41ae42978d9605ec36282dd009a1af4118849d089a0fec025c297098100ee026809b095600ec204871d00960c3a135c7210e3e0d8c16d84f504d5102628b858508a50fee36284790d9d0f8e26386ee875f013434184c70cf10dd610486b48613026c143830906df0134341430983120c221b4c49d05bd0c26143804d0e3a0a1c02681e30db216e40c88308861f076c38343078a2e16142d842878a96096419080bb050d026e026872b098e1bfa02dc54b051e08dc04d404d80b60624026405b80b60132170c2e1086a10ec37042e18e9e10dc36f429f8ed613b43bc427f89da1d4a138c1e108fd089e17286a883e30dc414f41718d92001c3ac404d82e201340f8818107f507c602681e50d5d072e05083e28103023c04041af86e20ff20b8c04d0e8205c40f0870882e31a2c026874106621afc00286bf05c603bc39b4141847a0c1a098c36f07f903c611e8009014209fa029c35b0b050136026805300b705fc33c405383120136029868b009a16e418481810d1501362dc81cb00a61cdc398839b02f60a8c02d872f05c20ee43a1853d009a1afc05783390c461214098404d80b6145c02680530e861cc40bd872f0e7e03c4098c0270e69016e28b805303961cdc1b3866b03d605ec1dc8255049a0fd41fb802107d60de40b882710e7e0244172830f0e8614f41ce83370c42188c09b82270e621244151842508f2154402d80270d7e1cd40a08317090a06bc09881f1047e271202dc47908be0e7429e82e5077202bc069805b00ba119c0a8809f06360c74496849f094200ac23a422784aa09641d98226861f145c099820104760d72135c62104d50b7e28b85890c350af617287ea82cb05942ba41cb80a6049c01e868a83430b742338621089d05c618781ca80a705ec1dc825504b2068429e820b00a6085c11180af0b7e055409b8171004e1da418b83a10782155c1518473057905c61bb858704ee103c2738375004e05c2029c2df0342014c364858706ee09dc3394053841614f412a825906ce0e741a08623026e07a42ab84e708e60da427085850d960aa402986c486d3145c1b4811f03c61ada1b4c0130042007c00c80a5031a0da40ed847e86d3085c057815503b61c520d0c2df0a2e008400c8369014a0d740c68373075e08542dc86cf0eea1dbc05781a0875f16e438d436988d20b7c36780930252117c31080270ede28043ba83770b0e09dc35a42df83b60b7a178c51700990b7e0f1823f075e19f42418674809b1614026428186ee161c1e9417b85e20da43b2858706ee145c16f8723031a02440bd873304aa0f4c36381290b7216fc3b3813705021d8429883a989ce0dd21b4c17b03ca1cca1a4c54b075602ec1b442f182f61ccc17881e50ec90bc63b182f10e4605ec399841103b61c42178c17b0e660bc436381db0e220cc434d42f182f61ccc057821702aa16e43b342df804a16c41ae428f81820da213cc36505e106361bb827082f705fc37841418a36028413840f186c211e41d182a305be09e412e84c3057218142cf80a7051d013e02780f1009e050402f80ef02f61e8c0ee800082f716e43d9404f80be013c0bd818d075216042a18409069210bc2d2404f80be05043d1804f03a307843d941418bb2017e07c88af00be21fc11d81411162115c40f81d10f6a0866077800483a303c40e840f98432000407c821b83c6015a07cc05f10fe03e4458849504320b8c00287b481f303e444482190002017c43f8483103e088c22f80270c42280445440f980be03e443f421983121ed202fc05f103e12d445781e11162086401388a9034202bc258421983c222c402f881f043608644448105000112d60a081e1116112c644481050937076c000446f897a11ba02fc7b501c61c0c38084bd00bd125e11f83ae809716140254495903e0fb407187b48283050407787b48907028428d8302880f08f42a0430587420c121aec01900420294138430586ba0cba161c30505850f462a18394874f120c4e640bd8bde02f2193c0690b95031603f83ab01ce03120c7c5cb06ad03a61da818e80c703a403142f189da1742088c3730a0e0442134c63304d10afe1d382f1057d091e28b82c080a301442f5413f8f82091c1a4813f11aa0c9c41183d111a203bc20443d1848e145c469849506670b8c0024327827e235438b871901b1017e11f805e848f091c411813f11aa1c5c38c80d90f81091e1e8824711a20ccc469813f11aa140c1934333892a0cca1e8c24711a2125409f88d50afa234c199c2e3000a1f02123c13f11aa1c5c38c85430b02091c2b9406380c6101a09fc333027e22da199c7c10666125445f80e301de208c46883bb815e085c0aa43338f820ccc41183bb04260eba1ddc49711a6009c46783a1092a22fc105833310460d841dd88d1078618b42138244877702d41494333892e234c3e08027119e0e8418b8495117e14f41dd80af042e088c0aa85bf11a20f041d5837707a2) (q (ReplayFast.packedGroup 6 0xb0c45582d904b6066444d415f8dea1bdc072846f0f5d04f609e815f00bd04f60f88411110a088c2df8461042e02bc29e820b03c607ec0fe8057027a05ac11d81ec83e3076c43c41b78b0a114420481b703e1089e013800481ab082c06a4173848208a4075416b8f5e05ac02f80e3103603b40008411110a02bc10b82230a7a082c11385be82d703b4000815f83ca16e445640eb8002009c2c4817281bb000c02f403781ce0842002c005114a037400080eb103200dc15540dd800a22940b58005114a0eac22281e5114d0016002815f1031001600280dd0001001600281db10ed00162088883042e00144538469091a017a002c00501bb0624155403781da2294093803701ba229a01bc3ab006d0a161c3829483ab095417a8016808b0bec02241d383aa1fa40e9880482f714640bd41cf85b20452091c1cf0245080e01382aa8247048c101427f80fe023c13c82aa813f11e404f806e84fb111c20b427b86c20cba033c01700ce050e1f58142837f13bc1a1418b8a0a06fa058c49d031501e60588078843f078c10f405d87f2017205ec489017909c617387d2833b022c2e24079833a01e2118ca01055506de28281b68367145c0d984f900e506f61ce827083570de417c823b039e112c1c681aa8087010c1768439037907161188261002d06ae0e284f9035509c61be855484d716142284269862e0e841e041cb847a072a130c4b70679092e2df81370752103a124c1df0f7108ce1e980e7016a0d2c2ae423184760332115c0a10605089e230823b074a105210fc1e703be230206ec00701b908761df87de843313b406e420783ca221a06ac09301a90816264815083ff0bac3ea411b868e0d4408d40cb8196030a029c2d100a60a1429c40cb819602d407941658a2e05942f341f7871617fa0abc3b309a1050e1fb82590286055a0f8c4f90255075e1bb82768247048c0eb415784ae055a0ebc047004507560ea82eb0a5907563fa82ed0fc5053e25e814e83a70ba43f9411f816a00aa08ec1db0f85035605780d48183047c3d1405b8182016a03bc58500ed017612b811c802b161c02e400f802a003a03bc15100ed018e1b680628243078c409411d87d60fdc08e40cd819a0d3206ac21701a9028e051812103a9071611d8061039e050a039c0730367050c20d41af8952068a0d4c179035d062e23c818a823b04ac12c811d002d02f611c81d303ae06a409180bc835f148c11e81b2828712dc00b81428343140c207418b85d613020c2c061080e150c2ce417b885614da0b9c02d0495055e16b801681bb0374417815711ee05fc44e40dd82e6039425e87570eaa08ac05a80e501ba0c9c188417391ee055c417815f892e0aaa0abc1731242057c48e81570b72247a0b9c17311d2131c44e417382be0eec48e416b81de0aaa0afc16b02be247a0b5c03d0555057e120821905550576120821882af0904002c2e3000a0aaa092c2590249054612b825905a2005a092c257024a005a095c4ad002e0712092c30105a5044e28d81d681f70e3c2b782d681f307940ed887c81ef0de428b85850b8103d605082390be10346068884b03c22182068c1db03ca2142066c5470a92050c06640ad815e0f9a04fc0f50aa1026e11d89cc80bb145c1bb840f082614da02dc2330be1014e1a8857105a101361cd8052801f007c00740338b0e00ca025c1f7002d007614d8016801f0074007403b86c60922015c23f096e01c413483530ad207e200bc017005500e627682aa805700ac15b84c7009a00ec00b803900561c9c10c86828077005c01c802b06660dba00bc017005500e6015804d0076016c025804d007200ec075872680770d2401d8039809600e4026805d06fe1a0a031c513012a10f202ec0e5043e07fc031815d00ba00640098049077a00ac292817b07e20fac0c2818b02be05fc22d809b05c20c4c11381130255026e0f086d680bb017406081250136139c12a81f100ba026c01582ab09da0dd204dc1af02ae00ac04d81e10e25026e02e80e50056055c06083650ba201fc23581e107120874372405d809a00ac0f081570e0d00e6025802b009a00e402dc1e50e39015613f87488073152c14783b1050e0804015852500aa0ef40bd825504ae017416e803906960d542d882670b3a127426784cd01f60a640f0870c807305ec01582010a960a3c1cb83650786188427a8055046e0ef402e82dd05460fdc29283eb0a1e189426d80c107ea038402c820700b6121c0b9816b093214442ce84b907c218ec165827b04fa03e43798365083e13b40f382610a5210fc31a803907ba03dc2518463135d01760f0870e80ab08042a583bd005614940b7404b809600ac02686bd0026008400f8019004a09c2025c04d0d7a00ac02580130042007c00c823104e1012e015804d0d7a004c010801f003215b40f08205034e11fa015c02b01360134025858706ee09dc341404b8056041c04d402b80560134393823500560134393854b098a1bda01dc4c70ded00ae1d78497061200ac02683e30e4100ae04d830900760a5c026817b061e0d7428b802b0e5a17ac099849d04760b6c135402b87ea0fac2a6849108f219a416e839b054609541268339013e188431184a7026e0ae401580d10e3a012c24e849f094201741c180ad0aa2015427385af067e0f14392405d85ba0a8c1cd83390c46) (ReplayFast.packedGroup 6 0x974174806713c1019602e801104aa0194105807508f210344e7825d0ed901d61fb801107d6000c28782550ed60274132406580221ca439581490e4900ee1f58005002e006c02e83f70022000c287875f00761d743ad8745086a275c10583490e4100e600880390d5d0176001805d00ae1d0a02ec05d006a015c3984035806a001202ec01f00c2015c02e4061800a005c12c82f7141a059c0a8405d80221d0439a872f02921cfa00fc061000b000c008801704b2015c0328005003e1d0c3a087350e6213b4026872f028e000c02b801f0e8600443a0873509da001439883f707d6143c1fa84910b3a045c39f401f803e079400b825700ea027a00fc011003e116201dc01104321d7200fc001003e00141f5800307ea12441fb80110a1e05f40c081390cea1abc34b82ab086e11e427689f0804305f4000401f80ca000c00880570ede007c2ce86b50302026200fc003000a1d7c336876f00221dec032801704aa093400982590042007c00c805d028e12b423b875302a211f4026825d09d225e44bb84d309b225d403d8972800b00141418473002e0954009825905ea0ecc01d83c905b202ac04f83f700220fac001850f07e2115402b859d13ea01940588365066e188c50a8137017e1cfc3bc876b0e9e0e7c18281350e5102fe21a86908157000c03280b1013a027c055840300a902c60018399073a1dba04fc0110d5d019600187690eea1a940088773002e09640ea809f0eb201940b681250e9605243b840ab800610d402a409d8006004414f877681331de41fa83eb0926005c12a81d506161d7c4f382eb04ba27bc17d875280cf25cc1e689e480c3005c17e81f4808702d4073829280070fe40338543064209641da839501560804104809d000600040308043013d0186339801707f212dc0a1815100c2016416c80b10c42117c06980bf01321c2205fc0d7065a1c1a058c0110b4e04bc3b640a581d2000204fc01102e21dca04ec01707f2160425b814302c616ea02fc1810001004600883f900cd004602f8011002e0274352405f80be004402b801707ee0fe41f58585035e04ac2a581f304261a2c34181db091a19f42038672813b0eac2404043891e0a0a008c0170042006400883ab0a2e11142c3818d01ce098405240118d4a004401d86970406015c3458a010c4604dc35480430d060aa402fc5b90d69010e21880168077005c12a8259076617da008c0570d161a9435480110002004c190825700320124348803b05da1894313859f038e138c02f83b3050611cc01382ab019601fc21181db09ce010c33e86750a3604341ab81b9039a04ea02fc6a50d521a4401d8623142a004c00c80490d2e0c5410182ed04aa0dac12e80a712950046000837306f21aa435282ab0d2200ec312859f038e017c34b8011009a01fc273804301b619d202fc3790d221aa402b86a5007618940e3859f05da0dcc15580010766032c03f8423008605f433a405782fe0002027c4c7000100d600b825504b20afa008c69705561a942fd8690800b005c17981f4800300042088010800300440028001044a00d40c480eb0f6500d600282630001001604e80350022013c10d800500be123402b400584360274008800500af015c291822b0efd0016008804f012604a422f86211402001413a847a806b00d410b809d80ae1e9201ac03500af078c0c340358efe004410d80a103820302016c2cd076a0a841e84011802200040ed87a3002200b401a886d00ae125c40a40578002013c199821710fa12342dc805e806b00b4008804f0b6a2054199887d044e00b4008804f1402189c271803500ae21cc0278213013a2054199887d0a2e16e42d0841b00be02c409f409d81c6056202bc04f06be038c1468814806b013c500862709c618b42138623142a0e6401686e3002200041b380350ab6042c12d809d10ea0adc43e85170b72017c12281e30a9e015c0db813f05ca1084260409d809e0bd443985fb013a21c201ac04f005a1b8c008800100fe0f6440a833310fa078c02b809b036500b624d801184c600b400880c7102a070c43e4011813e00b405f8035000a013c0138887015a004402f4035809e2804310845f0bc2221c2c48034817f00b404f804f10fa21b42c4896b02220014500862108be052c0f782df02b6258a016c09f01da039405f861d0f46090401680ed009e1ecc3d280ad00be140421940bf809e0b8c3bf409f8482027c2a2802c813f0d3c02f809f017e031e0ef820c817f041443e409f809e030c03f827908ca001204dc10f0315020e1ad8399013d013e02780c7056d013e05f804f01de020c2c387b2809f02fc06380010106161c04d804f01f2079440e8411040e11b415a409b81ce0fb407c4083817e08cc06380010106026c0f2881c8137020c05f81d70efd020e0638001017e013c04d8083041625ac0ed80ef0f45020e04d80dd010621b40f08886810702fc04d808303a21e8a06ec0bf020e075c3d2409b818e000405f802501361e940eb82068137031c00080bf009e082c10b809a818f031c05fc7af017e000409e8497103502fe0b987af115a02fc40d813d01ba000205fc15f0f5e05dc07186f50dee053c05f80a107e5057e1ec87ae81bb057c40d8007113e03b41af88850186023c00280dd018601fc142837b076614f41d084ed032e11cc20e81f7058a))) (q (q (ReplayFast.packedGroup 6 0x794488805711de085c05785b902aa244a033c25d12cd018e24b879080a303f40808066807712bc259803a809b0eac042403d8fb6018c026803d0fbd01363ea8687004e0aac028804d0fa603dc27c850504e604ac0d1404d8f7201340ef84e704d61e52031c54d00e6030c03180890fbd01ce079854d016a0f5c04482f10fbd018e2c2851706f60e4c11740518b0a145c03f85fb02d21f4a000c7db007a1f7c01382ab06b60d0431384e30c4a071c3118137142a0c5c28b839d076e1ee404a800100fe10a42ad80a909ce092412d803f0f2a0a7413587d30182004c3ee828905160d140e480510aae12fc0b0849d0f06099c17787c680a30ecc239814480031f6c01e87df004e0aac1ad83410c4604dc34380010f8e01440c980910fba0c1c0db806280a31f7c00087c70a2e1a1c2738051013601ca048c47907b61f52000c02705560d6c0de84e700020142046c3b1019501f601e8037076a1a1c01a403781121f7403e80370faa0ecc06540898fc209fc3ed407d8a4a1674012803d83c21ee201bc7e1074611e429287c70a7a00dc01e80e7016a1f6c04b8623026e1544276807d055500de3f083a308f21f1c29e836d006e1f6c0378623026e15442768211055500de3f08479055e14943e383bd043a00dc29e80c5032d02162c080b680c703cc4b58585018d00f63c1847d0fbd006e11a82a4801b049c2c3840f001a018c00d858706ee00f413e817b067a01440f181db0f21018e2a4816480a309243ca400d8502161c1bb8277024e068434386b1004e00342c3837704ee0aac337867f0496088a019c0550066018c2c380850416273410b866f00a10216358805080c70154019858706760b6403181db0f89018e2c3820b0192273410b87808067039c019405583ca078c010879e8093026402a4029804e08c200ac01500ae1a2200ac0150d66012433d866703ba00743564015809219ec00a802906ce0edc18c8251068202b4310868100c61ab408281db0d11012604286890052005433384110d02088c10b80b108be123402486b300460222042c01500520d9c18c8253010a1acc1ce83410c420ab406840898d1e0bb435340498052024c00a83670cce16dc310848b1402046434a81cf055500a606986b300ae1a2406686990ce20054128825307ca188427a80290d4e0b9416482cb093a01640a081db0cf500a602b868901a61acc00a83e50c4a071c3118137142a188427a8367073a033434c86710cce093c128825301ae016415982cb025a1a5416c868f01b2139c16a81e905561a0408a8029011a0244044804881b3005412780f7066a1ab420f82aa81af015c344867103b6072c33d40d38a86033434c8671002a02d4128825301a61a9c17283670232188427a82cb0592016424e823f03f1034e2798670819b047c338401580ae1a2406686ad0d46199c2c381db002a071433d40d188221a02066c05703ca1a2200cc3b3003101de16e85c2803b0ed42a1857d003a1582029c1af071e1614254807705a2046c02940c9842a033204bc39b070901e61d081be80bb025c03c401980320322029c05300b901560508054819f10443e740cd84160e9a01bc0370555031e10f80d0802f022c043801681830aac3e9825d0fa902fe13887da80e302f40388012817b1f6c17587dc80e301c405c814d03fe23ea05cc0b90fb901c603888f9029a02e63ed82e50fad02c61b38442815705e42ee409f80ae0cca000c0db000100d601a8000803f007c000409d8362000204cc3cb00010206086800080f7060c000407586560002038c057120e01c40f2892280e316e4492890703c6076c434813f00e210444758907042e01ea038c071120e076c09f841111d6082c0f1886900ea01ee1c8883080eb033c079826e80e3241c0f1886900d70644000406782a60002001c00302450196001806a80c3000c0d540538006014a02ec0030c7d016e001818e80ab000c05e405180060652025c00301e90126001805a808b000c066403b800608b201cc00301b100d600182908047000c136401f8006037a00ec00300a1006e00182428033000c50c40178006008a009c2a70fb5004629180ff020608f405081d8801b152c05c4005898a0002001c0050006015c00d868a8007012c00e8057001a004400b83f507e20fac24880130006115400d872f0e861cc439f82e9086a11e44f5801913e5006e0f2800c80330bfc2ce40038006004402280168027000c098801d00ae000c008859d07fa000c008825500260fc41f5801906e201240e98455062a27b44f1801b12ad007602b8003002e095409882f5003a03cc0388003075a095400b82f500ae04c400e80f3079e02d41fe834b04ae03ec070401d8422000a006c011000a1dec001825507fa0ec409883590ee60e74047808109ce015c3a083410c4604dc0f482bb0e55001600182550a160202001c01d002e0014006819f000600e435a401d802e0014006819f002600641d581b500920fac1f8801f002211541fb80030a1e09544fa895b13d2006e1458690801b001400b800d00360bf4102401b801a0fac00183f5006a1242006c011003e006c030800c803701740018011003e001400e83f707d6143c00b801b007601943a787510ea611e402a834913b2082c38f4065800a007400f8003002200ec12a834900ca1dec3b78779086a) (ReplayFast.packedGroup 6 0x4e0078011000600140098015841610443e640138026139c0058001001e00443c48093004e0aac00283a1000624d4053827b0c1a104422f81290f99004e00780110016009c15580050742139c0008789012600fc238810880230034005400f8006002c013841105562804310845f001e088c01081e30f25003e001800103c600843be400b80120794001c0030012079c01080588007145c00180850836056c00d4003801a0004048800b000201cc002800d00f6145c1d984a5015a12340468213097a000a005c00100e6025c002807500160b64007808f001a01ec05c82dd00a6012a007c075000e0ef416e80b9017a012c01e82b1028e12a4042838f08ba084c246400b80ea0004039800f0012001c0048365000a18f431183bd006e00f4000807305c61044042800b055616b41c9809e801f003c000800d0122030a007c00f011a01fc006807b004e0aac1868423017e139c030400f801a01ec01382ab025e188422f800100e617840094001800a00440e08017008600f401b808f0002005405c800e802b02d41eb400f800a005c00881c1008600f403d8037011e009c155812f0c46129c0078013809e0212007c005002e00440e08043007a013403a8479006e023c03d8001001e009c155839d016a14f4041832900ee00ac025400f808601ec1b38027055600f4026839d016a003c1eb807500de188c50a827b09ce0262007c517012e010c01e801500e202e405b8013018200a400782cf06f20c9402d4015804e0aac021807b0a2e0e7405a812f0076188c50a827b09ce0f5c05f805705820162000c097008601ec0e080270556145c01e804d073a000403f808b010e00a409786230c4e2854271827b0a9e00540428237035a181a00ac1c1004e0aac03f8097008601ec1ce803d0116021c014812f0c46285413d84e709d618940e381370c4213d401d831706ce025402683b7013602d400a81eb0a7a017403c805700b2091c040801d017e00bc12f83b30646151c1ca8157054202a40258269008211041ff80b307d100a605c80b700ca030200bc1db0023004404681e30042018a008c3ed01ce012411c80b50062004403680690142005c089817904e61772012c01d05561fcc0dd8066800b00143e281db00d50016012806b0f1a001410b83d4800b0094002806b0f1a202420887d10296117c310802900a900160068004804b00940048391041d00960e5823d01421ac40238113071202aa002c6b1006600b40358005004a1f42002c54b000900ce02a8009047607840464009818a08ec02787cf00121aac0478025805a00ca004c08f023a033c004878b004a202c403808f0446117c31083e500690026012880b001200d6052880e8013032c3e1854d0d5600241c48046804b023c08e80250f1600e41da86ab006900e625c8045018a03c40d480b0804b12e4403808f01961f0c01c8045101e009406340398192023c355808905ca0bac17687fb0fee00e400e40cb83b6023a064c3ef0f9d031e1dd87ce818b047404740b9817201d2060c0b71422004a02bc057049101f602b807c807b015c01e400180ae000201bc057006d02fe02b80c0817b015c05f40b980ae02f205bc057017101c602b80708027015c00940b180ae061204fc05702dd026e02b8684812f015c343409180ae03ca047c0570fbd023602b87b8810b015c3e3407b80ae1f6a03ac0570fa901ce02b878280d7015c3f0405980ae1e52026c0570fb9012e02b87d6808b015c2ce403b86b6173a01cc543029a00ec03a402d844201342c084190089007600e8039005a0bc424b87ec807300e4039401d803a00e44148497003a1faa01cc04f003a021403d88e3042e012c48c803900f60074042800d03ca245a025c01d00f61d3400f801d00f6012c2dc8916809701ec00e806b013e1faa01cc48d00d500b60f28084803b012c016801d1042125c01687ba803b00b4042804b0f760074035800d02ba231a00ec057005a012c3dd80850666231c00e88c9077600e200ec02d0e160072025c1db010900e602788b2805b02140f28039010a0164016804a80e7012c0424059801a10144154039810a00e402c800d0822035447240598072021403583bb009e017c3e44039807201641da868d006900e620880590bb200b4042806b0a8608ec18f813300720b94039882b11ca022610b80b080e7015c02c85d900d60ccc01686c100e501660428059001a246c044815d0fdd0226416808907d90166016882d0fde015c042806b0666246c20888e70446117c310802714022452016c057039601641f68331016a0704042806b09720f1c0468039062613fc31084f50122274c49581e3011e06142ce849d005902460e580b5034a0cc43e48011010a082c03987ee811f015c079879709061eea046c06b057a0f1c01c408981ce20b2042c05700be1f4a035c7e900ae23c40f1806b10c901ce1da803480971e140358120809300241c48011008f011c05a83df0095002602b80090802177201cc05711de00e40f28910807300e4006890e80731d1c0398827009200e43f24049922601244708073104e16d43f2404980ae23bc0398827077a082c024891106ca02140de84ed121a023c046408580ae23bc07183ed03ba2312024c05711de082c0398827004e10b40ed81bd118a139c28d804880e7015c477804f11c2)) (q (ReplayFast.packedGroup 2 0x16e4000c04f00160004007878100060034002400f83b6000a006c7b703ca0eec004800d0f7d002e005800d00020244005851b00060004002800f004e00443c486a1002600540f1879b058e009400b87cd0a7a085c05782230b7e11840fd819b0139005e05d81a7033a028c00c40158022003c00180150009) (ReplayFast.packedGroup 1 0x2f80050006002400083bd02ea007c3378051000e1a4a002c0030012079400080030012025c011807c8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16400 : (runProg 6 (evenMask 217) (s16400,get4 s16400 0) p16400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h28 h64 h70 h78 h87 h88 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s16400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4891 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1513 u94 94),(R u49 Z2524 49),Z3671⟩,⟨⟨(R u12 Z463 12),(R Z5454 u22 22),(R u12 Z463 12),(R u12 Z463 12)⟩,(R u107 Z1818 107),Z2764,(R Z4007 u8 8)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5772,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2085,Z2984,(R Z4362 u22 22)⟩,⟨⟨(R u88 (R u87 Z1230 87) 88),(R (R Z7391 u16 16) u64 64),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,(R u45 Z2309 45),(R u127 Z3293 127),(R Z4772 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5249,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u127 Z1602 127),(R u113 Z2557 113),Z3758⟩,⟨⟨(R u107 Z557 107),(R Z5485 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1890,Z2793,(R Z4030 u8 8)⟩,⟨⟨Z970,Z5826,Z970,Z970⟩,(R u109 (R u107 Z2139 107) 109),(R u127 (R u107 Z3042 107) 127),Z4524⟩,⟨⟨(R Z1276 u26 26),Z7496,(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u45 Z2335 45),Z3320,(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z5322 u22 22),(R u12 Z150 12),(R u12 Z150 12)⟩,Z1625,Z2652,Z3826⟩,⟨⟨(R u109 Z660 109),Z5669,(R u109 Z660 109),(R u109 Z660 109)⟩,(R Z1992 u70 70),(R (R Z2864 u24 24) u64 64),Z4218⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z6812,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u43 Z2222 43),(R u45 Z3125 45),Z4580⟩,⟨⟨Z1360,(R (R Z7704 u64 64) u94 94),Z1360,Z1360⟩,(R Z2457 u16 16),Z3465,(R Z4845 u8 8)⟩⟩,⟨⟨⟨Z331,Z5379,Z331,Z331⟩,Z1748,Z2681,Z3876⟩,⟨⟨(R Z776 u111 111),Z5718,(R Z776 u111 111),(R Z776 u111 111)⟩,Z2054,(R u49 Z2902 49),Z4300⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(R Z7324 u16 16),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u43 (R u12 Z2246 12) 43),(R Z3207 u94 94),Z4652⟩,⟨⟨(R u28 (R u12 Z1423 12) 28),Z7818,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,(R u49 Z2499 49),Z3589,(R Z4866 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4896 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1517 u94 94),(R u49 Z2529 49),Z3677⟩,⟨⟨(R u78 Z492 78),(R Z5462 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,Z1841,Z2777,(R Z4011 u8 8)⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5781,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z2091,(R u90 Z2990 90),Z4476⟩,⟨⟨(R u88 (R u87 Z1235 87) 88),Z7406,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,(R u109 Z2316 109),(R u127 Z3297 127),(R Z4779 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5281,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u127 (R u87 Z1607 87) 127),(R u49 Z2588 49),Z3762⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5497 u22 22),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R u109 Z1925 109),(R u127 Z2821 127),(R Z4036 u8 8)⟩,⟨⟨(R u28 Z991 28),(R (R Z6289 u16 16) u64 64),(R u28 Z991 28),(R u28 Z991 28)⟩,Z2175,(R Z3073 u64 64),Z4540⟩,⟨⟨(R u90 Z1283 90),(R (R Z7538 u64 64) u94 94),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u109 Z2358 109),Z3328,(R (R Z4804 u8 8) u22 22)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5352,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u88 Z1671 88),Z2665,Z3842⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z5678,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,Z2017,Z2868,Z4236⟩,⟨⟨(R u87 Z1070 87),Z6857,(R u87 Z1070 87),(R u87 Z1070 87)⟩,(R u107 Z2229 107),(R u127 (R u109 Z3145 109) 127),Z4600⟩,⟨⟨(R u28 Z1367 28),(R Z7770 u94 94),(R u28 Z1367 28),(R u28 Z1367 28)⟩,Z2479,Z3500,(R Z4850 u8 8)⟩⟩,⟨⟨⟨(R u87 Z340 87),Z5408,(R u87 Z340 87),(R u87 Z340 87)⟩,Z1768,(R u113 Z2708 113),Z3930⟩,⟨⟨Z811,Z5726,Z811,Z811⟩,Z2061,Z2949,(R Z4328 u22 22)⟩,⟨⟨(R u87 Z1185 87),(R (R Z7364 u16 16) u94 94),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u43 Z2250 43),(R u127 Z3238 127),Z4676⟩,⟨⟨(R u28 (R Z1435 u26 26) 28),(R Z7832 u64 64),(R u28 (R Z1435 u26 26) 28),(R u28 (R Z1435 u26 26) 28)⟩,(R u113 Z2508 113),Z3601,(R Z4871 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5193 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1545 u14 14) u22 22) u26 26),(R u113 Z2549 113),Z3710⟩,⟨⟨Z512,(R Z5467 u22 22),Z512,Z512⟩,Z1862,Z2781,(R Z4016 u8 8)⟩,⟨⟨(R u90 Z926 90),Z5799,(R u90 Z926 90),(R u90 Z926 90)⟩,Z2095,Z2999,Z4488⟩,⟨⟨(R u88 Z1239 88),(R Z7435 u94 94),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u109 Z2326 109),Z3302,(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5303,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u127 Z1611 127),(R u113 Z2617 113),Z3773⟩,⟨⟨(R u45 Z637 45),(R Z5506 u22 22),(R u45 Z637 45),(R u45 Z637 45)⟩,Z1946,(R u127 (R u87 Z2828 87) 127),(R Z4042 u8 8)⟩,⟨⟨Z1005,Z6742,Z1005,Z1005⟩,Z2201,(R Z3100 u92 92),Z4560⟩,⟨⟨(R u90 Z1341 90),Z7583,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u109 (R u78 Z2362 78) 109),Z3405,(R (R Z4809 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5360,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u49 (R u1 Z1694 1) 49),Z2672,Z3859⟩,⟨⟨Z738,Z5698,Z738,Z738⟩,(R Z2043 u111 111),(R u88 Z2879 88),(R Z4254 u22 22)⟩,⟨⟨(R u88 Z1134 88),Z6870,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u107 Z2238 107),(R Z3179 u64 64),Z4612⟩,⟨⟨(R Z1408 u92 92),(R Z7780 u94 94),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R Z2483 u111 111),Z3519,(R Z4857 u8 8)⟩⟩,⟨⟨⟨(R u87 Z346 87),(R Z5445 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1779,(R u113 Z2720 113),(R Z3983 u8 8)⟩,⟨⟨(R u78 Z819 78),Z5756,(R u78 Z819 78),(R u78 Z819 78)⟩,Z2077,(R Z2968 u26 26),(R Z4344 u22 22)⟩,⟨⟨(R u87 Z1189 87),(R Z7377 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2270 107),(R u127 Z3255 127),Z4696⟩,⟨⟨Z1469,Z7844,Z1469,Z1469⟩,(R u113 Z2513 113),Z3619,(R Z4877 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5216 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1578,(R u113 Z2553 113),Z3719⟩,⟨⟨(R u43 Z531 43),(R Z5471 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1884,Z2785,(R Z4023 u8 8)⟩,⟨⟨(R Z959 u23 23),Z5812,(R Z959 u23 23),(R Z959 u23 23)⟩,(R u45 (R u43 Z2113 43) 45),(R u107 Z3033 107),Z4500⟩,⟨⟨(R u88 Z1247 88),Z7474,(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u45 Z2330 45),Z3309,(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5318 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u87 Z1615 87),Z2647,Z3810⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5660,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,Z1964,Z2840,Z4206⟩,⟨⟨(R u88 Z1028 88),(R (R Z6778 u16 16) u64 64),(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z2206,(R Z3104 u92 92),Z4573⟩,⟨⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z7607,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3433,(R Z4839 u8 8)⟩⟩,⟨⟨⟨Z300,Z5374,Z300,Z300⟩,(R u113 (R u65 Z1723 65) 113),Z2677,Z3868⟩,⟨⟨(R Z772 u111 111),Z5710,(R Z772 u111 111),(R Z772 u111 111)⟩,Z2049,Z2883,Z4272⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R Z6877 u64 64),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,Z2242,(R Z3184 u64 64),Z4632⟩,⟨⟨Z1412,(R Z7792 u94 94),Z1412,Z1412⟩,(R u49 Z2491 49),Z3555,(R Z4862 u8 8)⟩⟩,⟨⟨⟨Z429,(R Z5449 u22 22),Z429,Z429⟩,(R u43 Z1789 43),Z2748,(R (R Z3992 u8 8) u22 22)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5763,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2081,(R u90 Z2976 90),(R Z4354 u22 22)⟩,⟨⟨(R u87 Z1193 87),(R (R Z7382 u16 16) u64 64),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2276 107),(R u127 (R Z3262 u111 111) 127),Z4716⟩,⟨Z1477,(R u113 Z2520 113),Z3653,(R Z4883 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4892 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1514 u94 94),(R u49 Z2526 49),Z3672⟩,⟨⟨(R u12 Z474 12),(R Z5458 u22 22),(R u12 Z474 12),(R u12 Z474 12)⟩,(R u107 Z1819 107),Z2769,(R Z4008 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5775,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2086,(R u90 Z2985 90),(R Z4364 u22 22)⟩,⟨⟨(R u88 (R u87 Z1231 87) 88),(R Z7393 u16 16),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,(R u45 Z2311 45),(R u127 Z3294 127),(R Z4774 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5254,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1604,(R u113 Z2558 113),Z3759⟩,⟨⟨(R u107 Z558 107),(R Z5486 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u45 Z1892 45),(R (R Z2809 u23 23) u63 63),(R Z4031 u8 8)⟩,⟨⟨(R u87 Z979 87),Z5863,(R u87 Z979 87),(R u87 Z979 87)⟩,(R u109 (R u107 Z2140 107) 109),(R u127 (R u107 Z3044 107) 127),Z4528⟩,⟨⟨(R Z1278 u26 26),Z7517,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u45 Z2337 45),Z3322,(R (R Z4801 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5323 u22 22),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u28 Z1626 28),Z2659,Z3829⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z5670,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,(R Z1993 u70 70),(R (R Z2865 u24 24) u64 64),Z4220⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z6833,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u43 Z2223 43),(R u127 (R u109 Z3134 109) 127),Z4584⟩,⟨⟨(R u28 Z1361 28),Z7707,(R u28 Z1361 28),(R u28 Z1361 28)⟩,(R (R Z2458 u16 16) u64 64),Z3488,(R Z4846 u8 8)⟩⟩,⟨⟨⟨(R u87 Z334 87),Z5380,(R u87 Z334 87),(R u87 Z334 87)⟩,Z1754,(R u49 Z2682 49),Z3878⟩,⟨⟨(R u78 Z805 78),Z5721,(R u78 Z805 78),(R u78 Z805 78)⟩,Z2055,(R u113 Z2928 113),(R Z4322 u22 22)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(R (R Z7331 u16 16) u64 64),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u43 Z2247 43),(R Z3208 u94 94),Z4656⟩,⟨⟨(R u28 (R u12 Z1430 12) 28),(R Z7822 u64 64),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,(R u49 Z2505 49),Z3591,(R Z4868 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4898 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1523,(R u49 Z2530 49),Z3680⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5464 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,Z1853,Z2778,(R Z4012 u8 8)⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5784,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z2092,(R u90 Z2991 90),Z4478⟩,⟨⟨(R u88 (R u87 Z1236 87) 88),(R Z7410 u64 64),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,(R u109 Z2317 109),(R u127 Z3298 127),(R Z4781 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5282,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u127 Z1608 127),(R u113 Z2602 113),Z3763⟩,⟨⟨Z618,(R Z5499 u22 22),Z618,Z618⟩,(R u109 Z1931 109),(R u127 (R u87 Z2822 87) 127),(R Z4038 u8 8)⟩,⟨⟨Z992,(R Z6578 u94 94),Z992,Z992⟩,Z2176,Z3080,Z4544⟩,⟨⟨(R u90 Z1284 90),Z7547,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u109 (R u78 Z2359 78) 109),Z3372,(R (R Z4806 u8 8) u22 22)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z5353,(R Z192 u76 76),(R Z192 u76 76)⟩,(R (R Z1674 u92 92) u94 94),Z2668,Z3843⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z5683,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,Z2018,(R u88 Z2870 88),Z4240⟩,⟨⟨Z1093,Z6863,Z1093,Z1093⟩,(R u107 Z2230 107),(R u127 (R u109 Z3147 109) 127),Z4604⟩,⟨⟨Z1371,(R Z7771 u94 94),Z1371,Z1371⟩,Z2480,Z3501,(R Z4853 u8 8)⟩⟩,⟨⟨⟨Z341,Z5413,Z341,Z341⟩,Z1771,(R u113 Z2714 113),Z3934⟩,⟨⟨Z813,Z5743,Z813,Z813⟩,Z2063,Z2952,(R Z4330 u22 22)⟩,⟨⟨(R u87 Z1186 87),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 (R u12 Z2251 12) 43),(R u127 Z3239 127),Z4680⟩,⟨⟨Z1466,Z7833,Z1466,Z1466⟩,(R u113 Z2509 113),Z3614,(R Z4872 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5199,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1572,(R u113 Z2550 113),Z3712⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z5468 u22 22),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,Z1863,Z2782,(R Z4018 u8 8)⟩,⟨⟨Z932,Z5800,Z932,Z932⟩,Z2100,(R u43 Z3009 43),Z4492⟩,⟨⟨(R u88 Z1241 88),Z7436,(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u109 Z2327 109),Z3304,(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5315 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u87 Z1612 87),Z2628,Z3774⟩,⟨⟨(R u45 Z638 45),Z5654,(R u45 Z638 45),(R u45 Z638 45)⟩,Z1949,(R u127 Z2830 127),(R Z4043 u8 8)⟩,⟨⟨(R u28 Z1009 28),Z6758,(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z2202,(R Z3101 u92 92),Z4564⟩,⟨⟨(R u90 Z1342 90),(R Z7587 u64 64),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u109 (R u78 Z2364 78) 109),Z3412,(R (R Z4810 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5363,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u49 (R u1 Z1697 1) 49),Z2674,Z3860⟩,⟨⟨(R Z746 u16 16),Z5702,(R Z746 u16 16),(R Z746 u16 16)⟩,(R Z2044 u111 111),Z2880,(R Z4256 u22 22)⟩,⟨⟨(R (R Z1146 u70 70) u94 94),Z6871,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,(R u107 Z2239 107),(R Z3180 u64 64),Z4616⟩,⟨⟨(R Z1409 u92 92),(R (R Z7786 u64 64) u94 94),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R Z2484 u111 111),Z3521,(R Z4859 u8 8)⟩⟩,⟨⟨⟨Z386,(R Z5446 u22 22),Z386,Z386⟩,Z1780,Z2734,(R Z3984 u8 8)⟩,⟨⟨(R Z828 u76 76),Z5757,(R Z828 u76 76),(R Z828 u76 76)⟩,Z2078,(R Z2970 u26 26),(R Z4348 u22 22)⟩,⟨⟨(R u87 Z1190 87),(R Z7378 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2271 107),(R u127 (R Z3258 u111 111) 127),Z4700⟩,⟨⟨Z1471,(R Z7845 u64 64),Z1471,Z1471⟩,(R u113 Z2515 113),Z3620,(R Z4878 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5217 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1584,(R u113 Z2554 113),Z3733⟩,⟨⟨(R u107 Z551 107),(R Z5476 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1885,Z2786,(R Z4024 u8 8)⟩,⟨⟨Z960,Z5814,Z960,Z960⟩,(R u45 (R u43 Z2114 43) 45),(R u107 Z3035 107),Z4508⟩,⟨⟨Z1254,(R Z7492 u94 94),Z1254,Z1254⟩,(R u45 Z2331 45),Z3310,(R Z4794 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5319 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u127 (R u87 Z1616 87) 127),Z2648,Z3816⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5663,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1967,Z2841,Z4208⟩,⟨⟨(R Z1039 u92 92),Z6787,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u43 Z2212 43),Z3105,Z4574⟩,⟨⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z7611 u64 64),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3434,(R Z4840 u8 8)⟩⟩,⟨⟨⟨Z315,Z5376,Z315,Z315⟩,Z1731,Z2678,Z3873⟩,⟨⟨(R Z773 u111 111),Z5711,(R Z773 u111 111),(R Z773 u111 111)⟩,Z2050,(R u88 Z2884 88),Z4274⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R Z6883 u64 64),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u43 Z2243 43),Z3195,Z4636⟩,⟨⟨(R u28 (R u12 Z1419 12) 28),(R (R Z7793 u64 64) u94 94),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R u49 Z2492 49),Z3557,(R Z4863 u8 8)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5450 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u43 Z1801 43),(R Z2756 u22 22),(R Z4003 u8 8)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5764,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2082,(R u90 Z2979 90),(R Z4356 u22 22)⟩,⟨⟨(R u87 Z1200 87),(R Z7383 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R Z2294 u76 76),(R u127 (R Z3263 u111 111) 127),Z4724⟩,⟨Z1489,(R u113 Z2521 113),Z3654,(R Z4886 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4894 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1515 u94 94),(R u49 Z2527 49),Z3674⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5459 u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R u107 Z1827 107),Z2771,(R Z4009 u8 8)⟩,⟨⟨Z899,Z5777,Z899,Z899⟩,Z2088,(R u90 Z2987 90),Z4470⟩,⟨⟨(R u88 (R u87 Z1232 87) 88),(R (R Z7397 u16 16) u64 64),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,(R u45 Z2312 45),(R u127 Z3295 127),(R Z4775 u8 8)⟩⟩,⟨⟨⟨Z35,Z5273,Z35,Z35⟩,(R u127 Z1605 127),(R u49 Z2576 49),Z3760⟩,⟨⟨(R Z559 u76 76),(R Z5494 u22 22),(R Z559 u76 76),(R Z559 u76 76)⟩,Z1913,(R u127 Z2815 127),(R Z4032 u8 8)⟩,⟨⟨Z986,Z5864,Z986,Z986⟩,(R u109 (R u107 Z2141 107) 109),Z3052,Z4532⟩,⟨⟨(R Z1279 u26 26),(R Z7531 u94 94),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u109 Z2356 109),Z3325,(R (R Z4802 u8 8) u22 22)⟩⟩,⟨⟨⟨Z186,(R Z5324 u22 22),Z186,Z186⟩,(R (R (R Z1649 u16 16) u24 24) u64 64),Z2662,Z3830⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z5673,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,(R Z1994 u70 70),(R (R Z2866 u24 24) u64 64),Z4224⟩,⟨⟨(R Z1067 u22 22),Z6834,(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u43 Z2225 43),(R u109 Z3141 109),Z4592⟩,⟨⟨(R u28 Z1362 28),Z7708,(R u28 Z1362 28),(R u28 Z1362 28)⟩,(R (R Z2459 u16 16) u64 64),Z3491,(R Z4847 u8 8)⟩⟩,⟨⟨⟨Z335,Z5385,Z335,Z335⟩,Z1755,(R u49 Z2688 49),Z3881⟩,⟨⟨(R u78 Z806 78),Z5722,(R u78 Z806 78),(R u78 Z806 78)⟩,Z2057,Z2942,(R Z4324 u22 22)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),(R (R Z7362 u16 16) u94 94),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u43 Z2248 43),(R Z3209 u94 94),Z4664⟩,⟨⟨(R u28 (R u12 Z1432 12) 28),(R Z7826 u64 64),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,(R u113 Z2506 113),Z3598,(R Z4869 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4899 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z1540 u14 14) u22 22) u26 26),(R u49 Z2531 49),Z3707⟩,⟨⟨(R u78 Z503 78),(R Z5465 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,Z1858,Z2779,(R Z4014 u8 8)⟩,⟨⟨(R u90 Z920 90),Z5796,(R u90 Z920 90),(R u90 Z920 90)⟩,Z2093,(R u90 Z2992 90),Z4480⟩,⟨⟨(R u88 (R u87 Z1237 87) 88),Z7412,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,(R u109 Z2323 109),(R u127 Z3299 127),(R Z4782 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5283,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u87 Z1609 87),(R u113 Z2605 113),Z3764⟩,⟨⟨(R u45 Z633 45),(R Z5500 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1939,(R u87 Z2823 87),(R Z4039 u8 8)⟩,⟨⟨Z993,Z6637,Z993,Z993⟩,Z2177,Z3089,Z4548⟩,⟨⟨(R u90 Z1287 90),Z7552,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u109 Z2360 109),Z3375,(R (R Z4807 u8 8) u22 22)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z5354,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1678,Z2669,Z3845⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z5689,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,Z2020,Z2871,Z4246⟩,⟨⟨(R u88 Z1122 88),(R Z6868 u64 64),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u107 Z2232 107),Z3158,Z4606⟩,⟨⟨Z1400,(R (R Z7775 u64 64) u94 94),Z1400,Z1400⟩,Z2481,Z3503,(R Z4854 u8 8)⟩⟩,⟨⟨⟨(R u87 Z343 87),(R Z5443 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1772,(R u113 Z2718 113),Z3966⟩,⟨⟨(R u78 Z817 78),Z5753,(R u78 Z817 78),(R u78 Z817 78)⟩,Z2066,Z2958,(R Z4332 u22 22)⟩,⟨⟨(R u87 Z1187 87),(R Z7374 u16 16),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 (R u12 Z2252 12) 43),(R u127 Z3246 127),Z4684⟩,⟨⟨Z1467,(R Z7836 u64 64),Z1467,Z1467⟩,(R u113 Z2511 113),Z3615,(R Z4873 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5210 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1573,(R u113 Z2551 113),Z3713⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R Z5469 u22 22),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,Z1866,Z2783,(R Z4019 u8 8)⟩,⟨⟨(R Z957 u23 23),Z5805,(R Z957 u23 23),(R Z957 u23 23)⟩,Z2101,(R u43 Z3019 43),Z4496⟩,⟨⟨(R u88 Z1242 88),Z7463,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R (R u109 Z2328 109) u111 111),Z3306,(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5316 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u127 (R u87 Z1613 87) 127),Z2645,Z3793⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5658,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1953,(R u127 (R u87 Z2831 87) 127),(R Z4044 u8 8)⟩,⟨⟨(R u88 Z1016 88),(R (R Z6770 u16 16) u94 94),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2203,(R Z3102 u92 92),Z4568⟩,⟨⟨(R u90 Z1343 90),(R Z7600 u94 94),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u109 (R u78 Z2365 78) 109),Z3413,(R (R Z4811 u8 8) u22 22)⟩⟩,⟨⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z5368,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,(R u113 (R u65 Z1714 65) 113),Z2675,Z3861⟩,⟨⟨(R Z747 u16 16),Z5703,(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z2047 u111 111),(R u88 Z2881 88),Z4266⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),Z6872,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u107 Z2240 107),(R Z3181 u64 64),Z4626⟩,⟨⟨(R Z1410 u92 92),(R Z7787 u94 94),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R Z2485 u111 111),Z3522,(R Z4860 u8 8)⟩⟩,⟨⟨⟨(R Z401 u70 70),(R Z5447 u22 22),(R Z401 u70 70),(R Z401 u70 70)⟩,Z1781,Z2736,(R Z3988 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5759,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2079,(R Z2972 u26 26),(R Z4350 u22 22)⟩,⟨⟨(R u87 Z1191 87),(R Z7379 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u107 Z2273 107),(R u127 (R Z3260 u111 111) 127),Z4704⟩,⟨⟨Z1472,(R Z7848 u64 64),Z1472,Z1472⟩,(R u113 Z2516 113),Z3632,(R Z4879 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5219 u22 22),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u87 Z1600 87),(R u113 Z2555 113),Z3735⟩,⟨⟨(R u107 Z554 107),(R Z5482 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1887,Z2787,(R Z4026 u8 8)⟩,⟨⟨(R Z962 u23 23),Z5823,(R Z962 u23 23),(R Z962 u23 23)⟩,(R u45 (R u43 Z2115 43) 45),(R u127 (R u107 Z3037 107) 127),Z4516⟩,⟨⟨Z1266,Z7493,Z1266,Z1266⟩,(R u45 Z2332 45),Z3316,(R Z4795 u8 8)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5320 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u127 Z1617 127),Z2650,Z3818⟩,⟨⟨(R u109 Z657 109),Z5666,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1990,Z2843,Z4212⟩,⟨⟨Z1042,Z6795,Z1042,Z1042⟩,(R u43 Z2216 43),(R u45 Z3115 45),Z4575⟩,⟨⟨(R (R u90 Z1357 90) u92 92),(R Z7629 u64 64),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,Z2435,Z3460,(R Z4843 u8 8)⟩⟩,⟨⟨⟨Z318,Z5377,Z318,Z318⟩,Z1742,Z2679,Z3874⟩,⟨⟨(R Z774 u111 111),Z5713,(R Z774 u111 111),(R Z774 u111 111)⟩,Z2051,(R u88 Z2885 88),Z4276⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(R Z7016 u70 70),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u43 Z2244 43),Z3198,Z4640⟩,⟨⟨(R u28 Z1420 28),Z7798,(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R u49 Z2495 49),Z3559,(R Z4864 u8 8)⟩⟩,⟨⟨⟨Z455,(R Z5451 u22 22),Z455,Z455⟩,(R u43 Z1802 43),(R Z2759 u22 22),(R Z4004 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5766,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2083,(R u90 Z2982 90),(R Z4358 u22 22)⟩,⟨⟨(R u88 (R u87 Z1228 87) 88),(R Z7386 u16 16),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,(R u45 Z2299 45),(R u127 Z3291 127),(R Z4768 u8 8)⟩,⟨Z1490,Z2522,Z3656,(R Z4889 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4895 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z1516 u94 94),(R u49 Z2528 49),Z3675⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5461 u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,Z1837,Z2775,(R Z4010 u8 8)⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5779,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z2090,(R u90 Z2988 90),Z4472⟩,⟨⟨(R u88 (R u87 Z1233 87) 88),Z7398,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,(R u109 Z2315 109),(R u127 Z3296 127),(R Z4778 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5278,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u87 Z1606 87),(R u49 Z2579 49),Z3761⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5496 u22 22),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,(R u109 Z1918 109),(R u127 Z2818 127),(R Z4035 u8 8)⟩,⟨⟨Z989,Z6006,Z989,Z989⟩,Z2155,(R u28 Z3067 28),Z4536⟩,⟨⟨(R u90 Z1281 90),(R Z7534 u94 94),(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u109 Z2357 109),Z3327,(R (R Z4803 u8 8) u22 22)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5325 u22 22),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u88 Z1659 88),Z2663,Z3831⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5677,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,(R Z1995 u70 70),Z2867,Z4228⟩,⟨⟨(R Z1068 u23 23),(R Z6850 u94 94),(R Z1068 u23 23),(R Z1068 u23 23)⟩,(R u107 Z2228 107),(R u127 (R u109 Z3143 109) 127),Z4594⟩,⟨⟨(R u28 Z1365 28),(R Z7711 u64 64),(R u28 Z1365 28),(R u28 Z1365 28)⟩,(R (R Z2460 u16 16) u64 64),Z3498,(R Z4849 u8 8)⟩⟩,⟨⟨⟨(R u87 Z336 87),Z5403,(R u87 Z336 87),(R u87 Z336 87)⟩,Z1756,(R u49 Z2694 49),(R Z3895 u8 8)⟩,⟨⟨(R u78 Z807 78),Z5723,(R u78 Z807 78),(R u78 Z807 78)⟩,Z2060,Z2946,(R Z4326 u22 22)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(R (R Z7363 u16 16) u94 94),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u43 (R u12 Z2249 12) 43),(R Z3210 u94 94),Z4668⟩,⟨⟨(R u28 (R u12 Z1433 12) 28),(R Z7829 u64 64),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,(R u113 Z2507 113),Z3599,(R Z4870 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4901 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1541 u22 22) u26 26),(R u49 Z2532 49),Z3708⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5466 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,Z1859,Z2780,(R Z4015 u8 8)⟩,⟨⟨(R u90 Z924 90),Z5797,(R u90 Z924 90),(R u90 Z924 90)⟩,Z2094,Z2993,Z4484⟩,⟨⟨(R u88 Z1238 88),(R Z7414 u94 94),(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u109 Z2325 109),(R u127 Z3300 127),(R (R Z4784 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5286,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1610,(R u113 Z2616 113),Z3765⟩,⟨⟨(R u45 Z634 45),(R Z5501 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1943,(R u127 Z2827 127),(R Z4040 u8 8)⟩,⟨⟨(R u28 Z998 28),(R Z6725 u70 70),(R u28 Z998 28),(R u28 Z998 28)⟩,Z2178,Z3099,Z4556⟩,⟨⟨Z1306,Z7562,Z1306,Z1306⟩,(R u109 Z2361 109),Z3378,(R (R Z4808 u8 8) u22 22)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5358,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u49 (R u1 Z1688 1) 49),Z2671,Z3854⟩,⟨⟨Z724,Z5694,Z724,Z724⟩,Z2041,Z2874,Z4248⟩,⟨⟨(R u88 Z1125 88),Z6869,(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u107 Z2233 107),Z3176,Z4608⟩,⟨⟨(R Z1407 u92 92),(R Z7778 u94 94),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R Z2482 u111 111),Z3517,(R Z4856 u8 8)⟩⟩,⟨⟨⟨Z344,(R Z5444 u22 22),Z344,Z344⟩,Z1778,(R u113 Z2719 113),(R Z3982 u8 8)⟩,⟨⟨(R u78 Z818 78),Z5754,(R u78 Z818 78),(R u78 Z818 78)⟩,Z2076,Z2963,(R Z4340 u22 22)⟩,⟨⟨(R u87 Z1188 87),(R (R Z7376 u16 16) u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2269 107),(R u127 Z3252 127),Z4688⟩,⟨⟨Z1468,(R Z7839 u64 64),Z1468,Z1468⟩,(R u113 Z2512 113),Z3618,(R Z4874 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5212 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1575,(R u113 Z2552 113),Z3716⟩,⟨⟨(R u43 Z528 43),(R Z5470 u22 22),(R u43 Z528 43),(R u43 Z528 43)⟩,Z1877,Z2784,(R Z4020 u8 8)⟩,⟨⟨(R Z958 u23 23),Z5811,(R Z958 u23 23),(R Z958 u23 23)⟩,(R u45 (R u43 Z2103 43) 45),(R u127 (R u107 Z3031 107) 127),Z4498⟩,⟨⟨(R u88 Z1245 88),(R Z7467 u64 64),(R u88 Z1245 88),(R u88 Z1245 88)⟩,Z2329,Z3307,(R Z4790 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5317 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u127 Z1614 127),Z2646,Z3794⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5659,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1962,(R u127 (R u87 Z2833 87) 127),Z4192⟩,⟨⟨(R u88 Z1022 88),(R Z6773 u16 16),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z2204,(R Z3103 u92 92),Z4572⟩,⟨⟨(R u90 Z1353 90),(R (R Z7604 u64 64) u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3432,(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),Z5373,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,(R u113 (R u65 Z1720 65) 113),Z2676,Z3866⟩,⟨⟨(R Z748 u16 16),Z5708,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z2048 u111 111),(R u88 Z2882 88),Z4268⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(R Z6873 u64 64),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R (R u107 Z2241 107) u111 111),(R Z3182 u64 64),Z4628⟩,⟨⟨(R Z1411 u92 92),(R Z7789 u94 94),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2490 49),Z3553,(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5448 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1782,Z2745,(R (R Z3990 u8 8) u22 22)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5762,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2080,Z2973,(R Z4352 u22 22)⟩,⟨⟨(R u87 Z1192 87),(R Z7380 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2274 107),(R u127 (R Z3261 u111 111) 127),Z4712⟩,⟨⟨Z1473,(R Z7851 u64 64),Z1473,Z1473⟩,(R u113 Z2518 113),Z3635,(R Z4880 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5220 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1601,(R u113 Z2556 113),Z3756⟩,⟨⟨(R u107 Z556 107),(R Z5483 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1888,Z2790,(R Z4028 u8 8)⟩,⟨⟨(R u87 Z967 87),Z5825,(R u87 Z967 87),(R u87 Z967 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3041 107),Z4520⟩,⟨⟨(R Z1275 u26 26),Z7494,(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u45 Z2334 45),Z3318,(R Z4796 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z5321 u22 22),Z141,Z141⟩,(R u127 (R u87 Z1618 87) 127),Z2651,Z3823⟩,⟨⟨(R u109 Z659 109),Z5668,(R u109 Z659 109),(R u109 Z659 109)⟩,(R Z1991 u70 70),(R Z2861 u64 64),Z4216⟩,⟨⟨(R (R Z1063 u22 22) u23 23),Z6800,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R u43 Z2219 43),(R u45 Z3124 45),Z4576⟩,⟨⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R Z7700 u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,(R Z2456 u64 64),Z3462,(R Z4844 u8 8)⟩⟩,⟨⟨⟨Z328,Z5378,Z328,Z328⟩,Z1746,Z2680,Z3875⟩,⟨⟨(R Z775 u111 111),Z5715,(R Z775 u111 111),(R Z775 u111 111)⟩,Z2052,Z2887,Z4280⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(R (R Z7323 u16 16) u94 94),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u43 Z2245 43),(R Z3206 u94 94),Z4644⟩,⟨⟨(R u28 (R u12 Z1421 12) 28),(R Z7814 u64 64),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R u49 Z2496 49),Z3582,(R Z4865 u8 8)⟩⟩,⟨⟨⟨Z459,(R Z5452 u22 22),Z459,Z459⟩,(R u107 Z1815 107),Z2762,(R Z4006 u8 8)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5770,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2084,Z2983,(R Z4360 u22 22)⟩,⟨⟨(R u88 (R u87 Z1229 87) 88),(R (R Z7387 u16 16) u64 64),(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,(R u45 Z2300 45),(R u127 Z3292 127),(R (R Z4769 u8 8) u22 22)⟩,⟨Z1509,(R u49 Z2523 49),Z3661,(R Z4890 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16400 ok16400)
