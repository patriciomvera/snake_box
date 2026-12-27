import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s39108 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072821) (lf 936836692550746120) (lf 57349)) (node (lf 1279038238836817932) (lf 94562496708652) (lf 9002893910262034235440) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 9371846792941266337816) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272277) (lf 112163071557696) (lf 15101272277) (lf 15101272277))) (node (node (lf 79791760605869319544422404) (lf 3391773) (lf 8781415867995595816972) (lf 79791760605869319544422404)) (node (lf 10847144904496058220550) (lf 918841539252813888) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 864793387331960860) (lf 13893181639) (lf 13893181639)) (node (lf 15101272225) (lf 7379535399074901999670) (lf 15101272225) (lf 15101272225))) (node (node (lf 43432789811215) (lf 3457359) (lf 8560081965106489327636) (lf 43432789811215)) (node (lf 59926403964941) (lf 94567664025616) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960662733) (lf 7822239229252087496734) (lf 130306960662733) (lf 130306960662733)) (node (lf 7047028777) (lf 9298077857433082495048) (lf 7047028777) (lf 7047028777))) (node (node (lf 7748434236364146507923) (lf 878304191582781456) (lf 1098992669026058320) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 6862900447727854010392) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085524113) (lf 9298059825442386935848) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657385142991847472) (lf 129757338665068) (lf 1657385142991847472) (lf 1657385142991847472)))) (node (node (node (lf 1335435) (lf 17114783935) (lf 7674647250169005228040) (lf 1335435)) (node (lf 105014032031887) (lf 13087801408) (lf 9003074065242245660740) (lf 105014032031887)) (node (lf 105015911309471) (lf 864777994168942620) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827037) (lf 138552693194836) (lf 1827037) (lf 1827037))) (node (node (lf 110512261177481) (lf 3162407) (lf 8707908114877520871436) (lf 110512261177481)) (node (lf 57727649128487) (lf 1144026468625399884) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485861384) (lf 1008916274136809500) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1990887) (lf 9371846809433940754486) (lf 1990887) (lf 1990887))) (node (node (lf 9346855575561) (lf 3375457) (lf 801730904363253796) (lf 9346855575561)) (node (lf 97318390243469) (lf 819734300642934800) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 7600959365160463040542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 9372081013107238862932) (lf 16846282987) (lf 16846282987))) (node (node (lf 954846693886673028) (lf 878301993096364056) (lf 9002776810074652622884) (lf 954846693886673028)) (node (lf 1107989974220161190) (lf 7379472332187444281368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 102762974726248130400632900) (lf 112161729380396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 1071972720797663268) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 6124985642184786214924) (lf 9463472261)) (node (lf 864779649745617040) (lf 107215269134388) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953460897) (lf 1134999473395925020) (lf 12953460897) (lf 12953460897)) (node (lf 8389402717) (lf 918836583665713204) (lf 8389402717) (lf 8389402717))) (node (node (lf 11476770955) (lf 3178809) (lf 8560226076996030562318) (lf 11476770955)) (node (lf 128104447402149) (lf 684626311687372816) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 7084306415907579953182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564549) (lf 7600923351756606799930) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316511015053) (lf 3457393) (lf 855777398426681386) (lf 97316511015053)) (node (lf 4362477609) (lf 7084387473004291375120) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092016033906830) (lf 109962437656616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590605) (lf 950352989259120652) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 1597468) (lf 9002947946860493013028) (lf 10671546503)) (node (lf 434217) (lf 900803493190074392) (lf 434217) (lf 434217)) (node (lf 680007) (lf 8265042159511796252716) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 1062965522348212272) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10134560903) (lf 3293453) (lf 1062937482385784844) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 900827140072210486) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 112713432342661) (lf 100059182432284) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 1144024264971190324) (lf 778319) (lf 778319))) (node (node (lf 42334217805837) (lf 3260741) (lf 6272631656766815633428) (lf 42334217805837)) (node (lf 10994736873683535806474) (lf 900799095143366672) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535388872717) (lf 123155906297886) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047274535) (lf 7527172407557188288576) (lf 7047274535) (lf 7047274535))) (node (node (lf 114910844559497) (lf 3473789) (lf 1044932980823097394) (lf 114910844559497)) (node (lf 92487031319406406334308386) (lf 9298167898639304491024) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750395921) (lf 7084369471799921393704) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712696983758) (lf 1044951121959649300) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 720660063086346376) (lf 819744752982736926) (lf 8707718980185845383210) (lf 720660063086346376)) (node (lf 12550824091) (lf 7379535382582227583000) (lf 12550824091) (lf 12550824091)) (node (lf 1826967) (lf 105565330604086) (lf 1826967) (lf 1826967)) (node (lf 16980598971) (lf 720652915320127496) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 155659) (lf 16980549853) (lf 6125057697579801018376) (lf 155659)) (node (lf 10478164980977407000588) (lf 954870334929666092) (lf 9003056039848619868208) (lf 10478164980977407000588)) (node (lf 69823350956063) (lf 9298086838244058185752) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 138551351017536) (lf 15101272217) (lf 15101272217))) (node (node (lf 92918464454791) (lf 3522845) (lf 7674638245168773726220) (lf 92918464454791)) (node (lf 819747502366670982) (lf 1135014321366990912) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893165191) (lf 1008908577555300380) (lf 13893165191) (lf 13893165191)) (node (lf 876645) (lf 9371783759039157452854) (lf 876645) (lf 876645))) (node (node (lf 87420906365063) (lf 3375445) (lf 9002812830075578630164) (lf 87420906365063)) (node (lf 59926403915789) (lf 7379472327789397770256) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 7084387480700872769566) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541542568) (lf 8265096218100487585864) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 15944596496389) (lf 918841536031588368) (lf 1071986464424575084) (lf 15944596496389)) (node (lf 7852171285) (lf 9371657641756916432920) (lf 7852171285) (lf 7852171285)) (node (lf 1008921229322158224) (lf 9371864816135868874792) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 111830139851395719213236274) (lf 134155385176180) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 7158066364012550996100) (lf 17114833089) (lf 7674728314962298044424) (lf 7158066364012550996100)) (node (lf 8191210140627843072142) (lf 14228676692) (lf 9003074071839315427408) (lf 8191210140627843072142)) (node (lf 864796144299327646) (lf 954849988058529820) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810587) (lf 139654889193596) (lf 1810587) (lf 1810587))) (node (node (lf 7379454313395251101828) (lf 3162411) (lf 747685508603494414) (lf 7379454313395251101828)) (node (lf 3288670245) (lf 1008922877850550356) (lf 3288670245) (lf 3288670245)) (node (lf 128107132035271) (lf 1008918473160097820) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 9371864823832450269238) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898505) (lf 3490145) (lf 1044925284241702948) (lf 44531361898505)) (node (lf 130304007577741) (lf 918813493921480720) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 9298077834343338311710) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 1004392885984198664) (lf 15772246187) (lf 15772246187))) (node (node (lf 2080579607) (lf 900827138058944536) (lf 9002803831672416895012) (lf 2080579607)) (node (lf 9076653868811560468630) (lf 100065759117336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307415701) (lf 138550008840236) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461525) (lf 950356289807319082) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 7231790286609372577804) (lf 10000375941)) (node (lf 1008911880453030032) (lf 113260637044788) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 565315) (lf 819749693805658140) (lf 565315) (lf 565315)) (node (lf 6241820701) (lf 1135009369000722484) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3522875) (lf 9003083042754686468110) (lf 13624270987)) (node (lf 97318121808009) (lf 7379382255796850196496) (lf 97318121808009) (lf 97318121808009)) (node (lf 7181295691) (lf 9371702681051725103134) (lf 7181295691) (lf 7181295691)) (node (lf 16443580645) (lf 9298059835337991585850) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059465) (lf 3252619) (lf 1062942981286101034) (lf 114908697059465)) (node (lf 106114751766697) (lf 7527136352371890192400) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465229) (lf 138549740404776) (lf 5436465229) (lf 5436465229)) (node (lf 1135037413930598572) (lf 950373879980359692) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1253401) (lf 107214597963804) (lf 8560081975002093977638) (lf 1253401)) (node (lf 335897) (lf 1008889885857579032) (lf 335897) (lf 335897)) (node (lf 581655) (lf 9371954890327439704108) (lf 581655) (lf 581655)) (node (lf 1144050111280365750) (lf 1062965522482430002) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 6493992581253686394892) (lf 11208351879)) (node (lf 95119098552453) (lf 1008913531129298998) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377247941) (lf 112155286732828) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827023) (lf 1135019264605519924) (lf 1827023) (lf 1827023))) (node (node (lf 95117487743115) (lf 3408201) (lf 8707601874500905631764) (lf 95117487743115)) (node (lf 129204227498123) (lf 1134986279256293392) (lf 129204227498123) (lf 129204227498123)) (node (lf 100344237589254090412032012) (lf 837756396002246686) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 7822338327135587500096) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 936853186835775550) (lf 7674638247921714299016)) (node (lf 102816619585683) (lf 10200776728) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436416017) (lf 9371765736944066543656) (lf 5436416017) (lf 5436416017)) (node (lf 139654017630414) (lf 116009618112550) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 972865490711134344) (lf 878307491057238046) (lf 8560226092389193351210) (lf 972865490711134344)) (node (lf 9224227823600260169882) (lf 9297996766251510611992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798002143725928598) (lf 123157516910646) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846250171) (lf 6493893499862860808200) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204357) (lf 14093884496544902398014) (lf 8560027915313891016712) (lf 1204357)) (node (lf 10551960982613777399830) (lf 1335348) (lf 9003056040948131495986) (lf 10551960982613777399830)) (node (lf 69823216672799) (lf 9371900836136794882072) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007709) (lf 123158724870216) (lf 1007709) (lf 1007709))) (node (node (lf 110512261111943) (lf 3473695) (lf 7674647252368028483596) (lf 110512261111943)) (node (lf 1035927981061849222) (lf 954873085252239432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 918839882200645660) (lf 57729796874309) (lf 57729796874309)) (node (lf 942187) (lf 8265006136212335362102) (lf 942187) (lf 942187))) (node (node (lf 113810124955783) (lf 3490133) (lf 8707800032884510294036) (lf 113810124955783)) (node (lf 130304007577771) (lf 100065222246416) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 9297996769550045495326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 8265069198701746569292) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509573) (lf 107212584484888) (lf 7674593222366639472676) (lf 46731190509573)) (node (lf 3691405351) (lf 7527028270378879615000) (lf 3691405351) (lf 3691405351)) (node (lf 942163) (lf 9371900844932887904296) (lf 942163) (lf 942163)) (node (lf 16577880243) (lf 1004399484933111844) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 2483101701) (lf 17047716032) (lf 9002947931467330224136) (lf 2483101701)) (node (lf 123705863954585) (lf 16913031292) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592305) (lf 11274616860) (lf 4362592305) (lf 4362592305)) (node (lf 2056403) (lf 918834384642424884) (lf 2056403) (lf 2056403))) (node (node (lf 1138699) (lf 3326251) (lf 1071944681774759950) (lf 1138699)) (node (lf 7046766629) (lf 1144030866671910996) (lf 7046766629) (lf 7046766629)) (node (lf 114912455598217) (lf 1135020364117164060) (lf 114912455598217) (lf 114912455598217)) (node (lf 8929278100447367282850) (lf 8265096208204882935862) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398541) (lf 3309923) (lf 765703206855852070) (lf 44533509398541)) (node (lf 15906218125) (lf 1134986279256490000) (lf 15906218125) (lf 15906218125)) (node (lf 131405532717255) (lf 9298113863140357341214) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389501005) (lf 1004417075240370184) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080563207) (lf 1135014318682636312) (lf 8560090981101837107236) (lf 2080563207)) (node (lf 450613) (lf 113259898847256) (lf 450613) (lf 450613)) (node (lf 8117540287063797563540) (lf 918828887084269612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416615636) (lf 950373881993625642) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 13221666949) (lf 3178761) (lf 747685508469276684) (lf 13221666949)) (node (lf 417827) (lf 123158389325876) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 12482723868) (lf 1663171) (lf 1663171)) (node (lf 15101305045) (lf 927847081589604404) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3408193) (lf 792721505279934484) (lf 1155085)) (node (lf 792726454291169416) (lf 9371630615761105649680) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13758980235) (lf 10603626526) (lf 13758980235) (lf 13758980235)) (node (lf 15906676933) (lf 9371864826031473524794) (lf 15906676933) (lf 15906676933))) (node (node (lf 88520417976457) (lf 3449251) (lf 882802294725836848) (lf 88520417976457)) (node (lf 105564995944616) (lf 7600959357463881646096) (lf 105564995944616) (lf 105564995944616)) (node (lf 44535523123217) (lf 864783491727261736) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135037413527748780) (lf 950352989393338382) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10330573011789929414664) (lf 112163272884252) (lf 9003083055948826001446) (lf 10330573011789929414664)) (node (lf 67623924949035) (lf 7084369463003828371480) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827033) (lf 13422362676) (lf 1827033) (lf 1827033)) (node (lf 2056315) (lf 1062965523690389572) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7305658333200028598407) (lf 3391763) (lf 8707601870102859120652) (lf 7305658333200028598407)) (node (lf 1026915284316102818) (lf 918841538850160698) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172896167502018) (lf 138546787024924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 1144027563506122804) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3293515) (lf 9002758786880050085908) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 7084261372214724771856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724082885) (lf 927828389891833886) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 7822347334334842257472) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3506559) (lf 1098982773421408318) (lf 1204243)) (node (lf 1089973376620322978) (lf 900803493189877784) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085573325) (lf 7379562412976084877352) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449944145) (lf 116010423418930) (lf 7449944145) (lf 7449944145))) (node (node (lf 3959660571) (lf 13087604776) (lf 9003074050948594499626) (lf 3959660571)) (node (lf 16980123821) (lf 7600923333064909127704) (lf 16980123821) (lf 16980123821)) (node (lf 729173) (lf 109963645616186) (lf 729173) (lf 729173)) (node (lf 1711436586065756268) (lf 6567707497755597504520) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1204359) (lf 17114816759) (lf 7674611221371986198536) (lf 1204359)) (node (lf 88521357615247) (lf 13087719478) (lf 8707746012778725933118) (lf 88521357615247)) (node (lf 140200686117051) (lf 756691601501437980) (lf 140200686117051) (lf 140200686117051)) (node (lf 1007691) (lf 139651667968076) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370117) (lf 3195173) (lf 8707718963693170966540) (lf 110511187370117)) (node (lf 22542605918217) (lf 927853686511222860) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877828) (lf 1144019866924613660) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990885) (lf 7600959378354602573878) (lf 1990885) (lf 1990885))) (node (node (lf 927828394321764490) (lf 3359067) (lf 9003074038853966594068) (lf 927828394321764490)) (node (lf 11611234445) (lf 116557896908816) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898083468) (lf 7822284265248361283614) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 9371900865823608832078) (lf 16040960235) (lf 16040960235))) (node (node (lf 117108257235077) (lf 83566373658648) (lf 6567806592340562624548) (lf 117108257235077)) (node (lf 105015642841239) (lf 9371702677753190219800) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990867) (lf 100067101294636) (lf 1990867) (lf 1990867)) (node (lf 8389566579) (lf 950373881590972452) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 4630618117) (lf 16913268928) (lf 6493893502061884063756) (lf 4630618117)) (node (lf 106113677861009) (lf 102265520603188) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581247) (lf 864783491727163420) (lf 1581247) (lf 1581247)) (node (lf 2056347) (lf 1135007169977434164) (lf 2056347) (lf 2056347))) (node (node (lf 2885804043) (lf 3162419) (lf 7674611224670521081870) (lf 2885804043)) (node (lf 57727649128457) (lf 684626310076760080) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 92369580261406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258149) (lf 9371954895824997842998) (lf 7047258149) (lf 7047258149))) (node (node (lf 10035389090457605750792) (lf 3342701) (lf 1062940782262845478) (lf 10035389090457605750792)) (node (lf 35737416605713) (lf 7379517363785671557136) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297862) (lf 11274715176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824868412175078228012) (lf 1098994316682887176) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268893319) (lf 92369915805724) (lf 8707718976887310499876) (lf 10268893319)) (node (lf 450601) (lf 139648178307096) (lf 450601) (lf 450601)) (node (lf 729171) (lf 1135001672419278892) (lf 729171) (lf 729171)) (node (lf 1040503) (lf 1098994318964588586) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1006706695) (lf 3326217) (lf 855771899526365196) (lf 1006706695)) (node (lf 1466531) (lf 837769597188259894) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 14227767324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16980353237) (lf 1144019866924613684) (lf 16980353237) (lf 16980353237))) (node (node (lf 15944059559941) (lf 3547567) (lf 1044923084413141012) (lf 15944059559941)) (node (lf 1044931881915941000) (lf 79168327090192) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8634004080183119200394) (lf 109961766567966) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369543845) (lf 9298113878533520130106) (lf 15369543845) (lf 15369543845))) (node (node (lf 114909770817677) (lf 3375485) (lf 1071953479075741744) (lf 114909770817677)) (node (lf 864788446778294416) (lf 7600977371862391160848) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750395977) (lf 1008898681950601256) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449927759) (lf 950350790772703252) (lf 7449927759) (lf 7449927759))) (node (node (lf 88520954912905) (lf 138551552344092) (lf 8707655929791062081578) (lf 88520954912905)) (node (lf 12819325107) (lf 8264961083723387158552) (lf 12819325107) (lf 12819325107)) (node (lf 1728711) (lf 15033172020) (lf 1728711) (lf 1728711)) (node (lf 8523833403) (lf 1098994321514725456) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134926016521) (lf 3293461) (lf 6567806579146423091212) (lf 40134926016521)) (node (lf 1368103) (lf 1144021520219095098) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 900819985864507420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 1135030259721961524) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 918828891648401546) (lf 3490125) (lf 8707628896098669903892) (lf 918828891648401546)) (node (lf 26941055131661) (lf 9297870661063897497616) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 1144001175226843166) (lf 112713566560397) (lf 112713566560397)) (node (lf 860261) (lf 9298113881832055013440) (lf 860261) (lf 860261))) (node (node (lf 10403094675) (lf 13087408144) (lf 1098986071956291652) (lf 10403094675)) (node (lf 3557187621) (lf 1134990677302804504) (lf 3557187621) (lf 3557187621)) (node (lf 123709085573265) (lf 9298023796645367906344) (lf 123709085573265) (lf 123709085573265)) (node (lf 7315529777) (lf 116012436684880) (lf 7315529777) (lf 7315529777))) (node (node (lf 12550660251) (lf 900812295390167080) (lf 9002812845468741419056) (lf 12550660251)) (node (lf 138551351525548) (lf 9371810764144247308312) (lf 138551351525548) (lf 138551351525548)) (node (lf 6510288921) (lf 123157785346106) (lf 6510288921) (lf 6510288921)) (node (lf 2072827) (lf 747685508200841224) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 90117) (lf 2072813) (lf 1044923083607834632) (lf 90117)) (node (lf 10478164980977407000588) (lf 107213926858796) (lf 8560226095687728234544) (lf 10478164980977407000588)) (node (lf 35738356244511) (lf 7600977376260437671960) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 113262583201856) (lf 14564368585) (lf 14564368585))) (node (node (lf 79791760605869320014209030) (lf 3440925) (lf 9002776796880513089548) (lf 79791760605869320014209030)) (node (lf 88859811120682653817520134) (lf 927847087293972544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 900822184887795740) (lf 15503794375) (lf 15503794375)) (node (lf 15101206689) (lf 7527109351664846848054) (lf 15101206689) (lf 15101206689))) (node (node (lf 9961593089371192508422) (lf 3490127) (lf 8707655917696434176020) (lf 9961593089371192508422)) (node (lf 26941055082509) (lf 774698304234946576) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 8264961087021922041886) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608430249) (lf 7822347338732888768584) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1220629) (lf 864780748316999696) (lf 1062977066146562152) (lf 1220629)) (node (lf 64324987412501) (lf 7084261376612771282968) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322191048) (lf 9371846801737359360040) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657384043480219696) (lf 130856044986478) (lf 1657384043480219696) (lf 1657384043480219696)))) (node (node (node (lf 1597579) (lf 17114718399) (lf 9002812823478508863496) (lf 1597579)) (node (lf 8191075032088930599054) (lf 13423370312) (lf 8707908152260916215888) (lf 8191075032088930599054)) (node (lf 140200551866551) (lf 900806791724777500) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810643) (lf 139652204838996) (lf 1810643) (lf 1810643))) (node (node (lf 110512261243017) (lf 3211559) (lf 8781713105571002810380) (lf 110512261243017)) (node (lf 2751782921) (lf 954876381639639118) (lf 2751782921) (lf 2751782921)) (node (lf 114912455614661) (lf 1135017065582231580) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 7600977392753112088630) (lf 1892547) (lf 1892547))) (node (node (lf 26939175854093) (lf 3408225) (lf 855774099891798052) (lf 26939175854093)) (node (lf 130304007577765) (lf 837748699420852240) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929432590) (lf 7822320294045380313118) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 950340894362599432) (lf 16040943819) (lf 16040943819))) (node (node (lf 116558232961156) (lf 878304192119652376) (lf 6567833613938326896676) (lf 116558232961156)) (node (lf 1107989974220161174) (lf 7527046284777389129752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 102762089264516544363790356) (lf 113261241024556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 1098994318561935396) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 6272559594774731063308) (lf 10000343173)) (node (lf 1008894837821472912) (lf 109964249595956) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1581233) (lf 1144006672784883740) (lf 1581233) (lf 1581233)) (node (lf 6510321693) (lf 927843783054671924) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624254603) (lf 3359035) (lf 8781587005880947834894) (lf 13624254603)) (node (lf 97318121824393) (lf 6715299469142098378768) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443753096) (lf 7600815249972386922526) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7852564517) (lf 7822284280641524072506) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059469) (lf 3482023) (lf 882798996190953514) (lf 114908697059469)) (node (lf 3288670225) (lf 8264979093723850162192) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 113260972589096) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 950356287794053132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12282224791) (lf 10939170844) (lf 8707908128071660404772) (lf 12282224791)) (node (lf 434201) (lf 918817891967991832) (lf 434201) (lf 434201)) (node (lf 679959) (lf 7600977387255553949740) (lf 679959) (lf 679959)) (node (lf 17114783975) (lf 1098994319367241776) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11208302727) (lf 3326221) (lf 1071944681640542220) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 918841538581725238) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 102258474123292) (lf 125908377215173) (lf 125908377215173)) (node (lf 1040479) (lf 927853678659469364) (lf 1040479) (lf 1040479))) (node (node (lf 80999653353768227677749252) (lf 3293509) (lf 6493992585651732906004) (lf 80999653353768227677749252)) (node (lf 90068884532266470469812234) (lf 918813493921284112) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162573) (lf 138549069316126) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 7600959383852160712768) (lf 7449927719) (lf 7449927719))) (node (node (lf 114910844690577) (lf 3506557) (lf 1062947379332612146) (lf 114910844690577)) (node (lf 92487031301390908245950482) (lf 9372080975723843518480) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436448785) (lf 7527091329569755938856) (lf 5436448785) (lf 5436448785)) (node (lf 139654017663206) (lf 1062965520469164052) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7969714099905612644488) (lf 878301993499017246) (lf 7674728333653995716650) (lf 7969714099905612644488)) (node (lf 16845856947) (lf 7527109335172172431384) (lf 16845856947) (lf 16845856947)) (node (lf 2023623) (lf 112162400469046) (lf 2023623) (lf 2023623)) (node (lf 17114816755) (lf 6493884492663606050824) (lf 17114816755) (lf 17114816755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16980484317) (lf 6493992579054663139336) (lf 77978150488493595035746308)) (node (lf 1279072873654419468) (lf 1008913530458210348) (lf 9003074054247129382960) (lf 1279072873654419468)) (node (lf 34638576148511) (lf 9371873814539030609944) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 139650862661696) (lf 14564270233) (lf 14564270233))) (node (node (lf 110510650499207) (lf 3359007) (lf 8707655913298387664908) (lf 110510650499207)) (node (lf 1035927981128999074) (lf 1144021520621748288) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8486430125394151096454) (lf 1135009369000722460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 876647) (lf 7379562420672666271798) (lf 876647) (lf 876647))) (node (node (lf 113809185431687) (lf 3391829) (lf 9002866873271107174420) (lf 113809185431687)) (node (lf 97318390292645) (lf 7527046280379342618640) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7379535385880762466334) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 9298113886230101524552) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 29139004497941) (lf 1008913528579162128) (lf 1099008062188847212) (lf 29139004497941)) (node (lf 64324987297813) (lf 756688303771942936) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229187940496) (lf 9298086847040151207976) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577896691) (lf 950352990869733412) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 17114603713) (lf 8560226073697495678984) (lf 1089541)) (node (lf 8191210140077751713934) (lf 15033720928) (lf 9003074085033454960744) (lf 8191210140077751713934)) (node (lf 1144019871287689398) (lf 1008893184392282140) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1827027) (lf 837769590141796404) (lf 1827027) (lf 1827027))) (node (node (lf 7379454317793297612932) (lf 3195179) (lf 765699907113009166) (lf 7379454317793297612932)) (node (lf 26940786647049) (lf 1135023665269669972) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 1135019264605519900) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925283) (lf 7822347328837284118582) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398543) (lf 3514795) (lf 1062939682751217700) (lf 44533509398543)) (node (lf 11611185293) (lf 927820693310439440) (lf 11611185293) (lf 11611185293)) (node (lf 131405666967751) (lf 7822347315643144585246) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 950352988990685192) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677910023) (lf 918841536568459288) (lf 7010564478907416199204) (lf 1677910023)) (node (lf 4362526773) (lf 102264782405656) (lf 4362526773) (lf 4362526773)) (node (lf 134705007206549) (lf 139649520484396) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980628) (lf 950357389318963242) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 8707529812508821061644) (lf 11074117765)) (node (lf 303139) (lf 116559171977268) (lf 303139) (lf 303139)) (node (lf 614467) (lf 918828887084204060) (lf 614467) (lf 614467)) (node (lf 8389369933) (lf 1144016568389681204) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476885643) (lf 3211583) (lf 738678309751390228) (lf 11476885643)) (node (lf 128104984289445) (lf 7526956208386795044880) (lf 128104984289445) (lf 128104984289445)) (node (lf 99740291179273090748661770) (lf 94568603549726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241477) (lf 9371846811632964010042) (lf 15638241477) (lf 15638241477))) (node (node (lf 97317584773263) (lf 3375481) (lf 1098971778305130538) (lf 97317584773263)) (node (lf 97318390276241) (lf 7600923328666862616592) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535523155985) (lf 139649252048936) (lf 44535523155985) (lf 44535523155985)) (node (lf 1067481769849749676) (lf 1062926485121818636) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1677910037) (lf 107214866432028) (lf 9002812839971183280166) (lf 1677910037)) (node (lf 11511056562061215858712) (lf 1134990677303001112) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 974871) (lf 12214255668) (lf 974871) (lf 974871)) (node (lf 958569) (lf 1098994319501459506) (lf 958569) (lf 958569)))) (node (node (node (lf 13355835527) (lf 3408145) (lf 6567779557548658819084) (lf 13355835527)) (node (lf 125905692598437) (lf 1135014320695902262) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289221) (lf 113254932578332) (lf 117111747289221) (lf 117111747289221)) (node (lf 2089183) (lf 1144026463994478644) (lf 2089183) (lf 2089183))) (node (node (lf 112709673787531) (lf 3424585) (lf 9002749779680795328532) (lf 112709673787531)) (node (lf 837764100167843978) (lf 86871082516496) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827885064449117683724) (lf 864777994169122846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 8265060184905422045248) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 1044939577892864062) (lf 7674638256168252850316)) (node (lf 133603213631667) (lf 83566373601304) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223377) (lf 7084387486198430908456) (lf 6510223377) (lf 6510223377)) (node (lf 7449976937) (lf 116009886548010) (lf 7449976937) (lf 7449976937))) (node (node (lf 972865490711117960) (lf 900827138461597726) (lf 9002947950159027896362) (lf 972865490711117960)) (node (lf 12953542829) (lf 9371783742546483036184) (lf 12953542829) (lf 12953542829)) (node (lf 1777753) (lf 138550679928886) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501134010) (lf 7674485120582419595272) (lf 9372081034555501134010) (lf 9372081034555501134010))))) (node (node (node (node (lf 1335429) (lf 14093884496544365527102) (lf 6494001586253917896712) (lf 1335429)) (node (lf 10551960982613777399822) (lf 548916) (lf 9003074055346641010738) (lf 10551960982613777399822)) (node (lf 11732696719620923932726) (lf 9298167903037351002136) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 761883) (lf 113263388508236) (lf 761883) (lf 761883))) (node (node (lf 84122371432581) (lf 3490079) (lf 8707664920497642422284) (lf 84122371432581)) (node (lf 1384489) (lf 1008916280780783688) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 927847081589604380) (lf 44535120437257) (lf 44535120437257)) (node (lf 106994141370981130044981282) (lf 9298023804341949300790) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 711647915559436422) (lf 3539285) (lf 8781587009179482718228) (lf 711647915559436422)) (node (lf 11611234469) (lf 102264245534736) (lf 11611234469) (lf 11611234469)) (node (lf 8707800064226900869260) (lf 7379562407478526738462) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 9298167931624653324364) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801187861) (lf 878296495538143256) (lf 8560036937906308562980) (lf 46732801187861)) (node (lf 4228309031) (lf 7822176175558769311768) (lf 4228309031) (lf 4228309031)) (node (lf 679955) (lf 9298167911833444024360) (lf 679955) (lf 679955)) (node (lf 16846315699) (lf 950357388916310052) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 4630585349) (lf 139654889996480) (lf 8707908112678497615880) (lf 4630585349)) (node (lf 106113677910161) (lf 17047249022) (lf 106113677910161) (lf 106113677910161)) (node (lf 175926223028272) (lf 92362466721820) (lf 175926223028272) (lf 175926223028272)) (node (lf 1728667) (lf 927841584031383604) (lf 1728667) (lf 1728667))) (node (node (lf 1006739467) (lf 3178801) (lf 1098966279539032078) (lf 1006739467)) (node (lf 57727112224777) (lf 1135030264486920288) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 1135023662652096540) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876069) (lf 9298113876334496874550) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398537) (lf 3342691) (lf 792724804620124198) (lf 44533509398537)) (node (lf 8707655931444491223180) (lf 1143993478645448720) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 113813078204559) (lf 9371900839435329765406) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389500973) (lf 1044951121154342920) (lf 8389500973) (lf 8389500973))) (node (node (lf 3691241495) (lf 1144003925751349272) (lf 8707664933691781955620) (lf 3691241495)) (node (lf 4362526745) (lf 116558433779736) (lf 4362526745) (lf 4362526745)) (node (lf 9003002018649834406036) (lf 927836086473228332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980628) (lf 1044951123436044330) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 13221798021) (lf 3211529) (lf 765699906978791436) (lf 13221798021)) (node (lf 1351843) (lf 138549404860468) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 12885426204) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 954868679756480564) (lf 15101305037) (lf 15101305037))) (node (node (lf 15944059559947) (lf 3440961) (lf 801728704534691860) (lf 15944059559947)) (node (lf 1044931881915957412) (lf 711647907975233552) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15772278987) (lf 100066161770526) (lf 15772278987) (lf 15772278987)) (node (lf 15906676901) (lf 9298086856935755857978) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316510998665) (lf 3506553) (lf 936845490254381104) (lf 97316510998665)) (node (lf 97318323159184) (lf 8265042144118633463824) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510223439) (lf 900812289283096616) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 116009215361044) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 116559171977244) (lf 6567833617236861780010) (lf 88520954929301)) (node (lf 11585104751532957909018) (lf 7379517368183718068248) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777863) (lf 13690830900) (lf 1777863) (lf 1777863)) (node (lf 8523849851) (lf 1098994320709419076) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1122313) (lf 3178773) (lf 9002749775282748817420) (lf 1122313)) (node (lf 8412490009117514285188) (lf 954870335869190202) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 139646432870428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 1008922871206674484) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552868493) (lf 3375437) (lf 6494019607249497178132) (lf 112711552868493)) (node (lf 1053944578863022218) (lf 7379409277394614468624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306155323595) (lf 954849988058710046) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 8265069192104676802624) (lf 15503777959) (lf 15503777959))) (node (node (lf 3422724115) (lf 3539327) (lf 936856485370658884) (lf 3422724115)) (node (lf 1089971177395601554) (lf 918817891967795224) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858316945) (lf 7527136365566029725736) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449944113) (lf 122607493185586) (lf 7449944113) (lf 7449944113))) (node (node (lf 3959676955) (lf 837761900606865448) (lf 7674647272159237783600) (lf 3959676955)) (node (lf 12886425772) (lf 7822284261949826400280) (lf 12886425772) (lf 12886425772)) (node (lf 5973385241) (lf 112162668904506) (lf 5973385241) (lf 5973385241)) (node (lf 1711436586065756252) (lf 7674512142180183867400) (lf 1711436586065756252) (lf 1711436586065756252))))) (node (node (node (node (lf 1335431) (lf 17114816751) (lf 7674638242969750470664) (lf 1335431)) (node (lf 105014166282395) (lf 12483584058) (lf 8560226106682844512324) (lf 105014166282395)) (node (lf 106115691372703) (lf 10603446300) (lf 106115691372703) (lf 106115691372703)) (node (lf 614427) (lf 116562057658446) (lf 614427) (lf 614427))) (node (node (lf 110512261111941) (lf 3227941) (lf 8707800028486463782924) (lf 110512261111941)) (node (lf 57727112241189) (lf 954875284275494988) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135164195684672269221896) (lf 918844280247222300) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876163) (lf 7822320307239519846454) (lf 1876163) (lf 1876163))) (node (node (lf 927828394321764486) (lf 3391835) (lf 747687708834709540) (lf 927828394321764486)) (node (lf 15906218155) (lf 123154966773776) (lf 15906218155) (lf 15906218155)) (node (lf 61028197556239) (lf 8265006123018195828766) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846266603) (lf 9372081009808703979598) (lf 16846266603) (lf 16846266603))) (node (node (lf 83572884127876) (lf 89620398637080) (lf 7010528450110397169700) (lf 83572884127876)) (node (lf 105015642742935) (lf 94568200896536) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728659) (lf 102266124582956) (lf 1728659) (lf 1728659)) (node (lf 7852679253) (lf 1044957720103157796) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 7674485122781442850828) (lf 2483200005)) (node (lf 123705863905425) (lf 107214866432052) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691323553) (lf 900812289282998300) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224371956932425629850) (lf 1144014369366392884) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 5033287691) (lf 3195187) (lf 7674638246268285353998) (lf 5033287691)) (node (lf 7046766601) (lf 6198790635077291409424) (lf 7046766601) (lf 7046766601)) (node (lf 7969930299079227113608) (lf 756691602306826270) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852630117) (lf 9372080996614564446262) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605734408) (lf 3375473) (lf 1098969579281874982) (lf 10035389090457605734408)) (node (lf 4362477613) (lf 8264961079325340647440) (lf 4362477613) (lf 4362477613)) (node (lf 8191291231262545068174) (lf 100066832859176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127639757) (lf 950340894631034892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12282175639) (lf 107213658325020) (lf 7674728330355460833316) (lf 12282175639)) (node (lf 450585) (lf 819738698689445912) (lf 450585) (lf 450585)) (node (lf 729159) (lf 1144008871808237612) (lf 729159) (lf 729159)) (node (lf 974903) (lf 950367285326413872) (lf 974903) (lf 974903)))) (node (node (node (lf 2617319431) (lf 3178765) (lf 882793497290637324) (lf 2617319431)) (node (lf 1351717) (lf 878304194132918326) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 15033171996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353229) (lf 918844280247222324) (lf 16980353229) (lf 16980353229))) (node (node (lf 24740957921293) (lf 3178821) (lf 1062937482922655764) (lf 24740957921293)) (node (lf 1400875) (lf 819734300642738192) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 112160789856286) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 9298167921729048674362) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114910844559501) (lf 3391869) (lf 1098975076840013872) (lf 114910844559501)) (node (lf 1466419) (lf 9371864802941729341456) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1134999473396023336) (lf 5436448841) (lf 5436448841)) (node (lf 8523735119) (lf 950352989795991572) (lf 8523735119) (lf 8523735119))) (node (node (lf 119307817394325) (lf 139651063988252) (lf 9002803834970951778346) (lf 119307817394325)) (node (lf 12819325099) (lf 9297978751853001097240) (lf 12819325099) (lf 12819325099)) (node (lf 2023635) (lf 16912449588) (lf 2023635) (lf 2023635)) (node (lf 17114833147) (lf 1071984262045827155) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 79790579942186610048679940) (lf 3408153) (lf 7010528436916257636364) (lf 79790579942186610048679940)) (node (lf 56628540137479) (lf 900825489529700416) (lf 56628540137479) (lf 56628540137479)) (node (lf 1630279) (lf 1008906378532012060) (lf 1630279) (lf 1630279)) (node (lf 15101305041) (lf 1144037459110920244) (lf 15101305041) (lf 15101305041))) (node (node (lf 918828891447050372) (lf 3359055) (lf 9002776801278559600660) (lf 918828891447050372)) (node (lf 59926672416811) (lf 9371657637358869921808) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 6863008537417445982238) (lf 130305886871693) (lf 130305886871693)) (node (lf 860233) (lf 9371900858127027437632) (lf 860233) (lf 860233))) (node (node (lf 12013707411) (lf 89619861766160) (lf 1044949473497514064) (lf 12013707411)) (node (lf 3557187605) (lf 1143997876691763224) (lf 3557187605) (lf 3557187605)) (node (lf 123709085556937) (lf 9371810772940340330536) (lf 123709085556937) (lf 123709085556937)) (node (lf 7047094321) (lf 127557510103144) (lf 7047094321) (lf 7047094321))) (node (node (lf 12550627475) (lf 927833893154439208) (lf 7674701315354766327856) (lf 12550627475)) (node (lf 16912957612) (lf 7527172385566955733016) (lf 16912957612) (lf 16912957612)) (node (lf 729161) (lf 138550948364346) (lf 729161) (lf 729161)) (node (lf 16980599029) (lf 765699906710355976) (lf 16980599029) (lf 16980599029)))))) (node (node (node (node (node (lf 90119) (lf 2072797) (lf 1062937482117349384) (lf 90119)) (node (lf 1279072873654468628) (lf 878301994438541356) (lf 9002947953457562779696) (lf 1279072873654468628)) (node (lf 69823350956091) (lf 9298077831044803428376) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368537) (lf 116561118134336) (lf 14564368537) (lf 14564368537))) (node (node (lf 79791760605869320014209028) (lf 3473693) (lf 6567833600744187363340) (lf 79791760605869320014209028)) (node (lf 100616656707719) (lf 954870336271843392) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 918836583665713180) (lf 13490512007) (lf 13490512007)) (node (lf 8302034753247350751392) (lf 7600896327959819272246) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 87420906365067) (lf 3539279) (lf 9002803822876323872788) (lf 87420906365067)) (node (lf 59926672416805) (lf 6715389541134645952528) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 9297978755151535980574) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 8265069196502723313736) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 15944596496403) (lf 878307490117713936) (lf 1071984265401319528) (lf 15944596496403)) (node (lf 3557072917) (lf 7822131139562495524888) (lf 3557072917) (lf 3557072917)) (node (lf 941365585509941392) (lf 7600977385056530694184) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1990771) (lf 134151156957267) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1335443) (lf 9408965512754617893054) (lf 7674701293364533772296) (lf 1335443)) (node (lf 8191210140627843104918) (lf 13691805772) (lf 8781695128555888640080) (lf 8191210140627843104918)) (node (lf 140200551866527) (lf 918821190502694940) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810635) (lf 138553498501216) (lf 1810635) (lf 1810635))) (node (node (lf 6198790635083801870468) (lf 3227943) (lf 9003074034455920082956) (lf 6198790635083801870468)) (node (lf 7046766631) (lf 1008919579315667022) (lf 7046766631) (lf 7046766631)) (node (lf 128106595147973) (lf 927853678659469340) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892515) (lf 8265060179407863906358) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898509) (lf 3440993) (lf 882795697656070180) (lf 44531361898509)) (node (lf 11879686285) (lf 864770297587728400) (lf 11879686285) (lf 11879686285)) (node (lf 100949364644899552838074382) (lf 9298059819944828796958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 116009215262728) (lf 16040943787) (lf 16040943787))) (node (node (lf 116558434312324) (lf 864780748853870616) (lf 8560081973902582349860) (lf 116558434312324)) (node (lf 1107986125593821334) (lf 9371720692151699734552) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 102762974726248130400632852) (lf 116559775957036) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 1099000915631702052) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 6493920523659648335884) (lf 11074084997)) (node (lf 1008911880453079192) (lf 112161125400628) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581217) (lf 11543085084) (lf 1581217) (lf 1581217)) (node (lf 6241820749) (lf 954865381221548084) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3391803) (lf 9002947934765865107470) (lf 10403045515)) (node (lf 128104984289447) (lf 6862873421732043227152) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663051) (lf 8264898036627138740254) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 8265006138411358617658) (lf 6778560549) (lf 6778560549))) (node (node (lf 88520417992841) (lf 3506545) (lf 936842191719497770) (lf 88520417992841)) (node (lf 4362477585) (lf 9371783738148436525072) (lf 4362477585) (lf 4362477585)) (node (lf 44535523156041) (lf 116559507521576) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 950357387305697292) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12282159239) (lf 13086654492) (lf 9003074047650059616292) (lf 12282159239)) (node (lf 532521) (lf 927825091356950552) (lf 532521) (lf 532521)) (node (lf 778263) (lf 8265060173910305767468) (lf 778263) (lf 778263)) (node (lf 17114783927) (lf 950367285460631602) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13355786375) (lf 3244303) (lf 1098966279404814348) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 954870335600754742) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111478853765) (lf 105557411659804) (lf 117111478853765) (lf 117111478853765)) (node (lf 778271) (lf 954875276826345524) (lf 778271) (lf 778271))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 6567779561946705330196) (lf 81000834017446539126980612)) (node (lf 10994736881380117200906) (lf 927820693310242832) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928551661581) (lf 139648580960286) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 8265042170506912530496) (lf 16040927463) (lf 16040927463))) (node (node (lf 6493974569610265067656) (lf 3539325) (lf 1098976176351641650) (lf 6493974569610265067656)) (node (lf 92487031319405306755432466) (lf 756688302966538264) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223433) (lf 8264961092519480180776) (lf 6510223433) (lf 6510223433)) (node (lf 131407344877774) (lf 116009483894820) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 972865490711134356) (lf 837759151492251678) (lf 8560172049193664806954) (lf 972865490711134356)) (node (lf 12550758555) (lf 7600896311467144855576) (lf 12550758555) (lf 12550758555)) (node (lf 1630359) (lf 113261912113206) (lf 1630359) (lf 1630359)) (node (lf 17114816699) (lf 7674476113383164837896) (lf 17114816699) (lf 17114816699))))) (node (node (node (node (lf 1106053) (lf 2089087) (lf 6567779555349635563528) (lf 1106053)) (node (lf 1302559) (lf 1135014320024813612) (lf 9002893911361545863218) (lf 1302559)) (node (lf 69823216705591) (lf 8265096191712208519192) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627771322520) (lf 112163608428616) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 92919001325703) (lf 3408159) (lf 8781442889593360089100) (lf 92919001325703)) (node (lf 1035920284480454790) (lf 918844288233209928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 1144016568389681180) (lf 1646665) (lf 1646665)) (node (lf 942183) (lf 7527136373262611120182) (lf 942183) (lf 942183))) (node (node (lf 113810124972175) (lf 3424597) (lf 9002893894868871446548) (lf 113810124972175)) (node (lf 11879686315) (lf 9371720687753653223440) (lf 11879686315) (lf 11879686315)) (node (lf 130306960629901) (lf 7527109338470707314718) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108541313192) (lf 9371900862525073948744) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 46731190542357) (lf 1135014318145765392) (lf 1099009161700474990) (lf 46731190542357)) (node (lf 1499191) (lf 6715371531134182948888) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 9371873823335123632168) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 1004396186398179364) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 872488965) (lf 16980385985) (lf 8707800026287440527368) (lf 872488965)) (node (lf 88521357598865) (lf 15033983072) (lf 88521357598865) (lf 88521357598865)) (node (lf 1144019871287689374) (lf 1134993975837704220) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1827019) (lf 864791188308672564) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793767399558) (lf 3244331) (lf 792721504877281294) (lf 7379454317793767399558)) (node (lf 57727649128485) (lf 1135023667417153620) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 954876376337989660) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990851) (lf 9298086854736732602422) (lf 1990851) (lf 1990851))) (node (node (lf 26939175837705) (lf 3539297) (lf 1071946882005975076) (lf 26939175837705)) (node (lf 15906218149) (lf 954842291477315600) (lf 15906218149) (lf 15906218149)) (node (lf 114912858267791) (lf 9298086841542593069086) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 950357387037261832) (lf 1941613) (lf 1941613))) (node (node (lf 3691192343) (lf 954870333587488792) (lf 7231925407792333471780) (lf 3691192343)) (node (lf 3691421737) (lf 105563317338136) (lf 3691421737) (lf 3691421737)) (node (lf 134704470204565) (lf 837764092583641132) (lf 134704470204565) (lf 134704470204565)) (node (lf 138554908754148) (lf 950363986388828202) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 9002677717688710758412) (lf 13221601413)) (node (lf 319523) (lf 116561319460916) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 426012) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 900825483422728244) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624500363) (lf 3350935) (lf 747685509006147604) (lf 13624500363)) (node (lf 128104447385737) (lf 7600743184681767469072) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 774706000816341022) (lf 13893214411) (lf 13893214411)) (node (lf 15638241445) (lf 8265060181606887161914) (lf 15638241445) (lf 15638241445))) (node (node (lf 114909770817679) (lf 3408249) (lf 801737501433020464) (lf 114909770817679)) (node (lf 106114751766673) (lf 9298023783451228373008) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412361) (lf 819747494782468136) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930401964) (lf 1062965519932293132) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1677910025) (lf 107215269134364) (lf 8560226090190170095654) (lf 1677910025)) (node (lf 1531963) (lf 1143997876691959832) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 12482723892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 958553) (lf 1099000916571226162) (lf 958553) (lf 958553)))) (node (node (node (lf 11208417415) (lf 3457297) (lf 7010501415318493364236) (lf 11208417415)) (node (lf 125905424130181) (lf 878307492936286266) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907840311429) (lf 116553870114844) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826975) (lf 954876376337989684) (lf 1826975) (lf 1826975))) (node (node (lf 112711552835723) (lf 3457353) (lf 6272640663966070390804) (lf 112711552835723)) (node (lf 1053944578930204834) (lf 711647909451644944) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947084) (lf 900806791724957726) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 9298077853035035983936) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252850312) (lf 3441023) (lf 1062953976402378814) (lf 7674638256168252850312)) (node (lf 133602945163411) (lf 837753097467166744) (lf 133602945163411) (lf 133602945163411)) (node (lf 101553310987325458780586000) (lf 8264979106917989695528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449976913) (lf 122606956314666) (lf 7449976913) (lf 7449976913))) (node (node (lf 1269787) (lf 954870333990141982) (lf 8707908131370195288106) (lf 1269787)) (node (lf 16980123835) (lf 7379562404179991855128) (lf 16980123835) (lf 16980123835)) (node (lf 6510288981) (lf 139650191573046) (lf 6510288981) (lf 6510288981)) (node (lf 2072701) (lf 8781289765007005958152) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 14093884494345342271550) (lf 7674593206973476683784) (lf 1597573)) (node (lf 10551960982613777367054) (lf 1597492) (lf 9003083062545895768114) (lf 10551960982613777367054)) (node (lf 106115691405495) (lf 9371954879332323426328) (lf 106115691405495) (lf 106115691405495)) (node (lf 680011) (lf 116561923440716) (lf 680011) (lf 680011))) (node (node (lf 92918464454789) (lf 3522847) (lf 9002812825677532119052) (lf 92918464454789)) (node (lf 26940786663461) (lf 1135017070347386952) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259970569) (lf 954868679756480540) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 9371810780636921724982) (lf 1892581) (lf 1892581))) (node (node (lf 7600770206283894702214) (lf 3359063) (lf 9002947938064399990804) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 105562780467216) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 7527136360068471586846) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960491) (lf 9372081008709192351820) (lf 7449960491) (lf 7449960491))) (node (node (lf 83418980840614172431630340) (lf 10939990040) (lf 9002758795676143108132) (lf 83418980840614172431630340)) (node (lf 34638307680295) (lf 8264898033328603856920) (lf 34638307680295) (lf 34638307680295)) (node (lf 1745107) (lf 9372080988917983051816) (lf 1745107) (lf 1745107)) (node (lf 9224480056519836713138) (lf 1004400584444756004) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409392645) (lf 139654889996480) (lf 9003074032256896827400) (lf 1409392645)) (node (lf 123705863954577) (lf 100059182432291) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575601) (lf 819747494782369820) (lf 12953575601) (lf 12953575601)) (node (lf 2056395) (lf 954863182198259764) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3211569) (lf 6567779558648170446862) (lf 2885787659)) (node (lf 3288670217) (lf 1144037463741677664) (lf 3288670217) (lf 3288670217)) (node (lf 128106595131529) (lf 1144030862041055260) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315726437) (lf 9371900852629469298742) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389073414974177288) (lf 3178861) (lf 855775199403425830) (lf 10035389073414974177288)) (node (lf 1450033) (lf 6863008529720864587792) (lf 1450033) (lf 1450033)) (node (lf 131405532717199) (lf 9298167906335885885470) (lf 131405532717199) (lf 131405532717199)) (node (lf 7315497005) (lf 1044957718224109576) (lf 7315497005) (lf 7315497005))) (node (node (lf 10268893331) (lf 1144021517937393688) (lf 8781451909986754379812) (lf 10268893331)) (node (lf 532535) (lf 123155503644696) (lf 532535) (lf 532535)) (node (lf 9002984002601856041108) (lf 954857684640104492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 138554908639444) (lf 1062965521945559082) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 7231862348606289805445) (lf 3227913) (lf 792721504743063564) (lf 7231862348606289805445)) (node (lf 1368227) (lf 138551552344116) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 13422362652) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980386013) (lf 1008911876090232884) (lf 16980386013) (lf 16980386013))) (node (node (lf 24740957888523) (lf 3506497) (lf 855771900063236116) (lf 24740957888523)) (node (lf 1044928033423917192) (lf 756683904920027152) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893197963) (lf 102265185058846) (lf 13893197963) (lf 13893197963)) (node (lf 16443547845) (lf 9371873833230728282170) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697043081) (lf 3187075) (lf 1044931881311469616) (lf 114908697043081)) (node (lf 105564995944592) (lf 9298059812248247402512) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750412305) (lf 927833887449972776) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735147) (lf 950349691261059092) (lf 8523735147) (lf 8523735147))) (node (node (lf 84122774184073) (lf 116561319460892) (lf 7231916403891613597738) (lf 84122774184073)) (node (lf 11585104751532957843482) (lf 7527091320773662916632) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2023641) (lf 13825065012) (lf 2023641) (lf 2023641)) (node (lf 8389615675) (lf 1062965524495695952) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 22541666230281) (lf 3227925) (lf 9002758782482003574796) (lf 22541666230281)) (node (lf 1026913085091496068) (lf 1008913531397734458) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 837769590141796380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 1135023662652096564) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 774698310208405636) (lf 3391821) (lf 6567806583544469602324) (lf 774698310208405636)) (node (lf 1417261) (lf 7600770206279531741200) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1008893184392462366) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 9371873836529263165504) (lf 1908841) (lf 1908841))) (node (node (lf 82814444134824463330082835) (lf 878285499884830736) (lf 1044942876427747396) (lf 82814444134824463330082835)) (node (lf 1089973376418857106) (lf 927825091356753944) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573321) (lf 7600923341861002149928) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315726417) (lf 107762877620292) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671579283) (lf 864783498371137576) (lf 8560090987698906873904) (lf 10671579283)) (node (lf 138551351525548) (lf 8265006119719660945432) (lf 138551351525548) (lf 138551351525548)) (node (lf 6510288969) (lf 113262180548666) (lf 6510288969) (lf 6510288969)) (node (lf 1711436586065690716) (lf 9002677715489687502856) (lf 1711436586065690716) (lf 1711436586065690716))))) (node (node (node (node (lf 1597575) (lf 17114816703) (lf 8560081958509419560968) (lf 1597575)) (node (lf 105014166282383) (lf 13087752250) (lf 8707800059272789360708) (lf 105014166282383)) (node (lf 140200686117047) (lf 86864908501020) (lf 140200686117047) (lf 140200686117047)) (node (lf 1007643) (lf 138552290541646) (lf 1007643) (lf 1007643))) (node (node (lf 92919001391241) (lf 3309861) (lf 8781587004781436207116) (lf 92919001391241)) (node (lf 3288670247) (lf 1008918479804039244) (lf 3288670247) (lf 3288670247)) (node (lf 99135754527523827993837576) (lf 927851479636181020) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876131) (lf 8265042165009354391606) (lf 1876131) (lf 1876131))) (node (node (lf 927828394254614662) (lf 3490139) (lf 765702107344224292) (lf 927828394254614662)) (node (lf 130303739125901) (lf 138548129792016) (lf 130303739125901) (lf 130303739125901)) (node (lf 100949364644900102929465414) (lf 9298023791147809767454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 9298167936022699835476) (lf 15906726091) (lf 15906726091))) (node (node (lf 954846693886673028) (lf 83567380430872) (lf 7674611236765148987428) (lf 954846693886673028)) (node (lf 135802505322663) (lf 774702702281457688) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 105564659515436) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 1062965521542905892) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 720657313635139596) (lf 4630683653)) (node (lf 123708011454617) (lf 105557411659811) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575601) (lf 918826688060915740) (lf 12953575601) (lf 12953575601)) (node (lf 6510321749) (lf 864793387331960884) (lf 6510321749) (lf 6510321749))) (node (node (lf 9597722763) (lf 3227955) (lf 8560081961807954444302) (lf 9597722763)) (node (lf 97318121824421) (lf 6346364587667236257808) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 6715371534432717832222) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693637) (lf 7379562422871689527354) (lf 7315693637) (lf 7315693637))) (node (node (lf 79724190736521) (lf 3408241) (lf 792727003643379754) (lf 79724190736521)) (node (lf 3288702993) (lf 9297978747454954586128) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 102265856147496) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127639725) (lf 116009215295500) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671546515) (lf 107213926793244) (lf 8560172045895129923620) (lf 10671546515)) (node (lf 4362510377) (lf 837753097467363352) (lf 4362510377) (lf 4362510377)) (node (lf 974937) (lf 9371765739143089799212) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 950373882396278832) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617368583) (lf 3195149) (lf 936836692819181580) (lf 2617368583)) (node (lf 29140078370853) (lf 864791194952532022) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 16912449564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1135030266232471756) (lf 954873077803057204) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 42333143965709) (lf 3195205) (lf 1071944682177413140) (lf 42333143965709)) (node (lf 10994520700901422022666) (lf 837748699420655632) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928820162635) (lf 113260301500446) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892455) (lf 9371954898024021098554) (lf 1892455) (lf 1892455))) (node (node (lf 97317584773257) (lf 3416479) (lf 855781796473192498) (lf 97317584773257)) (node (lf 32439284441139) (lf 9298086833846011674640) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535388905489) (lf 1144006672784982056) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485263) (lf 950356288330924052) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119307280490633) (lf 756694358199435294) (lf 8707664936990316838954) (lf 119307280490633)) (node (lf 12819325083) (lf 9371765728147973521432) (lf 12819325083) (lf 12819325083)) (node (lf 1728663) (lf 17046683700) (lf 1728663) (lf 1728663)) (node (lf 16980599027) (lf 1099008065611399276) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79791760533807327459983364) (lf 3424537) (lf 7231889365801174908940) (lf 79791760533807327459983364)) (node (lf 10846928731713944436742) (lf 900827140743299136) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302198343) (lf 1135007169977434140) (lf 5302198343) (lf 5302198343)) (node (lf 15101304993) (lf 1144052852273938484) (lf 15101304993) (lf 15101304993))) (node (node (lf 918828891648401540) (lf 3408207) (lf 6567833605142233874452) (lf 918828891648401540)) (node (lf 24741897609229) (lf 756683905725431824) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 7084369466302363254814) (lf 130306155323589) (lf 130306155323589)) (node (lf 860201) (lf 7600977402648716738632) (lf 860201) (lf 860201))) (node (node (lf 12013723795) (lf 107212047810576) (lf 1062963872007028816) (lf 12013723795)) (node (lf 7852171315) (lf 86871619387416) (lf 7852171315) (lf 7852171315)) (node (lf 114912724066449) (lf 7527172394363048755240) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657385143260479568) (lf 127558315409512) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12550627467) (lf 1008898686447255592) (lf 8707718983484380266544) (lf 12550627467)) (node (lf 16913006764) (lf 7600959361861928157208) (lf 16913006764) (lf 16913006764)) (node (lf 5973286937) (lf 139650460008506) (lf 5973286937) (lf 5973286937)) (node (lf 16980599021) (lf 792721504474628104) (lf 16980599021) (lf 16980599021)))))) (node (node (node (node (node (lf 155655) (lf 16980549869) (lf 1098966279136378888) (lf 155655)) (node (lf 1279072873654468620) (lf 918841537910636588) (lf 8707908134668730171440) (lf 1279072873654468620)) (node (lf 35738356211743) (lf 9371864807339775852568) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 123158187999296) (lf 15101272265) (lf 15101272265))) (node (node (lf 84122371432583) (lf 3490077) (lf 7231916387398939181068) (lf 84122371432583)) (node (lf 127005875314855) (lf 1008913531800387648) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 927843783054671900) (lf 15503843527) (lf 15503843527)) (node (lf 843877) (lf 8264979114614571089974) (lf 843877) (lf 843877))) (node (node (lf 113809185431691) (lf 3342673) (lf 8707664924895688933396) (lf 113809185431691)) (node (lf 59926672416781) (lf 6862963493724590800912) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 9371765731446508404766) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 9298086864632337252424) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46731190509587) (lf 900827137522073616) (lf 1099005863165591656) (lf 46731190509587)) (node (lf 7852171301) (lf 9297870665461944008728) (lf 7852171301) (lf 7852171301)) (node (lf 1008921229322190992) (lf 9298077839840896450600) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7852679219) (lf 134154579869812) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597587) (lf 17114833121) (lf 8707718961494147710984) (lf 1597587)) (node (lf 8191210140627843104910) (lf 13826023502) (lf 9003056057440805912656) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 927828389891653660) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056413) (lf 139653010145376) (lf 2056413) (lf 2056413))) (node (node (lf 7379382255801213173892) (lf 3309863) (lf 738678309348737038) (lf 7379382255801213173892)) (node (lf 57727112241161) (lf 1008922875703066708) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 954875276826345500) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990891) (lf 9298077847537477845046) (lf 1990891) (lf 1990891))) (node (node (lf 26939175854089) (lf 3473761) (lf 936838893184614436) (lf 26939175854089)) (node (lf 15906250925) (lf 900799095143563280) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967755) (lf 9371846796239801221150) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 950349690455752712) (lf 16846250155) (lf 16846250155))) (node (node (lf 1237015) (lf 878307490654584856) (lf 8707655926492527198244) (lf 1237015)) (node (lf 1107989974220062870) (lf 10200973336) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704738771141) (lf 123156845821996) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576213) (lf 950352991003951142) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221568645) (lf 3293443) (lf 6567707499954620760076) (lf 13221568645)) (node (lf 1008911880453079184) (lf 112163272884276) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953460897) (lf 94561490010140) (lf 12953460897) (lf 12953460897)) (node (lf 8389369941) (lf 1008908577555300404) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3506491) (lf 9003056021156922195982) (lf 11476787339)) (node (lf 128104447402121) (lf 7084234350616960499728) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 9297915704756752678942) (lf 5302231115) (lf 5302231115)) (node (lf 15906709733) (lf 9371810782835944980538) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316511015049) (lf 3391859) (lf 1044928582776586282) (lf 97316511015049)) (node (lf 11215908654132547092496) (lf 7379562399781945344016) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412365) (lf 123156577386536) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598604) (lf 950367282910494732) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 6715326495144419672198) (lf 100066497314844) (lf 9002776811174164250662) (lf 6715326495144419672198)) (node (lf 532505) (lf 954846689523826712) (lf 532505) (lf 532505)) (node (lf 974919) (lf 9371900847131911159852) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 1044951123972915250) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10134610055) (lf 3326223) (lf 6272631652368769122316) (lf 10134610055)) (node (lf 88255274414894044026257412) (lf 1008906383028650038) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 109955995041820) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843423) (lf 1008918473160097844) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017453136196747268) (lf 3375433) (lf 7674584206371291693076) (lf 81000834017453136196747268)) (node (lf 102815948431499) (lf 1008885487810871312) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114947140) (lf 819741997224329246) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 7600977398250670227520) (lf 16577798375) (lf 16577798375))) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 882809991307231294) (lf 7674566190327676371080)) (node (lf 92487031319406406267060242) (lf 774702701744455704) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 53331750363153) (lf 9297978760649094119464) (lf 53331750363153) (lf 53331750363153)) (node (lf 139654017663182) (lf 122606553661476) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 972861642219094152) (lf 864780749256523806) (lf 8707746001783609655338) (lf 972861642219094152)) (node (lf 16845856939) (lf 8264979098121896673304) (lf 16845856939) (lf 16845856939)) (node (lf 2023575) (lf 116560447045686) (lf 2023575) (lf 2023575)) (node (lf 16846315707) (lf 720654014831771656) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529118) (lf 7674584199774221926408) (lf 1138821)) (node (lf 10551960965571011592206) (lf 426019) (lf 9002947954557074407474) (lf 10551960965571011592206)) (node (lf 69823216705567) (lf 9298113859841822457880) (lf 69823216705567) (lf 69823216705567)) (node (lf 761931) (lf 116561655005256) (lf 761931) (lf 761931))) (node (node (lf 110511187370119) (lf 3440927) (lf 9002803818478277361676) (lf 110511187370119)) (node (lf 8486322021408760414342) (lf 927851487487967304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 900825483422728220) (lf 40136939708425) (lf 40136939708425)) (node (lf 843843) (lf 7600923349557583544374) (lf 843843) (lf 843843))) (node (node (lf 113810124955787) (lf 3473749) (lf 8560226080294565445652) (lf 113810124955787)) (node (lf 97318390292621) (lf 9664102416) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 8264979101420431556638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108407095464) (lf 9372081006510169096264) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 46732801155093) (lf 1144021517400522768) (lf 6494001601647080685604) (lf 46732801155093)) (node (lf 4228309043) (lf 7084306412609045069848) (lf 4228309043) (lf 4228309043)) (node (lf 680003) (lf 8265096200508301541416) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 950356289404665892) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 17047716064) (lf 8781587002582412951560) (lf 1409359877)) (node (lf 106113677910169) (lf 16912769148) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 1144001175226662940) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 900819985864507444) (lf 1728715) (lf 1728715))) (node (node (lf 7379454317793767399556) (lf 3309867) (lf 1044923084010487822) (lf 7379454317793767399556)) (node (lf 2751766537) (lf 1144030864524427348) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035269) (lf 1008919572671741980) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990819) (lf 9371873831031705026614) (lf 1990819) (lf 1990819))) (node (node (lf 44531361882121) (lf 3228003) (lf 1098968479770247204) (lf 44531361882121)) (node (lf 130303739076749) (lf 1008885487811067920) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 8265096195010743402526) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501035) (lf 950373879711924232) (lf 8389501035) (lf 8389501035))) (node (node (lf 2080563219) (lf 1008913529116033048) (lf 7674647265562168016932) (lf 2080563219)) (node (lf 3691421721) (lf 109961363914776) (lf 3691421721) (lf 3691421721)) (node (lf 9003002018649834406084) (lf 900814488306352172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 138554908754132) (lf 950367284923760682) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 738678309214519308) (lf 11074183301)) (node (lf 352291) (lf 123156241842228) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 12214255644) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 918839882200645684) (lf 8389369885) (lf 8389369885))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 765699907515662356) (lf 7453250302387237781643)) (node (lf 128104984289417) (lf 9297843639466133225488) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772262603) (lf 7527046288075924013086) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 9298077849736501100602) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559503) (lf 3424633) (lf 855780696961564720) (lf 114910844559503)) (node (lf 106114751733905) (lf 7527172381168909221904) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436465225) (lf 837761893560385576) (lf 5436465225) (lf 5436465225)) (node (lf 9298226494919463764140) (lf 1098994316951322636) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677893641) (lf 109964249595932) (lf 8781587019075087368230) (lf 1677893641)) (node (lf 34638576115755) (lf 6863008534118911098904) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777875) (lf 12885426228) (lf 1777875) (lf 1777875)) (node (lf 1693418338862825560) (lf 950373883738456132) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13356032135) (lf 3522833) (lf 7674584201973245181964) (lf 13356032135)) (node (lf 774711505958748292) (lf 900827140340645946) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 125908377182341) (lf 123151745187868) (lf 125908377182341) (lf 125908377182341)) (node (lf 1843297) (lf 1135020364117164084) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 3490121) (lf 8781397857995132813332) (lf 95117487743109)) (node (lf 1053936882281627786) (lf 6862900443329807499280) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 918821190502875166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 9371864829330008408128) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 1071961175657136190) (lf 7674638256168252833928)) (node (lf 837769598262853778) (lf 864774695634042904) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858317001) (lf 9371783751342576058408) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449976881) (lf 122607358967856) (lf 7449976881) (lf 7449976881))) (node (node (lf 2080612379) (lf 1144021518340046878) (lf 9003056036550084984874) (lf 2080612379)) (node (lf 16980074669) (lf 7527136356769936703512) (lf 16980074669) (lf 16980074669)) (node (lf 5973385289) (lf 105565599039546) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675347548) (lf 6493920521460625080328) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1138823) (lf 115457101795695841518534718) (lf 8560036922513145774088) (lf 1138823)) (node (lf 86441664369572064459407374) (lf 12215148598) (lf 7674728344649111994430) (lf 86441664369572064459407374)) (node (lf 106115691405471) (lf 9372080980121890029592) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007699) (lf 138552156323916) (lf 1007699) (lf 1007699))) (node (node (lf 92919001325701) (lf 3178789) (lf 7674701295563557027852) (lf 92919001325701)) (node (lf 2751782949) (lf 1144024269602144328) (lf 2751782949) (lf 2751782949)) (node (lf 57729796874249) (lf 1008911876090232860) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925349) (lf 7527172402059630149686) (lf 1925349) (lf 1925349))) (node (node (lf 927820697673220230) (lf 3424599) (lf 9003056024455457079316) (lf 927820697673220230)) (node (lf 130303739125925) (lf 109960827043856) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 7600923336363444011038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7181262891) (lf 9298113889528636407886) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108257235091) (lf 13087473688) (lf 6494019616045590200356) (lf 117108257235091)) (node (lf 105015642841255) (lf 9297915701458217795608) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 11543150636) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 950367284521107492) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483134469) (lf 17047486656) (lf 720654015100207116) (lf 2483134469)) (node (lf 123708011454623) (lf 107214597963828) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575585) (lf 837761893560287260) (lf 12953575585) (lf 12953575585)) (node (lf 1663131) (lf 1008906378532012084) (lf 1663131) (lf 1663131))) (node (node (lf 5033271307) (lf 3244337) (lf 7674593210272011567118) (lf 5033271307)) (node (lf 7046832169) (lf 1144052856904466556) (lf 7046832169) (lf 7046832169)) (node (lf 128107668971721) (lf 1144052852273938460) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258181) (lf 9298167919530025418806) (lf 7047258181) (lf 7047258181))) (node (node (lf 10035389090457605750796) (lf 3244397) (lf 1044926383753330726) (lf 10035389090457605750796)) (node (lf 3288703017) (lf 7084369458605781860368) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 94569274638376) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792233005) (lf 1071972718918615048) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671562903) (lf 107212987154460) (lf 9002812838871671652388) (lf 10671562903)) (node (lf 3691323417) (lf 138548666662936) (lf 3691323417) (lf 3691323417)) (node (lf 9003002017000365523092) (lf 1008900880973856812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1071972721200316458) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 3293449) (lf 801728703997820940) (lf 1105927)) (node (lf 1400995) (lf 139651063988276) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 13690830876) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832804045) (lf 1135012667535654964) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143932939) (lf 3522881) (lf 882793497827508244) (lf 42333143932939)) (node (lf 1044931881915957384) (lf 9663905808) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772246155) (lf 105563719991326) (lf 15772246155) (lf 15772246155)) (node (lf 16443547813) (lf 8265096210403906191418) (lf 16443547813) (lf 16443547813))) (node (node (lf 97317584773261) (lf 3219847) (lf 1062946279820984368) (lf 97317584773261)) (node (lf 105564995911824) (lf 9371846788543219826704) (lf 105564995911824) (lf 105564995911824)) (node (lf 5436465169) (lf 954855485616848936) (lf 5436465169) (lf 5436465169)) (node (lf 8523735143) (lf 1004392886789505044) (lf 8523735143) (lf 8523735143))) (node (node (lf 88520954929289) (lf 123158389325852) (lf 8560081977201117233194) (lf 88520954929289)) (node (lf 11585104749883086422042) (lf 7600878297068635340824) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777815) (lf 14227767348) (lf 1777815) (lf 1777815)) (node (lf 8523833459) (lf 1071972723750453328) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 40133852274697) (lf 3277077) (lf 6494019602851450667020) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 1135014320964337722) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 864791188308672540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348688) (lf 1144030862041055284) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 918813498284261508) (lf 3457357) (lf 8560054943508725055508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 8264852992934283558928) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 1134993975837884446) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274569) (lf 8265096213702441074752) (lf 7047274569) (lf 7047274569))) (node (node (lf 10134659219) (lf 107212047613968) (lf 1062957274937262148) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 954846689523630104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858284177) (lf 8265006128515753967656) (lf 114912858284177) (lf 114912858284177)) (node (lf 7315726385) (lf 116011631378500) (lf 7315726385) (lf 7315726385))) (node (node (lf 10671579275) (lf 878307491728326696) (lf 8707664940288851722288) (lf 10671579275)) (node (lf 16913006778) (lf 9298023787849274884120) (lf 16913006778) (lf 16913006778)) (node (lf 794713) (lf 116560715481146) (lf 794713) (lf 794713)) (node (lf 1711436585663037532) (lf 738678308946083848) (lf 1711436585663037532) (lf 1711436585663037532))))) (node (node (node (node (lf 1204363) (lf 17114783983) (lf 9002803816279254106120) (lf 1204363)) (node (lf 105014032031895) (lf 12886237248) (lf 9002947964452679057476) (lf 105014032031895)) (node (lf 140200686117023) (lf 819741997224149020) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608356753915930) (lf 123159530176596) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187435657) (lf 3326245) (lf 9002947933666353479692) (lf 110511187435657)) (node (lf 26940786663433) (lf 1135019269370642508) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485877768) (lf 954873077803057180) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925351) (lf 9298059833138968330294) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 3318163) (lf 792723705108496420) (lf 1187857)) (node (lf 11879686309) (lf 139647641436176) (lf 11879686309) (lf 11879686309)) (node (lf 100948774286038799349235726) (lf 9371810767442782191646) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 9371954912317672259668) (lf 15906726059) (lf 15906726059))) (node (node (lf 116558434312338) (lf 107212584681496) (lf 8707628904894762926116) (lf 116558434312338)) (node (lf 855784546461073558) (lf 6715389545532692463640) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 64327135043605) (lf 109962706092076) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 1062972118612672548) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 6051198665889813790732) (lf 4630814725)) (node (lf 123708011454609) (lf 105564055535668) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575585) (lf 1008898681950502940) (lf 12953575585) (lf 12953575585)) (node (lf 6510321741) (lf 900822184887795764) (lf 6510321741) (lf 6510321741))) (node (node (lf 10403029131) (lf 3309875) (lf 9002812826777043746830) (lf 10403029131)) (node (lf 92919941079177) (lf 83572547584016) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 6862945487022662680606) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693605) (lf 7527136375461634375738) (lf 7315693605) (lf 7315693605))) (node (node (lf 88520417992845) (lf 3441009) (lf 801734202898137130) (lf 88520417992845)) (node (lf 35737416572945) (lf 9371765723749927010320) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125265038) (lf 105564391079976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130307900154029) (lf 950349690724188172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159251) (lf 1335324) (lf 8560226089090658467876) (lf 12282159251)) (node (lf 532533) (lf 864774695634239512) (lf 532533) (lf 532533)) (node (lf 729111) (lf 7527172396562072010796) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 1044957720908464176) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 1044923083876270092) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 878307492667850806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747322053) (lf 17046683676) (lf 117111747322053) (lf 117111747322053)) (node (lf 794719) (lf 1135017065582231604) (lf 794719) (lf 794719))) (node (node (lf 42334217707533) (lf 3227973) (lf 1098966279941685268) (lf 42334217707533)) (node (lf 10994736881380184383522) (lf 864770297587531792) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59928820162629) (lf 116558836432926) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449944167) (lf 9372080998813587701818) (lf 7449944167) (lf 7449944167))) (node (node (lf 114909770817673) (lf 3441021) (lf 936846589766008882) (lf 114909770817673)) (node (lf 92484965266054652776169490) (lf 9371873810140984098832) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510223437) (lf 6863008542915004121128) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452495) (lf 950367283447365652) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 119307817394313) (lf 13087522846) (lf 9002812842170206535722) (lf 119307817394313)) (node (lf 12550824107) (lf 7084387477402337886232) (lf 12550824107) (lf 12550824107)) (node (lf 2023647) (lf 102266795671606) (lf 2023647) (lf 2023647)) (node (lf 16980599019) (lf 5239505895649074839560) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 79791760605864921497911300) (lf 3375389) (lf 8707628891700623392780) (lf 79791760605864921497911300)) (node (lf 10847144912192706764834) (lf 918839888039215168) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6912811079) (lf 1144014369366392860) (lf 6912811079) (lf 6912811079)) (node (lf 15101272273) (lf 7084387493895012302902) (lf 15101272273) (lf 15101272273))) (node (node (lf 1171471) (lf 3440975) (lf 7231916391796985692180) (lf 1171471)) (node (lf 59926403964965) (lf 7084306408210998558736) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 7527091324072197799966) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047028777) (lf 8265060189303468556360) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013756563) (lf 878301992559493136) (lf 1071971071261786192) (lf 12013756563)) (node (lf 29140480991253) (lf 711652307498156056) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 7600959370658021179432) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260282928) (lf 129756533358700) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 837756402512576650) (lf 13087637548) (lf 8707746005082144538672) (lf 837756402512576650)) (node (lf 1564735) (lf 7822320290746845429784) (lf 1564735) (lf 1564735)) (node (lf 729113) (lf 109964048269376) (lf 729113) (lf 729113)) (node (lf 16980549869) (lf 855771899257929736) (lf 16980549869) (lf 16980549869)))))))
set_option maxRecDepth 524288 in
private def p39108 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9ba97ad2990dae40b480d8777246e40ac209c6e50e110d9e209902106fa4bd49799031203209ac19692d9205a22ac456883f1086228c45e82932532406c3bb902b05824ad480a878507220d9c003827ca5f7144c2728da0914b210c45249338d26213449952f9809609da97bc2f52532406c129800f018209dc7f286d3060e40b2979c25306f60df47f992f320614bd6129837b06fa3fcc818831325e7013c36b827690f3113c03585370dda122a209d2992036094c43c8ff3009e104c13b92938d9a1b4c949902aa5e30f7c80c52ef8e260b7a976c71325d70cb481652e990461d8a209d2e910f23fcc94c901b04a6104c918878f20620cb41ec83eb07de40b481284310eee40ac160901507261e8474948cb8e361c7431d44138626406494c92d9115620fc465838d25d2406c1ec83eb07de40942188413101a20c296cc2f525324b6480d52e98626406417a88791fe60cac1968fe5205a02d438982e325c722ac41f88a302f6094c1ba87930f221ab41b7804f05264a6480d92e325cf0b04972c77720554b8e1c68f2f1e62405413e805700ba00a47f580c9018a18ec0cd81a30376181432c83a703d210dc1fb52e1838a0e9a43cc87920324b7e18992d584a64b5434b869907be0dd400f82f0a5ab094c13b800f00220f7c1ba86a705e121e643c838d25aa4b741c49030a5bb094c36b878f04ee00441b952db865a4a4a43cd2d510f14b6694e82df1fca1c4c197902ca5ab09ac1c49031257b1e3c95ac8010f5921e61c4887920614a7605a82f905b921e614992992036094c36b878f04ee004400a802b0096014c9558fe520520f6405a82f90892409416e88a9115620f441f88a3253a4054160902b08621adc6ce92970eee0fb426d8878a53b112413f86870dba1b8c94b86b1205e139438c902ca533094c18f92b51fe64a741bd929907124af4810901920620a4c15e82cb0f1e093c36b9015205609dc370801100964aac1b98fe5079a0e3413f92d525af228c968c95711554a7694e82bd25794ae615e825325a209cc34a869725714b46006800f051a1a7c17752bd863e4a9e952902904a609c4953826ea5531c7c177529da56a3fcc18f8253202a093495e90310dae4b44812839304e209dc14982cb001e0044025902b1fca1b84954827f114620fc45588bb25aa40641af929d20410d7e0b9835ea5ab02d417287110e2640b4969c8070e914aa61e692ab20420f3c95452d1a57a40c4968902d0dae0c7c1298277001e012c0298fe52052144c2728db1060240641ed82eaa5a34af481886d7202a093495a8ff3063e094c403843504e209dc1fa82930596003400783cd07b60f64815901920421b840b9839106be22ec41f88a3251e40047f5821d0296044a967d2c710b54b3622680530db211d2965c823106d4b1622680530db211da95ed2c525964af243cc74d205921260ca884910f14b2e18f92c984a61b3413852c792aa22a2962c2cb25794b0e32c83fca583055c80052bf81820bba95ec7cb20554aee0038362a5730a3495bc01705dd4ad6027831f04a609dc959c6cd0dae40ac3e590308a33175c1d345138a32189428952b1843a0902430c91f10c14abe4a488dea55b22a417052ab8f1e0dd2954c2eb20314a9e0278ff300963f94015800f0892094c34b86b30da61b5c816903109ca167c22e88db11be20f442188a9126e0bbc80c824f0e2602d418082e30e720f343f683faa54b094c02986d904e54a8e21d9000a543252444d529f8e520334178529d8f1e0f7c1ba5299a5323fcc1bd8389204240c41ef929b8dae1e3c1ba801104ed4a6602782770d321b5c818837d20420f7c0bd8374a52f216c46d80e703261172497c843125e1a4a94ac72505dd4a4e3bb902ca523194430086848ea30cc43a6c74d0d2e1d42947c24f00ba0a02946c869251725a44454b598dca1c1a08dc6cb0e0d046608c801702352d465a885690ab62d625a8d28b16b215245a8528b8ac6155c77e52898ab61bec9114b5996b2153c5a7528780b61b84140528585ae0b443668706a507033431d5281819218ea476c94311d91c3e33386070b021a12386c70f0d2a1c3293fc6670b2a18042f4527d85420a54808527b8cce15c4266853a8967030418780f4894b12cc25285e8a4f31c943b252778e4e0bba93ac7e90fce1ac2939d2490456130e0fb8028897b130c2e984bca4e311342d686d508f11c8e41088368e431c8c390863aa4df182c0f3526d8c1607a2935c92324d3257448552678406499648689511105498e32182030ce64986440925f92ba248a92ec4c709d1240e129825505a9213e4278902a4b3181c2ba848124ae496426084d30dca1d8a2e2c5cb0b8a204292dc669090213342b7853aa4b3199c2ba84810a7d495e24086670aea14ea3b4d013054a40723b3c7690d3e1d9a92ac66503e61f64109925390224946449892b12e1493e0f883d283d71ca431d41e183d6175c0f0524d87ca032c178524b801e0bba924c1bd03ea08aa923c6c90e0d1d0639d87410d6149161a285632483037409b47438cca07bc920473d8e7a1d0c358524383f20892920c407247548fe32f85ed0c7a19d291ec22503ea066a91dc1b3042148e631f856109d148de817902d0ede406a061c0bf018618ea91ac6ab0d2e48ce0278276a46305ec1b9522f8496098a916c04901ed) (ReplayFast.packedGroup 6 0x406445192d105b94aee02b900f005600fc01d90291fe616b40bd81a2907b1b8c38a883ca46f02cc09180e290bb096402b900f05ea0c0c17b8fe5203203041ef82ea907f092c17b82dc8e7b02d402b900f006e092c44b873d05c21a24389922f205a0c9c154901a8e7b1cf480a88ab107e228c44b8057201e00dc812885d205a1afc14b922e92731ba4384485d80ae403c125893920621b3c42e922f0d0e09fc1c68395204209643c787ad07de0dc242ec05710ba403a919c6030bd124e602b900f0d8648bc42ec295064e406a39ec89700ae403c01b825510ba40ac3758939204248cc39e922f246e40a495d902d05264af63638708a577112402b900f112e00dc9178293126a236c38984e525fa1164818848d0d921c2a91bc057201e48dc81883851fe605ec94cc0510b5a068a91bc057070e403a39ec057201e1acc35f86c30d8a40b481890290f1e113439e87aca4671bac02b900f049648ca49cc85d20561bac44b8057201e00dc12589392467099c12f86b305261c2249cc05706f2403a45dc6c90e11217644b8057201e00dc35c82b1245d210e037828e80af24e495f805705824b6a348c7190e910d9e0fe81fb005109ee034829080af4bac94c90152032093c49c829305ae1b3402b827b20420e4413f88a3107e22ac45d884325d64064127923306ce094c2838ff302e60d8c34882e1016a4af2421d2eb20324aec976427b80ae4bac80a9019049e48cc49c829304f640941c9827f114620fc45592bf06560cb47f2902d016a1c4c170427b84f64afa41ec24f114222a4140800505c109ee13d9299065a48da13dc93900ae4a6416b92eb202a4064127923305261b9413d838d04fe2284451883d107e22cc45592d9079a210c7f580b905c21c4c816832f25c5210e1c6893904d20d9c129930325ea373c00c841d25ee0dd2347c95710b909ee49c929905ae094c1ec92fa80af24e494c82d725d6405480c824f0d1e1b8c81792bf00ae0e341c8827b072640848129301115a210c420832b260a3f940b8817b016a002c01a8ff2a6034bac80c824f04a64b641e692fba6120dc202bd2bf25d6406402b92bb816a4c0202bc939257e09a480a86e3205e1a2c9759019049e48cc14992bb05c2408445488ab107a20fc45988a304fa015c02e8feb26064bec8125303a6064a64919893905260d9c80d8253142a372c014836925ea0d1c6e7811f0836044a97dd299203610c497d427784a609da984c6a725d14aee97590152032093c919893905260d9c345868d05c222ac456883f1086228c45e8391257609f2976d2eb2032093c91992ed05c14c1e45688a5251d4c1694c901506ce406c129836f07d60f648128431072638b296dd02b25324b6c80d530392724afc05892eb202a4064127923305260d9c981902107220cb4816871305c222ac456883f1086228c45e827f04fa1a3495d5303a57e4c0c49c80b1003e4bac80a9019049e48cc1498253065a40b438982e1115620fc451827f071a0e4c1b783d920494c0e95f9299202a0d9c80d86e3205e0cac971930307d60f646e7843120494c0e94c901b25f610c497a9024a5f70d9c97ccdcf088a400297bc6a70ec520ee41d800aa5eb10bc800821d104610b2979c123068d4bae18992bea5d31b9497452e78da61d22971cfe506ce4a6480d8feb02d2048c58752bfa4660d9c6cb5233a532406c12982f524661a5c369902d060e0bec7f292bf203148ce17a92992036094c919902d060e4af2393c7270c754b564a48936a4670bd41299233257b4be47f252b390161ff40614479889a142c23c52a788921b042cf845ca4670bd494c901b04a60be480c871f25ee0bba283c253246513de28384f70c7524e6129893905ea09c449c929920361b4c816830725363f92439c8731173255445c5293889a11e2470c06f0bd121de372870a908b05cc3c3825111b6238441e8845117221dc1b183bb032924e694c901b252624e294dc25300960cac1374939927240c497f90290d821124129827104ea0c4c195832d0056013c80c8fe5205a3fcc12780b50e2613942cf82e108ba22a44aa88daa49701a414649398dae094c94d827086cf0d9c49c924b20624a6e19692f4a4970d9c12992b304ea013c7f9804b1fca00ac49c82f525fe40a422492d50d820c4c1969019205a492c05a84e505c24b1c94b4939a54e0d9e96a8367079a094c49c92f320424a6c818838925794a6e129929aa57b3fcc027817b04ee1a641ba4939a5d624e4810831320320bd496a8367079a1c4c1958fe5016a4af481883891fe64b8c17052bd9272408413592bc92730df481892d505ea0c4c1b3835d20320cac7f280b5065a40b41e7902504d64a6480d92e712714ab641e92ac927340643898293202a0b84455883f11464ad413f86a10d4e1b8c974902e909b213449c52e592aa228296ac24f20320c4c1289021049e4b5480c4367a532406c129836725ca0bd4138826f0da6012c81683071fc94b961b3825325ca1b4c1968270a5cb0d9c97f90290892094c81692f520621aec92592fb0626406497282750056012c0278fe51fe602d42729297258e0b8a972d02d2532406c36692e4a6030cac7f252ff84a6014c36c8274a5fb1aec224803909ca11743d28738a5f740b412992a504de40a402592fb1fc9492e81682530e221c4c80c83132496)) (q (ReplayFast.packedGroup 6 0x4cb29c0c09f24d9242e2d2890b12222574495894d12d6258c3e7880f0ed61fba9bfd26912994df6049808700514dee3dc92baa53b197c2fb8641253923164ae88c4a6f34c844a5491592d224542e653778f7e1f0c35853758c3a4c722d9c6050b65235e46c88d6a6e725bc480c9431201406e332841120354dc606e9060a6df17dc3218674a6db197c3dd87d9081a4dae40893230ce94da61ae924ea6cf19b421292428ce317d42b28670a6cb043492d53638b3218ea9b0c6eb0e154d7e0618028a6bb171c24f535b8fa64c72956c18b04093f960f787d3081e08147f292aca63319b498c53598cda106c9ab805f04514d5e336841b265e22840fa8028a0371f4c80d923aa66f17d42b386728bbf177c2f39319882e490a494c6432631222e46788d512d224ac4458929266e0842982c59526094d5698c81a9125a084444ac8d911294946329857f0d0921f64a8887ca037494498e495b92ba256c3fa4967a036259a998d33111154d4e2978764a6a301240cd801f01f54c962cc87e30f29224e449932508654d3e33587e5084a20929a6c10d0a754d262ca9348a69711ec2f453498cae16ca9a3c5950b654d1622f85aea6871b1c3a45341840e03440b2533f8b2a16ba99ec92b12514cee0bd836ea67307c4102487b840a220443d4ff383de06a47f98210815f06a497c40ad815a003405753378b7e19d299ac18d2547163495153338faa1fca995c66326554cc64b48920a55b198c956532f8cda106c996c1c304494cae33a892112d24ab6445896725594ac632792b0a65324ac4438204a64f07dc0828222a64b24ac46a532392424c864b48966a63f0484101531d8cc61ef42088810a63710840e19242a563102495853198bf219d298bc1f30faa4c4e33281b306ba102c1e988c512ba2234108531189021302986c95d12b54be6332840303e6084297bc95f121a1692978c9111256258c3f952ef89424b6648592c192ba23a2486c95112194afe2c685ed0b4a49ac91f52bb8cc61f4c8078811256f256c4ae896aa567242c4ae887aa563198c3e9900f12b62574446896b255b08442e58810a547169448689511106081294ec7f30cea497e92f895aa52306ec0f252718c3a1fca818c7970fe540be4958892a0534984102488192ba2202812c9291256254a80dc969119d40660dd87c50745403e3e987f29fe708147f5c88b1fcb25a443f4f31836e490a454c667252122860fb822484c700fc131485d8cae117c2d8484381824a52379c8a112aa2142378c6f30de217a241ec2550de6210a3a7c6a70d5605fc1ba473d809203ea223c8b9112d0b7e0a080f485bb0cc495940fd85ba0b7c39e8057201e03f480d82a905a234e216ec2df0e7a1d3c16e889712aa22a407e825900ae403c1258447204a0e5c96c92bf107a0bcc7f590190d1240bc377828b25d20b6241ec06904f60b64144474f81fa217480d44f78e3e030418e82f0888f03f480d843105be1cf497c42df85be4bc213dc6eb04f50b7e1ec902501fa406c02b900f05ee10c41e682a904963cbc79883e307c20b7c16e8897113225544ab88a9116a4a7497783471fca40b408f84fb066203e216fc0fd2036015c80782f70552092c7978f31070a0e1c7f990312576111c131889712aa22a494e92ef05be3f94816871109f60cc440386cf0e9d111e02b900f1e5e3cc427b42dd80ae403c07e901b05524ab207ec83d088e4bdc7f282dd00ae403c7978f3107be0f8c1f0901905fe40b427d92c101f303e400780fc888f111c95144f78d8a1afc814902d00a213dc93852ad80ae403c125826104be1b0c95d9030a5470b746cb8057201e0e1c818880107f940563778725256e0a4244dc71f05d9111e2239000907b0b7422183f28e7b015c39e900e85bb015c807824b05ea0c341938325203240b47f286bf0e2600dc05a82dd20560ac495682628e7b0e141c38ff3254640c216ed30d061a40641928fe500ae403c01b8327205a1c4c35f82dd05ea092c7978f310e7a0f6421a9311202a0a5c1318897113625544a4883d126e40bc37292b1262640a42728739262b1fb41fb53138d961294383531184b20e5c37582c505151cf6186873d20314c36186901905ba09642ea85e70f22079c0bd837507b21cf2958c1b7073210a2951c259261922ae36a87ac8d131c5498542dd861a406419282dd016a3f921dec6eb058a492a16ec2dd202a0c3480c82f500ae403c1258327064a1cf48168fe5072e10d435f8713006e0b8445689491136099c13183bd075b0eb46f042dd861a406417a8057201e0a5c39e92a31fd602e402e8689070a0e1c7f990310f1e0b72344c05d04961a2414086870d16098497e930a8d13092c45088a312aa255c44b88ab04c21a24985473d85ea015c807824b064e0c94816873d1fc94a8e95192b120014c3e06485330226019c2f4530d82f64aaa985c0b905c14ac60a592b0a55b4ab444b5309843a10a2982c6510b654c0e06382eea567012407d92b307f94c0631d80c309f203ea97ed2c7112d4bee40183fc91c7247c47152f780ae403c17e92f089f713ec286863a8e7b1c4c05a92ad0e794bd60bd92ed8092066a975c4f90c754b8e3898738a5b7121401452d984b21a7c353829100320dda95fc259002e007c14886a106ed0b760bd825900ae403c125923106ea0e341e683df04fa) (q (ReplayFast.packedGroup 6 0x4db60288474a6b3133429d53578eb6147299bc6cb08e14cd624084b8a617060c9a452bf8f2e1fba956c043008e16c294bc1c5250f01942f4527d830616d2939c04f0b69498e0df8028a4ab152439884e70a3a23ec479523d88924a5a80ac66128193fce30294029fcb19249dd496983864d5a4aec1c326b1255e3278fe492ab19947f949518c924cd2445c65f111521161be8844929f19b493949498cbe498a4a3c66d2479250e0f993ca926318f495f492b8bee4db248fc64f2559247620792549237197c99b42638d8a098a48cc64f201d245e32f936e9137095c44d4907849a4c2a1afc25720290a7e14f927c84a309441af48d9854e4a1a109c665042509f6126827c8cf3197c33c436384a20d8a1b0c25106c10d96128836485030934140427f849a09fa170c24f05c10b8e12782e285cb093c17244598892116222dc44908b5115e224845688bb112422e426184960982133c24b04cd147e330851e8b4b16342d245a18b1a168233bc65f0ced20463318810842f199410b420f8cca083a10ac6650429204e3318812901f198c40748178cc6205a292c6610a49148e33085228a3b198428e45218cc21482132c24b04c9097e125825e91932364464461f9256187a443c92b110d23be49588ee908325244204875929221d242ac94910a923764ab88dc9133255c44c48f7928623da436c94310d917364a885cc91eb25444a7478992ba1e22425c95d109505d64ae817491e3257447a487192d221c2461c96911852336466890691cb233447244cb923e132a42bc91f10ad20ee4aa883a8f13251c3c4469392621a4a30fc91d0c3d21c648c861e9097246c30f45cd922e1732265c8f1099505d643881748017212c00548419082002aa0dc7b927471f640f993a2a8331b84141c24d050519c632f8670a56b1b2495a5417836608463328210a82b17e4339c65f0ce54d1630186572689504e0db8224902b198c40a45af8cb216ba928c66724a14f5630593d4914319b4450533b84b24cea798c66d1e614a9e01e92a684f7095413d4689849e1a22981c2572605492e12a924a9087095c42152ab84b24aaa9fec6ef24f149de12b927684eb094c13a4471889a11c223bc44d08ed1e562cc8794a49b095c92641818b360602138c25304e109ce129827284df094c137428f84aa0a3a148c25505210bae12b82ea8d0b199c342428d84aa0a32145c25505150a2612a82888b6f16542db45b18b2a16c22dac5950b69136622884d888e71134239539f817e48b223ac44d08e914ee334853a8917113c24542f384ae0bca176c25705d90bc612b82f085df095c177453d8cd214f229cc6690a7114fe334853e8a8319a42a048258cd62092810c0fd20410dd612c837486ef09641bb437384b20dca1b7c25906dd0dc612c8370a463096491842298cda08a2111c66d0445490e3369242844b19b411242278cda089a992c60727f91086210939ea5731efc99244f784ae13da1dec25507794a7e12b929e86170c2c95c52498cda4922a08c1b503c508ae336822aa81f120c2f4540d841e186c28f540b899a1452a04c4270c41501e35087088b5f16543d485aea80b19a424085e8a80707940f4819726f94c9e3369326a803167c7e153ff8e5a144a97bc7a525ed4ff633386530af61a1296ac3430f01237e96a88dea7f7193c99c53f38f4a4fca49fc1ef203523ae49f88eaa7f3258c47cc92b11f14bde2c6864f25ed4fde4888962a5834b0447a52f78fe6064c97b53f5a5b21262494c65f12510416082810900514e1e2ff864f270d24e625e84bb0d9224e29f9c64f27754fc60db93668ceb197c33a53ef8faa4a729f6c23103c94fae32985710a1d4fa6118931aa7cf199c1188f30a7cb25343e753e38cca06a410853e18c92063499c53df8a9a4f029eec5650f014f6e0c193468fbf060c0f247dd8fbe1f7435853d992a223aa9ebc92d2672222646c8888a7ab06dc116809f03c522f64a488bca7a71f64331840d0f7a20429e8c6430fb24cae0f8840f26564f3e2df85bd24a54da63ec840d26d14f3606e905ca79717dc3ec840f26554d3633684810aee4d329e4c0f10051168e2c685a2a78f037410353c5910223429e1c8cf08654f0623e849ea72b19349ca493f92a224fa9dfc23b0e1d4a8e32492a2a77b1ffc28953bb83264a8a9dcc19304094ede1c18204908f002c48f8846a76b190c0f793558cca4d5294ac257252916ce2ca86590b654ece0688168a763060c102523b8cca104491d53af910221aa488c92b122121be46c886e974301ac08b48fb92d223ea03ac07500f22e82954c25725514eb6990893aa75718743088204a75316342f881930f4619242d253458b2a4d1242ec59510b925064a189408b5f118c2d74769a3920aec3b453a7831a08129d2d30d11a14e8e20792538cc6494a9d0c7d327394e1e2c6818d270d4e7e33681c303f208aa9cec7a125394e6e37d849ea73307c495653978bca178c1d1539581ba080a9c9c4cd0c754dae32f86410fa64daa485c64712150e860c986490f464a8a1cfc39f0bce0e829c8c8871256258a485c7d30f7216342f8879f12154e3e3ea87a10fe54e369ae87cea4a7494c108538b837618140f253898b1a4e1e3cf85a4a70b1bec3c0531b8cda4c6a9c1c64f0bfe1e7c99a532d8df61cc48c1496792ce10ca310c6290c42) (ReplayFast.packedGroup 6 0x54c422c55c1882e089aadfc7450a2d56f65ed835d17d156ee4918928ab7314bc2c355b78a8e56d62638520a8a31d6c40a5449838251229abc55b098e11f49ab542b8ab6131ca159450a6d34da4462896b27a556ce2f885fb17fd56c637d8e60ab5f1cc4ad6c7d50fe956ae26c863aab531e849f755a78c3e258aad2c731098e251280ac47d2029568e323879f25e34bc42d255a1a11e0bf48ed559fa542217aacec7370fe9566e3d0879f1ce5566617b83032105565e02795958dae09daac9d59319a6103c6ef5593881a104466a5591814212f2606c5f71819405603b9014981b17c42ff8c0c896f19142d244a9896e12a42f4558f8dd21b9c2f452ef8ab64bbaa27c64509da513c2d2558d8da60cbc13b558b9d6634c42088f20ab1311542d15587a7ee403aac2c7a31661560e3dc87bb1d69560600782eeaaff0c74954557d8c261844929557b8f461e8460755798f3e38e2968d2d1116955de0f8864f040d55d681b8fe7025a42b2ab9c56b0ced55c6321956f8bee543aab6c64329e555ae321891724c253caab4c0a32acf06ec93655658fa6103ca1492b7102121ee43d81d0834b49ac9d4419f834a00440cf49498ac203744a455638dd60a42ab0c79f0fe54c7ea14930d11194ace0d481ef0be6063432492b30b4a2424489928b11124c7c107555fa61a1fca005c8e50015557602580f4aab7031c0145559812200a2aabd23f124649a49c355558fa64bda973c71f25cd554e8148928aaa34fecaa7d2611251553606082eeaa974dd449055498ac2159c6df554788a218eaaa2c63d0ce5550e2f3822aaa831ca406682eeaa7f012c13b409b8122026c014553d8e061c14358553b8e321ac2a9cc7d30f721fbc3e7876b101d531608094c50a4154de30d84ec826b040409a55358202083a625c731189554ce139800d051954c6472889eaa5f1b4423a552d83ee043c111552b8df617ec3dc8663098e11f43ad851d11fe2404a90896f0c2e203a91dc1ef247554a62fd847d0cc207bc080852311fe2414a9088950b86083aa93c8ef12c5530e3ad87d32642530c40980ff07fe08a2a92c48b0bd150ee0d9943aa4bb191492e944f0b41548e47c8970a6ff4dfc3e7548791fe25b4a435521a7b2173424f81a72a05547e43f951da51623eca66d4cd041d546e06180f4a0df0e1c83755198b3e1282a8bc6c9248e545635087ac91930f4c4648964aa27134428b5511a9e6543e9308674aa1b1e343d6550b837202a2a84c0590015541e05e80f4aa0b1f94412550380e607a2a80c1bb03d153fe2408538a9fb4c9c7f954fb9246510e440930d288553e632b93490b621e5c229940ca9ef186427654f591ea4f64a0654f383de0812a78c963267a19daa77c4c710e153b60268472a9d7179c0f254e98daa11daa26c63d0bda156422a944ca8a7514c2d254e788ee1b4428a546789221bd424a9466a9cb4cc433954e3813a0782a70c72d0a2d537e04e81e8a9bb148c0938780a9b70dac3ca54d98ba617940f354458f7a5112a6bc11f048d51869ec88f528c1535636c9292a9a7179c0f454d19202249aa67c1b703d153362e4851ea997151ca0154c9881607cca0b54c78eb6148c29085c9298b186c10754c3a64223ec3e9875b101e171c29154c18e321d2aa5fc06305a552f62298797267d52ee2138224a97324044b78814a5df115432292ef0b4552de080891ca84301dca1054b5809a11d2a59c51d26e6203aa58d2ad05b140560d4810103a221f480a54af88fa0404a569014a5674acc2d254ada7b2127aa55d3d9093552a60e187c5084e0e8aa53c5fd0f2e16dc22987cb0941529631a8516a947034428b54a18f8a109c412549f89da527647b8884a87707cca1d549b80be029aa4cc7d3291b1ee4a465497814e525600c819aa927240444854918fba18eaa47c7d3101d52363ad880ea917012407a54898e82133c28754878a3a521630c880ea6eb4a2c99093752475520e4b5930d285152063e9947f8f72203aa3ec1f9045551ee00f819aa8f3010428852d989424b642d05477818e4a5280ac88f11fe4052427c84f12c5508637d84a1093e114c2e485c703a21f3c0c19420a8eb167c3e754738e5a1dfaa38c7d928df1ee440853db8f2e4f6a29ac7210a6a1362a36c4810a7551ae2688510a6d71ee49b5546988fa147aa33c05705b151960238472a8c74ab405354618f3e4e3637d938ca8bf1b3c3a4545d817a03ea931c1c524c54ef69a2845f2779516e0d481ef041d516693585a08ffb1ff431d54578c8619d40f789212516083aa2ad3230ce9514e93489230ce9514622a85a309ce513e47b890ea86b18f43d19434a89b168c934944b924619ca9fac64508aa4fd42d149458a3a1df44278944a583126496084e6a73711f49cd5449837a00a2a23c7b9288b1f4c4085443a7561fcaa20c7310efd50fe4af87f2a87b1b5423a47b5899a14e23d7c7b50d321ebaa1dc7d90816494aa1cc61b0a3d50de31e879f286b19cc93585a4a8674b6424d54318e421d92a17c3ff04551a4e4238692a85b1b2c23a542b8ed61472a14c64f2665509e2ff818d270e4ace95981d0a84b051404a894ea5c30a149705423818203eaa06d40d0f9d4ece07f93b2a8431e5c2db541f80a6507636c8276a82b11fc24c540d8b8e1262a01c4c70a394f2e440891ea777190ca0a536fa67e)))) (q (q (ReplayFast.packedGroup 6 0x7e433687e10cb618eab81c1f904455c0611681b703d24c9c9be56ff8c7a17b4a88566f898e59bab7eca2108022862506c5d50749281e5038a0d0e6a2a7ab7cd6f9149a1e7c52a56fb8d461a6c38456f98f461e8455652f18f4a4bc2ad1c5ed2b45281e3988733140d5bde4b596f5a61a1fbaa91c5492a454fae226845127d55bce3008651267d5b8e22886a9089e1a8c2bc96e2ade3113422886530afe143ab77c44d089e1a8c34d86070b0212e425d80a10e115bb62be96d2add71134356869b0c0a1eb499f56e9a7ee1fc2b73c1d50bd15b9605196dcadc71d8c29c50eba1ca0de487556e18ec61502b6fc2c904e55b3e37d89a8853f1d6c519429b85365b3c14f91930556405ab6ec44d089e182c25f55cdab9a49b2b6dc1f32db3103c40896d78b960842b6ac66b0b2e113cb65c7c52d952a663f0863a951f2a642a38559151d2a6654c854d15195b4e226844f2da3027c30584baad9f0a6c80e91a505324722b66c63d2c725512b5dc2cb2d755b2e0dd85e8ad93070c1d356c7a1a60e0486548eb8a9e4f044758782820f041c26a853aa85711f432685fd08aa06342d193f5121223eca1554418ac65102b62c6510b615b0e2d6847692a317cc4a847f7867a5b0a3f8c7f10c221fdab61c7330efd50de2fb9436ad8324a499193d2aaff19dc998821288f301343688478945f28bc51886b0aa671bac15e86cd2a652366060957e849b093446c56bf80c602927b7cf6f1ecd5af606082ea9edf3dbc17b8f6cad771b340258272ad53199c2f0866d0ba25aa40f256b982960462223c44704c95ade02c807b10aa22b2b5ac87511595ace36682cd008a09cab58c09d04895abe44e96ad90ae01eab55c42f2d115aa6123815103cd5a9e2078e7ead4b018c14756a38e260b82b50c6ef05153e6e03482889e6b335c701810116293ca679482bb055e3e6a794cf3505623ca2b4fc04301515a76031828cad37018cb4cc6eb05195a5e090805900f550ee3de943aad2b199c3368246a657193c3ea932a8503016c14056938586018cb48c6ef05195a3e05c82e0ad1b19ac336842cad17016c14156898cd6199c41b5687885e20dab42c71505c15a0e3f6882e85031b8c140568183de190c101567f8bee19e2aa2c5ed2a8959f605c92d1a5a20d1ab3dc6ef2495097e01b825eacf3492421f82229f7f59e47df82b11f2159e615482b71f350c4638f831126054d4e38c86ef26a559de01b922ea5a34b44170567580fe59ce4728858ace3182411d9250acdf11f42a6851eacdb182411e81e4acd71e3c1b95669870a0dec8d15667870a0dec8d94efd8abe3bf2b32c5490a9e3bfa77ec5530aca3bf2b31c7190e8d598603081d50155524632d9490acbf12d4365804708ed04d62a58134acbb17d42a68672acb705e40628028abe717d4af956598bea19e2b2bcbed268a2fbab2ac0692bed594e6f293d31be959460e1841b046608a2a7ac5fb0df653d2b16c96f12e2240499e851d0b7619caafac605012606640f15013a31245643bb9184a0171bec4e74b8d87820ec41e18b8c9aa717dc6a98678a01325044934d53abea249a150c6fb1aa50a6e14d82ad05420ae4804429ba0160acc14d9012a01758b4805564f891a1162b26c6fd1a6d02ae02180aaac9705040ad853a94b7296452d9376ac9308640628112954b07640524a93952615942af8a8c95272a4c2a78aa4ac8f21bc4965645845e0892b21c0dd0275590636b8270ac7f012c137563d824604c4a72d4e5041d58ee061948aac734984103544b9102512ab1bd0290ce958d68d091c505f646a2b19d073238a0c1c8d45631812e0234014562f85fe436ab16c2a7231d58aeaa79398ac530de48915627859209bab12d6252c4e0bfc17e9092ac4f46cc180906aac4b47748cc830920f15886b10962523ee0bdc8d9562585f60bfc8d15623803e068ab10d1dd23a60c148cc561f8186575c07a561bac360eecb0ec3b1174d586e5d483c31b954396b0d91b707124392b0dc387070a4422b0bd61720d60bdc84256198be20e82b0bc2fd05f2468ab0aca03138a036c4be5613a0f2474c1819198ac2304343b2560f8da609c2b06c0490345082e32680e10411080610086130415582e37387c8ac131e845f45365a6ca19cab03c63f0ce5581620f8104ac0718fc2af8672ac03013c02985b0abff1a8c3548764abfb1a8438355fb8d3a004c357819b0f5a4d1aafcc6970ec957de14887c30dde2092abec1b30f7617dc208957d2a97552c33a55f592821dfa6dccdb90e661cc46d84db99cd21cd46dc55f38c8219caaf8c8911202223c332810108fa173430a851ea97b192ca5e55ef8c321472a5ec7d30e62180432888a90a86131ca4c896b11e24c3427394bd0fdd548e263875b09da548c40755ed8c021944af2878f2462579aaf5c6cf0f59578e99f95e3268d57a632b85b6abcf1eb436a85b0abcb4d1c99f817b2bc701440cd55e18de20a42aefc7db0c75577626a8028abb714fc29e85e50c6e08aa42ec60310b9576634f8706abaf012402685b0820b572408284c3ab9208a411381c10985575604a808900515636025958caba702f408b55d1867a455a9b2c6710abe15ac2a98bc117862b049b28bc4ab9f07e411355cd8bae179425f55cb8912042c29d55c983ea06f411255c78f4a24c2a29c63d28a557164928674ab87) (q (ReplayFast.packedGroup 6 0x1682c26c1b90909612e2e4821089d32424487932111ee13a44085833b066566c73c540f8f8e503ac24c3c5076a3592c23c7c508465412c22c6d108e125362fd894cb08706ec0f35841837638dac1fc49d307b01cc0f0583b890215dcb9a5839837660de051926eb06b4b6c25f559d8c965672c19d59b0f463c72a06c7b903e6103c3ec946f12d625b446288f50f9e0df41e9494d8b42243c93488ed129a5032c18c72909b160be20494468abb0d142ae87310df660b63c1981d127945ce22a9172b0571bec8c1582988fa4b02c13c95f11ea256494587cf0b964be2b91d7230fe160962e5820e8a3f11f4263855b12b2258c4b088fb11f223bc4a0851f09da4f043c180ff01a201cc19a8164b0471e84c10c79f1bad607e3009304a5b7113c96d581da61a1fc2bf6c7a12fd9606e1e183bb1c5960660c196c4b02f1804aeb97be8d1f1a3c42953378dea4c42946d28d026d45ce8b9933722f517062e0884ab02b1a0c7f058138af2572ac08d3111c99603e07f9256b01b114cc05c7972de560262bc88a8b00f131cb98407180e200a2c02c7c31049600e3d49346ab231bec2ad8780850b15dcac84071a4c60a14044810b091201c2c00c69d0d5e1eb2bffc16f0a5e0592bfec2f30665545634a9514aff70f0c5fa48c991924ccabfcc69b0d5a1eb2bfbd10522321ddc88b57f58d461ab43e49744afe71a743528706afe31a6c3518706afdf563c383427b85a209ec16c57ed8f3e39dab70c6a3089e1aa422896e0afd736e48c157e98d3a1a9412a82530e0e0b4abf3c3b91c6d13a630c84e8afcb0ffca3857e383760e9abf0d3171d615f7e02f8112afbb0e9c1cf87c106e9535602994d4afb711cc23892cd008e1b2c16c57d9898e5cc44b557d787865f561dd8e38afa71a5c34f8708afa3013c13a57cf8e6a1e0abe6c6c705b15f2e1d88ebaaf9305ec1ba57c7ab2e5f1696696f2af871e2c3d686950f915f06a1695172de55efe3009305287a5b12bdec33d01be422abddc0cd05e51216242923289df1c7c17844eb89d6183c2774eb987623ae2bdcd32128dd3b7676e840f08163ae276ecedd08223a1abdbc5d50bae0e92bdac2d905a21bac92357b386861bf43c142a18dfa0a82a16c4af28595ec62f893888a5314a431d57af87922e72bd6c5d50bae0e8a048c485012212fabd5c57909b15ea634b86a70f595e9e080851eaf4b1a9c179578baf1657aabd1c78d0fd61a5ca8640a580be0292b7bc7d32ded5e8634b86a70f555e7e3ea87d31add5e7686d81cf20095e6e1549206aeff5dfc5e483c117295e661cf83a7037e0dd2bb2c2d32eca0b62bcbc6d5009a4a4abbed78b2ef95e560d49534af270de488356f7adee511abc8c5d10c755e3e3c79768af1b1b3c36885b6af171a643538746af1317c42fd8f08af0f4c5c6b657858a8e581abc1c6d304ed5e0636b8274aeff0f0c1e48d58aefb1b3c3d5577b8f724e8abbcc669090248caa5fd4bf05b15dde03180a6a8b317dc31f87a328b15dd692f9332aee71e7c3d08e348a33175428c54bfa97e029abb8c40f28e15dbe34a8290844f0434113576d8902041abb5c063015151662ac845528b219cabb4c6d70f595d9e03b94a6aecb018c1485763a55a078a9d1c1a927455d8637d9520a74b4e94219575f801a003c08953118c0e15d4988575d86820cec69b575ba2b61a0c9025111a45244442cf921caeb31fd4a7bc61129ed5d5e1ba83a8aeab1f1c243927eaab3181c2ba8481097213040239558aea71e84ba8c7310fe15d3e945932104261874a37574d898e11f4b96574b8f761ee474a4ef99df21e843cf8e529df3395c3d18ef8ae931f2c8f8574785e21a5c13b5745889e165c2f457438c7e19c2ba0c66b0b2a19643ed80c2ae7f03a40778028a82318140cb9410ac6b58d4b9f830505ee47c2b9fd20b05fe476a8ffd20924560bec8f751e7a11e167c82251d5a3aa0c1c17c91e6a3ab47fc18091d4830306d40c0573d8b9e17740f254eb8baa53aab9dc1b900e15ce612c825507495cde2ed859906ea0e92506c1bb141a07a2b6ec09f2df65b72b9ac4c109761b2c949573392d623141e957318b1a191442549d393a6275401440859392271c01440838106000404249e38376537a4f0c9e113c600a2b93c4052e4d5cbe3dc8409257551b62bb946cae5b1ee43ec875b29655cae3e287bf06e55ca639886fb0ab6131c23e8944ae4f1ee4322879f25755c9630385750d095c8e9fb85a0ae43174c342571f8af21a142e985d70a7618dc11155898c8a5622b8ec4532de5296e3e28a5aacf3190caa555af8c9656ba989c1f326254f1e32693c6a5df17bc97754358bee50d29fac5ef27e959962a99664954b1b24209478980862a922c9c1bd2cf105d62c981748b2316443c444cb8896132a958c1ef25615b0e36a96c2ac8b06dcb225627808a589aad9c5ff2b655c6e06382eaa977070ca5d42638496098ab8cc7910d4e1a843b287931049242e331890aae1b06dcb8656c58c025b122d7c6030b5d5c5e3ec840528dd5c560dd966cae2717c4b8357118eb657bc40956db83265bfa463c3d3118e2314817896b2db5577644982128a7f14fc29e84892bb95c3e3388565124e25043c1570d845e4c62919c59524655c2e29887648a6b18ec0648534ae130194253848aa4ab131c3259254ae0f4fcc30e92f6ae0b) (ReplayFast.packedGroup 6 0x24164828895041d251606b98d1318a25140f7938324a218047024945b18a07bc9c180d71c0a0f0cc6880d7115220c42a185810af25274c498e4d1c9e1bec1e1981b1ca2108c3e284c708fa54143a98944b1271cc4727549db1a222a42bc85810a8663142ff80d7293a624c37d8e030a3f1cc445485430c9e131c23e851f2582114cb798797285237bac49c8a90b0237faa4ec5ff1dc23afc77386fb08fa5274a148963110e23bc9fd81cf093d527630087970f964c14b79818308a64fecc4984988e6f1cdcc52949d29ed1cde3278736b1a3035cc328e068e6f1cdcc5298cfa7221fd29acc57326b1633606b8e08b1970d2c0b258c981ae2eb2c63c7970b69631606b8c52b1871eec6f0535588164d52c60c69f0e913c0e2b285531e0562fe47a87cea49b1c7c92657238e5a114cb9158bd92c64cf4c4052f18c8e4bc2c5dc46b0a2162e63cf93eeaabf4d6caaf896ab16f258c99e8670a6ab19049aa58b580be00a2c59c79f30a12dc637d8b70a78b10cc9e28206b16300c413258af813e328ac56c3b51bd5539ea738510b15702741a581e905b20b440dc9562b15313fca7658a78afe22a2c52c64d01c2081ac51c3c7176d4a369468212918f07cc46358a18c8e627e3cf9332b13b0ed46f4484982e62122c4dc69b0051626623485b6b12f13342b9851484cf1ae4133581db03a248ac4ac73320c1624e4768884b1230ed40424849909222fac47c33908656236406883ea7ff081c3f880d127fd622e06d8206a74b100c9d258898e661fc2c43c4e7301a1fba02ac465255a575cb0080549127224c10858858e62193c06e8563040e5d66442888911ee2594bac58838df6383a439c19510e60d8ac40c5f72f555ec632397b081af035c41f587d89e218eac13c64726655c8637e86fb1af9035e1df8ddb2e420efc06b98270faa608c94e8dd881af609c1e387d501ae0efcb908dd30cae37645d3929d0c0a31343cb9347305f060cab55827b05e60861df8dccae430efcc3e982101ae0efcc17987d1ba64c94c1353a58faa4e943f947b58ca615c4b9087b4b04f37346e88dd70faa17ec37d8647304e1fcac3ec8a901ae0efcc17987d1ba615fc2b88dcd161e37540f9987f868a0404aee587d88063732c17c471077e60bc1da8dcab0f715c434258698b0222a2c17d82f077e035c21187c52a0a61a43cb879f1ba64c9432983c70f9645ac37287070d2e61743b28bc70ae21824342586988461f14a82982f077e035c8b887af2a2a5ea445487650ae2374ac17d82f08e1617e1b3863ab0bb11a4b79582f880e0efc6e5982f07fe0efc06b87c51ba60f141e38d39174e1bec3049671037607a458783a705860b1cc2f582f877e60bc9928dd0b05f0efc06b8dd2a95752ac49257ab8c8219d2ac8c57f2f5522ae3b295048abb19ac3e281bb2a0a14ac2f4451d8b6222ac9a340d789ba20fc1df8c4d077e147406b847103de192c45486010a8615743cb93052de6060c2298205110a222447b89650e62547632587f50c32139a2aec8a90c020ed40f7864b078a0f1ca8e855d2b222c8439880dd0fe25cbe9c88206ab2307bc32587310fe2258c4438207040a03740c18afd30722b022aec3b509b61614ac88e2f0aba2c82ac8c4230f8a5414295927f03762e9aa8ec5430c9615e42c0951d1c6638bc39885fb0df6147c3f8551d88461f14a8e95050ea61cc43f8877d2a3f25044b0551d8df60a844f18bc0a5fb19bc4194c6d8202131ca8f8206965b545449ed7a90ec90cfe618833f15ad23f698697528a3b61a4217883101ae0efc73c88a90a8631c432681ef0ca224f472f85fb0df60ed471c84230f8a54143a992fd166215e473784c708fa251428e88fd11fe22049ec820709ca126249ec54303de1c3c2ba8b311cde03741a284c7020204dca8e8868907f10bc41840d781ae137621783f681af61a406b4471885e20e206bc47101ae20fc3258c6d03de0ed41df8e731cba38d426e8e7708461f14a82855b0e621bec3a9877d25fa24f45968881040a060cc2e94e3078e2f1a26ec5fb0c9619943dc83c708121f4cc17972f178e494c4b5896d0f9618242e185c9261a212ca9084dd0fe931b61df8c6c907f11c441f52fd8c9a03741a282072b222504442447181ae1ebc238819f0be24bf43cf90df30ea5c1c0c69851178161d61df8c4c88e317c406b98750f3e11c40f79707076a4a8c0c18dd90c124a4471798518ab66142c3cc70d230e61de37d8dd088e31ebcc3a879f01ae136c1df8c6708aa45e423886cb0df6461ac3ad8751bb661ae2f887a330d561d61df8c7081af035cc39c3bf1bad527e06e949f278d035e06b819f25fa1e7c3d790df077e61c6626986f831a2e9a97ed2fd078e2f2a97ec5f107861e8cc358b7881af035c1df83b51c6a55a4c2e483f877e39d206bd86f0f3e0f343d7842f077e31341fe82f50e62462c198831b064e0cb4832914b22b644bc06b834104be4bf441f586fb0c661bcc3883b51c7161c62f8986b076a31f2c37d5691bb617c4c35986d87823102c35c1ef1fc961a62179864b0cf0ed41df83c7177561963378838b0c71e8c6ed58618bf61beca06585f868a4552c2ec3c5077e355ab53c4112d4d616e6ba83c11ca1616672c83c11af5615e72683c11ae1613e22a984eb0ab2c94c29c3b1166d614632284550df62532c27c5f10c8a))) (q (ReplayFast.packedGroup 6 0x3964a4481e30a3e395432a8609104e1a144f185430af21c0437d952b1de25404948807303064bba380cefb1af63bd4948870127eb11f40c193f49cab60f472c945903c6395477b98c38f466142c1ec1e30a3e645432a983ca6bf17740dc935e9cb35164a4481e30a3e3964c9098c3260964a61d88e8e9aeb17ec3328d61036635d2c90c51f03c65224a2c8e590c0a278c6b998c3a9121814c6181e3324220dc45485430af2382ca958e02b24f52240f18c992a56324a243c4870bd1648628f81e328b2209c70358c38a3e078c32c9915307b1c3c6ff4e598c0a196472a8e4f104e1c3c4548e591c9a150c2bc952b1ca15166c61866f322a52240f1983d28b23ba464881a5834a48faa2cc1e3291219bcc8a98c3307a5164702583d8bee393c72985590c7e513422a867303062494a7193d9307a3542c61c1e33242630cc91d3051c9d630e2fb863f0cde64542ac86733246078cc90892511ea248c440992503de1becc61990cb24b0ec463b592383c6373ac8bd91718ed64860f194890cde6454c738605037616542fb866b0f8a17a423d86fb324232443218675124a1594a8159218bee156431f8673124a540e9ec86052a06127aa5cc75b2972500ac8fc5e52e6a647602884bab22b64540f19489323a027c6ff591db23a078c700591da91207840c1863f0bee078ca888c52b23750d46e75919a9a219caa69c5d529a560f6380983d0941645e1dc8c38b22b078c703590d8f9e0e241025489b21a078ca445913831a1692c88c0d1040135d66bd8d750f724d5ac87c1e31bfd64360f18bacb217030c07d59098aca1282a44c3c31b9d1c0e32d857d01424d1422f87a7097a1c0ca44953ca6af156c9ab875b098e11f447f94b30c2e1732c83d3470b6e180c96659038aca157c77057f38ab237fa481d7f312054a4e3689292b1f763ec5c783c1177d63ee1e183c91aa1638662981e383c663e4c3a98eb0a3e0ed4c7d98e132061954b3886090d0a150c2bc98fd077e38c4a958e32b1fb0ed41df8e3ab1f761d41da98eb31f2147c41398fb31f9641601886bf04c9640e1da98fcb1c363acc7c987513c6538c30498e0b20305ecc7fc04f034563f61df94e3305e38dac7dc9e329c6638630281832ad66382c7cc3bf078e2e9ac7bc073093d63d61e38bb8b1e75cfc0b256c380a25b0ac78c33b086563be1849156acb31594b2c58ed8aca19e275cceb91cf559664909658b1d70f14c74c3bf1a71639e3378836a7bb1bec9ee58e583064ce2a1ec5b1287a4d1aa65c47d2cb2248447d94cab1c70fbc1a858cd8cb603cc3a29896b097013c1375341877e0f141e38b8a9a8315948bd41e38a3e63340f18609104e195438786850af2350404e89e3268207bc0f481a730961ee42048211112a25cc40a83b50eb63a62c25c3b51d414d060f1851f0caa1c3c62a4d4183c6147c32a98cd0c121a142bc85430e1e209cb38848303de0f146c18d7f1afa1ee4204875b102a25bc4b88901205e612ca014483878a30ea0f1c837268263346a081e32ad262720f1d875268263346a081e30906638670f98dfb0d63762241c51f090661229a0d8cd1a8261d404f9340b1bb06cc2038214890b182c0cc8054890706ec21187c525d6541430596d50cd61f842ca85af0cb248cc24295f5280a120c1b3872130520dac35858dba7624d1ac6ac1bb0f8a108c97595050cd61f842ca86590c0a5b542f483670dda122c298863aa5d7096412a83a89c2319642ca87e110020f84975933e83c763346a08e1103c635029a0d8932ad5078ec66809f03c663541df85f72682190c1da8c60a683100c0f9867511162484491928b110253241098c6101fe4d02c6ad5673199078e1df98cd03c638ac631874330834cc448b41e38c16027c0dd81e3030655ac6284e11876a0efcc2093809a833844c6683c518aa55ac0c194e31a8140268048780b19b147cc6a86550e1e6332c6cc797303d6356c6a83c71769635e3d394dab1ab63341e3851f174e2da4c35956b1766060c32c860310024d1ac69c3bf174d4d06321934108650d0637e83410f014d0619a9340b19b0f1c5d7451f8a3e6332c49c18303c1559e04f9566b0b735dc1e08e54b0b359c4703451f8a3e624cb388838b07f4f6447a85fb0f9e171cc1f577d8f9e1ee4c2c5389924635c6440956c8a3f035c700989330b61e7c6b898510a3d35c6325809f0e6207842f8879f2711147ec2d85f10f3e624c325851f01ae1cc46b894e32713060cb7493889ae31e7c3868d710dfa461cbbe9182b0b7035c28f8e04b0531f14211950507524ff41f452c191da4f024a2d3f72751147e41c894501ae147c5f78e4f25824c161d88e8ca583393c30089e31ae70f046b9451f907222a42c080d70a3e17ec6ff451f81ae251441c8831175a22a42a185810af260a4960851f30b61cc437d930503325f04c6953058c024c14a8b98d2b0b73a2c1d88e4c8a3f22a42bc85810c02165433381bb13c61f1493f851f08465414376848b252e07a228fc8a90b02615c37d85790a3e616ac69d8d3230d4b065d688a90a8616042bc864b191e324c39886fb098e11f496084532de65b140cc97c131a75e2c8c158298c961e5c3d096f308a6393472887310bf61bec2639828b1a3504401458c98da21b3c99f58c59aa20ee47165893928a6322a4ec0490339251606b89451c11) (q (ReplayFast.packedGroup 6 0x50a40c198d8abcf181432b95e72691658691f995fa4be50a2caec5390a7a1224089595ba52a005c146595981660392cabd11f056e44a2caac2a905624552ca9d12f2196167c89259518de25492ca7c1b7045e49b2274c8fb251613a299ac56f2669653631f85610ced53be330863f29dd259e4b39716ae3f05e40cd56d78b2a16643d94d758ace35d2a42c42f03c5490e3e28824920b148c29085c72909205e086971f046a1894314853b0bca088a292c555239a2484b6b8904842b085410985c90b96186c30e852526e6205a91ec1b7046208a28b9c011001e0f7c18982f10d4e0dd27f2c6bd09ca48f235ac02d0d6a139424a84589b471a841484da183e23f926cfc407036607bc44943f59b420fd46d58d9f0ca219546d28da9329a31144858d9d031a2c045cd4d9f87ea36ac6d0870f1b3e156c37d994f1736490c6d1857922e5490e2fd855b0f72198cba6847d26ae366ca5c81a703520ffc9218ccab29f1c3c6cf86092a561a142bc8da287eb0fd44138da887eb20ac1fa594d9b52035cb938ccb1b364c6c1da8d98a2e7367c6d088a922e63692ca5d3d11b35652638f9302b28f0ec46cb59458472278a998d4c926626202495c6431255650e03182c3051965064158b011b5564fe11781bb24da02644ae593d8c8619d2c9dc1833273073ca5343f587ea3664c9ac3b51b390fd63f68d9d01ae332c98d83f4960320b46d487d30cc618243dc99351b4a22a42a18b01264a15c46cf8da30df61d6ca4c847d12da64dea5999338c2a5482580c82d1b5264d46d299331b421cc4622874d1b4264c45805935905a36a432386090f3e242c2f881832e2a3664c9a8ccb036e0792c9ac7b908224d6cb7b896d0e6223d46d087cf264a1bec6cf59339152629c2bc8da1297a368ac98c0f926e164be3ad90b0b25b06344aa592b83e6100c109574f88125d3a9e7c1f30fb24f3c33c4ef5b256103c2018ef4b2573b042048ed4a39b23ec94591cc920b19dc33c860f120950e632086768b7750e449085bab24f248c98697bb8c82531ab8fc2352e3d06060fd8180a99b17b4a6654db8f82536abc4c5f72f11164e0fa8592af4f1ca4bdd55298aa254a2a90c5fb2a4153e62fd94f8aa571524a9554dd8aae5372b0fc5952c3d57ee01295faa8c317bca30523d807248f2af8c5512be14b662f792d8a8571524a155775899e1caab6cc6412eea5eaaa49c6412a1d20560f9932125161f64b6c475f8cd61d7a3dec1b30f7916ee0808555102a19e4309860f0b76084ca4997a6920b16fc48256d78c2619da482c101120a14827bec1010aaa205433b83ff1242209494588fb0ea63df240ac5550cee50e44904813a5164c8440988150c3a5b5ac90c7a53111645e4908676b22b4cc433b590f8d9a141ac70c3d9074d6266aca989904ed632e228844d0a2d42ee3e987f4a07740ec09690baae23166c2cc8372a4a720542e397109273159449c47bd8f7a494ac2cc01d0046113c089853aa87323ec9458101042a084c2e49438b07f060cc1c583db0362efc1d88bd0aefb1e5cbbe576d8aee5db2be7c641271d5dcec1c8e0eaa8f165caa357619d9660e46b7574b8ad619e2b40c5650ad62d1ab2ec6fb0ef9571628b8513099a1622ac4c08d308506061b48180aa23133429e550fa4be1fd2a81d7731d661e8c71c54cd8c7a1682a63c7d5298b1ccc3fa53938cd24e4aa55c5550202522647d928b0c3a1864a66548788d616c2a39c7a11b99516608094c69efb3df42aa94c4a39b04048e6479d867a5f3a349c7990f3a1a4a9fac07727194d8e3a99472a39b53147bec5c90a451e0e399833d0f053bc63cf87ce9dd313342b794fe8ebf13343af87009aeb01dc09c4d418aaa18fc3398921251623ec28f47018d6249d49b1451f898e13a608094cc83c7078ca4484e92ce23bc404e985b0a3e5224778809d00e61c042fd848d09d2078c38686fb0aca35046ba81a51c093506729923f1a8224942b993d92782394228fd4891de2027438081e31efa147c0c18ee9322d147e0f1948909d2147c32d87010bf63bc47be809d0c0a4d242d8879708a61bec9fa99169efb1654a448ef1013a1c042fd848d09d259c40f181bb0e1a1bec8e68f7d03c65224778809d1ae9473637d848d0e1a06ec2ca85fb18ca3df62b286430ce620dc7be89250f8a47329fad83f0c8657129c4c54d295659729bfc643271219ca9a5c565286947362fd86052696540a815d02b237e0a648e64ef1a91213a40f1985931c252240f081830e023ba62fd8e958c86544272cc6fb2e1d3956321950f2d011c0e9bf85a48e0313a4c87857d29121c043814d7b98ca35d61e08c389273154c77147038c16027c0f093810bca06d425d846103451c06a4484e903c6147c3028701321e027cb76857d268a117c49c8703147e0ec452e4701a91218144f184e903c61c042be98568e03522430289e309d2643c04f934508be24e2274d48903c6147c33294591cb260f42fd84e91dd63ba432a8609104e1a142c68eef0a8615e43dc8ee708fa1d6cbb0948689d3522472a8609307a147c41386550d0a150c2bc99270c9a07bc0f187012e9617ec72c86fb1af635d404e8e952a563bc474794e308aa06cc20881832b122424274928b01a2038410b8d9d01fe632a74acefb1dea4fd4a714d7b9af654ac1dc8e8e9af70ee474a4701b07a) (ReplayFast.packedGroup 6 0xcdc19e8afeb26b29041d88a5eaf435e8467b58c18192045ac58c7a10f4634c2c31d05502423ff2c11c8e510b201f2bd0c79f19e55b2e33596caa50f06e4943535fa6be447a8cbc301232d561634a98c0a6bf44f417e90549b4f5e84a2f4b0196022c62032c4ab00ca122a6ccc6c331610f3ec1198631c410e561e783951bbd1d462828750974306d49af4b018f3e5612294c2210a510fd66d38b0117360fd411e996a9603369c1fa83c7088a36721fac3f517362c04415996696032c046d543f587ea3664ca0993487eb1824ca08d9d07ea49445d043f5b2820fd46ce8ba1960236ac5d0882701ae332ace1c6090476278a373c6e7094a1c32ce0c10d2ca14fde3cf942927ee5ec2cdfc0f90cb6030acdec2cb259166ee0bd9231082a0dd29dcc649277147362ab91ccb37314dc08c59b7845a4fc2b5cc21d2d7166d618f9626b3670f7c1ba59b18d7e0c24b3b55c1846e5702cb9c1b704625c0aa9bc75b32e6526247cc64f01ba42ec4b1888711f254dc103540391f64c84a0185c7101d66be3dc8a48b0f7194cc3d54c58c9e5312b03c2c52d314ade95b95aea4bf497cb03555183165542cd6c1a303cd554e0c59552ae671f64206835d2e664f4a927c7d5249d4dae2fb936ab35715c4a8859a784621824cd3923c974308c430481c30cce1f1421394bb281248f445086330d0a17a42968ba0b35301bc14659a7b2f60892464c7d511916696cb18920a8ab17dca2a9716b34706e4047926ca79f4f3c40a8920aa87550c41253c3908e22ba409c40910264f0a9c4c5f508fa4e22cd0d2ad2879667e32892ad2f7d66762a3960729de2482ccdd2430f8a59ec1d45307a60e241abc6d78d0b6e4d1c2858603296966664118766b32f135c3958639019d11de3658476ad1f1c4cb47599589be124c22c474b85ea1d2acc9c15b01f166461bf8383225d20f617a835085c71c4c171428f8dd61c22036c83d051e01b42f4598f802e003c05447878f0e0d8acc6c6c3071600ec132598b8d720992cc4c3911c89661e14b8264b30b182c96d8029011e12eacc1c0510a2166060db81e92e020524cbfc1f5044565f620d81c32c8a08bc0fa997b2fba175492583a30d420dd228fc8fb251607bc28f48178af2205acabc1b9045a0424111546b813e182c32b845f10ba15f424284bb032e4b6c075946aaa170794a8581e0a5c70bfc97159558d921eb2ca7c019003e045aa5cc54929715cfe0bc81fe8d4b1a9411c809f24da07840da995501de068a6d0c2690345329e31e863f0c86329a4fec3f1105d26e63d28da08d4b027c1a6973f13ba08e4c3489b90d492776129825505a11a9612982550d4a1a744fe8709053526e604f994f2e7e08e404f834d04a60954352869d0c1649b40f082d10bca060c38484c10536150c4ee937f13715cfe305973f2dba651450a83b114315cfe04f823928226554b9f81b9270153960f785f70c865392caac3f1013e08e41a6816f0b02150c0b280ff24da0784ca781a70376060c1f58cd332aa655c1d88c4cb2af655c9bfc5f726fd655e6fc8dd9262e3892caacde9189e59ce2fb945699a7334c1d88cd0aaff07bcabf56478472027c0f05615846a1c3aad1d647026d40c6818981ea04b6554cab4e45a5ca22e4b45868d06c51ade35b8495010659cc22c4a538f721eec71d4a45ac2a2034cbe8c4d148a17dc327822f29d6060c33a8a4fa4c24fea524c5f70df619c481287ce948b2914722841f105620a45248e791c720ee4ad18d5a94932034cbe8a451c8a107c41493ef0f3e540c1dc95a31aad291611781b7083e089431c88250c6618a445095c9105220ac33686052ec617a429b88790dda4b6c34e86ab0d5e293c4e18a5314921eb4b0885f70aa64d144bd944b1489568e4148ddb105208bc0db88a12b921f54cbf95a32df24fbacbfd8b91495568ead180290346017c0f055a3812e07840c195a31bad65f66ec882b1bb965ee0f481e500be010cb2d589b84a6626c13a5979808a65de3668274ac2b20a46ed4e65a9c6027428382d09017166c2ca81a28ffb202c3fe4e45845e4cbc0fa970d036e106c0fb82292fba01a412a961532ea00a4cbb804303d218246ec970d045e4cbc0db841b03ee07d411497dd00d20954b0a9975005265dc02194d303d218242f580510092060cc9f86390c6e18a47228e651ba6200c28b4e659bae51346e84e45a6a639947228e5d1c7e65e472f4e458ab2581ca2689231cea391498695ae9ccb39947348e4132f31f54ad153538a22145c9a98825105d65de117932f03ee07d40db841b04525c34bee806904aa5854cba802929d607841d1809706ea1a8492559758d5a00541ba81a329d60e8ab0ac1b7045e106c114932f03ea5c34bee806904aa18dc31981ed0c5219b4302938b2ec61bc40c189692dd620b452885f72c2a278c1465615938a190c226897d0cea248c4408203272a0344b0a95bf148d5d8e30281992ec565ce9b98522a897192c06e944b2aed65c602c802d024201fa126c6b7049a116446e88a2b2df4ea40c9891311120802afbc00f022d0706afb9655038208aacb6c5fd0b9207360e6849e80ab180c02a5967878e3672580c80d32da20c45809967173565b6416996b9b3a65a61df8d96b2cf0f0c6cb596592ca1fcaca3d9471b314c8eb3f93232e2d658e47d93211209636643f895927f6))))) (q (q (q (ReplayFast.packedGroup 6 0x42a27f3c2f5215916ae3c9830105f60f8c17a90ad1fce16ac3c9830105ea3fec1f18fe70f260c0417a904f214e050481e4fe785263f9c3c9830105f60f8c94786bd05ea1cd422c88e510b2414c856d11f20aa012c855d5950f96456a829c2931ff2016403f811f207b110c1aa4ffb857a41443e5804b2b2a44ea7fccffb1ff20af47fb4ffb85860b2488d4fe78d7a683445145ab849a1e4c18082fb07c60bd47f385ab0592413c853804102a6541a2d5c2f5223e415485680450b553f9e17a8ff71ffa3f847f38f6d80960b7a126c49500661cd4126479387c6447439682f50f264014cde99f722951e4e1f1911d0e5a0bd4cf899ef009656548a587932a7d21160b999889013014c17a941c8f271b34cfb45ad8d9a54fa2d5c13d2a0d111e3fd88092a350f8e39686bf05fe0c1489e830920a616ac7fd85ad07c6054c0208f6d34120bd407c80f5088e142406187f93405111e17f830920a60bd4182913d0b563fec0a980f9008203d4268872d0a1e196cd0143e3ac5e00ec0a980411eda682412d82f5088e682c07c80f509b613fc281801f018640f42cf92a7108a44fc1f18792888f054c020962f070a00ec7b69a0905ea03e407a850301861e343fd83fd07f61eb421a83cd07c61b248a0913f2dbe0e3c158844704a116b618282ff227a0c2482985ab1ff6054c0208f6d0e5a682417a80f901ea007c0d1819b0cae181406185ad09fe4cfc3fd9a028b5b0bfc18490530b563fec02082f5060a44f40a9872d01ea03e432b84d10a1e672c2d6998f34160b3cd0045ab85fe0c248298305227a1afc396825b05ea01cc0189131207a0abc8a190cf00924d848a299950926238c855889d01f203d4132801f09a20e1c0d1850f0b56452a9b0c04902b603e407a84db0a06007c0d1819b0b3a181422e81e9267e238c0dd889d2cd609941bc913e87970e441e5842f06a90d662218358a2ef0b149b050ab823e05040ad90ab228a0164b3a9994a2631cb417f913122ee681c0e7962eb40f1cb417f830920a644c48bb804d006201cc35f9a1304ca225cd039a112295681e45c9a06885310d42145a078392066c0b8817b227e0eec3c3513185260acc14c914722621b2c147517785fe0c24829804d006201cc182913d0d7e1cb417a9143219e681cd098265113a215c8bb807ab42768441c39a0ab42301342d696c30346067c0da926cb40f047c02680f92a0e13fc8558129228945de02c90ab05bf02f416f5143855e0e14c82889d10ae238c0c1807303c2073c01d82ff0612414c182913d0d7e1cb417a9143341645dcd03804d342202040418059023e541c8555a1185fe0c24829872d05ea1afc182913d00760e140e782af320a22744719a0b22ee681c0268b8b10ae060c2469a1109fe451424b9147058a11dc898981f00b62f242b3807ab4230bfc1849053009a1cb423a86cb34031f2cb6f5177b32a4a9c8a284db3325450e0e78385030601cc0f0873310022f2a81eda072249401617a96412b2e1b5caca953f052600ac0298045207a67c480299bd057a450c8a490db22ee68048c1979d2272093c05a84490dc2016c040885125ca20ecb458173071a4b748b151438602433c8a191472262125435a81cf00b6683e4728859010140f614982f5207a67bc830905b1fc266f415e86bd20be414424a805b039e02044299a0d91ba1cd422c5a0ba2960bfc8c55a099ed60bfc7bf5a07a2ee0bfc8a1562fac5e433ab6fd14705fe460a802d00506023fea5b9c0452dbd2ae61f0874e81bf2dcc06f80e115712dce56580db16e5681640087aeb3f31ffccfc5a0388860ff2d00d183092a45dacffd18b0f96460acfecad90f422ba2cfdd9fb20a60bdc82759fb86060be488e59f3b3e6200ccfcc2f50e9967de3e59146b3eb0bd407c59f385ea67c407c99ee8f271e4c1ba59f1b3e20c1c180913cb3e3452417c9156b3df415483082fb20a567b611d81e2aa6308d498d49058c8607c406d96390ced224644a897311222404080875b120917164b5888d0fb2171497c445b8d8a116ca988262b3d701a408b591183066442cf4d71906e9679e221914eb3cb52ec31c94a0b3c7092412381b728f96786a2485e8b3bf1f141d359dd869e02740b259db88fa154429159a5b34a5512468ce3327a6390a408c1ef112610cc2e588cf11a24c8444093ab1021676632180db0672568ac89c18d0b4506ae02c81ab03a14fe69fc87f4ab3b629430e959ca89f1924c89543f921a1874a1f451f8c36513a09ac0dd0a3e21a409a405583060152cebc649031a080aa34c55128d1529ea53818303a21f2ccb659d58cb218eace9d391123167460db822d2e05609e02281e0ab47568c33b461f8faa16343cf861f12c6609a636c1ef01ba152c63659cf8a3e21face6d9a710ba51acb8f59a78c6e18a42be846101e21442c02c65b2b7d5f460db99a6a3231b5cbe8502b8bd212b40f4490784b209541cf4009801200141c883630d1a0a0a345d2e5258e4a3c3458906854f60148c882a72055601612d82b320555a8614596a13009672e32b845f0a1d6726051926ca5ab1bf496a59c78b0e4d142c440bf817e03dac58c3792425008600d8021022d5e86c5897a0b38b096412b83e8b2d71bec74f59678b320dd2273c4e70ed61262ca0c70d059e0782b4fc1bb074e07a40f2806380c65a7abaed75d1b3a) (q (ReplayFast.packedGroup 6 0x58be00a802703465c52b14c6512dd557de3ed83e2abdf07c4321956faade0812875d0e506f643aa166c2cd32f1569e33681c32e894f7e2fa93deaac70c7cb2055498cb24cfa7fdc1a91ff554be1f683eb0e992d6e07080db16b5546e3e288369b330e1c6cc525588fa115492a54fb9252062ca7d550986260f7cba354df8ad62412778c5ef0df63bc2a6ed4dd27813f860918fe0a907068c00695f6a88f511c3cf9482a95f20b46fd54978cde20baa32c0a12859313e1dc8c4ea8670274a16c2d12ac60b62a0ec65b27254f0e4948b9a9c8b154c3ad99a488c3130425e846125b5212e23e854f0eb657bca3f4717805a5ab205dc5c52836247444088c5109606bc0d8933907aa02ec0c887171c89231e3ec88c6a6c31bec8c25301801e09da961c7c106d60e8a947c72d29453db67b6994ca51b0374ca692610401494e028942ca2ef19d42df92f8a287155c8a15175a64223ec3ad855724a504d62a58134a2c358a48ae51438812085289fc5490e621f4c85d875b280625622e0c7d30f72152426394990eb61704a59513b8202103c0f988912a6e172410b512db0d244b2898d5a72b5d44b699286090b02027c0f4991f03c14496b9685c18b8225aa88ec40512cd08563ad88910202085247cc7310ac623e288dc4050865433e1aa9054a15b1e7cb7a50ab831a242a854c6490bfa50ccc8950a783de414ece79394a0a303fc946446588ca51940f0503781ba40da81ec551295d401ea5894bea00b5804aca4ffb8bfa3fe603b94ae9fd719bc1fa48e191c265427f3c11f32612c2e0f7895096135524585855916113e6e0f7956d1fd608427b6d261278d142691d8509111907ae0f583e89c8b4f0c1704a0d8f1e48c24a3d1370562446a46ec6a10f8e0dd41d148db8086525a460c0bd24591fee3df83708f2708e4a6f46df813a091a0e3c01d004e071cba245ad883a0e9a2d5c57d0a29142644093c688cb0144239444789fa54ba145c28b1f360a24351800d09850f8e011802703fe551a1e5c1ef27e501d603a900286b3180c99f934708ca251a16fc23726350886324992c82e3193463640b984420314cae811880170bd41f1879305f605c488f800b340500f627f942c80170f8c3c9817105f6447c22183e30f260c040b8904f0016449417d911f05ea01347b38f650e260b7c01e83f3023e054c0ad87e11fee449c1ac80b9100a0b9602693008173429c1e6805901720f840fd83dd2242448c1c782e5115a229442a827d22360f2c03f8083005e07240cd90ca8797123424b91290d9645da1acc29306a105c6005879306020bec17a880922a2416c025959522f25aec3e5917480fb056c27f80f8807b013407c83f307fa03d428487e10185002e46e8073007a1e4c18082fb07c60bd42d6911f209e44a400590cb03c2073c03e911b058a0ef48538171224e056c1ac417180b200cc35e8493332a04a4c11407da196073c180904f05f6447c01986bd08a6112402d82a300fa449c2499a0f332901f686581cf1ece3d9417a815b00fa44840b8912f32a61b7c1c48bc682e31b2407c878f09ea140c3d687fb088e18ec00883e1255501f615181cf02e60dec03e88c105ea0f2a03ec171214e0ef488d82a33311002e1f185ad0f260c0482782fb223e237417a804905be429c02c800b1ece00cc35e84530e2628340e481a30b3a181472288db11ca4b1c42c85ab0cb24cfc3fd961f023e056c03e8493224d16ae85380b90b560fea722c0330d7a66547f3845c82e3093c05c80591075002e01986bd0892093c00f817101ea05040ad90a7224e02e402c800b3329283602480330892093c0cf93510336167426d801f02e2117407a88e50282429c05c95088b5b23740198073007a1af43c9830105f60bd42d6915520be012caca91871eda141c34c929b05260af489b8ff922c20df41c88a0d033e4d440cd859d09b605c422e8e4511b5283689b91610722461c1be807308a657345068e2f092645ec0ad80f901ea140c00f824d03453fe60bd92312f92066c1ec94d32fc53db617a804b2b2a461c039845321b207840e783890b3e2f1c2db8443258516b63c983010e5a0bd42d699bd33dd16b617a85ac91bb00f43c9830105f60bd446e8f6d1ffa3f84b5d90029edb0bd4b5999b522a923761f18ff707c600f489482f50f260bec88f8301209e0b3c0a9835888af068c0cd824d8c0a4cfa01ec3e30f26115c01e8491092a0c0482782f505f6447c126903c88af00f424a879305f61cb480287cb08ad1b7e2db865701f1115e8ad99b5200d09360a9815b200100f63c9830105f60f8c17a90ad007a1e4c22b830105ea4a6c13799b504e200347f08695051a093482844578f260f8c180904f08ae056c82945ab879a0b9222bc2f506b200f635e879306020f8c17a82930b5600ac019803d0dbe3fe43708f6d209e3fdc865815301f203d4a8384db003e429c94788a311ba115c2ce81a29edb1b7c17a82c92b2a1f2c80346df85f60bd4855911e8b571e4c18082fb07c60bd485685ab0dc21e4c18082f51ff60f8c3c982fb060216ac36f86e11ff2016405c82930d7a093c17a904f1eda1164cca8fe789b6664c8934f6d8892236c472883b10b205c404081c9039e4bb486546df8dbe1b847f38f6d209e429c88d912d028201a4ae9852f20a71dd48934f6d8dc20bd415e90511eda) (ReplayFast.packedGroup 6 0x113430185b10b6a19643cb93ef146119161e883a12dde28b230fc4c7153912de11681b727010e861e88a21144e254c54984b703e20e844c586070c8a187c1e389748c8b19844c799310fb25c5cbec89888c3f5b541da897e87430e841a283c7223a26bc55a860b2daa0ed453443a18c0e12dc0f885f10742192400a86a900461a6c1a290bd078e187c322890901ba3d2c9e2840114d524261da8a628c8b0d1488e80150d52008c34d89ef1e96259cb6a89aa8c3f0d1488e882714ad12de4eb89770aae198400a86a9004e008c34d801d217a27442638645096e24244ec8747288e1e7c30f873113b607b4b7a92290d060ed4a5d8084921361fc2ab8345104e276c20291750eb624ec96a878113761bd4b7244b78aae17c42ce80150d5a009c011869b003a1e5c3d583c71322209c4ed840522ea1d6c484893b25aa0ed425b89bb307e0212549ca21152627161df89c49527254c1e88a21144e005435480230d362a4c58c8aa9068a447455890bd15363d2c4138aaca17b113400a84510046194c2bd85110a1e0cc407a4f4b8c9e1fb40f884db01ba1cc44f580f70e8e3d2a549ca9310721134356869b0f5a5bca549c3d10c06113432c8801267d259e55a99311c31254e1e88a21144e11344b38a93122e190c49188812672060c85e89530c0666524a9d0bd0fda07c4321891712462204103945516320f1c4a950bd8c86245c49188812672060c9868a2903e21134301885d0b6a1e5ca14898d278e2a7a549c5f713aa25dc30185532e964c8c49189db261a2a4c4ec95af0c824ccc3cb934513a12a4e22680150b2e009c2278023003a19642d883b503365b2c042496794420f445138015004e008c00e863d12ce25dc2a994550cee276c491930d313e27643ed98910f8a289c31e8f7d136e2816aff94a092cf18f42cb844f03e2245ca2a98b9124622049f08207076a254c4ba898f13da25fa4a9c0d1076a165c2278555120a03744a989ef13fe259c70c89ed1355259e226845112ce56fa4f7c597089e2adc4d889ed8c165b2a4b3c65b1461254e226845114d6298cc028a048f6f553c9f0454d8c9e4fec444896526650f465138a2112ce0f4432c844d0a9a181499f87970f6e17dc2a98953076a27b437d8a61334a4c8c54b49ed876a1f3c1df87b914ae669451b4953802a009c011801d1296254c990933d2e2e245c4ed89c5334a0eac04247b794421edc4dec3bf14a11536510851b878e0efc4cf43d18f6e0f4454985832fe2288c22686fb2436289422a8a2887a31edc41b8a210f6e259c32d83d115523c0c28d866d15221bec226801508a2009c011801d0fb6551c4e981ed122e190c4918881040e27bca51451b95520f344f68403279e2ac433595f687a3288c2c687b71442259cbc497f1144e4aeca65863d0a9a19cc49089271282577cb55866d26425c5c513865b079a198422684510d521ab401380230df627bc28b850f01e6056c0a189db137a056417887db0676664caa399f723ae42f41bb81ed0a3647d41e8887093df1cb43a289ef2e1d5aae32d844d002a114401185893259577e51087b712ce289ca65854d2f1219cc49093212e2e196c1e684510b2e009c01189db03fe5aacaef54cb8f6e275a860c10121814aee4b38a210f6e28b432481f10cb6289c2a696cd01a2632c39687451cb227be19d89fe89cf154caa2892527b2248c478863d0bea11f4263845509ce532a4b3c8390f6f5fc45108a27089a005401389670f6e27bc41397f10d5a1a6c3d583c713525b3c4d689b10a9e1e7c913d2270d06461a898c44d002a009c4f7c19b2d891ede356869b104e58a43d587b693d71f5433084c722611ede22785970c125b2c3db83b514c11ede22785970c125b2c413854f0bf61bec4f587b7145127ae4138a308f6f18243338015004e008c00e87d50f3e191c91399510d061edc3dd80d72e8a06dc4f049678d521a8c3b097f114420f34513802700465b7c0ff89ef0eb6259c4f592bb30ff0f1c4c852bb878e199c2288597257619543fc863a93d708eccf6936113d527beb7a89ef08060f1cc3f89b533da263ab6fca2110621aa435187610cce5fc451384510b2e19543fc863b03da68043ec97170eb6259c4b5823526c21984226880310025bc4b7996df1519680633384510caa165c3fc863b03da2a5c2fd89db089a2004b798ab10742295a4b3d71712de2504480896d27b21d6c3dc8661078e259c23e854f0df653749128fdb12ea19fc341952092cf10144c3834512cd67de2a79384b0174614857875b0202263ab93c1e313bd511eb8b896b261a113400a802700460074b93864b201e602c4e952bb9362193c22689b5136210143dc94472576602c4d659cf8cae5baacd2c597089e1814b6559958cb216c2cc9c6a90d461d94cf25989831a4fdacbcd6c52b2e5bcaca9c66f048965463f993e5a61a4f92c98c44d002a114401186530af620c4c96c5110a1e1d1407a54dd8aae17ec37d847d29b9647e08b822ab047063451457e3936201dc54a50eb8a9a261a872d0eb06fa4392b7ac1f303e226daa77c55315422adcb7a89db03e253bcad785b924bd40de0809036ae63276c558942b152d4b3e3ea864f2aee4fec3fa8035016a039496796a2adeb1f643ea8ab6adbf131cb988a90ad771f84b3a56ad848a035ab3ac66d03f2551ab35d5ff308d))) (q (ReplayFast.packedGroup 6 0x2a3e51384510b2e5c144148ca7053e2a3a947d3190bae48a44e246458c8a2954947938987da5be2322ca550c8a4a3e91489c98c0627162268015004e066cbfc85b48c8b29544cb89c904662714322928e938b17dc41986451389272698d89c9251f0eec53249c9a63617dc41989c587762722419c18d28a5161e4ef8a550cde161c4e2883324531964b5d49c5a452289c94789c51452245c491926925774ea450a528f8bee2a044e68a852f0a248c93493a9148148a62c3866f08a2165cb8288328767265c1d98a1892a7254c5485175b3c6573a547c5f722ea2a3cc8c45878b0e6192523c42503f2008c00e81b7336e647a4e8c79f0fe1161e3f2967508a2165cb8286590b0e274454d8917124649a49d48a468b0f1f9421281f90d521a8c2c387652a85487e53083bb1351161e51385f72f0a24b4437892111f6151c3f284510b2e5c1433780ff2cde56d43a9934f294217542f393670b0e29f44e78a61077649144d499b7130d161e226844f0b0e05340a284ba8b0f161c86b8248a2eb289c54795b50a4611f454649bbade245d44dd4a998cce11442cb86551531486e2ab8214a27f155c44849cb9396037453850dd94ee192c89f4f75813e49ba7a5c073271116f631f84c72c5a500c40789210b7a19ca54ec29f218528160ce8a0494ab072c50e4a0983de28a44c88996940b1d6c86e9823132d274e51089c114321d0c2a9991493771134228857f0ca614424c9d3cb12451916011801d022e10821d0d33d2c05072e4e081cb0742190c51385f70aa619cc4909321136e19144148a329323190c9d346458c8a072c3218a270bee154c3398923261a22044c889932f9e50a43cf8a4c9327190c0f889b1274e2ab24c8ca270396191432185f70aa619cc491930d1322264cbe795af148d264e32185f70aa619cc491888113624e6452a49918c8617dc2a98673124622040f889911362081432185f70aa619cc49293d91eea2a5437d81cf27bd264632b86430bee19cc491930d03e21f54a638991153a1fd44c989750e5a03ccc654645944e072c32185f70aa619cc4909321136e248c98689d30c8a2adca779429339e26ea322c9d30396190c51383a10bee154c3398923110207c4504921b040a060c50299a50c0a591c3224a058c8617dc2a98673124611345028f4b2451281632185f70aa619cc491888103e22a7c55684e7314a2a543528a04a43708e4ce796ed2fe21ab434d87ab0c8617dc2a98673124a4f64491930d110207c4102921b2df250a290dca95155a11f437d84990b3e461a504c9d30396289c1d085530cde165c227921b0b0e1624ce7860b2d965be49f78a0914a9486e32185f70ce6248c986888121ae486cce791818d5a1a6c3d596f9088a460290dc1f124365bac90f93c7153e48a6c5c8a9aa43f2634ad78988a43719bc32e99a50c0a191632181f1089a08140c185b50c8a1e5c3dd93ef14922a5286bc60b089a113c25c84bb01465bea4e9c3a11052072c51386430bee154c3398921264228cc4dbc7d92919264649490d71245072e51683a1144e00540138023003a072c4c889b72262274a4dbc3a1039626dc90d882d1559486e51383a10396264489849b7944e072c4db882b074126de3ea81f1089a26dc8fad6c52de627560c187970a9926de3278661156252642e0896b1536194c86b49918cc208f4416962913aa2ab40f8864f10562ac43ad94990b8225b44b78a9b27b224044a09671264a2c64a6e8a9083970e8451391f524361f543cf81cb132250a44ac9321291a20ac4da41cb8b3a1ab434d921b0fda1eac3cf83a1144e1aa43519989243e20ac3b089db0eb6072ca0d918d046e26da90fc90b1056276a90dc0150b3a009c8fa819d0742289c90d921f1362063491496ef2fe22a5437d854f2856443c2bf8a9ea453289c4c685571056444e51386a90d461d8455b875b21ba1a0c889521f905a0e8290dc82d13b147d61d0882d23ea192432389d8a3eb0e848fa882d0d521ab4351869b145d47d62ce86ad0d360e8441687ab144e47d4415879f047a289c35486a30ec2276c3ad918ca3eb1e7c3ea86ad105a18242c68667079a1aa40f893f7285227ac0c189592e2a4c84a46882b0fd62a84bfa8653036e0f8a8ebc50f0a2245d60798748a1af193c226845111024c34103928f0fe93dd60c1818d10ba2ab27a5d30d1102190c0f887d52aee66743fa84e5088a3dd254ec6430bee19cc491930d1102113422887d5289655dc4d587f501a2195ca704a938c0619642268015004e066c2d84a09876229aa502cda9317228224f7c41f2c89278622689ab135226c44d685450f3e115490f413593aa2c6454880770269275e0c690d693772ac43cf8ab692a71e7c54a49098c16278cb6e4645889a16c42da86590f2e4fbc53543d18f3e65421d0c3d11442289c00a8597004e113c011801d074219144848553076a02144a989910c165b2c99189da92a700540138a2714420f441d086451212008c00e8553076a02142fb844f0cf24c8c490892313b64a2c986866b0f8a02bc4db81c32466274c31e989f13b21f6c5024909802a009c011801d03e2245c321892112464a2c4408205076a060c48493e112a62684b6e93d5306e27840d392f892a7190c0f88917124622041028183132e182c04f9842921328a432181f1122e248c44082050306) (q (ReplayFast.packedGroup 6 0x741068023022a07bc0428a27002a150c0e3857b014e101c4c3898f0bf61bec32287b9317d101e080840703961d6cbf18fec880f2a5c4da85fb080d072e080953711221724a9a41c78a8627040d681ef010a289c0e381a9039654d48538895153e149455089732901072e330898d1312263c32785c0838f07bc4ba9053135504d622696f3010a06b41068a270d52008c351801d026a5bbc08a81c7131a040441588ab156e1d8411e992e838f20ac2a28a27035a02144e0813503961e7c10686070cce1aa435686a30d361f243b081c7047a4c948c685250e8e1cc48c54545944e06b404289c1026a072c3cf801d041a008cb778115089a5bcc35486a3105658bc3b08545131e4acc4da45458f3e151485589748a8b04043ad90c883975bbc22696f303de2ab458c855703962994415962f156226b44489794839707bc2a24135889a5bcc0d689c103de021451381352c5e072c5568a650a8b406c4158ab083971134b7989c1144e06b404281352c5e19842c685f1039611f42a28a6b0f7606cc2e6888f247620ac55b4545835a02144e08a27026a1e7c11e882b144e1aa43518761053e46320e5c1ef152a2984415901b152d04d622696f3002a009c0ce81351352254c548818d2566437c11f8986826b1134b798135039656cc00a8027033a5fc437d854f0a8a2a6c4d681a90b763fe458c45bb8d521a6c4dd45458f3e26c40c6840721b208fc4c643b38df6489a0e5d7f10df6072a09ac44d2de656cc09a83b3135a0f0c52643b38a8a005422696f3004e067422a925d22f2443406e823f031a25d209ac4db002a009c0ce844d026a1e7c22a83b3136208fc4eb413589b61aa434d8aad135a04d411f87472fe24cb22a5c085105d14963ad8aa0880f154480a41cb8a9e489a042ca55039620a42a58085035a289c0f18407150e27344c285f70a4a0404a2b87530366611c52f440794aa072c414854b035a021435481e3144e1a8c4bc85570eca611c51685bb080e28620e5ca27035a02142a586a90d461d844e08a33145a1d6c00a80270bee64f4292892111f64c8442581cb12f2288c4848a931409152e04286a90d46209c3b0854b035a08345138023003a20b4545875b03c604544c281012161152e0d68a270a9610bc4ed81e3228625da2a5c1ad085e1aa435187610cde08345138015004600740f181150a9664c407b85df131e40dc4b345dfa28625e22a5c42f03c65fc4c0586fb152e450c4c34085810a152c4138a2c8a971aa43518761134602142a58a55035a289c2ef875b156a1a0c51381ad14aa152c04289a30d521a8c3b085df0eb62ad44ed820d002a009c4c097f1152e153c37d89cb33da44c44da819d1562063488749cb835a08345138023003a0454860898e8bbf08344e58ab50d06177c4c08a9693971ee4204914328a225c481787b9041a20dc3418a990bbe07b410893e30b9252e44c089a9130e59c454649a3810a152c0d6820d144e1aa43518a87104e2a2c3b0875b0d06177c53e8981adde435c12045df891a153c37d97f1244902162a581ad041a289c33785f732a620dc2a98679124649a404289cd326a669452093a91509021652a854b0cde20dc00a8027004600741da85df2cd602122efc1ad0a9619bc51388370c86274c2c3d66b14a9155606d81368a9720b451686a90d4620a43b081ad144e17dc2a589970472154c33c8921251623ec2aa898f053e14922aac55328b225e22a5c5f7105207240d4854b15261554c9e83c3124223ec9908a571096290a2aad7f10cc2402c4ed89cf0eb61ee423e86451fb617322a5c9c1039217dcc9e8923110228220e5ca192afa28ca0d6c1cb035a161c4d183c3147506b62aa89df004600740d6931b0bbe10821d9c9b1131a27645568a9f152a5f8c2a5847d08aa42a20d6c9df03f2008c00e81ad13960eca455c015004e067451389b1131a27645568557031a444a1d9c8ab0b0e26020d6c8ab144e277c2c381ad0766179c2eb81f915324944b7795ff269e0a7c5238a8915025ca453e4a478d5a1a6c94787ab271246324e5c1172b8122ae4ef81f9153220fc4ef81ad0bce1aa4351842511550ece1d98237130106b64ef8023003a06b4212936728fa177e11a8116835b277c0fc8a990b0e19b4bfa86070c02177c0d693191303269c1dd8a5e835b08d411b8985134e2a2452f8a8514fa273403b81ad284d177e1d9858793be19b40db85870bbe155430493e92fe915562aa8a2c8bbf277c523858793be06dc2aa866d03961aa434d8a750c125d142c38a6d0bbe0ed452d45df839629e451385df0caa194c86e8a708bbf289c0e58a790eb61aa43518761036e19b430497450d5a1f2411886851302177c9484981836e18241188023003a088c08b88ff8292533a2efc5df14de5fc49b0464591fe25b442545dfac2a4c944c0939f1396418a2c3c1b70cda1824ba286ad0d4620ac4168a790f9229dcb14971514e6060c485455593be161c0e585552e1a28722aac1cb143a19142fb866f144e11442cb8023003a105c2ef8233274e155433c8921022e1084a3e921f034e179c8758ca72e0a20a45509731132d43ae23e85f70cc21ee448a858d145115562aa90eaa74f48a42ef8233082e008c00e811728fa175c4e24a8faff2066c2db45df8c8a105cae780ff251e2a3c2ef866f194f1aa435188ab105d) (ReplayFast.packedGroup 6 0x1e0403986f50df612f4511429f8d461a6c35486ad145a25e42b58a212cfe249c4a0892d11ae248c98693231466296c31e989f145e1f6c510843307fe5bf420183c70f8a490c4ef89972b4e1d4c305829f0f0129be5108a2d0a864c8c519967f125a235c52d84332dfa0f1ccd2899694db20e43f08543145a59fc493894114b60214228844f0046007453696750682044c2b7854114461d4c9c24a6d9382150c516967f124649a432c92bb14510d065168a250abe18fc0428669138219dc49188810fc211442cb863b03da62941f789fe850b0d044f88085089a1df43bf965d0dea295c1428a2294d7114434d86a9145a113451891d71382195c51485ed2e0e2852532c085089e114429c86a30d36598c5128a652dde1c1c9448a2294cb28944e08015004625e407b856301ba426a531c0850ae61cc45124a618a8617fc0428731144a15bc32b9421144527265168641010a1134228844f0a7603fc3988733144a27fc287851301e62704314865701a225e44c68a290ad61094a1c95a31246296c9349645270e265a05fc75312f228b42b5869b0d5a190453089271282248c98687ed089a0054013844f10361dfc3be83430dea27c4531965d14465b9405f84b90c061eac514819d222102fe042866b0ade02fc4e4865c817f28944bc801508a2165c31d9675138202fc121937094c728b432095ad1439298633b8a2c94b7288452bc34512f1057e226921908a20214227853b28da288c24a902702be45b252ac0bd028614bccf54a518466581235bc0330d6d29362b0944a84c700fc1314a47805a5a5a419c5ed1065116e01f845a948706eccef4a418472677251bc5f33225289e300999e94131afc97149a38b36268a22ec6c508b9281e17d968e862f0c5c9734a05855e36624f0d1732a11276e38c934293af17cca2749a18f1665524c6c45113411f9e3f3898c81af1fb406b49d3adc202124e7d6e30109273618d924c819b0334c1849cba7d602123afd24b0d3e4c0a3aec75d0ebd26f62fd93f49377198c9ab49b193c662aa4d7c55728b11c0e2f88702935b1f94c14455d884615724d5c5492e9926a632b98988f3b158c3ce49a38bba5cda4d0d8590109263e2fa98ec931b1f04c6b498ba68263ea4c4c651302d261e20496a69303013c0cd445d807e1172407c80f26e6676a4bfd31f299125de32689770c361864c6793c692ef193406e84ed293e23dc30e89610fe925d60f7988a92cf06dcafa810492a72f340c68c7292131f9ca6d48ab839e0202131c6c52b86098a448c8912b3e66c2448c03709c60494072476b87c205fc955476995721c8230fc305060e413a303c657290d0a7614e8769056e0ad480b429d853a0a94151901c8bbf177c14b829d054a46922efc5df05520ac48e445dfa31e0adc8c945cda41e0dec88a45c19fea0dec811454ba09a0df48234525a02614943b78773230514968ab876b22a9105e0e197dc872b45b48b19149072a44e2203c699280d1016321957e87674d9c2f3934e838f105c08695ce835b07c43ec84052672081c1e983d5006a05cc069837b05c25ad40ca4135834600a40dc8ff2810b021409a9865010a1aa435686a30d3628bc0d68135144106b60d68085026a071c1d98a27041a035c20386ad0d361eac1208683130216ec1e389e0880f06b44e083b5010a04d40e383b314aa1134b79879725620f1c4d0966b13690ece10696ad150d071e09a81c7137a2a1a0e3ca27035a02144e08135041a1ab4011869b003a58a43d599ed022a071c5448a85130a1e7c08090b30d06155c86241c7b3da58a40e38b1930d625f20e3d6290c12071c1da864f18da0ecc54d8a630f3e5b549588e188767071c1da99ed0d5a1a6cb1487ab0c12155c85e97f107665b5441843b394ca29843cf83b2838f18242cb844f22860d1455b8d9f2d9629aa09ac1ad138202145138135038e14942a584068b0f06ec30287928a971aa435686a30d3628bc0f782390a965fe450a89171246220422681a5273a1f4c9d585c11561152ebfc866115662ad4528864f0fa65c4c3d08aa9201e3e14ce789590c3e21c2203c0850a4a071c09a89c1035a08345138023003a04542a58ab31316294408084068a97245c490854b0b0e26349d0897c8b0f07bc48b89210bee3504a558a15034a4e7454f99cf1559152e55b8a57131e52ac9ce4525838e152c11c89c10a4a245c491888112424a2c32181ad03de0214513844d0d5a009cbfc858706e61734a0b85df2df218149d885b48bbf0e3c8b245cdaff2113451b81a50aa629949bf85c18c0a49f22a5c9c10a4a245c490928b0c8629543f281c7035a07bc042820d144e008c00e81150a9606942e08b19076266944bf45c1922e2484945864303de04047be9535080e1f140d98a6a8a9725f47be95350f8a06cc51b4525826a28b2203c7a12ff2111485941c7826a270404281c7181a5be4203852515522ab452685458c8653ea292c83307862942203c9af135a06944cf429f8df6288a0e3ca55038e106409a8085138a175465341c78a9604d60428a270d521ab4351869b026a1eac0e3823f30d216ec41597f10ec20a7c34d86a90e8e4624809834d140d071e35680850d3604d422687ab2d8a060cb148797035a083451386a900461a8c00e811510561d840e389790202155c54e41c78d521a8c3b089c1035a)))) (q (q (ReplayFast.packedGroup 6 0x2d4a344cb4f0ad63bfa2f1c6690bb214cc31d41138032007c089406780ce135408943958bc60e92033c06700d61a041ca463d9cea115472f451b8d921ec21cac669104217a2131c4e504c50a0638a828086831c5405a828185024b5c1704329805a0a7e097807e850b479c8434213a92619e20d6d9fb26bd057e8918431223d04de1938354817f4b1c3458689239d02be3cf984e8047021422684510d521a8c34d80af017e008c51285711396194c2888137264a288c383882710561bec2dd874914b60ca48aa4137810a02bc0118a250ae2113422886530a22113c29c927b017e19a42cb801d027e592440d863a804702fc057882714621cc434d86a909b61d1c0578085002a008c35189c114ca15e42ba897901ee288c38380dd0df6428205fc085015e113c22886a90d461d8c29c85751446273c4bc8137132e01dc00e8015014e008c4e98113017e288411b869b0e0e1bec8014137815e273c00e802313a6044c05f8a210872021422784510d521a8c3b185390aea288c2b88a25105a591451886292dd662cc51440bf810a02bc22784510d521a8c3b185390aea288c4e78979003a005405f8997014e01dc0428571144a25e400a8023138203dc06e9814817f02fc435888110d2230c05789cf14ae28cc2178085089e114435486a30ec614e42ba8a230ae228944bc801d0046274c089844d002a1ab434d81c90462270407b80dd0c9a23e482a905b20c628bc1aa867b08aa1d54b5d82f5035a287205fc0af139e021422784510d521a8c3b185390ae228944bc89d301fe49144e040af810a1144354844f0d4628b405f8137144202bc3b189d3146614e407f810d0aee277c511974f2cb102be51680bf010a02bc07f810d13be0e5404280bf015e04344ef80ff145a04dc5108451089e27040f79727122e053449089270a72435c94589410ea6288c10985650df610c43c040af938202bc4cb80bf026e2884516828513be1144042946d1446263c490928b0e862864cd28a2930d62852057c0bf026e2884516815f050a277c042845128da288c4c7892311022484945844f0a7615cc0578a1d0682270432c81ef132228a2142c51b045a06dc11483b5084e28620afca31026e288405f869b0d5228b40428451089e0a144ef810d269a150429d8a230ea6150c2b98a632be628943a38923124e4c344a095af0efa1dfc50e84250862057a142c0bf010a0a14512857314d50a1634d86a9145a28c405f813714420a7c51185652be6249c4a08923261a2484945808508a2113c26d95af0e621d1c50e863d0f5615043a982848f57021407f852f31ba611c50c463d810a1134228844f0a7614e48be921d0ea605143be849520590a7e04284510c7904de05f8a2d010a114409b89df053e18f62bb946d2da603fc1cac9970bf206a4a2b89c0853f04dc4ef80bf0d461aa4516808508a2113c14f8763146614e42b98a250c7e0e544a183ed14390e5635186a9145a288c04280bf089e114414f87630a7215cc512974312464c3431f8a3314621cc485d429f945a288c2b2813713be02fc0428451089e0a7c2b9853b138203fca7281a90366265c50c8829334a460214fca23017e1a6c354808508a2113c4148747053e14e42a0814f029a5fc4292429f8ea628b45129743124e25042b28a310e62597209bc0bf010a114435486ad004e113c01186a30d36007408682332ca210e42a0853b13a6573c14883770ae620a41798a312cc6298c1ca40bf810a1144354844f0d461a6c14f863d026e28942c58539017e1d8a09bc29f145a25e431e8a23131e249c4a0892d10de24942b587ab01fe04dc4e0855513fa27fa2aac33d0aa904de4c6829f105228c4351869b12f228b42b5863d1446263c492892712821eac37d87070f0627fc4e08a230df628b44148a310c821a8c4bc898f124e25042b581370efa39643a98335068627c4536822f0a4a67941969764826f20a451880ff087228b44bc8a23131e24b44378923110215ac042844d08a21cb44e4852f14c21dbc09b8d7501a2265c28b86292c89298651186fb230a08bc53649c98e5a113428989c901a255dc50e47ab94460214228844f0a82274c3a988292cba28c4227808508a215043a9853b10fa4f6447a8a230d461a6c3d5498d8d461a6c5168979053e18f4511898f124e2504492887d27b223d42b5808508a2113c011801d022626342a089d30b161d4c4148a3114de1eae38386fb0f021eac53099cf132d1eae37d8a310d5a1a6c51487ab0f3e518409390c694df28b44bc898f089e0214228801d0046044c2a08753124e25042b5965c8c7b25e4516856b0c7a29ba05fc8291462598c39880be94df19dc32189c08c7b28b45378a25124623c44bc863d067a27fc14f856b138203741f88a2514621cc4a7b939d142929be042856f21ae29b64cb83c3142918f614f8a2d12f215ac042844d2cfe24b4493886f128227045368829146218f407f813701a20374512856f1dd24d8c2894a6d810a1aa4351876313a63ba407f9241144918f60428451089e150492d87532882289214fca21053e288c31e851a853f28b44bc856b2cfe249c4a0829f143a296c0428451089e1bec3c0875314da14e231ec29f143a29b486b429f945a25e452d856b010a1134228844f2cfe24b4493886f12820a7c5148a6f0a7614e407f87530272) (q (ReplayFast.packedGroup 6 0x79c03e8fa9056a0a8c7a082bb05823d040008f8b0c5e188c96492ff065a3ebc28b8fb509ca2e4215dcfa700b600b403e8fa9025a0ad40e7807b10a20aec7d5837b10890aee2cc859b0bb617741ba98e106e50a8e0008f8b033b1b34025832b04ed05162ca859b033902960a280a4850716542cd85dd0b9e66b2139c5950bb2173c25f84c109fe5352040c5950b3663fa03ec0011f160c7c0008f8b00fa59040408f2b00023e2c03e95971eb600bc14982bd05963e9c7d9805b0dc209cc7d78495115621449728283071a0e4496e8faa84e70004a0f8f8a80fb00047c58fb905460aec0008f8b009e3ee413986cd00f90a8e0408f5b00023e2c2ee85cf03ce0a8c15dc2cb00f90a8e0408f2b039e00047c58595254a3ebc2cf8b9305460aec7d395331f6502060008f8b063e00047c58b732d661b5c040427f913a238c953427d82c2055419942798fda20e202cc6e500b1098e36584ba80631654018425f82ae092205ec79f1b6901662cc85970d8e54ea01dc7771f6900c62468495092e3ebcc548fb0800b0164093807e800300ec79580051eb600c40008fa70b32165405e8fa905520944163965f1aae3ebc2cf851b1f7109467d989df0b2a681205ec03b1e5600047d38595017a681404040bd85865a6a01dc0051eb600c40008fa704aa16642cb85950bba173c03982af039e079c5c58bc700763ee4cc6859f113a3ebc42b80810dd60b143658fa9017a1ac41288f41025a0c0c0418b9d091a1cfcbed42519f52096c7da830506662e7205ec595009a11dc01e848d1f6204cc04140819f7201f63e58fb2807700c42e780050bba01cc0f38f5b039e0abc5c5803b00023e9c12d80091f6a641444e885704a23d0405e8f5100b2020403d8129024e3ec47d48325058a01f47d984951f5d02f603982550b2e166c2ec85cf00d202f4014804d1f5e097c1de8fb3097e12545e0425f8b32165428d82d884a300c415780091f6a641444e8857000a3d6c0e780d1148e3d4412886d504b32004b6b4005806216542cd805d1e8200dc0d1819f008601440e48f2b1f5e0abc3628265113a215c5238f51000a09467d786c500623d0401b82af04ca227447180011f4e096c31786231f6a145c18484e50d6a36c47d983bd066500160188595033e07242ee85cf0b36068c02181e91e560abc0288faf0d8a01747a0803704ca111444e885710c24bec5238f510b2a0bd41938fa9025a01ec0418005092603947d8845508e500c61c283871eb63ee40038fb3056201747a0859b253209447d780311e550176024880a806300247da80071f66125418482628013201c35440078b324ad2000c2790002001c1bc89ff13460f647d5400780020a5c2ca825f113a215c00386c50d7e1b0c35c8faf1f6a3ee47d984792cbe3d04795803700b61dd403f807b091a073cb618f5a800f000400383911f5616641c6859b07b20dda003c0091e82097c44b88b925ca0a5c0038f2b00b609f2003c27f04fa1a34003805d06c63d447d5825913e1002612f80311f5e00fc44e889711724b9400082970496002434342518b2a166c02181a280133dac224843711463d6c4c682790bb617741d28fab072200240b98251108e0f3402e93091ea126362cc859b07b20dd2451c5950b36010c4e4468784be00c47d7803f113a215c00082970b2a3cac02d8775131a01ec7ad81c9033d11ce0a68b18853f18bc2ca862308e500c644e885700623d044518595053e2704795965f09621a1c7d949c1806e000414b85950b36016c3ba898d00f63d6c0e4819c8eeb04843ba48a380020a5c02380511e563d6c02d81cf131a291c3bac12d1ea23dac0338fa8853f00c47a08037052e3ec414f804700a23cac7ad805b025e263214fcfb11e82227442b829f0eea3eca239d4e708e51dd63bd87750ee21f2c7d48fb51f6e3ee440086cf064e1a4214fc5952cbe11dc795848d00b60a7a018c89d10ae0a5c2ca804d13fa3ec44518fb32cbe11dc795848d0062016c04088ab039227047ad49fd809a165401e84ff1f665e5c4efc7cb1f71228e2ca84790eea3ed2343c7cb29d23ee212fc687052e165412f4001852e09e42ca85db0bba0e9c4ff8001114622644ef825f8d8a1afc3618faf1f6a3ee423c8f4104be0bd44038da693bf000445188990bb6177413c83a713fe1a1ecc3802b006200ec7958f5b13be3daa000c5db0bba09e41d389ff1f5a0e4c14b859513fa22e444b800128320a0c7d98687330e00fc0188faf2cbe3caa000c2970b2a000402d998733163cac3628fb32cbe3eba4ffc3792e223eaa4fecfad07260a5c13f8fad07260a5c34689fd1f560d8c003827c93fb176c2ee8279074e5c424f8c0410b2e166c05e98b493bf16542cd89c983b206724e0c5950b3652724cbc5cf2f21263614c8031070a073cb5799868de71bcc03d497985ea0bec283904291f323e4181830705f2467a47cc86f20e20bdc83f486f85f60c1483347b186060c1c7ce47ab85ea0d52216d2cd23224cfa033c21d0876019c0a58355085a0fbc418477f870e62c238ac3ef1fd5019e21d814b043a091c341867d04821824b5c88210e2a019a3a3c29306ad1c56334862f261d02e62728fce80cf052c41180b900cd1aa636796d680cf5ae440e85e31046052c10e86830a7218bc03346a389c63f42345c3d921c91a2634485630abe) (ReplayFast.packedGroup 6 0x16540a58623029e1a140a3862f1b8a154c2b28dc31b7e14e4c1d84c10dca119c38447879e5e3e647ea8309055e34da270c14b029e17a47bc85e90eea05040a7862f0c4614440a384bb02963c947bb849309c238323bac14102963cf236ac65b0a291a8e005906122920bf489546358cae4e4a2cbc6552e491586700948519b515662ac85651c1915662ac8561162d0cb6369832d0a0d13b630d861d27f213b228dc1f13109089e20f8233044d0886af1819e802b005450889a3002a1a8c44d87b30a3608844158a2a844355444ca418990562ed200ac89b002a06243d9851b0c9e20749cc41898d4620ac00a89a30f6628c428d401583121a8c41589a30a361ecc44d864f002a08842cb8bc70bee1e7ccaf93648b2f07c44948923110226446eb42219792662473940158d4620ac6ec862713460624351841f11361ecc28d81f10c9e18e41108015125227fc49189250bae180c440930d27b208941029333046611de0c18b270aca64e200ac6270fb6268c00a86a3083e1ecc28d87e30c7218d4560823314a217dc1128819144a175caf587ad0daa2f0caeb8516844307c432786270b2e15ac2f586030ce6248c4928881261a4f641029333174e060cbb38dd08313268c5d382210d46226c3d9851b0eea08fc40d811f03e2193c3e881a9145a215c2fc8a251252515c4908923118622049868205040e531c99992cf0312061405983d701ca11dc3c34a2d847e376240dc1f10c9e1f443138a2c8eeb088453586a311361ecc28d81f10c9e1f943e88627103620ac3ba8a2d99ea17fccc48a25253a62046798cef0f2e248c492934511024f64676820512ab1594c9d477583e2193c31a87d10c4e06a43ba8dd9145e4a744ff9673040a081c3cb85d30c0603fc0c180d10b6e15046e8816508a63d2c6ea42218c4e1f6c3f187b31136268c516864f19a22e9c1ff895504424ed40c18dd90d52375a516ca6d0f8a1f8c3f286270fb61ecc44d851b03e2268c5358cd1174e5e6401193831bae29bc35491f513e228b4028926294df07c45d393831bae17fc0d48b0f0c9e1f443138243145e37641028207278e515c94e89ff03060344b1e8dd330c61e5c30185b708d65dda536c9a32c3529ae22186a294cb07c4327972f2851298e30095e294c3073c5ce426384c61c3252dd507001a574a52bcb7f29922eea00ac027002a11345474a47abe254d2519c00d292928c6ad48bb4945f220449198811bb128b6be483a2944722049d84a21ab3e03924d1c7b31136146c3518a23145a1114313882b0c7227bc3f187db145e268c5188a210d1928c6518819327ed28be41587d1145d28c6bf08d2e945f18142f592f71c3d28b63d9851b2b52288a2cbc56b0b2d288e3d9889b0a36288c0f8864f0fc61f6c31398813172248c440820503061a346eb4a298e1a1492512c55f24be56ba511ca230d45165e32786770b2e248a511c82b1bb128863278183103a4fea50ed7bb2b5e4b3a50cc5ed27e5285614383a693ff165cadd49fd8326062c5f949f1801e51ea4efc09d05b12726bb497c4875306ec47083a891471bc41d4481d911225949c7451b8f66226c327851b0fc61f6c3f287d10c4e228c71e87a10fe6258c443891127523b0c4e48d09103a4e74762481d8fca38f440e823107862f7a40ec7e50c7252ec40e8e7f28260eec5ef49c99c7a193c1e181ef13be2f7a451c7e51b9a1ecc44d864f0fc61f6c3f286390fa2189c45189c913de20ac68787a103de1fcc4b1888712224ea476b89dfa7621a324e4c8a30fca0f0c4158be691471f449ce489b9136228a4e0c67312464c34be749a38fc61f9420e81bb20325f240f2489b989a1ecc44d95a918b5228e3f28c50913720ac28d8c52912f063c64a485783e64d5240cc6390c4e0894ae485d72bc51ece3ed8c5d0c72228c3d989ef112d1ece3ed88570a361ecc45189a31c1207bc3f187db0fca1f443138819103a20ac44d81bb07465f2434696191e39268e3ed8d1d105634d242bc7db10ae338a455c6cb0d924cfa42bc8a30f661f8c3ed87e50c4e207445587c503760e8cbe4868d0fb617dcc9e8923110207bc42b48abaae21f8c3ed87e50fa2189c0f7956d2772060c3468ed926263aca451c7b307861f6c5db489b9db634d49898eb6912f146c3ed8e0890af4ee471048498c8658aa423c56b167902a600880a8908b08e4ab347b38fb6376a3bacdd91b9a62e46eb473f82e600d442487868dc311f437f95a48d870d1458746b58fb620e2354c6010a391a8e3ed87e507ed1a36302851c8d0f06dc11882248b2f193c3e8862711024c3410293db0fe5146e3f287db09b909ce2cd9966817309cc05c8fd4843b08740a6824686370c6c44d44799ec63f742cf8fd088ef218445f447385a6177c69b44378e320dde36792d2857700dc01a8f54854716542ec85cf2526611402384c084e7138435140318062225a128c2bf2d3900c696396a2800300047c58031059a094201dc5990b2a1b5c40087b280633cac0008f8b0bba173c0408f5b03ce073c1518fb300763d04025832b04e600c4aca8bc107123ee201dc2a31f6600047c5807d1f520aeca0f832d00750aee03e8fa91e5604b41518fb300023e2c0408f5b039e173c2ee81e7056a17647d784bf0d6e12542728bc11f6a0e240048fb885473cac0008f8b01023d6c0e785cf0bba))) (q (ReplayFast.packedGroup 6 0xd763f6820d06ba2254448435d86ba356c6a68cbb1a9e07cc200901b1ab910066a683b5105635421aec8ed06ba357c65f8c37076a35ac32787a110565e7caaf8d6e86bb0d7461a8cbd0c9e4e3c4ac93212ee235a441583bf1ac10d7698b8c19262e1e841ae81f10c9e4da44648cc9080220ac66048919122356244ac89511be23b61d88d6691bf17dc3d096d90762357a44accbb1ab6353c9988d4c912335946c997871989223e32b95128d7b08e404e834f1cca0b4436682d68ac3653ca41420f847659c430486bd041e19544168560841f1af4ce196711122223c10788951bda38a467293171bb92256ac988951bd6372c6f187a111371cc432596f6912b4f4c4b5930d0762374cad78dda911f1af444748918d7a20ac447d9ed19ae20761df8cd08d7b08ec04e86398c12533a2b0c8270ac24efc342857933da336466e952b19c9083ece18ddf2ce237cc107882d19aa37ec4158dfd26b625ac2fed30d2ea637321dbc5630e6213b2107c233041e4cbc6ef85fd1121083e21c8a1b0466008c082888f1be6083c6fc99a71be2159444a83b71756259c6fb86bd1bf6624ca1b43b78466223c6f984391436008c08283b701fe669c6f881671bea11f41078df90aca314431c93bb1136248447d881d0a450ede44a888f1be610e450d8233004604140789651045205946ef81b7069e2eac1db8d3c912b223c6f98439143608cc01181050c6e18a4078800f2b92575404980471a7a2eac28883b7029259446ef41678c6e18a40788573021a14440238166911f10e4119888f1bea0434ce082291bbe06dc448c8951755223e1078df90a8e131c46f8df70bda5e1449088fb111e22446ef48df98a2083c6fc82330046286c21c89671756151c26393bb124223ec447889b9bbe22561d78dcc911f08cc21c9651265e03fc31c8521103b1d4c3ad92431bf9083e40b8df50466083c6f9882b1bfa20b46fd8731293252f43e9864b12d642b46fb46bd8bea159440e8c510c8619cc490892311f64c84440888f149220a46fe884b1bea22446ef86bd3382373466a838929e51af635e8c5091230ec46e6488f8f7220a46fe481db04237ba35ec6430ce2249c49192690df6159435e8df72752373235ec5f70c8619cc49288f5124622044768b13111e1e5c35e881d1756114c30284990b8e60846f794731bf619649a38dcd030664349bf81ed0bfa3352447c5f70c8619cc49288f5124666bc52489bd1bfa171c3dd8bab093e377cc10860500e6610c6f78183105205146fd481d8f2e1af45d58605267e373432c87a11bf51af658985f70c8619cc492887d1246220403b94a70cb2195c6fd86bd1be5206eb1881e08f67190cc45988f33b207b43d948198c3a55823d9c0ff285d1df61da8dde8bfb10e4b22443fa91e4eb43be420f841e37d49928df1105637f4a5786fb0bf611f42a787b90c8a23d49ec8ef10f9e1264c068df6841f15c4415882d1bfa37ec3dc820f11524c943da8df71be21d4c77893792901083e4168dfb046e08fc66a8b1318a207bc3d98df1047a2eac03b81a9023e15c4329864f284e37dc300882b087e37f480d85691bbe17f410780ff24f612249cb946301f917f62fe888d111e225498688f527b221f44b994a72a711ece2669257264a3ba4415882d01fe08f43a98dfd1bf62eac6289481035207bc4b8902f041d1eb611f98a68f0f1f941f4477591f2469c8ec82fd21151af6327856301ba1cc427693c680fb1af403e88df0e711ae60db97032e0a134408b805f299d1a3e32193d7247d1386177954105da07f431d44c1b3e267ba24bc3091121119e0bc81a2877b0ef4233919b060241b2233c30905fe41ea1ded09923720bf48f0432981861cf2188c53504550aee15d91f906f246a215dc38706fa468a151d08506fa423a14cd1f306fa4812133c65930050516327944282835bcc9b6981e80fb1af401c845880b3031c08b402ba2a64004096905c801317a43ba84e1029617a40a3802b001201440f48144801316540a78147028218bc311851500120c8c96292a505961302004c14b0c4605040a7862f0a2a0c4400084db028e047c02c83bd00120aec05a8f7b1eca0bf451086b9056648ba004c2bb016a3c9c7918f3305fa039442f92a104ce0e2c0048f3880b3052c0a38f250576052c3118141029e18bc28a8311000202d426d811f0546016414f848d1ed2016c0a5814f023e3de47b2807d05320ca202cc2bb0622000405a84db002601647b4805b1ef23d9403e8f7b0532125c194c0e50d1e0ca2151c4db00fa0aec05a80e510b64b1cb428f82805713840a585e9029e05040a3859529aa1e1c009802b08ce3c947bc8f6509c63dfc18882a300020ef402c80b51ed23e0c14c828088cf1654a6a807c8057052c2f484e10b2a5354233802b00fb3d9417e830900fa0c447bf402b8296053c01583111ef23dfc3b68f83061a51da3c3c5952e6a0a7a015c11f028e052c2ca94d50002053c01580b51e4a3d947bf802d01ca216c43192c7109a0b8c504807f879a4c52015c0b50b2a535494998450546004c015848d077a0164072885f10b621549638f692d0a3cdc7d0805b053201fa233c5950296053c319862f069a119c94986d1001a003ca608539023a10d41124467869a0d3c0a7814702961654a6a878708ce1654a6a8f7f06123d92233c34d069e) (q (ReplayFast.packedGroup 6 0x8fcc34882d0f5a131c4158601069e0f0c38787758f2602740dc82d905ae368c4e4470f87622f72263c6510c02545c455814088df1f4c98e895b12d509763ad87d30c961cc4263940311e62564c4341cd847e1eb44168601039a0f041e183b11b0e30144f18ea6839b08fc32898690c0220b43d6882b1152150c2bc870f039a369c12e8d810e1a11bc1a687670a4911be11f98690c0220b43d6882b1152150c2bc870f039a09747f58735047e20b43d689df0ca261a46d3882b139e22a42bc84430ca21654333846f26a21dd41f383e51313033431d446f9b86194433396c51312607cbdf846f0eea5ea4a8a83e5019a1c026c0c23f105a1eb44ef865130d2369c4548579069e0fac7f587351b02607c51397b49b03194430085950cce360400892ad2f6a298a6c0d35103365c7c3ba817b08720f9c0f5829493bf22a42bc86510c0261a42ca8667259a58044e496c50f1b5bcc353878d0529097611f98690c0220b43d6882b1152150c2bc870f039a0974697834f03325f044ef83eb2f8d097611f88a90af220ac416860130d209746ca8d8b2a56360212ec23f30d2180432887ad085a1c34416882b1152150c2bc870f039a369c37e83eb1fd61cd412e91c2885b58042169781320d26ae0cc81348e1f0f3411f9869105a1eb4328882b115215e41e18d9b047e1c3c300882d0f5a20ac45485430af207340f88db5047e1c3c30088a9105a20ac4e787ad0a8615e40e68dc3135636fc60b4e0d80e654026dfc3c1076236544f18eba93571bec2fd940d1b7e660460289ab1811370e34e9801028136fe69489ab1a5936d67878f011e0e198c3ec864d137726dc2639124839b3b7c7648ed31d9e1ee42fd86fb0c8a54ac23e89bb27b207345f44da78c025e2cc6481409b3732dc6518c8b195626ac658499584664cbc31b841b0c42070c40b808524a215fc2ea92eb020a03c4288804702de0d3c4ca4d998ca64e4a4fec06b0bb218ec2f198c0912f27f444b8b6e9b1348441bd91169a1f343cb064d758b2a575cc854d6f9ad63504182877e9ad70de41be96329acf0e2c8fc4d579eaa3e4c1c18fa29a9b3e547ab83831f49350683591a3060e46ca697c23929c514e6b0b961288a30aec1bc837d14f103ee006801701f5113e22784510a720212020c0c10081198633098069a1f007c00880fa94ef29dc8714041808203ea66ec389225d336e2ca99d4998b1abc3e0802906da1e5265fc6a10f8e5d5a012cd9b1b2e31145cd884907e9004e00980250345082e0c993a924ca082a65cc1b50345329e0ee880b2dcd31b600c800d03452e760c986491727499c9d44b53809e23e254ec4431006200422283ed07e22d4c54e84c096a75af40058a9f2a7e1b34cff4b4f920e67040428104962f002c2608a9f1efe66fcaae4ab98092012c8724ab78c0a2a6255ac26f309625ca559c55b08aa13aa54fc00b15422a7c8ab4aa18016452254fc2f722552a7617696bd0c3f2a7430f912b0606418254ed11f31de4152540d8711bad23e647c8a8095371114401816f0a2e160a54cc659283e4014aa44a978cb216da54ac2f9152743f41be910495230c1c8e94a8f951e43ec1bd91de951f0e241be90f4951b0df45444a8ba1e60c1c8214a89a3b6420c18391f0950f2a1c17c830122052a1e82282fb20950bb617682eb0d2e4c02542d005267d2a063ba8a7d94fa0c248cb4a7da0d20bfc83b440d9b9a10346e54a79a0e60be48d04a7788ba0bec8744031816a00c4cd84a75901618ea539c3052cce5e4a538c30506f2424a537ca6f070a0de487e4a6facd2438a536c01f002203d2535c81510fd298600796229487030439e4a2d86fa3e4a500c1d90086066a499c6d72a7d238e2ee85db0745227e16092c88f9b0114137472f85fe440a22ed0f921e60c14870445b81b665ba030c06124fd0ade19a8133024e40ea14ac9f12e3e56aa130cda9067a2cc2125c4450886455a05ec82908322984535916d0496448c1f58443229e02f48b895952b2e5e3c02290d503c245745218ffe817b36a43cb87a1017a28b43b78db90d9a45bc9a28b588497106415b916b14d645b435f824b052a0a4c530882907d636a441599e708b645c41c380bd04c228046db859d113a227c3e6879931021de439787311b72238c4928933268a11749ec94151b5d116e12d92b52a2a1ebc923878f0b3a12348b0845b22ce117c6dc42b7883229ac8b6877733cd0a5620c8a61056e448c221914f052a0fac69b4295852a0ab4155916b226a5a6c7ff42b78886298420c914f07d634dc96482b722d529ae1f58a6a8f87106438484130f865412535c82914d6276c21b8419145929ae5309847328d2986414841914c245b4535831714d61064530916d2282563482c82f933cd29ae20c912314d6450417b99e694d710648918a6122da236482c830333cd298620c99e700160bd418283072246416406082ef0d2e54fa521c37b14c1251e20e8a42854b251c1528297225129460399642945f1f140e18a2f074d28c63189242945f6794b3d82288fc71f8c3c58824945b45ac3e5917094571bec6c04a219b121cc46ca4a1b8c8627feab882069347449c1bc915e932b57240e18229082e237492549738472024c0f048ed8e8a196cae248df855e0ad48d248c9a56e4f4a1aec35d197122560c985a488031904ad7855f29e1) (ReplayFast.packedGroup 6 0x64ccb96495b905605ce26d81731c3d23ae71a83bb178d1fbe1e18b848e7f0f3426d81731ce639dc5e389952ef633ca0cac7c5083a67a41d1417398b2059e39f866f1c2a1fbc0b38173032a20e470288eb0fb652843a9895b084e06dc3e292eb0c8608b499394bb045257240868085020a4df4cd38f030cee248c44098932671256e58c86430ad655cc1a28923124e22044a083c526721e046a281830df65dca445c6432ae521d606d8339278906566f383b502ce38120b9ccdf0e7e1fbc0b389c9032a05cc702440583063dd20cac73f02ce07c432181951c0a337c201888b08660cec6d241958e7e1fbc0b389c91c0a337c17a81bb039207c43218e150806256c4b99339040e2c640c18035319a3dd47818677080a2484059928b01ca4be442f81af10ea0efc0ca49c98e7e059c6f383b513be34620b9c38d0392190c201895b122e248449188c3261a05cc710497383e2190c201888b0866256c1038131024610124adc87f11024a2c491917692574f4477d48eb8c86388ca2a8e048ec71d3cb0841678e7e059cad48dd682cf059c4148e208e4f1c9c48b89210ec64a2ca6495028ec72484491928b261a50a447541679c2a1cfc3f7864312b606dc11781671632088c5588aaf0ad617dc48b8923124a220447a93d9125664fc3b1492b922e24949ec88f5124622042fb86431d6a0ee46c899c90ec73c3437d8a211ced088e495856b122e24949ec88f51246220432185f70836241c1178023327e383c37d8a211bad059e337822302ce3ad41d88e76844708bc20d932f108a2724b2899c10c422d3c31b8149029e050c4b98051153620ba0b3c22f036e190c2fb8a2912e24cf4339854302ce12dc7814167a64e133408695cb13a6088c29d951103ea059c376876317231aac0144a29a7a6379a510c1f1267264340c185c731ee0782495c92b1bcd277ec2094c8939308e420d932f169e188431b897301e2660a4adccdf27a2388a475ceb3299234c246fc1f131151fbe3f7873e90e71f643ea8f208fdf2ecc4248dd68e7f1cfc62c47ad845a4c6a39fcdf70e7e1eb23f5c33d2b451eb6c398e048e7f1cfc3bacdd707d6388448b87a112464c34c448da48e7f1cfc3afc8291c451cfe1f68e210fa64e746eb47279a020ec467946cf8aa6658a30bc8810c2b248cc9e44c7888a08140f6932e885b03ac9e4439db1161874a6241c78466071a14dc6170c29073611886092a022574021971482e707c4927864f28524fecabb93b70e7d05060b98872819b072458c80770ad240048bd949b2cbe51e2036c23f30d2180432887ad019a10b4221823f30d2194406687ad105a18040a0839d001e4ab4aeb816500da19440e683eb1b4e5ea4bfe41cd8e1a1d343af88f91a6e593446f901d05524042036c6510c020e74956823f2bae0594008814130d203343868775039a22a42bc882b0f5a20b421c829b0e9a11cc47c971b07be01b214dc439105620b41f592ab00db0e7c3288da70e1a18042ca86672a2a5f0c3f7806d0536356c2638d54873b08fcc3487ad2f7e05043ba8651115215e441685950cce0e74bd48726873b08fc45485791056194434b81410d9e1a64c3487ad2f7e1dd40e68543105a165433382950fd60fac1ce478d883604120a0c601047e22a42bc882b0ca21eb4c3481410d2a1a5c3b098c9047e61a40668a28898f52f45c883bb1ac50e764ad935107ce23e21cdc39b073a2382066c23f30d219441a78775115215e43d6882d0c02165433384c7087e5efc06688ea8e4f543414a40cd847e61a43d686010ca207341a7882d098e10fcbdf8da70eea22a42bc85950cce05543c689f12e3e27241f5827d019a1c9c17949c98ca220b46d388a90a8620ac30f895b9b6236ec6d4825d1b651e3611f88a930d21eb43008651069e20b4263843f2f7e1dd42bc85950cce1e32475c2d90f1b4b343c689c88eeb1eb411f882d0c0261a426388eb069e65143ba48eb847e61a441687ad105619444548579039a369c2638601085a1fbc331854311d639a4b908e5b1cc61ee43e988f38c8a1d6c23e99368c2b1854a5948eb847e61a441687ad105619444548579039a369c2638601085a1fbc15088f31aaa0ee447548f38c0252f4a958e5e91d739bc71987312a02470c0b0979a8fdf39c4ad88e7d1cd639846ae87310bf6470c15482af11d510feb0094b0839b073411f88a90af2150c3d6986911e61f4c3d087b912b6277c1e0843f0c9609743f78d7f12be17ec37d98be887f1ee4b908d850eb610fa4efc95b039a23cc3d0823f115215e42a187ad0c0261a41e183b113be1bec5ee94bd1442651474b49df8f721f4c21f875b13be192c3f7895f11ea1f3c2fd8bdd9d32278c5fe49df94426514751495b91e61ee40e687a1047e61a43d688a90af2180439889df17ba0ec474b895b1d452f764f183c314431ee46018bfb12b717ec37d895a93bf1cc43dc87a12e420f046c28d7d0bf6256ec5f864491e707343d6882d105623cc4ad873113be0f0451049df847e1eb4415860113c60f0c603495b91e608fc415860112b6278c1e18bb892b708fcc3488a9105607343d085790a86256c03983c11b0636342fd86fb2782549c3f8495b847e61a430086510f5a10b4415882d1b4e131c22189df3056360a479c82b11e6256a4efc6fd240e40cc15591c292b70f041d88d6891e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9e1b3802905ce1e1a6aece37127e39ea6aac3670e411856ab68f9b110216fc30a4d4591024c3493893c69a67193c6988e6a978f34ac5db474f978e3b6a30dd94d251a3db430d892303061874229930d318e1fca30dc0dd329a3db4491861b11e248e233bc74f0e41151e2a386772b6d34c606e83b73109316631481ed31b52e460db822d264e19b40fc87e118b2655c31d8b9109b119dea6886769a5721246ed4d23a83e49ca231c4630b69275642e89d52689340672594291cf933ce465874899bf060c1004cb58e8a2a8a36fc6df308532ce1ed83df074532b604e9842993f008c01445ef95822b242f79554982333446088dcd102a233a62cc10d33a13046361911b1b99303e4eb83a497ff07bc204887497fb59e45dd4bdd83064a42554c1b9010e07a2408c40910210b0e769987b1d9d04de2178137058617a41ff847b155210ca43ac8751fd5275e2f486f1335125463248951287e275a4a9c19312a519863ec81f127a64da44b58e690cc239ba5e3d3691cf12ab678a8d95155a3c3a5d9cd29198e2ab469245a5ab0e16925a8c4812da11016202956c88db196c3a0846d0a1d2d3e1f7835495631824b6a81bb0f8a5ce421397d0955b1bfc9774aaba51664aa554d4ad11a52a9e11893f0954715c4a054a4ba4920dca523c2c514531f1421396c89443200c41c4a1d8f8a109c35ac6b51049272621281f907d126ee27a85030c75265600c81b52a491fbe2ce87ee92ef07c450e87d507ad23ce9c887f091d7064cae348c997d22f945f0925517c521ce0869358901f0c0496747ef83262a023dad7ff02391dd6a96811100511d7e1188609084e1884a5d99e5247a4efc31988792d95146ec39851a8e7f07c41034727884a45d236dc7d90cc626ea2dec5690c8a4f642de467b841a090406b45bd8bfe01dc9cd41378c5e3ef409b83250a290b0e1d183a701fa0b1c16192028a37033470243a189a61caa0cac4432115033662c819507da06543ba8727019a0e8439f81952e1a203a128c7351b51033639f81952e1a033470a81bb082a241c1d0851b0f5e242441786670c125c54b17950114c2010c0d1880b00320da40fd839f272e1bc42de8b1901ee0374bef828d04a255a416383eb2a5e119436d92750d620fa40f592952a8219ec2a08b510fde42722dec415073e1824a8099c32d39146e39f823d1c3d0e864158e1e8447008c08241959bee1cfc28d80cd1c2a065458c83a10b7a20b41118e1e8b7b20a441680dd03e2193478f963911150e860668e15032a2c6439f851b0742033470a8b190e7e16f406e85630ebe182440681b70cda5fd43da8aab0f2710e4be8475fae2a2abc0c18aad03e2193439886e1aeb208222dec80d105d0e862b180dd03e206dc32683a110563c8439897590412060cb3643a183e23db42b180dd03e208bc3268f1f1e3a2a9c55489ef0e6256bc0fa81f72eb2258410489410306206cbd98d8e832b0654370851b019a3854393855f0b7a28a44b885f7074116f63ec880d1c2a67043f785bd1c351c9e4168e1e832b1b8439f851b019a38540ca87b51c411b863af851b0e7e06dc11780cd1c2a1c9c304912d1056205c3c98f0d1e421fbc78c8d910ab61b82393c73f0a3606540668e15169e10047104195836e08bc20d99c12b92241c04297d1032a20ba28dcdf719be21cc41687270a3521ce6fb851b19be033470a8e210fb2193439887f5102a2562393d3d11c3d146e7118829019a1c9c58c8df71c2a146c71047279bee388c415873f019a385443987271c3d21ce11c864d108a21cc70f867712462494440930d11ea4f64ad785f71e161bec5108e7490e7157c2ad8f08901f38844398cde8fdf388c3ad8e1a8f6b23246f342158e62158c4bb41cb888a4c6a0b9d30d11025672066c1730ca603343f7882b264a072c39f96710c1220b4b868b190d0a34cc6918d310ad215c437d86630f721f4c4798d2a839705cc41681730fde4c94066865310561cfcb38860916321a142a18571039632cc65a8c9f195a1ed43e987b90202203a0e5cb19039623ac0f7820d132a2724ac582151e2d27260f7893f039a3aaa4cac5fb2b063ad478c81b3148d072e58c83eb132a07bc71081cb1c3526565588dc68f6b1d4c3ad87b51959256e32787a132a123ae7868f0b127e3a6a439c1ef1c46406c6f347ef82e608f439fcbb30786375a0e6c557039503366fb895b02e6194c06696710c1208f458c868508724c942a18571132a021411e882d0e7e1fbc9b481cd1d663c2c55785fb0df6503469841cda6d21ee4042864f0f424e3cab2895912c6258447d932111de25044db89c91546073475547ef8f7202143048e5d149639b437d97d10eb654a4679473f9e1a3c8473b97ed0bf61bec327942912c6257c44388ef11ea2882066cc5902e6256c2229325105a03345ff95b30df621cc5e340cd92b611145ee87b90e7e4e8c3f783c3087257240b993250ca60f344758e5d03864cbc20b86fb0452228431b8069019a15c408b473f8786256c39f88ea90e730443dc8873181e193cabd99508fdf1fbc6794bdd878639da5c2d4c52a3e1fda5a7ceb1076239ca558c33d01b608f4304813bae2a54040c1807304024ebc09d4aaf8836241c0e64a9b8eb6203a4efc64f298a4e44c4549c99a4634ac3ad94dc932b32d464f8cad0cc61ee437d864508fa) (ReplayFast.packedGroup 6 0x35e06b86ec815f08443cf80d7026e0eac23080af0c122ac426e9671047606040dd8d0d30a24e0468544dd8422035c09b83ab08c202bc5588aea815f084406b8137075611841e38e1b16fa1f141e3879f0c9217c433381c3084e205c11a92eb010a52eccf294090452041431986370ea658546d180ff0bd219fc26e88c9314225644b1895f11f6244447a8baf015e3bc460185c71b75137607885112e461452230d8671b1a59c411d8461047618240db83b5078a533c0f2809d03064fdc6af43ab826e08441e380d7077e0eac26e8aa715da670c1e28cba89bb2b04a988b7c87570f1c70c8aa7075659c411d8461876a1e7c67f975112c62444bd883c50306538c65e43ab878e38645538aea826f035c108813731fa63d41d5823b0c1208441df846112c624445ee97b088c31e7c68043ab8c122bec5a2823103032f749fb4137877e04dc1da8e3a826f0f1c06b838d026e18249f48afb04760f141d5413781ae2b44a9884dc81af035c1df8dda81af118410886db068a060406b87c8824715a4a3040d783de10bc08f867b0c1206ec2d087c5024617c43cf92a30306035c333866f1be6610c1e2865300e634f4c1c87df1be20fd437d85690d0604da3e4c18102461df20c0c5f103de1e7c9518183085e047c33d860901ae0efc71a87c503765b540c0842325d619f434181bb0b4217c43cf92a3030619246e983c51a72610cc1c9589012e374401484d10f911f7e39988f312e916862f8879f2546060c3248d45278e21ac4418889121a25942d089d103ce137c52841238f3e1924c5093a514ca25640918aaa8db70efc6ee4461907e1b6c67198a3156262b204dd53d0af6026c23046db842220fcc7c86db10391f263cf86fb0ad22534229850f0e5a60b236dcab1046206dc5538609076a377c3ef93f689bb0f1c5c44487b0d6146a1d5ccc913c6341a108c51b00cb10bcc7c83bf042224ec1088b21077e019426e98f90ca20eac24381f10f924efc5768b290462193445485970a861b6c59547c9964263e41df82110f9225c440b8b0e92e363e41088b21077e1f2411888a90a8601941d5848703e2374c32686db1ba9121e300865119d22c8c7208231277e360c71f952b1c850eaeb388b0e84232c841df8065068a44746e6406589ba63e430086510b2a199c3f0806507561f9c0dd8db516421ee42438a11277e16bca0783bf12f625f457686b1090a07bc5948211165615d426994ff0d861d4c409421188125144a5c89710b9240bc1084a11877e63e4243842f00ca2c843e4893bb3da2c3a3e4c60115da33b4b388d8304761f246774487964263e41d58db509ba209c1a283bf127610241e29143090e28440f78dd31a72375406e85630146414492c4a118fc214ec5088484890f121c590893b077e13746e9864d0e830fbc5ff4487964224ec0f783bf31f20eac0dd84dd0fce18043288595009a121a29dc601089a3a6c4e544879ba2450c20483450fc215a450880231baa121c2b884cd1b661d04a05853b01a2414249dc0651039212e3ad8781127623ec990884a9643137435cc3bf1d450eae21798f90d7267b467383ab16421b0c6cf43abb1f210bc35c99ed19ce0eac5884ce78d720d146cf8e228f9354ac67846b999ce019626e87e131f2180432885950cce48a40db81f904624fa49f39973154e5d8c31d88a90a52032403295910d721362032c5950d3e1aac35387c90bd201ac03298d09d47209c6ee4e9b8ffe552274cc8db144d259e11689669cf71114cf3453f9b1a6152227c44f0a7d28be2138a2e80630bfc0184a7d94fa21be183886e9cef04fca8344978166125a2d6c7c50b59358e20e901893931f944e44a438632290a51bc649146d32560668c94809b18146b1403d809a00f273ac5fb294d009e01399749ce75c34cbe4ba189b63f9a4dec60b205519a62b489bc8bc317845d045298cd214a2736c22d33010b7602e82dc8517095414542a780e60a9a2e2c40f0b8915462a88ffa92eb193c4ba423f847e44b2515c6fd14553996aba9863024e3f8272ec7690ec9361e3c7868c9147194430086670b2a5794531890930ba07ec0df8d870f8e228a380c1fd09a21c0226ec42f09ba20c2673c3b519cd392e37d856929f1339e1df8ce6893b1bec2fd849c8ddb0efc58744dd89ba63e43768e35876a388e1df8dca9b1b0ed41df8b208ddb1f94b1486510c02199c2ca984708461f14b6581bb0dda4bac6c6836b0a3a06641d3806f06ce388631d87212e15387ea0287649c370f1c55f4e19876a2ea2707d41f32f138160fc87e5084214d4c234df78786376a27ec4fd2de5379e27896f29baf22ac3834dbf8af636fa242c6510b2a199c22f84850af64ef406199849b8f1a0c8378801213d36fe42e9911277936ee2a785229b6b065c0c04db39b3212241b34da58afe19442ca84cd1b32604c0fd842d31760d9a6d1c427038608d4b0a99e510f208a266fc64f11024c3466f9030890f19a43e384869b371ac43d48469049936562d786b09b23575cb0083329b1f165430296cb2daa1f140dd866b143a109c37692eb107219646c686770eca14dc2449249129e4aac0cc93469b1b06ec1d14d8b869663ca6c3d27503d61ac26c2c37d2299360e11d98089b030f6499d4d7f8f2e4c2a6bec9950051189639597750c4a4dbc9a34d698a9a33526b1c1990c0d)) (q (ReplayFast.packedGroup 6 0x20c41b28ce32e2a060c3d08d6886cb08f40dd841b155e58a401341f5974e0ed41888b7d046e4cbc0e1841b0c5207dc0fa822906ca2edc32782370f42403c4ac8963264224449d480cd0c0227144548a632bf65ea41798bab136e110c5d885710eea5c946d38d9086cb08dc99786290386106c11481f5182e26d44d98beb06ca258c48893a9019a180453192ab0782110c5cc8417074601a44d0843f12d10ed62d283eb27d20ed22d2c31105be2df21e2c3c50b4a37a47138dd926d237e22d2c5a5078a2ed4b868ce08b4b0f141eac0651c0d0f161e285a50d72334c36181b70c12199cbfa83d51b9637ac3d0840507fe285cbe843d5876210346ed864f0fa61014a2287970f3e25ac0668881118a4c34c0f87f503061cb46e681f107aa082416d80d108860ccc12987928d8737b41d88ddc8d730f1433dcbb90cf62ea233fc7a1080919ee5d393691755169603284e70b4a33f46848d1f26d233aa2d2c42b00ca1a1c0f68e0b0adb37846f797331b9d139e0328bdf177e2f449b48bf8880b193c9bd440380ca382a1e2c3eb10610ed60328cd6862301945d641878f8e2852081c66d062102ee6fe88491bb902be3cb93ee80cb0f1c05783b50ada245c49688d712462204490928b0c8602ecc698065085e63ac33d83c51b9a284c507897308061cfc99c92f9325663c401a8183035e06c4059883b108260e42e2885b10ca374428d80e509ce040a057c0af0cf60f14c6983b5037615b448b89271282248c4408187308e1d4c2d283ef1b2e0cec20293dd1ba116961da98d3030e108c80c866b015e19ec05d80650cfe0fbc40185a51b2d19fe2178b4f015d19ee1e298d30ada61acab58183015e172628d85c7900216ca2e2c6050dbe4e2a1e2c3bf078916963f0842f048e0f7c58b43c5817633421dac3b50ada245c490928b0e86388a1dac0bb19a50ce66aa8764841f0274a0889ab29c506463a78eb68303021408689d281770604c6980bb03220bd41da820f0f5a66dcc7e420f885e0bd41aa833903f2245c4938941036e19b403283c50fca1c9c41c85a5308e2884402875328ee27f410783bf0d864f7459380a324de27b4405805d1f82013c53e420f922e24b446b8923110206dc10745a59b1a245c49688d71246220410743c5922e24b446b892311020efc1078b32867306dc1df8917125a235c4918881078a2bf4107c56b0f650646c6981b700ca083c19c822d0322109c3e294bb25d608a40f6810d010a37644b396190a350ed621783f28673083c05d98d3076a0ce4217846d85ea0fca19cc42f05ea0d5400a8065067219b40fc84250e4e671441c8191308e2014401880128ee28a4b5d89fd12120a1c1df8b2f01b6169407c8a5b2a0e29543ae84cd08d9169617a866d11f23d0ca0f8e0513da571219cc3391635168607c86572c3d0ed610780bb05ea10bc1f9842f00ca1c9c1da98472cf628a21dac065309102eec69856d0176061c2d09821076a06dc2138643122e248c4409339030600542d2822d29c608a4ae4810d33d2666a2d2c917124649a4032842f161e4ea46c78b18876b245c49188810c86634cc10933903060ed42d08b11045a538c1e28d3a8b43047c48b89271282248c93488810c86019421780150b424ce40c18e3529421d4c6c7851b27521b0c1e2856b1a721e04c1c98768b430d1400a877d29421d4c3e28427122e249c4a081b7077e15ac1e287811a9e1bec71f90190c1660e413997c9280a5c6205dc0bb32d115b60328471877e3762230c0d10dea223cc1a43658c9e4e3a107c0651c4d0646032989c830f0194b43418180ca2034b4341378eb61b3a06ac4a90e0d02ee1f780af88e201961e38065085e083c09b99ed0a3619240f780af0812035405d8feb0676168440995dd278a1d4c3ad80ff01c22f94cd58be281770bd406a820f015e10243dc8065085e04dccf6851b0c9216340f78665077e2ef44cc899d0fb202ea06ac20f026e521434183cd041e02bc1e284090f7204dca4280650a36192408f81ef077e19bc0c08feb067663c440988112bba224c9e288cf11a61d6c0c881870b9206c406a80e1264223d49ec810328de219443387d7117a2154466836500f611842b6902102ba47cc1ec91fa815f02bc413842f041e04dccf68bb888ab2f4c22a8bd48b4310240f787d90b8a447444088c50e7e0be41ea41378dda168409b820f041a0efc60845a1815e04dc10780650a3619243a0449d8c92193470a420f826e207440680af0caa0194c7c860904621a1428d820f093a58544e785a1078a533c736809d13f1168640b858d0a8608c430487b90cc61bec2d0971712da54841e2847d299e39b404e89fa8b4308c430483c5299e39b404e89f2893b083c03298f90a3608c430481b7093a1924589971712d62204c7281e489bb38fcce48d4e893b0d1488e9821041f02bcc7c865504621824342997311fe1bb4c7c93e707fe02bc032851b0c920fbc10743ab8a9e084637d884a841f3fac43a988f0c3a5ee4467418187de02ba09bc6b9015d035e2f8879f0b4902bec468181026e060430480af0422035cb38823b1c52083c3af99c3252254040c18073013e2eca107c0d703020eac057820f1bd60ee46a444618be21beca3a849c875706041d58137885e04da1d5c181015e0efc73e8aa719c50606c5180af815e10bcc7c8137b3da) (q (ReplayFast.packedGroup 6 0x67b459243d3885607bc03299ed16822d24bb887d9081e19344b588c507a65dc44b5888106f64ce2215c5950376182433381ef00ca59c43a289cb13062d043dc97710fb2103c4b5896d118a23d41e9843f08562d1a076c65503de019407684871c7a394c3dc88150c9252dc43f82071ca24f1c0688cb51c9d03b632a81ef041a01942738e3d0f722054a5b887f1ca24f1c727874501d9139e2cb87b909ce198433144e78376139c284975503de01942d785752ef2435c3e08703278e21fc40a8dee8e0729fc75f86b1123a134cc07466383de019477086631d79198603285fb0df650346f745978e8a195410685970cc203b655180ed0b2a1fe440093932e7e16ca330c7b900ca3b0477a8815118e252c43f843f1b7e3b8a2cbc7b903de019489f875b296e54d44d791cd0b7e24044a5887f12de36fca468ebd27561bec1c487ce8a1307bc0328ec10cc63b9a273c06502e252dc75f448580ca380a232c4030caa07bc0328465090a38b420899ed164a14249ba87bd1c9e21fc3088745040e486c0688aa31ca11216243870308ca100c03283ef33da12143a09369168112164c3806509ce486c33084850b2d1c0e23284030e7e1c0c243473f847614fa381c1ef00ca0fbc4c3921b09ce19842428e8d1cfe198e53593c6890b07bc03284848cc301943a286611d163a3c2bd85bc8cc301949b493751d7a21fc6df44e78bf61beca0683b11cfd12169b485091d7d11961f784e6885716bc21582c3890a065c42e41cd804e20c4331877d004e07347f582c32e2a060c066864903de081443f881508ca0facb0c8e4888cb5c540c187808587033411e860905861cfc1f58703166238e47249671047e10443308e690c7a397c2bc855b0872119490b4703832619243dc83b10f462cf4381823f32d5035e3e987b901ae17c43cf818332a234bc150473f8e7e0332161c0cd03de1cfc1f5961905851cfe0f7873f127e55e43dc956507d638aa0e6c02700da07346d48b1d0c1208f432881ef07d637ec2078815118e1ee490d894b10fe38749e3987b2e4a3c0421f8dda858738e40f784112876142490d82c2839b009c0e68fea8f4b1ee41da41cd839a5c540c1864f03de1d0c102888912ca24641f59472839b01b40e68b11082219fc58741cd847a22a40f7893f039a62146f185711bc91df65d388310efa2e6a3c9c1930f03192406b477d976e07bcb0c80cd0e860fac5d546638cc637723bad67100da08fc73580cd31663982331c831177218243ba877d0f02198c5869945078234da3c0c0cd032608f430487812a0201cc1f587932ce208fcca28aad27ee3b2cc598ed08f272d8c9fb8b448f035f2c3c09671019a064cbd8890d12be0ec4ba98ea88f030ec459f477d80da2c7a3bac02703de1ae40138feb0efa1dd41f597cb0c9e34c475493171da11dd63ba877dae2a060c1f58e2903de193c102888912ca4e3c6fe4775847a4c94304987b07d65f2c3be87751d5e4c5c76a477d9d424c5c76547758202193c0f787a10bf61bec1d88e890faa6364ca8928b30491d7e37d94f88ebb67b458c43dd87ba0f841d1474f8c9e19fc3d083ff12320f144b1818326511d0e40a98d88e832f44cf68b368e7f1e94ce993b8864f194c193832515451b862f081e88857503c3ee4027804e10ac1f883f48dbf158c70046db8eb6380a2dec4cd339510361d78de0804f009c215840d0b7a3762361c54d1bf116f61e18026881b10341e18cf719f2193c36d87b90fa6193c2ff860100da2bb42de8d3119de4d1422f885d0f2e060c0a2995112d61bd4a4c933519e116f60368aed0c02193c6768d310b7a33bc678844530f510361e1840d1bb5164e0368651303e298c4f88a33022e164a206c237081a4cbc0f686c327060332361c237265e07b420d95c90c420b7c0e183c30392298c3cb92ab0c9e377448c8963110e08140c186a90f820e8a206c3c30d863fac327840d0db703340c680d6881b07241f58439046e1944ae48a630f2e103420246c3877638ea35cd6190199198e1d88dbc84bb152412e442b804e07d61e185a4804f07d421586630d723384b8681b7045e1b0c06686490dbe106c4838027327e0fc46e48db71b821ee436d46df9bb20ec46f446c3845e06dc30286592ec61b0c20d9501120e25741f88a0a8d87376471386c32e1a37e2361d3691bd11ae60fa842b07a9198e0fa8bb5085710ac35c449f8df617ec2b487b91536191423e821127b2049c24f45979d1e165c745429b8f721d6c331847d053510ae41680650856335a331c7b90cc61bec322847d2a4110ae361842b0a361924118882d0c1201943dc8dcf03261e8c38183c10df6533c69f80a31bfd1b6e0c986878f4615b637d870288571b6c3618231036e1954bb186090d0a150c41680650856008c50f8def03e215b470188170b2e61ec58a8e012f7e193406e8183032e08243ba887f247a4c84bf2456d8eb626dc4b6896f27b224044a0856d1bfe61a4ab48b1525aa34fa2b6c75b0c1254aca6e8e012ce22c52215c06508561a1c0f6856c8db720b49f480650d9f373c1d88de08d8720b420146b9905a0c4221fc5fb0df60df43e741f583ea0fd21e2c60503761a349a387c10f1e0e8a1dbc563076e1b821dac5fb0df6256a0fac3c503ea20ba1b2c6052dd665ea0fac3b503ea10fc2d2836519a116960328dce887f) (ReplayFast.packedGroup 6 0x334324819f05ea1ebc11881cd0e9a0b7c5e5899b133e2dfc5e18db90fa61ee43cf85f1080a0384c5999512a460ffc8528bc10dea1bf45e295c901f25db4aac8b8a85bf0bd43a681932af6446411bc7330e6a30120e6c0cd0462192499281cd17962f043e987b90f3e17c437d9950839b033411893250f5e067c17a81932af60fec2219105067a08dc92885d70bd64c640e642378bde2b3a118c23716fe5c4c5c341cdaaaa2e1a06fc06d05ea073407c80df0e9a0b7c1188db903290b7e19e8abe846301b40e682f501be03e45be82f51c1e0fec22182df20d257b4108c3792109082e221861e839b0bd43008b7d046e4c94c3d85932a2a5ea4a8b945f0ec2110c292417181da009c118883103de0734108849d0a36082ccf681ef00ca13f4274842b1c9e0cf439a8171278e158c728888510da23dc4a0964315661e7403993371c9913a627e81ef03262e4a105c065177e082c5f74211842267b417a8e0f0c0219540f7866700ca2efc5f787350c9a0384103887f102a2f7c3f08d750c02195440088032bca4294161d0710702424a108c1ef00ca13f410882c30856393c19e873502e24f1c2b18e51110a21b447b89412c8613ac3ce80730dea1254c0842c3858613f417a80f91c1e0fcc400880309cf413c83286a307020f7c82b42c389fa0bd407c8e0f00ca0b0c3078b4885870bd427e80f91c1e019436f8dc684230bd4106806504822b1c5f7873510062e820e6c1cd00ca121c6e741cd906207340329671134a15fc300853b05ea383c2ca84db0caa199c1f987f91002200c6d2981f14c661749a2965717e205dcbf786fb0756153c8df83052445073617a8601041a20c403281cd09d210ac19e8065147e14ec300866707e61f842d082c309ce39347288569042113a6418820d0c02073417a8e0f0c02199c03283f30fc2168428480db09d20cf4867450989ce14ec4c18b4b05862d1c2fd86fb0a9e191423e93d909322004b8e44e981b6180433382f50fc21684273853b00ca13a4100887f251623ec4d78a8305863b8c2b48dc689d3060c400981e89cf19544018aa287a707bc9ba83d310fe1844c4541cd80ca0904563833d0399116e0bd960c86ab1e84ce98974846303b401380650622182427385970caa08c4342851b0a8613a41aa8ceb1a2a064c2f887a301c2082c39a851e86ab009c076831109d2139c2cb823106aa06dc99386550c121a1433382f507e61fe4ce881f903ca053c0a18571246a013cac88a7486ab0bd407c84fd0caa182434282f507e61fe44018f3132e60f6c1aa845b0a5200047a182fb1e9913f603284fc89d3165c32a860909ce08c4342854300ca4c94c3d84e92ce21824c3d80650caa1a142a193250a12036c22dc2f500ca0fcc4018f3132e60f6cccc83550db6296c851908d05f64202118c065046208ec6758af108b634622cbc2f507f913f606d80e11691139e30482f500ca165432884e71152150c41884fd2ce2273c6c1986909d206dcbb1943d032e2e441f944fd89ce20c417a8e0f00ca13f407c859719d62bc468a80db0c1f1cd44008803214a0e1c838459785ea03e44188e0f06aa15c617a83f310063cc41ed88f889fb182427388311152150c17a8065264a61ec27e84e88a132d2c14d8b4689fb16541f988011bce5c12274cd170536344a273c2f500ca08c411d8af101b60ff43048a99046201946758065046208ec57889e713d2182433387f90b42371c2b485631a260b0c68a41cda64a61ec5f683ab17e103b601380ed039a389a21fc0eb1fe606d40dc842c880702741a7816e839b100c273882d087e073473e87752fda1f7c59941cd905a10fc3d780cd047a07bc0c987a309d2082c0e68b632ce23c52274c2f5023e036c86f906514da583221fc23d105a18240f7806d1152150c21f8e7d166625d469989df10fe61ec30c84e91ce110fe328806d047a20b430481ef05ea142427e8b630f42193c399988912c6221c1048183087e1a34c0f86a7200a517cb3344fd9152150c17a84fd0aaa3c6c2b88f150e9a1cd45d0455583de04042aa886910d613a4440860f311513f603682f509fa03e43a6989489fb22a439987df067a092c3cb84fc8a1308f4454854300da20b430480db16b62d8c992987b0f4262245ab8b5f12c617ec37d88ef07624f047068b3e89cf100c4168bcd0806305c3d084e7039a0332273c06d0fbe2b42076c02701da389a0fad97b045107364a2992081db100c07682f5105a0fea076c40317725c34672402787ea073401380ed09ce07d46ec8509105a376a284c3eb0a12255c6e64509835207bc0c1818d019a01b43a1981f16461e5c48c895912c64a2c990888728b654d4a4093c701fe390c3a999ab1c81139e6ee81f5878603b20e6c1f501d906464d881b51b4103b61fa81cd004e03b40c898df019906460e680ed004e14242cb8dd907e20642232d7dd11ba0a320c8ce27032218142328239328a4e2c0c184e712ae0f046c944e7878235b2232c1ef09ce103c23244e796863b6c32787d30f421fcc3a789630cae221c9e38ecc83230fc476e8eb909ce19fc0c84597982a2f9c2078bc90cfe0fc4609450987d6073221fc605087d139e6ae8e7888cb19fc712443f9b0e4d1a0e6c3d501db009c0e6882d01d90f4e20887bc81db3fac232840300ca0c4438a80ed08560f4cc35875c8857)))) (q (q (ReplayFast.packedGroup 6 0x2da206bc82b01ae19bc0138b6908230f0c62640d78f7a1804416882b088a19bc0e4950101ae1e4c3de8601088a07a40d3882b0cde072406b95010f921f042b683eb1056111433781c901ae1804a80878303d206e40f08199105a58a44548651088610e433384111892271c399836704625742208c3b10822311c3ba8733067a1d448fe47c18f921e0ca0d87c08f9330741d88c1e8f83318c1d88c748f7b0334416882b088a19bc013879d0f671d3c33780270c8e17c43cf87ad076e403c37a87a512b24c44990949916ea0f0c63547ad98e60f0c5bd47a596e21bec1e18c668f3b0334304950103c2060c3c1890b0f2731c41d88c7c8f0731cc1d88c7e8f0366448b2838b22411df634b95d88db71b6c70542b39ffa4554159911e8eeb453c82c812d1ffd08c62ca82308ec318243428543277e15e4647829b19251d761e18cea8eb73be428d89512e262efa3a7cc7107862de23a1d6e9270d1d061b58c528e7f2cb4451472faa2a1d921b5c06530e9026e2ca81f90ca6199c3e2931b308e10840e1868124fe1c8443c89ad06d20dac04d433f80ca0cfa38ac4530e29045626881148e2b23c4986951c8e170f9c4c447038eb6155c3fb43d58e620f5229ac5950fca5794af181fb0f0e14d4186831902d11bb6337802718a504c609581311fbd1b9e09790388813102460d46df8c8e558235cc55f16911a369a885b48d13492412246879c025fcc703467f95021fbc0c78b688cc705f41b7442b9dfa10aa330c1bd32fd19560328ef2853f12d4023870b053e5984373464d8bba079a322c6ef32b518f617a82ee8c4f117c08d4611809629b40cd89a8862b030418a955c8c1f0eec5e445f38642557222ec6e508b917be3768b1481eb0bd407a45938c4e5292238c4711c0d15feb2785888ae315a434444eb801a13aa0efc1df03ae17a22b6cadb07622b622adc6571155155633699e084575124115453b808a5afa1aec35d188114a63898301260d147e392830f861e5532284c4af259913ae34a828c89d31b4c1918b72893b05842c5446f8da252d222ec52f24f10d16629834515ad10aeb328f050ab63c42202c6fb15e50f5632590ba87a70f4c7f5873519550f4e3998c4a84a30f4c1288f1287a71ccc3988dc480431824010987b0109008630497d1247a61ec01043d18d321a9c3a443b78f721f4c1e843b5a296456c17c906487570194326864f1dd90d5653b845d05ee1cba104c6492f62244c486888912be206410442df8016436a130c64f0e6203741db425d8c1206dc9f6423f80ca2bc406e8d14847b1b9416b41cd85de002a0b6d8c90e91009e01381cd02da2a742d2416d81ae009c11e81cd1bb20bd41fe87af088a110c066818d0c9217cc0e4819f07f6434486f833d16020eecabc931b2f4207bc0d4820510fe220c945887d28b6074407f807302da05942bf87511b72436a11ec027039a376417a83fd088a110c1fd86670ca218040368e0f115208f42d0875107ce2a7a11ec59505ea06b430f83e504636324679420b89f61d320e6c3c301ad06d63e6826f009e07820cad6411a4609ba0b8ca9d07f504ee119931a81bf06d47f940d781ae037c54e802681af035c41740ed8c0a507c802824c81bf0f5406bc0ed004e05c441680df039a08f430482f5027608c410580cd093a065411f874d1b72035c7348e5f01c218f42ad952b1cde15e484d94ed2439065617a80f91b721d340ca82f501f21ebc5948b0101c24292118c13b047a18243299671264a61ec34285430462397c14d8e6e84631f4ca62895912c64c844438975291a2caa09dc13b30d6033209dc13b041708f417a806d1c1e03e43a6820a827708f430486530d0a150cc3d93252ce208c409d8b5d05362d5209dc23d0c12194c342854330f6036c1e9833d0aaa04ec7564231847a4c94b3881ef0c9e1f4c39994c508de258c443897504624ec4b8a42318fa61e9459c41cd974e08c40e680cd033e1ebc16f41cd84620bd4328806d01f21d3411b8195039a2b2c56784452e4a0974566423183de1ae4300806d088a194c342932530f6150c0e6855506aa30220e6cacf15921ee43e983b481bf20b406f81cd0462098417a874d1b7203343d783ab2f4233dc67780e131664294676823f01f1098611881cd04c20bd43a680cd03261ebc1d597a11a52038439a91191a1e4292130c793019908c60e6823d0c120bd43299671264a61ec3428543080a09843e994c512b208c49908085047a06dcb868aaf29862342202c23d264a033432481930f261014bd08d250f7215b2202c193047a1824c3d8085264a1924b868aaf080a1ee434341cd85ea01b40e680f90e9a0eac2158aed1b720652215c23d05ea01b40e680f90e9a0eac454842b15f234a439a819488571f4c39994c512b24c840ca87b9076a5234579857515e9065606d833d03290eae17a970d07f5073611e806d0c120bd4992987b08560734130c2611cbe0eac737423184622bb2215c23d0c1261ec99288a90a8607342158d25053634b2215c23d0c1261ec99288a90a8658a4b868aaf080a0a6c75693691da5101674f93691d910736036823d1152150c992860930f61f4ca62895926420734118948d15e908c63e994c512c225045c287830eb61bec69041cd847a22a42a187d3298a25640db94c32c522abcb8693210c1261ecb2940df81be) (q (ReplayFast.packedGroup 6 0x2514ba940d9810a182433385950ca24ab445485850956023c25896cb2de65b14c008197141a329c41082e6816f17c405b8ceb047e064c10440b7842a0f2c7274099804238240108c530ca60084418801507ee0ff430480d70cce02dc0ec8099130a2c94b898b19255a069c06c409981ae07643418653004220c455386670232028c04c808f21ae217477c87af0a365c4c51f8d5106ce0d0c08083271f863662080cceb1ca2155c0808fd9218a045431d411981ae0764341864f0ca600844188aa70c12199c08c84cd03c611342298047034e3be428d97131c9a1bec2b4894c834f1654af393930d5e1efc9438366823301cc06c8ef90a365c4c7288ceb1c9a155c0f7823481b3076433385952bce5b1435087bf2e12077a05bc5ef154e335c329860900e62a9cc3d93250d0a150c0d392ad0b2a0214327866703de02dc7268a7b1dc61e840808751040a060caf386990d421a9c3df8701250e35f205bc6530c1201cc553987b264a1a142a181a70df602dc72887a102323cd48599517215d02de37d85fb03de19943278101278240f447388e90b86172c0d781b1291221c48e68cdf12b6654422580b709921d6406c8a3d0d25069e28d85f1034e33ac68b8d1327521bec960890e834f146c2f88ef903de0f2c9518e511c9a060c37d903d034e079211dc6672d8a289c2539232846b193c37d946125b2220c4af845327fd078e28783310a21075668c80651851064668980651845029ebeb8190804320b44158443088a035c337802100da033401380a718e61eb404e83c11885029e3d780a703aa31c465583c3318662bc5bc41d58be21f4c323879f076e1b7c37d895926425204a4687730ee248142bc85811939029e2f89671264a1d3c32387a5076d008641580210cde009c62f4021905619bc013882d0886111406b802118e21e4c57489d907820f0c6208b790146078c5578ca3195630b42fd86fb318650340668c8b0ca2369c1f580f907a65ef47f54021905619bc013882d0886111421c80d70fa6008411a83eb03aa029c06687af0c8e17c43cf86df076e256499094810ee21dccbad41d583aa08ec56e8ad333fa2b8c207889a83ab1824b22825d036e48f4ae486290086068c34281d506ca15d46e1423b80e608ec051828d07aa256499082952ee230741e08c18852b318c1e08c36851b31a41e08c3c84771ee43e9823b0ac60f544ac8963264223bc1468c832ee2308a146c64b0bf61becc59995109426034066423b98d232146129861193508d6010882b0cde009c41684431fd603e456b83d30e9a5ef462b40218fa620ac3378027105a110c222843901ae4c9411a83eb0042236c030829480434c943298609004261ec3428543051a2b7411d8ae0851b1f4c1468c83184644ec64e428d8476127c6434235a64a1f4c7f58235015a236c1468295819a191c2f8879f0f721e94ca842358e664c94329860930f61a142a187b9046a31ac64e87a10bf61bec9f287f083c71824329932530f61a142a181e2814f199c2ca8e990c02194445492ad2e4a12c4b7996c52f525e8c14a4061a64a194c3008607303e5b14354987b014e5454b84878b00c10a3630086071c1e607ca8b94be83ab182432888a9255a161425884ab0146668c33396f32d8a545465381d5032e5f0c14697dc847717ec14d86fb18d65034613423585365264570896f12821c0a0f1ccb719460a6c658419197960ec45ed40d786d6035c0c88c52837308ec3b040d78322035c222882b105a01b406687b300da1e720c8c191104e1e0a0c8c0d7037208d433e86810d0606442a8836b03c618e470485bb0eba0eac0e4866703de0ff4c1e8775308e108c29a87970786262c727834b0e621fc44ac89632516221ca2d93b3040d16ee2dd87e503921d743ba95fb0e7f3694c1e984708461cfa3bac51b1df22c2a31cc55107ed078e2a88830837306440e4855101ae0dac0dc81e3041f54c4c1e41e383c61d720dcc5510f06209c1fb419186d6154406b8191046a18e45d641918aa2035c1b58783104e064411d8bac83231dd4304950107ee0ff4c9a87c10fca078430481e902ee06e42ee8667069606444ee86510332083c6c58367250106460f08609032207a23e0c1e30f7b33ac1e08cc08f0719bc013477583c62e0a2a8c66f1056009a06bc55101ae1d02367cd3117dd15462a880d706d619bc0138827002a0fdc0fc8aa7104e199cc1e931b038610843e2867d13fa49fc3ad856d9cae0f0c5fb455181ae0dac62980d706d6199c3378027104e00541fb85511cae34741d883c1078607bc7498d7917ee58640dd87c50846611c28d83dd030e49fc2ca86511c4115463378027104e035c1b5856d039209043ae855107862c922a8c1c9042a0f0c3ad8e4f0c024c94c3d8e4d1ca21bec2a8456d81ae19bc013882707ee00541b586cf0ada335a367c66f004e0dac3338ac7164a18241e0853f15fe54040dd87c50846611c1ee9713030e19f43ba456d83de193c06b866f004e209c1fb801506d6199c2b686810cfa090436781bb0f8a108cc2383dd03ce0e9c0c186ef040a220c48697b10eeb146c2ca8e2124fd1d4643f8889291265922b6c1ef310a193c5d681ef0c1207840f495010306069c102887f251654d42b6987b1c0115b6c948e50882307bc68440d7888a20ac06b866f004e104431c866f004e) (ReplayFast.packedGroup 6 0x38c42258e32815f03340cf8833031a43341c99578814f015405d841f020208ccae48829014e089c08686290452175cbea8929124649a49c380cd0776578c0578e2a814f04ec02a80bb020220a405388290bf204dc1dd81f6847745a41c7915e83ef38ac71881f1047504ee05d810100aa20a40538233083e083c26d95c906de24a449188810276154c0fb857d22d2457c1c78e2b13aa09820fbc9290776053626d892527b2248c4408e2b1c5e09849f793fb0cae255209dc3bb1c65015605d8101083e20a411980150cde070c3e294bb2812679409d965133824bac0f68753029a03fc04289290662248c44080551092247c769844b1d9d015649489231102248447d85f9026e112c7208e690aa609849fd805503ed04de09b8e6e83ef112c291847d1cb504de7218a251cc504061ac8ba70176107c1198829098a04dc1d981c72b9e1d4c24280ff07622f6c5eb810117a904de1ac8ba70176107c11995c910520dbc09b85950a42089c08686290c6e07dc11485d70bca179c4e295fb0aaa1504aeb92ad08865ffa290c0bb10522e9c1ac84c50c86121429083b10a8d08ee11d85b91449151e5ed8401179d13161ac8ba70176107c11995c910520054336820f0ac607e41d993670382175c2ee8569019a067c3d784c5032614ec2a3910b072643c22b4c6570e421cbcaf14563846602ec20f8359174e5724414836f026e158c9a2885d08be180c2be98010336010c25d99cd0bca08922b1c359174e02ec41486432c3a2f6c5e78bd30aaf62dc9c745478aa62f5a09bc643019a067c09b87af032614ec486910b2212257c1c795bd26662f3a1accba70176107c4148233002a19b4321866f03861f14a5d940933ca04ecb2899c10c66053424284c50a42151c3018359281e24f22a3c0ff0ea6190c43c85e90bd619cc490892311f64c34ada8be52b5e3022290cbe30a8e3012262c0cd026e49acaa244858abe154c601414db38202140e192eb0662594408486370c6604ec11995c90cda10b4cd388790bd21834235851726a61c6465f9610826f190c33780cd181a14ec44a40bb826e155c05d8065303504de05d855725fa24a449088fb00ca158c210931b01fe053408687670db612142a995b5026e14847eb8eef098a5c122b1c0bb0aae01946e7855d909237ba2abc065175a02ee2b194970aba0fb405d855710920ebc6ef4563a92e0fb433d855d84664c6cb2899c101fe157405d8929124204dc6fa88491ba91576b2880ff3382190c5dc8bb10aa604dcc8b45579b965b046e645478bee2702104c6410411026e302809a8a7f167433f453b8b3a55ea231c30708c514d6c33983c89df047c2b844ed804228820eac0cd03a9132615f853a88df142c2374135826a066a255c6970c49129e19a8d6e81130224a1244a18b36265224fc043194d123e30984ec83d71fa40f5446392f221ba226c2730ced112e31f8546881f1ab4662407d89ca01f21fed59914f10fe6327988a87a724a4492887d27b2248c93489210bf2197c2b286fb32da0f4a1eac021106d0f4e2c6818d146e245424781d083eb06dc0fa941287973a440328c7a878f0bd40d684ef0c3d0ede22181ac87570bd41fc43278bda0c9a1cecd1b00ca30aa198c2330f190c9e0c682e7949e5eaa14dc021105d0a5639980e10abe1cda130c26102cd0a36c93993c84c307c44c840b78896163c05b425d804220e2120c0211c0d075e2fb993d12424a2c0eb41b18c9e06c211fd585257908ee32589ea846b62e4066420f821a21cc2f282288413543cc4041d7a99237aa0dcc60308c504660108bb480ef15a403b88f527b221f408c41b19116248c440930d073906be4aa81cf26ba29220d3d88127de159c03b892527b221f473a41199cea19a208ad8bd2f750406ba9884f2b69035e3d18c94816f1f540f88870814b1084525409b83b2668204cc065162901860f98c8080b334740328c2c804300841e3809931a600860108c5300b20264010866f004e209c2b640598132008402c8b6f0786319202cc0210fda02dc04c80d707ee0164107875d041e2e0a02cc64f0fda20c4030809b0c0219444e295fb0eba01641e18b251a62393a04dc7ed0eb501863f688310c9e269c4d28b83158e1d6c36780598c0216540fc8425002a199c32992ad00c2366431d84d10456017c0528059013657b44e440d98f3e1d0a05bc0b7078e02dc032809916d102de05b820d0132008406b807303de1e0c41383f701b217fc3ba81a9020204541d5887b0306289c050898a822b035c0108099041a07bc3c1882707ee03642ff87750352040432886010b7504060398241115201841d58e9910f612c4c0c40d983de2fdc5df864f0eb6180432892ad01b204045f783c12ea62e3c4b180a1110e4ec4a1e410197ee1d6c06c89a5134e005439f40d997ee08341208ac7042a2fbc030d32511b6018205bc02118a502661b580210cde026405b8805104e009c0dc8c98816f026406b809d00420fdc6bd809d0cde009c55399ed0f79026604c882700421bb204cc02101ae0ff41fb80991c1201cc05b8c6515be32443d097530782158c4b1895f187223bc47a80a3191e17ec9c640b790622a9c05b851b0ca203640eb81d90d521efc11d40d990622a9c05b851b0ca21824956859511520364b92855d287a060c29f8261324502de05b8b49164a))) (q (ReplayFast.packedGroup 6 0x6dc088851b0c0a639c21387c52daa4bac4b3411180aa190c03281110ce2615a0e0c06500aa00941168111027304e4aa2411180aa019449192692752373a087c9830aa606c40878b4b0222496a04cc0550131043e2a1856b0aa606c486b8b4b0052043c92d41b18ad61ae20c0c05530c9053652f83b913ed04e633785431272640c08684cd0a7a4b2c107413780aa639a082c6710aca1bfc8044055826e041402a80252e1a04e40a68181019a06c41d88a58836308bc0db89ef0c5220a420f8365045106060c983b1286a15ac59a414d826e0094b868a39026e009411781b7020a107c11489ef0c5220a402a970d1c563924c4087bb0772249447a836509ba3bc40664139826e0094082841f1052190c09c87bb07625c3451c822f036e08a408680852e1a259c7248e43019a154ca1b879f030629249ea8e3e8273009411781b7020a107c114810d010a04dc02a970d14b23a144b385531c5603340c99434826f009411781b7020a107c11489ef0c5220a43218a45014e03343028365300255c462c4013896e1c3400981b10bbd045e1d88e88820b10e401281b7045e041411480ff022e0cd409b8073027221b44938916826f0094117964503da053208bc025045e06dc45095c9022e6724082866f026e060c0f286052fd220bc066881b07e22a740c98a02826f0094b2281ed026d053601281b70c8607a40f085eb030658da08bc43900aa009411781b70cda19bcb228633029a045c221818083630114c4d4181905e2a741f88d370f9a409208bc1170e190536012822f036e2284ae4970d0cde07a40f0926d0c0a1c340d1960d009e110c1e39025105e0fc469b41398ad604e209bc6432052222a08bc4072c1626f2082c0252e1a0154082949707e22a7408b8b02802706dc99384b703d207843868605053a004c0068288820b00940c081b7045e015409b99c9013a0d3ca71890308720412006c00d003204d2082c229020a013c13d4137826e0fc4a4b4137804a08bc0db8137029a051c21e8228829b05346ee83c11a950536012822f036e07a430280cd087208a407f810d1c8a37541e08d42826f009425b870d292e0154117814d0f9a04da0a6c025096e1c34117949700aa0784c25813788720a2c54e8472822f2c1c5829369161902ee11781b7083608a4997970d0ec501a659198b916610156012822f036e106c11486212b92241c997970d082e01a402a938b2ec6008cb2d40558c860094066923f1246220402a8183098d015611781b7083608a4b8695c91142241c0f297ad06ea1ab440d8e72804b019401280bb022e10343378055004a092498d80bb022e01942ae4117804a0c4205dc5a5004b00941e180ba804b02ec01283bb1b9500960e580bb07860092023c9291c5638e44ea814c804b02ec0128929008e20a402a8137022e03340d881c100aa02ec0128829026e011c6ed8215077638c20e0c6430176078c0c189231102110c0e0414d829a38e20f1c923110208140f883bb1c55070632b8025083e20a400a84450382175c2f389c50a3a181cafd88250d421a9ca2484c3021e1d920e0c44510ba195c2b58595004a107c414801500aa19b4321866f044a08a40f68637040e03440e097a92a2a545c0fb881f10f21d942f4852f0b4e078a0fbc5250fc657aa0e0c85d0cae4d242db85d508d62094a4d802b0a5e671a08bc833077655e2023c025017620a402a8137038206c432189291246220400a87c50386107c22284430c424cbc51795c904522284a5492e103da061c1ba81170ed6081434c840f2ef2060c13487070b6e011c16c41b19252248c9868881036236a46d694292b5e1e5c6d893450cae24a44918881124a06c403b8dae8363190c0d888df1c9104de09b8b3083830334aab8dda804b040405d83c3004904ee924837482030fb4a4b4025820202eca4b813b07e2009209dc9291246220432188df1b9904de494892527b2248c98685f916460b9ca1495af064e2ca406689d50cae11da080c055161d02ee05d8137020220a409d81c1174d071e2ca863483830fac0e081b1176d07061d88b9e827704dc02a8ac107622b0a09bc1cb0175040605d83ed174e04dc080870e826f2e9c05d81f900aa108407f810115a2305c4758917273a1e8406689211246187430c87d1028a165447d8f6d0306301c32b885d27263004a348c0a82032edc9d08ba6817b0ec45e740bb80aa2e9c05d8829017a190c3378101158a2fa4b04939d042a245c2b5861d17c6248c492865711024c340a282070fe2060c068872d10ba57145f0845329e9040605d8829020102f606681930a7624c205dcbab0176040432c8ba703e20154321866f017a3db409b8c07122e248c492888111be4ce41038ba5030603443a2885d2b8a30042298567071253d209bc0bd017604045d381370fb22e9c0f88f6d0cb2190c32f94df11162484491892511864c8444088f52672081c0c180d3268e1e5c2fb87b9136e51fc3e787570eaa0dec37c83d70b22093c17088ad115e24bc265858f10e104de32185eb0cea248c44093390c062ebc1c499ae82032e9cad48bb6817b015455f40bb974e02be0d280cc814f064c3474055814e0f0c02a8310814f169402ac1010786015405d841f020208ccae48829002a19b405381f907664d9c0e395cf017a07043a985d70bba03fc05785690776) (q (ReplayFast.packedGroup 6 0x1e14456892f08fe1bdc24c4077ab52398403b8bcc8273009466a802519c604e40a0809a827302bc04d8657004a2754ad48ced034e2dfa03bc88b00ee2492057c14d1bf617dc0c2993d124622040a680af0136195c09c8b2307624e84ab68b35168a060c20e83c4827317dcc9e892527b223d449188810136181409c818d1b9a0ec4ab68e81030615943af418d813618142ca866f02e906160a680af004a2bbc688802501362794a358d0b0c0a190c33886fb0aca248c49288f527b253e40c18ce90f4205120a6c09b015e18142fb8643029a4f44c9e80b31242248c94588812992061432b8b63167a1074c7283c4830b17dcc9e89212516532449293d911ea248c440809b0c0a02cc2ca86430cde04e40ba8e9f0df6159499c8181830653e20bac137105d05360128ce3013602bc0a0c6050bee02ca09cd345300251aa057c1410272525c04d8175078602bc1dd8046815f07bc00a891712424a2ca2d80ff276a0ffc49293d91246220432b8643248606040a680ae83034d1492d8b2c82eb04e45d54141804a04e45c08025078633a209cc1391a5605020a6c1752ad905065db8139827217dcc9e892125165324491930d1102230c0f884db013616743ea95772b524fbc1738209006a1e640a0945b030a203c1eb8363117e21841469958828300d43ea8923261a220449088c303e2203c0a083d6827304e40a641758aca1bec2fb81ae827317dc04d8657004a245cad489d527de0b9c4928b7f19da4f644aa41378cd606ec4a387c5328a275a059d6d91afe0b9a057ce3f17c23b24054c9931251026e0348829019a01a41f685ed0c8619d44919269004a4ea404d8cd0814f0064054409b9b9a4f446ee4069819a01a4b6d80cd00d223ac09c40699bb606040668069013617b43218675124622044ba83eb1b2d026e6ed82351b9901a606681a5161e026c06696db02ea033404d85ed00d220a40534069819a02bc03481831a5e05d46e583b91a7101a60ba80cd013648fc491926900d20f342f68643026e20a40c685a30892294c059954b07762f32059ca3501662eea0c6c5ed031a2ff44a9417580d20fb4066923f124a4f640ba88450356064c0d441ab819a5bfc04d41a984721ebc2f681831a5e078403998790b3e1e7c72f8a2b321105d6066809b2db6033404d923f124635c4c3780cc826f0334c3780af879e24c2053cddd2cf2372a04dc0af03010266337968280d3026441480cd00d20264053809b03de05d450c8dcc813700945778ce903260ec4a1a8cfb0aca026a053c829014e07bc09b8175834a392209bca192aae2ef2053c02519d223ac6884069813220a40668099026e05d4053923f1246248449293d9261a220446187af00d206a491f892125165324053957932c238e20d4c2390bda358c422835b12ee397c37d85652ada060c69781e10e1a01cca8c918682eb04dc04c882902e906060128cd082eb07c406680252f4205d457c8cf70472064c1e08b9d286a331c0688543080505d62f680250c8626e4a148aed12c64cf448886730ce253342a1855319da114c5a88cf0829b00945c3884919ed04e60128ce2826f026441480cd0f6e0334c5c8bb681b70e1c8654099819a02640d28dcc816706941e9923f124a21f449192691102248494581ef0bda063441981a928b6675c51b83bb07921e6c0e881ab016665c401c8851117220ec1b08174813721146854099819a02649e880a71bb9026604c8025013633e457d8193076250d46838565108a349a04dc099013600945758025108a564ca38896b24d24ea4668409b804a190c66c99af0f46334204cc099247e4f4449189531ae1026601280a719a10096012809900aa04dc337809b336e1c9c07f80650c8606041f78d9d01b615ac3f54099804a04dc04d99b70131043e321861a8137019402a8def0bee07c402a80250c86019404d8139036205340878673124622040e081e303ee3db498241f780aa04e40d8806530a607020f1c643276221720e0c6430bee01940128055013604e40a6810f0ce6249447a8923110206c40f881b7164a38b4a6f87bb077236746a880a30382393c4a4818324dd07060328a3f0c1607c442e845f268a01344ea8183032e1e5c72b82030f9e1d14230414d80aa01940a6851a836304e404d85f700aa009432180650382146c0878673124622040d898e5307106c609c81f10362078c02a806503ee3db46b941f787822bfa0f1c1b10c8617dc032802500aa026c09c81c10a36043c33989271282249447a81f10cde2c946a88e4f0dfa4b5452689490ea6395c0c18a1d2efa16ca0d8c6430bee01940128055013604e40e0851b021e19cc491888131ca2172087c56b036221740268197021d070602a8065029b029c6e74139813612dc01241118abe154c541946b1dcd026e32185f700ca015408896810ce624949ec88f512464c34934888103e200940db8dcf271e4ea428d81390df66394302806529f2026c32c8207169a0374776413980ca01546ff409b8c0a07940f394f901350446012822d022204e404e81c10a361814a674139804a06dc116932700aa019409c851b029a3fcc52e83b913e904e60328055004a08b409c8065124649a49d498c48223009402a822d00ca04444f194e30ba618140c1851b03c6640ca1a8e4d289a393a0f1c8731272646a088c02500aa) (ReplayFast.packedGroup 6 0x319c19b8104803b06dca7e401387e20a6c00980211c4a02bc009c013004200746ec83c30231007600983eb008e07cc6264013802a19ac1f5802100f2004c20e8d63128e241c92182730dde04dc05d8605003a03bc07980e90cba0f8c3b486ef00f208e43b280851a5e05ec03840858dde5a44b4e81f6803b01e400983eb1ac609cc09b8605002a107492189470dde02ec3e2807904720d3400e8d2f013a4b845208a610f690076377967b2d3a0592009c0790d4a08e41a680131a5e0274bf48205065603a4a16801d0019004e21c8079047200541f58021069a5a8404281b711425724114810d0025021600a96a100f21a9438683eb00420d340e885df053a024c13a869b04060fac02381c101a5004e042810900260372102c0790d4a08e400a834d013a2904a698439104a595411e928483eb195c12641f3ab520f0c5b641d787822d92069c079008e31c460e8c6118c6270c32081b303e61eec205885716d608e43528c670ce22924490879f07724a2c066835d042e181406941c1876231f463a8c790c82155a0d3c4ef034d06be30292ff2c025e04126407987e201e20d5c56f0b79029e15380fc80f306ac2a883eb00f2029c62e41ab80f23172057c0af18b9062663880691cf104e605199c91972078203cc021088a04e41f58079008e3764023818907862ed20c4d713019a4e2c0c187a10d85025e2ca99a50c0a00a4b6580970332536203cc82f027202bc03c818907620f0c5ec41898c1e38da03cc43907d604e4057807906920624b22822f036e18a4ce482292fd20d9406681ab148a391a0d5c19307624fdc743418987d604e405781af0c9e062430281d703de06ac71b8e47042a07020d5c64f07623a1c10a87a10355075e67a83b11a0507064bf94c91cce1e5c4468a23269106ae9c7854d1d4a258c4af818313aa23bc47a8e4b1d39062606697131c6e33d4723959b12fd04e61f581b118b501e62228078824718142ca80b680f3048c1f58079004204e402381d7172904e6010812307d60702091c021105e01e409183eb0792011c0c4412380f20f245b440a7808e389203cc07902720fac01081c1008e35646b68d930f421534b898183024501e6010813900f228bc417407982720fac03c80a7008e107401340a798ba0ffc20e80a718b6107460d86411286317a053cc8d19124dac645407987d601e40538047004d048e9c580cc814f0fac03c81ab02721f144a3804703ea5a7c30280cd014e060c9fb8e24814f06ec0f0969d014e237203cc82f18ba04e43e281f52d3e17ac30280cd18b62b5c62a974b00f2048c49241f5928e668c3059691146202da0d5c3eb18a2011c6fc413980420fac0d580dd81ba011c09c41ab83560fac627804707723adc68181f5083e009a0faca6714d23a1c0fa85eb0c0a03344dc8e3683570fac10681ab00420746448804706b906ae01083eb0356313c0238335041a0ee474381d1087a39ea0d5c3eb0356313a101c3c12fcd06ae02381ab008e08346fc81d10872453a0fbcc6d03c1078e69a809b1859075e1e18d5883a337a42058ce0838330cc61b8c412b5230fa0dcc025004d06c66288c5d2b5231320d7cb4316c22cbc57b93171675051615981451fee0ae489441ab86862c6a0d4c77322a5069e2ac8b1a831b2aec1e18afc830b0a840a2912883033e5c7aa859f1f4505360138c5a828b0acc15682ab2005050609c809b01bb037461a41399ab20ec46b241178aa615ac57240dd876234e205ec66f0c0a165441780b7837619ac3e289d7128d02be1f5804681531c343e186950f8622ec0dc4077aa824a542a0404780ee009402380a91a0a0ec467b40a9808e02a403b81d6808f19bc04d859500ee02a4057860502ea07c40238e171eda2c72057c0771bee2eda054cdfb00ef02a403b80252b523342054c02519aa01de03b80472b52374c200807783de011c04d864300ee181405798811246220498680bd02e604e408b855f0e6202dc06e80a9272904e6c4088fd1245045e11c809b0c0a28e451d8dad1c560ee40d98d4f2ce6034e697809d01fe2aa40cb8d8a817b39041d88e82815f02bc03b40b7aea62c8a057d8811246220404d956d030611149c54077808e07bc03b89170bfa248a054d30d11e253dc95f81830e2a16d203bce4101522f8a023c0471bf6011c09c81ef015e026c6e680a900ee02f430289170f420ec44918925028a23d49ec81830ad621743af8e8080ef01dc02381390136195c20e8bab305e0f1203bc0471bf6011c03b80b72742045a05bc13903de011c05780770152026c9d08beb122e1e842b58605124624940a288f527b2060c3af83c12ec101de6e68047813602dc3028047027202bc3218ddb00ee034c42e818326722204491888a81a7047c48b83b1124a3a7c42388f527b21bec0c0937e80ef01dc05b809b0cae190c20e83c5030655c499c40b7808e2f1a03bc04700ee04e2059c37b224101de9e88e28808f026c0a095a90136195c05781392656275403b80b313aa009432180b71236248494594c9008e295a05bd3311c5d02ce012809b0cae19ac00a83e313aa1f540f786430cbe10749218dd11236159c2fa892112462494482821305ce02ccb6c88c3016e22049ec81830f2e55dc2db80d308a611a42eb86bb083a19ac48397ad0b5a0d6c22686ef07ae1ac412796a30e26))))) (q (q (q (ReplayFast.packedGroup 6 0x60c9a5407782021f14222807900ea0d3c009802b105236a43f298470cd6105433785950b0e01dc2eb86032f5a061c1ee8cb3012e03bc05d80a900161d34cff407580560404414866f00ea048c034986d031101d60808443088a004c01588291b52611c03a8108817b026c626409799660f7400980dd1ede082c0d640798056004c3378101105236a405e80b70886072c12187e5308e004c414841500f2041404b84c10da61a4205bc0690e9d01e63e2866b0b2a034c05b4075882a004c03a81152c1e01e208aca9f047e409205ec4430179043e5309294817b00ac08088290f8a611c08780131b5202f44a381bb01ba0afc62e809b0c0a1114a80410f8ea6004c6d4872d0e9a10dc38c87490da207d40348ae90ad60cf46a940bd802620a41a980bc821b00ac62e41099ab60f0c5cb402b8fda00ac0348013188a00ac066879f247e248c9869888817b611c00a87c50cd6004c4a386450376004c22281b5017a06b402e973c820b184407c40998b2a195c078985e812f507c1f283e707be02a4bd685b513e2024e91a82ee810b187c0428a9e80f34a6c260402b805601e43f68055036101e60e5802b8026024c62287ed005601c600983fa805700ac038834f00f21fb4009866f082a01dc2e885d50bae5eb428c8099002a611c04b874d01ba5e3c16084451966002ccff40dd888a32cc54f4097882a061c0774077888a025a038c09300f201c40f9811518c501c604980790c82004c03b86030132611c3a980710786075a03bc0990886611c33580130fda06542228076812701e400980932786248c4408d9701ba062c5cd40ddaada4eac9ce8ccc8127111404940a9af525e3caca958107d1024e0158093069e1fb402384150cde20bc33587c5002a611c05485d70c065eb40c38cb307ba03743f680130e9a002c54f80bb2f1e67fa054c7ed008e024c01580790cde025e0098415120e02a41a7882f308e025ca0f80ad0cae0414499868c820b13041ef9477073e0afc0b240bb8d9a2d62056d41f1509025e41798470cd6004c04b8843153d024e0098079012634dc1e097ae8127111404940a98e9a195c4e283d12b0a57acc6495e52bc61ac493a81fb0e3e0fa2049c7ed008e10540158641002602643359847012617ac28c97ab0c8a59ec491800b11024c343fa861d040e03441db87cd08860592049c013032a1fb4023844300ef1054009809700ea2a7ca97850d0e3205b203ac3df0c8a0e7a015c09300263114054801300f2024c05687ed008e01d404c841d002a490c3e2866b0cde090c22180770bae180cbd68519030e0f7426480dd01f22c242c5802a80ef004c0548079012602b43f6804700ea026420e801524861f14335810f00ee02ec0c383a301df0f7406e40a9802601e404980ad0fda011c04c841d00ea005492187c50cd619bc12184430152175c30197ad030e0f7406e80f91612162c9e680ba81bb165432b93931cb902a6056866f04861fb42d0810f0176195c05493452a2a5ea421b81ab0ec902a60549006817736c41e18ba2815319bc372811b0e0e545c2ad85b51612162c46d802a80eb024c03c866f0486004c69b80bb015a02a40ca87cd2592180cb26807481770f245b340a98126004c04c80790fda011c056841d002a490c3378243002634dc2219025154a02a438693450306245c94689231ae2333a056cabd07862c0a049c0990f8a107403c866f04861fb400980ad012602eca0f80dd0bae5eb428c978f057a0fec65983690209037600980dd07f502ee00a87c50cd616543f680bb01a7175c05ec013017a0fea05dc0150fda02de00980bb07f502be32b98c88127107400a866b0fda004c05b80af0c061c340498443204902be00980af07f502b604c87c5083a01e433782430fda004c02380ad01a6507c07785d72f5a14641b4978f057a32cc082c9812bd267ca077c66f0486011c06ec013083a005492187c5088601dc9618cb301ba5da49a299f280ef507c2f281bf130216d42d895152f525654bc786290eca003cbaf807707d103763e2866b0b2a16b44708cb307ba071ccf940d38fda011c04c80150f8a19ac03c866f0486165405d85d7017b110c65983dd153e67cc27d81ac817719ac00985a10886025a056c7ed008e026420e80150cd601e43378243002602dc0578603015902de0ca826f04e213ac28c40ad80f202b438687ed008e026420e8015248619ac33782430c82004c05785eb0a325eac32289230016220498687f10fea18741fc87a115fa110c0c240af802616841a980978026187c0d6952f07ca195c11840858182522a03cc5950fda19bc302817500f2181400980990cd600542d08c45010a025c09140858fda011c6da841d2486251c2ca86052d9601bc48387c50cd606ec47088790a62021405b40798c0a16543f6866f02ea01e430281bb0b2a19043f680af013210743e28015280a490c3a981170bee19cc4918927261a25043fb99fd311102be3f6801301320fec4a385950c0a5b2c037866b03761f14470841d002a490cb48853110f2004c2d089071b6a0212049c64115aa30ec399833d1cb101e603c8093012f1114ab440938fda011c20a81bb00f21814ca289071b6a004c2ca80990cd600543e296cb128e611c2d088e125c266e42988085812e07f465980ce80f31fb405e406380c60e92038cc471866) (q (ReplayFast.packedGroup 6 0x4714180907283533e347cf82fb1f2106660cc8a43035206ac184821083570de48fb41a9860629c20ccca7314dd06567c787b11e7d0616181830924160e048fb417582ea0b0c1c08305210905d68528305211d05c6009817100cd05b625382ba826f46bc1be91c0814f004c053874c82370cb4c1397828233114429c4117a3aa41f208ac3fd2b4246a2021c043323904460888065137d044650f84450886004c033825704a62a7c355869d0026019c54e8748821b0fbc033410b8d2a57e2077c02304ae556a064c48902165cea05fc5a5189902c600980a7953a019a00bc255002e0a2200dc01b010e00340f04097813a277400bc23900260d3c697809d001a025ca16976f0a0d003601180170019025e16b990f05a1020e22180778026019c222861e80eb11043514073a34646a41c190e280d70c74a114069899e232c2874067b28e31140328d9d00560fd2031c7c503765ce40348423084e01ac031973f0b8d018e035806910461f140dd80672ef26694031882710525d0406280cb012e4d1403985950c0a5b2c0338659334a018c03580cb00d2208c0629741012e0934251866b0f8a06ec2528427104e20a403a82472ad245fc8bd8357035101d62ca86052d96019c32c99a500c601ac065806910460314ba08097049a128c3e281bb2ef25c2433584a50162108c246882902d201d4607834b07e501d608f8659072e020a035c0691046109c21187c50376019cbbc85af091a1814cd28063104e1f6c41480750cb21654b65866b19b65e9c03592db01625d0426880c909ae025c358824d0f2a1294b8484a3072e5404123811f02d201dc041c08306962adc16a408381fa07240d7835105ea029c04180ef10a2214c05f8899233a28148f5407780ee02342a481058caa32ba046ceeb00ca32a203bc5530222157c0328ca480e711c42a9855f1c2501ae0318659037618140cb85b12e12079a034c7c50cd6019cc2681bb2ef2669403187db00ea19642ca924306721f1403381bb2ef21f6c92180630cb219ac3b2844d2031019e30299a5104e1f6c41480750cb21654b65866b0376019c24498d500ee01a4411852b0a6218ec80c807302fe01aa039c66b0b2a1f6c32c863b032e5cfcba092ab2f92093434c936d0cb2200c28a406980ce06eccd285950c0a5b2c03a882900c6209c2448077011a1f6c32c866b0b8e065c014844f2e82135431d80cb012e09342238659334a018c03381bb0b2a1814b65807510521f14413848900ee02342e3819700525d0433587db09aa18ec0658097049a114c0f6844f0a86060c41283ff31aa375c23d83f3020a1a643ca936d072e15cc12385252a020cd418f8073054a01a4cff810d0df64614857905f226e451c3718528821b3b9464786151a2501a6032843311a623549ec933d00d2224c2df867909363282082c82900ea165430296cb00ce1224c6a99a500c606ec3e2882700ee02342e3819700525d0433587db0cb2135431d80cb012e0fcc255824d089e1ac4be484690db2162c199834b181d025e3d487a70ffe665c358408d80ea165430296cb091263543ed80630cb2669429b852d0a66178cb2d80c532ba16cc133943d0f4e1ffcc6686b105d61caa03bca1d084e21e44a740678b2a18143e2866b03762384514806680d74aac2d940678f8a1814335859500c619640339847084650c41f083a880cf165430296cb00c6122c00b866b0f8a1284cd287db0cb207fc66d97a72862019c26c8d9b0b2a1814b6580630916005c33587db0f8a12840ff8cdb2f4e1964a18806709b220941ff806b252e209c41487a70b6609340c184f109f2540412383f302d20cd41a5807730b624e4084407780ca10cc46a933d00ee263c62d407780ca120a034cc2b131e0642033c66b0fb618142ca86591196200425540558f8a06ec03180750cd618146da842300a9018e03185950c0a06eca07968900ce06ec03180970026211420a818706a5019e03180970f8e1a840dd80670026211403497c9074a0a1c1a94069908a004cc1c835280cf165430281bb00ee018e031806700d20d5c04b406380ce01a404b87c70d4201d40dd8605020a10ec046950100c6542a082c02b105a196403381af00d218142ca81bb0f8e01d41d386f10dd65dac7948d46811b10eccdd950a80cf025c3e386a103760a1c0c383a500ce10eccdd938a80cf01a404b81bb020a1a840c387c7050e0e940108067011a01d42e297c931aa20da082c287004228a441b40678c0a610ca8097c900ce108412340efa17242dc14090c280d306ec3028069050e03bc6564069812e18142ca8069100216cc0cb98e303761a84be481048213335c9bf8c52820b1f1c607968d11b901a61f68445086a01a2080c4d10da903be3e386a1074e0e941ec97c881bb33040328c1881a70c64aa640a99cca17ba04bc1bb0c0a19642ca80970de20a1c37581af1f7e02a4c748d3e8153004c54e8d36812f1f1c0dd83a70d420e941ec97c90b8d01e6012847080ef5a24a0740758332171a02ac9070fce1f842ca974507ba17a41d38cdb00de00a426a84d71b2a122a023c2872f6d00ae0238a9d00aa004c023882900563114665994b1b550156023805500262a74622406983764e2c302819715521192023c02b008e0432015c07700ea04044148079005619bc03480cd031202dc4228d2f1946) (ReplayFast.packedGroup 6 0x37c9be40fb8336067c028954881c3200c03840db904a149cb8c40d992723b942a78ef2815f02bc1c28cdc816703641c280b281b3434c1bc90ca817b09140578897070a057a057c0db21bd01c601f825c80d301a45168fa280d30de41c38fca807f0084009806707a2110c01f806913b64d0c95a871f00e202f406c832d015e00acc23814c81b302f4038801300d24d0c38f83d1256a276c01f84450886005c01080d9308e20ba06cc01300ce02bca0f9783023606fc00880cd06e62a3c29f8116817b004c03493430e3e0f4401f801701b2507c19681bf01790366222801301b102de010983280d301a401f8439088a110c00983d1002e019c010872d07f657ac417801501c2507cbc186d3065a046c0df80110e921c6438e984706e60fa431485110a8602dcc1983b4816f033405b95450f3e6072070c01300d200fc22280d9876e019a057c11502320e241c3923101f60384871406980d20c6a055c379070e4252034c021105e004c38f87490da2517c18b803f08721114221958507a2005c1ef8069308e02ac872810732925d94b5281651cca051457e40ab802e004c38f87490872008441780692a0a17540578a61255101a61ef83e700261c7c3a486d128be273418b803f0872111422183d1002e51dc03497ad06be177c169810701b2195c9a281f5132e28cc27980ab02d639940c64107837e043a034c069088a273421c801307be0f9c38f87490da20c5c2218017015e036408793fd0c8a0d7c94a9393266a4a449cb800f0a02041ca5f410f8042177c169839f02810366009810e80d310e400983df062e110c010859511c60d7c2ef82d3028100fe46c958d002e142c28284450886004c034945f26861d2435980d9002e136c01f9151223e454c0c4910524120e140e04189870e07048aa403f802e136c00980670312073417b914505ee0aa401f90f721f60e1c0e0403f807e0e140e0826504fe47ba0e6d1270ef644a20c4c189237a1dec8dd418985ee47943bd91e281b3008406c8015105d0366011801307f60174024958d002e14342228443022207b40c4406980260f44af580230e36005c286844500260f44221958d00d20fec38c811103da0364024805d031358ec27d800d06cd036621c84452b1a142c010872d037e03340c084fb07c243940c481cd0136009ca8294eb01b22f220e6c439088a0084637802b18c239ec1c7914c83033eeca008f5c80d3004c1fd958d002e142c22284430026019c0e681ed00d21654000805d019a0bdc0c0406980461c6c00b850d0a161414009811100d2030c1f081fb03e6012409a963a83e7563400b850d2f1a439405ec021017a37620f6c0131ede019a0e8c09b004d073600983d12bd50706362803f05621244ae1998a837f195caf585b6822f2a542a540fba4620dcc87d8011070e5e0c87040f9870e0de48ef40e185f240fa049c1fd05f60c041514017888607cc07d844501c2004c020941f0042019c0e680f90a0e48d4c8786990126045c1288237005606fc9188439002e002c0e081d1014657320e8c1a70b160a641839097071e424208bc0fb0026019c222804101f2074402783ed2e8e002a049c01301f61114033800b01f201040e489f10026024a07cc0b103da03340e6844303e603ec22280e100260104a0f80a70042019c1fd8251005606fc1d7823703c2028c69780f9034e162c08b83df07b608ea0f6c1f301f603840098041283e00840338a9703fe07b412841ff952e16d43028236822f07fc54481170b3e2a2a0ffc2fb06020a120e6c013088a0104137800f04e21a5c07d81cd00cd07ce020801303e60bb4222801300ce002c07d41f783ee07f41bd846321e507f6548907883ef2a1c17d830106f642120f9c023088a010400995972b2a003cb2081110022206c07d80e10042019c1f68251046e07b601583af037d07465308ab713e106be0e8837b035d06660cc838906f6484a0ebc1d106fa482c85282f923e107468fb909305f247720e0c0132606290207dc01300ce2a741fd8443088a038402080a701f624ccacb84c121b60f7c1bd916281f7004c0338a9d07f6110c22280e1014e462c1c4837d21b6458c00b83df0981005e0208013309603e407d8d0f26a21af42c38016835f2a1c87c4199a2320df488340e18026019c54e8db90082029c07095972b2a011422281e103ad0386053801300ce2a746dc81af088a455c0538041033211140e081d101c207cc16681ec83e711140098067153a5faa0f6c01300ce2a746dc8041014e227cc8792c90d7a075ebce8ba683a311140098067153a36e485082cd321e5e740f081d681c3004c033833d1652038456c41c18dea004c03380a7088a2a746dc99fe8333029c0098067153a36e402089332a7e1b3422299fe8083029c04180a7033207440098067088a0704068801300ce2a746dc935103ae5e740208a9e83af00845e48b6b17862f2c2af848f052907460cc801300ce2a746dc80a7035f0cd412541998332110c053801300ce06bc07c82390383070454f41cb804e30aa0e0ca43008207820dfc7350e663a9a0ccc443014e004c03384450c3e004c03380a702e2110c0df819907be11149a880b3219506fe05381b5888611140098a9f00cd06661ef819883630e24b1a41af814e020a03ac01300ea019a0d6c1ab234101d603a88f88357))) (q (ReplayFast.packedGroup 6 0x1c4c8db86bb0026216c43192c7109a0b8c03f873880bf047c0978125201a448485a82cf00be1e22074d0e509b6139407440f3a2420a6480640e989c646b49298136806f1f2c8d8403183fe0aec00181b3236643943bc876f0eee46d48d880130e4a060c01092e9235610c47038c53004a0422001c38706f201ac0d9877f0d7e000c05580370062477c0ff82bb05521de43b787772cee483c90a8243113a226422e8861116a42fc91b806525e500c605581b30efe004c1bc83870042439416d81ed01d2408c0798147006103ce85f80f302c2483c24b876d052e4854b4991ca81e7004c14c916480631d1c01840e983661dfc1578030800701ac0d9877f06f20e1c00190e500260fdc10282bb1572082c01081110ef21dbc41a920f242a1f944e4882305c20fa4074815902f2046a001c38706f201ac0d9877f040a0aec0018ab900d21de490787f9100a030c07b815922c9000e03581b30efe082c07c8713040a0aec15486bf0026136c07983f70fda000c50440f380420e1c1bc801301e60b84105810d139220d2170c24722c901ae1bc838700d20b8455c82eb05760c1417b921323be01ac4e684f707ce13ea175c379070e0bac220916485d70e1c1bc90e505c201a42cb846d0fc20ba43bf82ff23be20141f28a430a3e18ec27a92150eda483a145c65905150b861bc838701560b8418491f905d2484a159c2b3070e0de47e642b39f4a0df47ca40ab81560aca174c8030366165c22082e9070e0de48b242e988820ba41be912085d3110489742e1860602aa001c935126e4b1c950922f00060b82173c021002620e20f7c1ef0c86554c01542e582ba05440f642df9ece0de47b9418b83162eb216ccf7106f63d4a161c1b918a50afe0e18662856741ac1be907285330764124427180260fda121c379070e4842037c06f2bc104ae09581251fc504a609482be826740ec09986e680e701cc12190fd07024412121c37f1acd081e3c096c721bd06ce00984ec82cf09cc03440e78072004c953859f11ca218c073806502ce3bda082c10521ce0e248e04105870a0e1c88a408d836602342a481048367157c2a98ee681b300841b580d8820b0084082408d804202320b9cf651ea60dfc7b84171849e1a5c06940bf840a002c1878697049e02fa07fc3b119f902fe102802b001602cc1ef827081370e2416f4077b1c20e92015c0211bb20b0c6e78c4d05b233440f78643013600ac0d98013153a05c405f801b17966204b39892301fe22040b9956d040e2f0c0c180d100ed02fe00b8013017e0b6466882b30cd61f9404d8243153a00fc32b80130042020c40480ad0c065712121c1ef0c86034414c82070bd6185a0b8c3bb005501de00984450886059401f8077008a090a015c02b1b9502fe0b880be85b3009462642c3885e02fa15fc2b72076048484442b99d8a019464441f383e607e40a041eb83d60a02159c021016220ba158c021105e0ab605883d485572a249058301211d025e34f84cf012d06360128e0682d705acb58816882bf0bd40c6406782be019a153c2f52c7d02b617a80ac8027004c03342a585ea141a076c2f501d90a8617a8ab6853b0bd4a45429985ea168209ac13500cd0a5617a990a851b0bd4a2e428b85ea343a144c2f506510a1e17a990e850b0bd4499428185ea138213fc2f5113d09f6476806684ef0bd4536427185ea5af2137c2f506ed09ae17a8e7684d309f4033426785ea5d72132c2f53095098e17a994884c30bd4172425585ea66f2128c2f52c81093e17a953e84970bd4aa0424385ea26a211fc2f52b2908f617a978284770bd4b59423985ea4a5211bc2f52a0d08d617a962684670bd4b07423185ea565a117c2f526a108ae17a873c84530bd494f422785ea49da112c2f52469085e1978066842b0c8c033421384d2019a108c2f504ed083e18f8066841b0cac033420b8632019a104c32100cd0816192806684070c4c03341ff861a019a0fdc2e900cd07ce17a82f083db0ccc03341e984d6019a0e6c2f507f507061a5806681d303a403341bf8e8a019a079c0f300cd0636a45805d14c2195c06141898d6a20da042c013010a019a07cc0f923320df48d0418585fa02aa0bac37d225d057e00982f500ca35dc1a3802529ad05160c2817481331c9401440238046026200ec02300390506011822a826b008c6c54123804610b2044c0230111046e0118134822f008caea410780465122077c0230bc1037e0119262818f008cb80409780465242036c0232a79010601193768053008c358401b8472010404e94d3069e2774697801300ce02c400d806d0376670c2c38a6100e2005c1fd8cb3082a00a40bc817b0f0e20ba014c023005210b45a9406d80820d3c04b404dac6a0df4b10404181620134020806d105d02de01f861e809b01040e881168083005c221801307f608e4b38866b0082004c03384190fca2ad401f8111003602dc4a38141004616540268657087e0d9c47c863b018e13440838164818f008c06380df01dd045e0208c30822b173c2ee81e88083110c02040f18046054c07886e0821f004c30f8066808310e41498013156a01042ef80b1007e02de00983fb0042019c417810f0056611c09180b70c8a1ebcb1a410f8fca5a82020c0b104720a4c0098ab5008200841fd882f0e1a1f0c30593810afa027c2f28262820f) (q (ReplayFast.packedGroup 6 0x80c0458001036600ec01080130102123431986310c5e16642cd85db0bba01f405082750d2a02440478c9f019e028c10e83e906e6492c03b40a3804206cc073408b8c6618bc2cd808b0292033c64f409180260242050c01301460284048c24901cd001e2e785d9097e02040918091091a00840a3801304060004003807d0257043441c407d8366004c01585990b360fdc1ba87ed025604bc098871300f9051e2ed85dd04fe49bc00b846d00ee14d20a1cf6307123f7209fc30702673d741c48fc282633cec7a783831e8904be7b18fdd07063f22095cfd31ebe0e0c7e241298bb2173c09484bf04aa083a094c2c9046a17642e782cd09720584009835681cf3cf47bf8f7709ca039a091c5d90b9e048c0ce84be824702442ec85cf059a12e40aa99f50419024612985950b3617642e781290afa15ec095812f0096563414282a7049e1b3425f8091046a028c64f81a10182000409880cd0492048a098c47905f60602097c12b025215ec129862f0b32176431185cf0a2e08f41198045097e01b439d803f1071039e2ca8f3d1eee3e1c7a980b501cd04ae3178623041a145c0df8013025215ec41c41298c5e176431185cf0a1e144425d84b90476085a092c0cd17e601945bb40f38b2a09b4029804f024a033412c80f2824b013c08a8124824f109415841258b2a3d4c015836b112d048e092958d024504967b2802b00ba11b42cb81731ea60f7c1c5800b1f0e201c7bf4123862a002c7bf4121af6e12ec2f2839482373e54002411985be01ac0ba8004822f02c401f81b4821300840a640f780165e72079cf771ea6167c7c34095a64e198408b4089812a022411140978d2e025a074c0e918a501660f18058803b08b400e40c9827e230202fc25700bd021e04380c881d723e40f640e189ce00aa04cc1110235015e0708057013204ac7f440e980ca102462f40e1825204ca04cc099056e015a055cfc906f63d8a01ec0ab050a08fc11888012f1e5ea401e800f005618f40d740ab8156038436b872d046200ac14281f701625e3a070c801047e003cbd4863c815720042cb40a78b9e193204cc2b7026101fe40399f90cae1eba033c1f908d9017e3728098807b201cbd4826e80730efc011c3b1004500de14582888063057ccfa40239d22009463b400d848e44ba001c46d000a0df400180210046003498d8534801b165c0108003000a0df400682490062058c401963280630084124859721ca067c3f08003000a0df401181f919b619644f8800d00d200c44018d6b0356052c8d0823907b6576c3854031a1ca133c401837d022235ac0d585130296468402883db03e5008e122912e801b000c872806902222ae42cb822f08da28cc0cf971f0fc24d140af941d004613d406c8136800b000c8728031000a003401b803d02a2448201bc067006e003400280310006008487280690232350401c83db2242098c3448a008073273401c83aa806f000c002803721c900e611487fc806f0764890400d800600e40018005001a0574890400d800a000c872912100420a62002c003000a00e401b80050006003409b900d006243942cb846d0fc2017c32d82e902be5894125851480bf0084cfa80ab025e13f4573855f15c500de00282e9000a000c890815700be005c01885972c4a201401b405f800a000c01c8005000600c42cb865b006e0ba4b128157224100de018846d0b2e1f84034807e800b000c0068137201a00c48db90e500d20aec01b805f15720014b108a4300ce165c236865b0fc201fe1ed807187ca07aa033c003088a4482002c00500ce08ba002c2b509b6142c8d686c10066124c22c88e510b2001485a826b2241017e08c8d4104c605a201bc03121ca00dc01ec29d33ea29844f880c1268a07d42379620806f00c400180e11a810036001900d006e42d403490e500620034055812100be01c401e82e92366110c27e873515c500f601e82bb1a821c7c053874b2f9a099a038c05f006201c422187aa80e301a48728031001a000c08c8d41139a13cc3fe807080bf01a48728031001a00dc001805f1a82059422280311006165a02fc163224100f6b1282e90a710036088803d02b60564006805f148608bcb10806780360b7202fc15b01d6140c27a8505024658840bc82270c7500f614e99f514c227c427f81f4806f00c401b8ab9028608da01bc03d057600c401b8263094d00f60188003029e00e43d54037806e053c01e8ab9046d00f617496248073110489040378232588455c8505051900c600191b7004243940d991b30d7600c4055820504160aec07c87790ede1ddc09b91b5236200f48d68037201a00cc01c88b711664abc9638a07216a050cadc852f09b615fa01cc777236200f48d6900d00660ad43b791b5002644840ac8249039200e452a90b5140e049cb5b403980260b4419f8067187100de0098269024900c600191b7006e06cc068803103da03e400191b3236e008487280e900be03cc8da807f007103ce05a87130d76004cb4288b1109a09e439c4039816a004c07b91ad0072039408f8109216a0484079412585324482084c52f338e158207bc6cb095e21dc0e082cf0b124034297802d216a0484072405f800606cc8d980e9006203e405a80d103da439409b805f00fe03940168039201a46b416786cb053d01fe00181b3236603a401880f9016a) (ReplayFast.packedGroup 6 0x4c01e8082814f02242218013009200ac0538287049e03d60cc80b9060e033a05cc0b90a95029e08c802a811302c401f404980561b3436386c9009202240538013016210e402b811707be43940b697ad14862ae4060855b01ea006c0cf410b848a04c206ec36b3206325a053c0dd0e821b2c36486cd005602bc05380f780ca03dc081c0a30141029e044812503761b3401586c901ba43943a08699004206e45148427002a490c095967b043220e4163810b100a029ca0e8102824b03743a080650d921b340158021024704a401297fa81bb1d0404480490d921b1c36686990056008406e8125048a048c098c0e7225e0de415980048247048cbe44125838606e4a5487c5024903763a080650112012436386cd0d3200ac01088371072018c28d864927520f0493489230146037409894a881bb346c06e86710e0a0642098d7c908b60f7c075412b884204ea094c02b004209140574125af924bd465980ea82470f7c97a80ea817b00841e589310a35022636486cd0d3200ac0449231017a04660098445023102f6024802b0d9a1b2434c808924621b2c01096891072201409180bd01ce00141bc81218072003205ec695017904164f882f2817b14d404e824d05a2027e636829081131b3401586c921ca1a641b883df0d2e044408b808900da0112044c6cd0d921a6401590e506e20dcc1ef8125013e045c36580f7009205f400c811100421c34a1980bd014a022413d40f7804216dc54b8657002e20e204fc0490d9a1b1c01586c921ca0f7c075802104ee004c09540498d961b2436386cd0d321a5c0158021088603dc04f8839024204a43828049328243941b8810d0f5600ac010816302ae041428983bf0d0d0126402824d0042110c41b802b2462298409881c108da18f43c380f908ce0124b12818506fa06b2098ca61004204c4ae2829d040904c6221802b0042162c0d380230056008412389a2825304842218123808a00aa090c6c901ee1b2c2218021107220141268837013e1a54a8d8015248606ec1d382c532865a443868c6d24dd027e22180210252027c2118836813f110c236802101ee04a409181bb2a3604fc34c809f059e0b140e083a5048e5f240f0409f83761b2c34c870d06ae027c9c08f7502c631b4be496990241048e2218122825304a421484430056008e011808b877e022a094c1310886008409441318d321b3436481250306110c09840f182ae03c2098c3ff026104fe1ff80f708861b2c36480210c0a16d4aa48183106a0fdc212813180420dac7038c530c2a335a094c425106d0496015868b06e24392091c427106d03de07b84431316110c0108837148e14d208dc9f10c790456010812a81ef0084221802b0d921b3412280af13e2067c36586c701ee04542cb846d001655241ed82390baa062208ac021088600ac36486cd048a02bc519819f2c0e110c36586c90d32008441c85352a920434be497b681ef462c1c3912a80ef04444848077005217743b440f3a5720f64b8c40e7870e0df408d40cf95260e241bd91f881970aac1c48a8721e502b632b80ac817f075c15182fb151a07f205cc38906f64252048c03d0056024405c8a8705f60e2485240b9807a02440158a890712410a048c02b05f20c1c04840abb08e1d4c01580210b2e091403180a10146325c64a923f0f46249c498894103064f741e08c8f307230e2051c4870055028601580211a3630840d281d4812347c41c490f9050e5d248f6408f81964a0a045d9250055008e015802100ca008a038c3db07be01c202bc1cd04e1014e1c4901e808b0efc1d683b11ac100ee02b85ee8013165401d80cd000e002402282c902a6663c2f940458012012c022815700420a0c1244045801213b42ca8007258a18bc2ec86230b9e014c287868501160114b25842b1ef1022e02e800880a7045400485950b36056ca4e80458012082402584ed007604542ca8125096603da004c4ed0076165400392c50c5e188c28b8e15008a002402986830b2a620c7bd40538596001c386400989da00ec2ca862f0c46001c96285171c2a176402285830b9e176c2ee862b0b1600242a0849d02c60454965820f107a0af41d38534808b02e47a38f4d09be3d2201dc04509d200ec3698215042203cc22084ec808b16542cd98ff0116014c2ca8007258a16642cd85db0bba083c02299b3131a0dcc00083a706020af47a38f3b04a2167c7a7408b80a6165400392c50b32166c2ed85dd010211e4955837300ee0af4ab1405380a63f24015820f01560df41188fdc80a7014c04582bd06160004015820f04ca558c1808130811716542cd98ff336a18bc3118595000e4b140298517041e029c2ed85dd074a00ac12a808b075e02440478f4481230dec1c88f58811f165400392c51f8a3cb47e384e5092a2fea045c595000e4b14045808f031e0dec22a8fc4811f165400392c51ebe3d8479184e5092a3a5a045c595000e4b147a38f3b031e1152029c05d0412012c2ca8007258a011411f8478808b0084cda80bf014e110412f403b84660852003c00700a61654a6a862f0b32166c2ee8623004200ac4048013041a06cc2d58515096200ec0868375034649bc12482d88077001c40482e6800f048c0948081000e011401d823f047a00ac03ec143027e3cec1c48f4e8077094c0918007008a17642e782cd0972)))) (q (q (ReplayFast.packedGroup 6 0xa3c51486e92f9227b4094401f811e07b2008c089004220dc00887f9100a200c002800701120124088802b0cd61f1400f810d07be611c48486e500ee00a41628769010e034a00fc02b004211b401a81c1003e00541df812303824bd4be489f12f4a07b200fc7c50cd602740dd82d10dd60e5c38380b9307202a43b48e1e802300140448049131606ec03d84130e1a101cc2397c91ee9001605d87f90056001c40080690566201400f8803000a03ac06182bb0082043407c90e5011201240888021106e4ae400882930066010c02f806d33921c44035922d0192047c25b81592e7e18ec269836b00560234b3e8137070e4312035c111268a025c0bc960c80bf5fbc38381dd0dd60b42019c0490112001c05d8801100a1fe4020810d003e200c00280eb002200ac03482b301862ae48728111016a041c01987070dd60b4446d813d05ca0252019c0bb0ff200ac0038801100a007c401800501d6022405a8021106e52a48728a33033e0124020810d002202a4aa484b52859004601582b321ca00cc00880430169001605d8041021a00ac003880100d220140448049004220dc02f80050e121c3402286e913d900160248089000e02ec40088050082043402f802b056600141bc80e700420b140e081250241017e01582b321ca008405a80110382092409840118e1a00cc054801080671c2438680a90065010601580bb1002001c00f87f9100a200c044802108da013441b89c9016a20f41628125016a00ac87281830566039c002806b000646541c886050179007e01580070176200415980690ff22014044801f00e211b200fc089004220dc01580bb1002001c0ff82bb021a0acc03490e50ff2201404480490222007c2ea80410e5207ec31d81792e7e0884063812d0689007e95c805f03fe00ac159806921ca209400f97d30efa1ca40fd80a90c7605e4b9f821f04366724110401fa57200ac159806921ca044401486e90dd6031424f82d10e1a182c00f958e818b00ac08290e48177022412e40b58056008408540a98c16180c0cf402f82fa00bc33181bb01f501be03785e8810f0174075405b8056008412480ae808704440158ab901dd00ee0158021048e3e241c38f66806b059c015403380561a84ac797c900d100be01590e50cc60afc0dd8128803f074c0984011837a06dc110400d821a1fe4402802b0d160f641ed8003805603e415980690222008400180e700d658d40d5800d01e200da007d76d090215dc08880430336021c64f4007800e00d4007808932ee0044203811506e900561df83c316dd001e03d801f1046207c0078213058200d410681b3059a0224010883901762004402810d000e00541d3933b01c9005608885d70bca198c06f81bb0976579408094d4800f0124088801f0dca00d4335800f0112008441c810d100a113401480bb000e208c40f80150426083c10682cd01aa05f433182bf01be06ec0e2824501b618ec06281350151007e00a866b001e084c01a80890092008408a805704e6201405c8723003e00cc06a84a90d425f241ba802f02fe61f423a40338732198a017c089001e00d408a805710020b041b88a2901ee1d02016cc8f192a630c648401f8112003c01a811500ae008400a8805100209cc33582c10526083c10681b304060b340248111005604ec1c68a29007604fcbe483750032007c0bf8113023a18ec08f816f07421334122802900da4b340e486dd01ee00b406e80fc805b00b401780332d16016c3794033a0ea0e24820402f805e00cc824402d805a02d4b45805b0e2e229a05ad0ed0712471a016c02d016a038c42f885b114a4b1cb45968521de0e248e8413f806a0054044800f022a02e402482cd0406083410782c100ae2004010872302760e6451482730cd6084c350836d0e0e129409f898100c6068a09fc293004260e412280f702de0d147fe913d226641541a091588277005408a80b91b020dc433186a10e0e039693785348173209492187fa807705ac01d4035806a013ccbb82c1011202e44c081770042039429a412d80ca00840c640b9806a013ccbb82c1030602240108125017204ae045802a824b06ec072d51b074902e601580210172032e1d883ca817301940158025014f17dc74a80fe80f702241ea403586d600ac0448021006a01eca54803880f702241618034808f00ac0f880471a3248fc93093b8808f00acb6d892a806b00ac1d8808918a6029c044800f00f6015c4008035100a00ac0f8884901ee586497f851b320e16cc9a38627008e2f42053c021011201ec02b8801100a00ac64b839d01ee028c1d892ff320e4d1c1e580470c4d01ee0078089022900d610681b3040600ac05c8199151e02d417188ad115e4b1c42a8861006a00ac0d9819904062a3c389820d017202d410782cd019e01ec1be8ff1056a00b409680a680f71704016812d01ca136c27184e50b9a142488640358056080c547820d017202d40d98199041e0b347f28035019e0e241bd9023241a0ad409681cf25fe01ec160805b2395029e071806525a1003e0448049005609542cb82870422093c01e8803001e02444f080f4812300f4048802a8113012401580130162110c02b8089014e0f7c08c8287049e00f4048c09101950466058805707be045a069c1b106a9029e04484430026029c95a803d0d4e046406981168233) (q (ReplayFast.packedGroup 6 0x1cab74015804a0052001c00306d600cc01a80d1016200dc01c80230002043405880071436009a004c183032616cc0044039816200ac010996f0b92060c10088811246245c065403781a202c4015802103720094cb78ef700c600e201ac0b10e8100ce1b5800301a2000408680b1002200cc0128643000e27fa019c02b00425fea016cbdf27a22e0a014c02b03720076424801c801f2fe476388491931000e1b58003100600040f680b1100200140158021001e00441568029005a018c28d80a30f46346cbfb9901295100b60158021019500a60158025014e0094011c0630205003e0088001021a02c4010800f05722f7c012801d83de342200ac021016211c2007c003001a0084058802b1092381a006c0b10042003c5c1956b17e9000e058802b000600340c580118162314a006c0b100ca0042001c8030002000c0f64009804232547618ef70372011a001c801030616cc015800d00060dac00080b1100216cc0dd8021106e200c4028111000a00ac00483c1187207a4c1c92c5191e00b437d851704fa625c2678d89002a5c640c38028801b060c058802b0b92064c045400981ae00aa001c1930a3500060068003001202c440187f9100a2004000801d2c6a03ac01580d3009a00ec01983870352098200ec00d0006200c400802b0046007401a802b130205ec017403585426404017c02f03ad007601182a50d2a20044028809016211b4027801d006a099400288030012000c00680010ff2008414e822b006609ac0ac81512726143c1f48041097a18b412282d70542076c1cd809e804720240028801100a200c05880090006003400087f900422a5c04882a700960a4c1358041048e091401b811f02a20724b54829509b60114011833b0085011600480b10042091c0a88159100220144018003001a00043fc802b05f6016c01d9393000a12f400680030162200407b80d900be478ca3391e88083012c23681110cda019c0618127028100de14980051002201440180b10012000c00680010ff200ac0108247048a047c0a881c92d520a5426d803700821adc0298fee808348041c490fe806f44041c491fe8003000401b825b00c202042cc85cf08da00ac01082a7009609ac02082fb025e0f64b8880a5048e32b41224041810204cc0154037800200ac075963500ba0d541c58f9d05f63e3a006c0030162200c400802b001a11b41ef803700ba02040a28194806f02c400687f9100a2004024805508d90036006802b1002200c00192df01ea05c4006c0030162200c3fc8805100200ac23683df00e600dc1828d571a9a01c2001c009016211b40018041029608b42108534800701a440088050ff2200c058846d0042002412381570006165412280ed0b66060c302800d005601141df806300aa0ef407481092ad6335a02ac02b07be0acc0384003801202c4010824702ba091423688030ff22014400800500d2165407685b3032e181416a81d32d1220dc038805500065cac0374069801202c40108335106e0dac236802b014202ac051808a808700ac05080a301ad010605887aa805f024c05f837d060e0aaa004c0b108da00bc02088031002010c03080091ec901860158195010201f2024c2250091010e02180b10ff22014b44807080bf0dac647402f816211b440287f9005e0104005805f1eca3d9c038405f805e05c4005405b819e0bec5474049803a18f2021c00b005d010601782ff0162200c2368043005e0bfc4018aa1008202c423687f9100a200412d802b040e01740388f8907023dca021c3df15410106058846d005e0c2412d88031002038201dc3e108d900de01b803b24260dfc88c403b87160e048834037a38a43a41c191b2804748ac0119220806b5c7c1268466805f00bc05888030ff22014400802b23163e047bf912b07160e0486d9163006a1a8c061845b006608ac23685a91c2100d605883df08d900ce22d824d25e900be40188051002462c404802b07120df486d9163009e05ec22b40238d6e40d200ec9f10542298200cc09b2315005600c8015004220e440080190b6620dc031802b06d604ac07f818307fe00ac01086150195006601583bf0032040c6294019804220dc015842700450056088801c80230054015400f96de00945fa4007800e07c4208400780c23082002c005000e1e3c95a40078112008441c800500225c44017801924624cec1ef810d0d4205ec3fc8803000e02240248021106e5a2438380a9001e03ac22d8e11006d003e054840701e60b140074019805e004400380890056008400c8837006604a42d9808b077e040a019d9b70a69006601780050022001c044804908da0dbc1b880190d421c2438381c128c900be00280112e22001c0448049005e4cec1b886630d421e44383805b0086017a017c089000e00ec3fc880300660012008c7f9100600140038089002200ec0178033821a0f7c3d5802b01a600c4075402f8112001c008803b100a00140108035006601a441b80432a3600bca0285e9095a01040bd81e700b50106010837500825c64ce48427048d01a602495fd00d1007e061801e807719b401d4069800e0044002802b2f9202bc04480490042091c38386e5143a20da02fd26f03ca12b4b4a81de8083010402d40438152182c02d404181520882019c007006a02240028049004220dc384870d080e) (ReplayFast.packedGroup 4 0x5a00fd5c9001e260200cc00105360064005800300260cb4221803d000e0004015866b0fca00c400d801500061114009802b0e66003200cc00b0006004c132804f065a110c01e8809088a000400280210032007c00d81f500b204e4bd08733241648ac19e8404803f000c0098443007a002c196802b005e089408d401d80560084066805903a217b497887d3185d006600b8002802b0f0c5c34011985e15145c4400fae1a015a005c003000200fc00184450886004c015800b023202ca005c02b007a003c96f800b0031003e00790df06f64592007c37d0712434a004c009001a0c1c82b837d20c900368b1837d231500266c2915a800f000402b400384ba000601a8021016201e41b5801100020434058802b048200740588001000e000c1078801001a060c0944007816200ac0108011106e001c1ce83b10146018c1e5400781620044000810d100200242d981832ad6008a001c035002a0194000810d016200ac0038003004e00a4016800e800702c40008003000e080c40081290002000c10188050cd6200c3fc80b10012165400f810d2e7e5e9c66d40078002043405888010056008400380090b66018c0c180232ad6032a011c0650042346caf78d0880130194081400780ca000408680b1100200ac00480270c86000408680650162))) (q (ReplayFast.packedGroup 3 0x5724007931903364bb40cf85dd00a219b40098017007e164c32b807100e9004600c8003000e002c22284430002001408b801d0022008401f83e507ce067c00b81c70cd616541ef802b010626ec4d18525002a4ff4169977e802b4094292855327fa0b4c66140118006001c01084450396007400c811707be0004015801502621e5c9d08010803b000c000800b0306001c00f8021088611140e5801d0b2a006c00c811707ce0f7c009802b02620b7c042807f2f520a0200fc0030036001c00c811707ce002c2228443002600043358031016d0066001800b0872111422180130002202401e801f003205ecc80898103ea) (q (ReplayFast.packedGroup 2 0xe7c5c6400d807e043a004c00b0006110c0098001007e1114004804f0306000c2218013007a2024000803f002e003c21c844500220a7404c801b02f6067c05685eb2f5a03440158021001a1ccc3c98e550786304a008c9f103ea2982004c03d0056130496f8008801f000c21c84450002002c00380190022) (ReplayFast.packedGroup 1 0xc00481190016000c0048117000200fc00b8439088a110c0098005000e0034060829d00360f941f3819f038e00ac29293fd05a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39108 : (runProg 6 (evenMask 217) (s39108,get4 s39108 0) p39108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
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
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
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
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h87 h90 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39108 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u94 Z3197 94) 128),(R Z6773 u16 16),(R u1 Z3 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4319 u90 90),Z7671,(R (R Z692 u16 16) u30 30)⟩,⟨Z1573,Z5028,Z1573,Z1573⟩,⟨(R u107 Z2269 107),(R (R Z5543 u23 23) u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z165,Z3452,Z6968,Z165⟩,⟨(R Z959 u23 23),Z4560,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1815 107),(R Z5138 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u128 Z2480 128),Z5654,(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z309,Z3684,Z7233,Z309⟩,⟨Z1105,(R (R Z4799 u23 23) u87 87),Z1105,Z1105⟩,⟨Z1983,Z5252,Z1983,Z1983⟩,⟨(R u60 Z2648 60),Z5794,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z455,Z4008,(R Z7386 u16 16),Z455⟩,⟨Z1316,Z4926,Z1316,Z1316⟩,⟨Z2093,Z5388,Z2093,Z2093⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6280 u16 16),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 Z3244 128),Z6833,(R u65 Z29 65)⟩,⟨Z764,(R (R Z4384 u23 23) u87 87),Z7828,Z764⟩,⟨Z1610,(R Z5063 u78 78),Z1610,Z1610⟩,⟨(R u109 Z2313 109),(R (R Z5575 u23 23) u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z186,Z3498,Z7027,Z186⟩,⟨Z996,Z4648,Z996,Z996⟩,⟨Z1863,(R Z5160 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2512 113),Z5679,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z354,Z3758,(R Z7296 u16 16),Z354⟩,⟨Z1133,(R Z4826 u90 90),Z1133,Z1133⟩,⟨Z2020,Z5278,Z2020,Z2020⟩,⟨(R u113 Z2718 113),Z5862,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4076,Z7421,(R Z509 u90 90)⟩,⟨(R Z1408 u92 92),Z4957,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2176,(R (R Z5423 u23 23) u87 87),Z2176,Z2176⟩,⟨(R u60 Z2959 60),Z6338,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,Z6903,(R u65 Z62 65)⟩,⟨(R Z824 u78 78),(R Z4432 u90 90),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u94 Z1665 94),(R Z5086 u78 78),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u45 Z2332 45),(R Z5600 u90 90),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3581,Z7158,(R u65 Z226 65)⟩,⟨Z1019,(R Z4738 u90 90),Z1019,Z1019⟩,⟨Z1888,Z5198,Z1888,Z1888⟩,⟨(R u49 Z2530 49),Z5710,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z382,Z3829,(R Z7324 u16 16),Z382⟩,⟨(R u56 Z1219 56),Z4849,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2048,(R (R Z5331 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2777,Z6050,Z2777,Z2777⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4136 u23 23) u78 78) u87 87),Z7477,(R u107 Z556 107)⟩,⟨(R u60 (R u28 Z1428 28) 60),(R Z4982 u90 90),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u43 Z2216 43),Z5476,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),Z6478,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3378,(R Z6928 u16 16),(R u65 Z116 65)⟩,⟨Z905,Z4480,Z905,Z905⟩,⟨Z1770,(R (R Z5115 u78 78) u90 90),Z1770,Z1770⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5624 u90 90),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z267,Z3637,Z7189,Z267⟩,⟨(R Z1065 u23 23),(R Z4759 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1956,(R (R Z5230 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u49 Z2579 49),Z5753,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z398,Z3877,(R Z7348 u16 16),Z398⟩,⟨Z1276,Z4896,Z1276,Z1276⟩,⟨Z2064,Z5353,Z2064,Z2064⟩,⟨(R Z2834 u120 120),Z6214,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z612 u92 92),Z4206,Z7608,(R Z612 u92 92)⟩,⟨(R u94 Z1498 94),Z5003,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2237 107),(R (R Z5522 u23 23) u87 87),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3141 109),(R Z6715 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u94 Z3203 94),Z6779,(R u1 Z12 1)⟩,⟨(R Z696 u30 30),Z4348,Z7680,(R Z696 u30 30)⟩,⟨Z1582,Z5040,Z1582,Z1582⟩,⟨(R u107 Z2275 107),(R (R Z5549 u23 23) u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z173,Z3458,Z6976,Z173⟩,⟨(R Z983 u87 87),Z4584,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1828 107),(R Z5143 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2491 49),Z5662,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z331,Z3707,Z7246,Z331⟩,⟨Z1114,Z4804,Z1114,Z1114⟩,⟨Z1987,Z5258,Z1987,Z1987⟩,⟨(R (R Z2676 u120 120) u124 124),Z5802,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z470,Z4020,(R Z7392 u16 16),Z470⟩,⟨(R u28 Z1323 28),Z4936,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2100 u120 120),Z5396,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2916,(R Z6288 u16 16),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3294 128),Z6863,(R u65 Z34 65)⟩,⟨Z775,(R (R Z4400 u23 23) u87 87),Z7838,Z775⟩,⟨(R Z1619 u87 87),(R Z5067 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2317 109),(R (R Z5586 u23 23) u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z190,Z3517,(R Z7054 u16 16),Z190⟩,⟨(R u28 Z1000 28),Z4676,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1869,(R Z5167 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2516 113),Z5686,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z360,Z3762,(R Z7302 u16 16),Z360⟩,⟨Z1137,(R Z4830 u90 90),Z1137,Z1137⟩,⟨Z2026,Z5290,Z2026,Z2026⟩,⟨(R u113 Z2726 113),Z5972,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4088,Z7432,(R u43 Z519 43)⟩,⟨Z1412,(R (R Z4967 u23 23) u87 87),Z1412,Z1412⟩,⟨Z2196,(R (R Z5429 u23 23) u87 87),Z2196,Z2196⟩,⟨Z2989,Z6402,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3326,Z6910,(R u65 Z66 65)⟩,⟨(R Z829 u78 78),(R Z4442 u90 90),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5090 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2336 45),(R Z5606 u90 90),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3596,Z7170,(R u65 Z233 65)⟩,⟨Z1027,Z4742,Z1027,Z1027⟩,⟨(R u45 Z1904 45),Z5207,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2550 113),Z5723,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z386,Z3854,(R Z7328 u16 16),Z386⟩,⟨Z1238,Z4860,Z1238,Z1238⟩,⟨(R u56 Z2052 56),(R (R Z5338 u23 23) u87 87),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R Z2782 u120 120),Z6078,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z565,(R Z4144 u78 78),Z7507,Z565⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z4986 u90 90),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u43 Z2223 43),Z5502,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3047 u124 124),Z6518,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,Z6934,(R u65 Z126 65)⟩,⟨Z921,Z4496,Z921,Z921⟩,⟨Z1774,(R (R Z5119 u78 78) u90 90),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5630 u90 90),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z276,Z3653,Z7198,Z276⟩,⟨Z1078,(R Z4766 u78 78),Z1078,Z1078⟩,⟨Z1965,(R Z5236 u90 90),Z1965,Z1965⟩,⟨(R u113 Z2604 113),Z5762,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z402,Z3881,(R Z7371 u16 16),Z402⟩,⟨Z1292,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1292,Z1292⟩,⟨(R u56 Z2068 56),Z5362,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6238 u16 16),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R Z616 u92 92),Z4216,Z7618,(R Z616 u92 92)⟩,⟨Z1518,Z5010,Z1518,Z1518⟩,⟨(R u107 Z2241 107),(R (R Z5527 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3151 109),Z6736,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3234 u64 64),Z6788,(R u65 Z21 65)⟩,⟨(R Z747 u16 16),(R (R (R Z4370 u23 23) u87 87) u90 90),Z7725,(R Z747 u16 16)⟩,⟨Z1591,Z5046,Z1591,Z1591⟩,⟨(R u45 Z2300 45),(R (R Z5554 u23 23) u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z177,Z3464,Z6986,Z177⟩,⟨(R Z988 u87 87),Z4600,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1849,(R Z5149 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2499 49),Z5667,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z344,Z3713,Z7279,Z344⟩,⟨Z1125,(R (R Z4814 u23 23) u87 87),Z1125,Z1125⟩,⟨Z1991,Z5266,Z1991,Z1991⟩,⟨Z2681,Z5818,Z2681,Z2681⟩⟩,⟨⟨Z477,(R Z4052 u78 78),Z7405,Z477⟩,⟨(R u28 Z1362 28),Z4944,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5407,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2934 113),Z6304,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R (R Z3312 u120 120) u124 124) 128),Z6872,(R u1 Z38 1)⟩,⟨Z810,(R (R Z4416 u23 23) u87 87),Z810,Z810⟩,⟨(R u28 Z1630 28),(R (R (R Z5074 u23 23) u78 78) u87 87),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 Z2323 109),(R Z5590 u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z194,Z3525,(R Z7065 u16 16),Z194⟩,⟨(R u28 Z1004 28),Z4692,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1876,(R Z5176 u78 78),Z1876,Z1876⟩,⟨(R u113 Z2521 113),Z5693,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z369,Z3773,(R Z7307 u16 16),Z369⟩,⟨(R u94 Z1141 94),(R Z4836 u90 90),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2034,Z5301,Z2034,Z2034⟩,⟨(R u56 Z2748 56),Z6008,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u43 Z530 43),Z4116,Z7439,(R u43 Z530 43)⟩,⟨(R u60 (R u28 Z1417 28) 60),(R (R Z4972 u23 23) u87 87),(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨Z2203,(R Z5435 u90 90),Z2203,Z2203⟩,⟨(R (R Z2996 u90 90) u124 124),Z6426,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3351,(R Z6918 u16 16),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4452 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5104 u23 23) u78 78) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2356 109),(R Z5610 u90 90),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,Z3615,(R Z7176 u16 16),Z247⟩,⟨(R Z1036 u92 92),Z4750,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u109 Z1925 109),(R (R (R Z5222 u23 23) u87 87) u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2554 113),Z5731,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z390,Z3861,(R Z7336 u16 16),Z390⟩,⟨(R (R Z1249 u87 87) u120 120),Z4869,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2056,(R Z5342 u90 90),Z2056,Z2056⟩,⟨(R Z2786 u120 120),Z6118,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4160 u78 78),Z7564,(R Z587 u16 16)⟩,⟨Z1484,Z4992,Z1484,Z1484⟩,⟨(R u107 Z2227 107),(R (R (R Z5512 u23 23) u87 87) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3105,Z6638,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z139,Z3403,Z6942,Z139⟩,⟨(R Z931 u90 90),Z4524,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1778,(R (R Z5125 u78 78) u90 90),Z1778,Z1778⟩,⟨(R Z2456 u64 64),(R Z5637 u90 90),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z286,Z3668,Z7213,Z286⟩,⟨Z1093,Z4774,Z1093,Z1093⟩,⟨Z1970,(R Z5240 u90 90),Z1970,Z1970⟩,⟨(R u113 Z2616 113),Z5768,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3885,(R Z7375 u16 16),Z406⟩,⟨(R Z1302 u90 90),(R Z4912 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2077,Z5373,Z2077,Z2077⟩,⟨(R u56 Z2846 56),(R Z6250 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4260 u23 23) u87 87),Z7628,(R u45 Z628 45)⟩,⟨(R u94 Z1560 94),Z5014,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z5533 u23 23) u87 87),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6753,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3238 128),Z6812,(R u65 Z25 65)⟩,⟨Z752,(R (R Z4376 u23 23) u87 87),Z7799,Z752⟩,⟨Z1602,(R Z5057 u78 78),Z1602,Z1602⟩,⟨(R u45 Z2309 45),(R (R Z5565 u23 23) u87 87),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z182,Z3489,Z7012,Z182⟩,⟨Z992,Z4624,Z992,Z992⟩,⟨Z1858,(R Z5156 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2508 113),Z5673,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3733,Z7288,(R Z350 u87 87)⟩,⟨(R u94 Z1129 94),(R (R Z4820 u23 23) u87 87),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1995,Z5271,Z1995,Z1995⟩,⟨(R u113 Z2708 113),Z5842,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z500,(R Z4069 u90 90),Z7412,Z500⟩,⟨Z1398,Z4951,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5419 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2947 60),Z6326,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u128 (R (R Z3316 u120 120) u124 124) 128),Z6889,(R u1 Z42 1)⟩,⟨Z820,(R Z4426 u90 90),Z820,Z820⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z5078 u78 78),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u109 Z2327 109),(R Z5596 u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3553,Z7101,(R u1 Z206 1)⟩,⟨Z1008,(R Z4733 u78 78),Z1008,Z1008⟩,⟨Z1884,(R (R Z5194 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u49 Z2526 49),Z5701,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3817,(R Z7316 u16 16),(R Z378 u16 16)⟩,⟨Z1215,Z4840,Z1215,Z1215⟩,⟨Z2043,(R (R (R Z5327 u23 23) u87 87) u90 90),Z2043,Z2043⟩,⟨Z2759,Z6022,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z547 107),(R Z4126 u78 78),Z7464,(R u107 Z547 107)⟩,⟨(R u60 (R u28 Z1422 28) 60),(R (R Z4978 u23 23) u87 87),(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u43 Z2210 43),(R Z5441 u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6442,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3359,(R Z6924 u16 16),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1754,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1754,Z1754⟩,⟨(R u109 Z2361 109),(R Z5616 u90 90),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z258,Z3620,(R Z7183 u16 16),Z258⟩,⟨(R Z1041 u92 92),(R (R Z4755 u78 78) u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1939,(R (R Z5226 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2558 113),Z5741,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z394,Z3873,(R Z7340 u16 16),Z394⟩,⟨(R Z1253 u120 120),Z4876,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2060,(R Z5347 u90 90),Z2060,Z2060⟩,⟨(R u56 Z2793 56),Z6178,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z602,(R Z4184 u78 78),Z7574,Z602⟩,⟨(R u94 Z1493 94),Z4997,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2232 107),(R (R (R Z5516 u23 23) u87 87) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u45 Z3121 45),Z6666,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z160,Z3418,Z6960,Z160⟩,⟨Z936,Z4552,Z936,Z936⟩,⟨Z1782,(R Z5129 u78 78),Z1782,Z1782⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5645 u90 90),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z3677,Z7223,(R Z297 u78 78)⟩,⟨Z1098,Z4782,Z1098,Z1098⟩,⟨Z1976,(R Z5246 u90 90),Z1976,Z1976⟩,⟨(R u60 (R u56 Z2639 56) 60),Z5777,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z3996 u23 23) u87 87),(R Z7381 u16 16),(R u65 Z437 65)⟩,⟨(R u28 Z1309 28),(R Z4919 u78 78),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2084,Z5380,Z2084,Z2084⟩,⟨(R u56 Z2856 56),(R Z6270 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u109 Z660 109),Z4278,Z7641,(R u109 Z660 109)⟩,⟨(R u94 (R Z1569 u78 78) 94),Z5020,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u43 Z2249 43),(R (R Z5537 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 (R u94 Z3188 94) 128),(R Z6765 u16 16),(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u94 Z3199 94) 128),(R Z6774 u16 16),(R u1 Z4 1)⟩,⟨(R Z693 u16 16),(R Z4320 u90 90),Z7673,(R Z693 u16 16)⟩,⟨Z1575,Z5029,Z1575,Z1575⟩,⟨(R u107 Z2270 107),(R (R Z5544 u23 23) u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z166,Z3454,Z6969,Z166⟩,⟨Z960,Z4562,Z960,Z960⟩,⟨(R u107 Z1818 107),(R Z5139 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u128 Z2481 128),Z5655,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R Z323 u23 23),Z3686,Z7234,(R Z323 u23 23)⟩,⟨Z1107,(R Z4800 u90 90),Z1107,Z1107⟩,⟨Z1984,Z5253,Z1984,Z1984⟩,⟨Z2664,Z5796,Z2664,Z2664⟩⟩,⟨⟨Z459,Z4010,(R Z7388 u16 16),Z459⟩,⟨Z1317,Z4927,Z1317,Z1317⟩,⟨(R Z2096 u120 120),Z5389,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6282 u16 16),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 Z3246 128),Z6837,(R u65 Z30 65)⟩,⟨Z772,(R (R Z4388 u23 23) u87 87),Z7833,Z772⟩,⟨Z1611,(R Z5064 u78 78),Z1611,Z1611⟩,⟨(R u109 Z2314 109),(R (R Z5576 u23 23) u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z187,Z3500,Z7031,Z187⟩,⟨(R u28 Z997 28),Z4650,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1864,(R Z5163 u78 78),Z1864,Z1864⟩,⟨(R u113 Z2513 113),Z5680,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z356,Z3759,(R Z7299 u16 16),Z356⟩,⟨Z1134,(R Z4827 u90 90),Z1134,Z1134⟩,⟨Z2021,Z5279,Z2021,Z2021⟩,⟨(R u113 Z2719 113),Z5962,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4080,Z7423,(R (R Z510 u78 78) u90 90)⟩,⟨(R Z1409 u92 92),Z4958,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2177,(R (R Z5424 u23 23) u87 87),Z2177,Z2177⟩,⟨(R u60 Z2962 60),Z6342,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3322,Z6904,(R u65 Z63 65)⟩,⟨(R Z825 u78 78),(R Z4436 u90 90),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u128 (R u94 Z1666 94) 128),(R Z5087 u78 78),(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u45 Z2333 45),(R Z5601 u90 90),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3589,Z7160,(R u65 Z227 65)⟩,⟨Z1021,Z4739,Z1021,Z1021⟩,⟨Z1889,Z5201,Z1889,Z1889⟩,⟨(R u49 Z2531 49),Z5711,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z383,Z3830,(R Z7325 u16 16),Z383⟩,⟨(R u56 Z1220 56),Z4854,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2049,(R (R Z5333 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2778,Z6054,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4138 u78 78) u90 90),Z7479,(R u107 Z557 107)⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z4983 u90 90),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u43 Z2218 43),Z5481,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3042 107),Z6486,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3380,(R Z6929 u16 16),(R u65 Z117 65)⟩,⟨Z906,Z4484,Z906,Z906⟩,⟨Z1771,(R (R Z5116 u78 78) u90 90),Z1771,Z1771⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5625 u90 90),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z268,Z3639,Z7190,Z268⟩,⟨Z1067,(R Z4760 u78 78),Z1067,Z1067⟩,⟨Z1959,(R (R Z5233 u23 23) u87 87),Z1959,Z1959⟩,⟨(R u49 Z2588 49),Z5754,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z399,Z3878,(R Z7349 u16 16),Z399⟩,⟨Z1278,Z4903,Z1278,Z1278⟩,⟨(R u56 Z2065 56),Z5355,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R (R Z2835 u87 87) u120 120),Z6218,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z613,Z4208,Z7612,Z613⟩,⟨(R u94 Z1499 94),Z5004,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2238 107),(R (R Z5524 u23 23) u87 87),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3143 109),Z6719,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u94 Z3204 94),Z6781,(R u1 Z18 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4352,Z7683,(R (R Z697 u16 16) u30 30)⟩,⟨Z1584,Z5041,Z1584,Z1584⟩,⟨(R u107 Z2277 107),(R (R Z5550 u23 23) u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z174,Z3460,Z6978,Z174⟩,⟨(R Z984 u87 87),Z4588,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1833,(R Z5146 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2495 49),Z5663,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z333,Z3708,Z7270,Z333⟩,⟨Z1122,Z4805,Z1122,Z1122⟩,⟨Z1988,Z5259,Z1988,Z1988⟩,⟨(R Z2677 u120 120),Z5805,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z471,Z4032,(R Z7393 u16 16),Z471⟩,⟨Z1327,(R Z4939 u90 90),Z1327,Z1327⟩,⟨(R Z2101 u120 120),Z5401,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u113 Z2921 113),Z6298,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3300 128),Z6869,Z35⟩,⟨Z776,(R (R Z4402 u23 23) u87 87),Z7844,Z776⟩,⟨(R Z1620 u87 87),(R Z5068 u78 78),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2318 109),(R Z5587 u90 90),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z191,Z3519,(R Z7055 u16 16),Z191⟩,⟨Z1001,Z4686,Z1001,Z1001⟩,⟨Z1870,(R Z5170 u78 78),Z1870,Z1870⟩,⟨(R u113 Z2517 113),Z5687,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z363,Z3763,(R Z7303 u16 16),Z363⟩,⟨(R u94 Z1138 94),(R Z4831 u90 90),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2028,Z5292,Z2028,Z2028⟩,⟨Z2731,Z5978,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z521 43),Z4092,Z7436,(R u43 Z521 43)⟩,⟨(R u28 Z1414 28),(R (R Z4968 u23 23) u87 87),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2200,(R (R Z5430 u23 23) u87 87),Z2200,Z2200⟩,⟨(R Z2993 u124 124),Z6406,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,Z6913,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4446 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2337 45),(R Z5607 u90 90),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3608,(R Z7173 u16 16),(R u65 Z237 65)⟩,⟨Z1028,Z4743,Z1028,Z1028⟩,⟨Z1913,(R (R Z5208 u23 23) u87 87),Z1913,Z1913⟩,⟨(R u113 Z2551 113),Z5724,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z387,Z3858,(R Z7330 u16 16),Z387⟩,⟨Z1239,Z4861,Z1239,Z1239⟩,⟨Z2053,(R (R Z5339 u23 23) u87 87),Z2053,Z2053⟩,⟨(R Z2783 u120 120),Z6085,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4148 u78 78),Z7520,(R u28 Z568 28)⟩,⟨(R u28 Z1434 28),(R Z4989 u90 90),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u43 Z2224 43),(R (R (R Z5509 u23 23) u87 87) u90 90),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z6526,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,Z6935,(R u65 Z127 65)⟩,⟨Z922,Z4508,Z922,Z922⟩,⟨Z1775,(R (R Z5120 u78 78) u90 90),Z1775,Z1775⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5631 u90 90),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z277,Z3654,Z7200,Z277⟩,⟨(R Z1089 u87 87),(R (R Z4770 u23 23) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1966,(R Z5237 u90 90),Z1966,Z1966⟩,⟨(R u113 Z2605 113),Z5763,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z403,Z3882,(R Z7372 u16 16),Z403⟩,⟨Z1293,(R (R Z4908 u78 78) u90 90),Z1293,Z1293⟩,⟨(R u56 Z2069 56),Z5363,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2841 56),(R Z6242 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z617 u92 92),Z4220,Z7621,(R Z617 u92 92)⟩,⟨(R u94 Z1547 94),Z5011,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2242,(R (R Z5530 u23 23) u87 87),Z2242,Z2242⟩,⟨Z3153,Z6742,Z3153,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3235 u64 64),Z6794,(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R (R Z4371 u23 23) u87 87) u90 90),Z7728,(R Z748 u16 16)⟩,⟨(R Z1594 u23 23),Z5049,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2301 45),(R (R Z5559 u23 23) u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z178,Z3465,Z6988,Z178⟩,⟨Z989,Z4604,Z989,Z989⟩,⟨Z1850,(R Z5150 u78 78),Z1850,Z1850⟩,⟨(R u49 Z2505 49),Z5670,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3715,Z7280,(R Z347 u87 87)⟩,⟨(R u94 Z1126 94),(R (R Z4815 u23 23) u87 87),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1992,Z5268,Z1992,Z1992⟩,⟨(R u49 Z2688 49),Z5830,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z478,Z4064,Z7406,Z478⟩,⟨(R u28 Z1365 28),Z4946,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5410,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2937 113),Z6306,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 (R Z3313 u124 124) 128),Z6874,(R u1 Z39 1)⟩,⟨Z811,(R (R Z4420 u23 23) u87 87),Z811,Z811⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5075 u78 78) u90 90),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2324 109),(R Z5591 u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3545,(R Z7066 u16 16),(R u1 Z195 1)⟩,⟨Z1005,Z4704,Z1005,Z1005⟩,⟨Z1877,(R Z5181 u78 78),Z1877,Z1877⟩,⟨Z2522,Z5696,Z2522,Z2522⟩⟩,⟨⟨Z372,Z3774,(R Z7308 u16 16),Z372⟩,⟨Z1144,(R Z4837 u90 90),Z1144,Z1144⟩,⟨Z2035,Z5302,Z2035,Z2035⟩,⟨(R u56 Z2749 56),Z6010,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4118,Z7440,(R u43 Z531 43)⟩,⟨(R u28 Z1419 28),(R (R Z4973 u23 23) u87 87),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨Z2204,(R Z5436 u90 90),Z2204,Z2204⟩,⟨(R Z2997 u90 90),Z6430,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3352,(R Z6919 u16 16),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4462 u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1731,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1731,Z1731⟩,⟨(R u109 Z2357 109),(R Z5611 u90 90),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z249,Z3616,(R Z7177 u16 16),Z249⟩,⟨(R Z1037 u92 92),(R Z4751 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1930 109),(R (R Z5223 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2555 113),Z5736,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z391,Z3863,(R Z7337 u16 16),Z391⟩,⟨(R (R Z1250 u87 87) u120 120),Z4871,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2057 56),(R Z5343 u90 90),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2787,(R Z6170 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z592,(R Z4166 u78 78),Z7567,Z592⟩,⟨(R Z1489 u30 30),Z4993,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2228 107),(R (R (R Z5513 u23 23) u87 87) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3108 45),Z6646,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z141,Z3412,Z6944,Z141⟩,⟨Z932,Z4532,Z932,Z932⟩,⟨Z1779,(R (R Z5126 u78 78) u90 90),Z1779,Z1779⟩,⟨(R Z2457 u16 16),(R Z5638 u90 90),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z289,Z3671,Z7215,Z289⟩,⟨(R Z1094 u87 87),Z4775,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1972,(R Z5241 u90 90),Z1972,Z1972⟩,⟨(R u113 Z2617 113),Z5769,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3886,(R Z7377 u16 16),(R u1 Z414 1)⟩,⟨(R Z1304 u90 90),(R Z4913 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2079,Z5374,Z2079,Z2079⟩,⟨(R u56 Z2847 56),(R Z6252 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u45 Z634 45),Z4270,Z7637,(R u45 Z634 45)⟩,⟨(R u94 (R (R Z1566 u78 78) u90 90) 94),Z5015,(R u94 (R (R Z1566 u78 78) u90 90) 94),(R u94 (R (R Z1566 u78 78) u90 90) 94)⟩,⟨(R u43 Z2246 43),(R (R Z5534 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6758,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3239 128),Z6823,(R u65 Z26 65)⟩,⟨Z753,(R (R Z4378 u23 23) u87 87),Z7818,Z753⟩,⟨Z1604,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1604,Z1604⟩,⟨(R u45 Z2310 45),(R (R Z5566 u23 23) u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z183,Z3491,Z7023,Z183⟩,⟨Z993,Z4628,Z993,Z993⟩,⟨Z1859,(R Z5157 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2509 113),Z5674,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3735,(R Z7293 u16 16),(R Z351 u87 87)⟩,⟨(R u94 Z1130 94),(R (R Z4821 u23 23) u87 87),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2012,Z5272,Z2012,Z2012⟩,⟨(R u113 Z2712 113),Z5852,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4070 u90 90),Z7415,(R (R Z506 u78 78) u90 90)⟩,⟨Z1403,(R (R Z4952 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5420 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2949 60),Z6332,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,Z6895,(R u1 Z43 1)⟩,⟨Z821,(R Z4428 u90 90),Z821,Z821⟩,⟨Z1659,(R Z5079 u78 78),Z1659,Z1659⟩,⟨(R u109 Z2328 109),(R Z5597 u90 90),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3555,Z7112,(R u1 Z207 1)⟩,⟨(R u28 Z1009 28),Z4735,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1885,(R Z5195 u90 90),Z1885,Z1885⟩,⟨(R u49 Z2527 49),Z5707,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3826,(R Z7318 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1216 56),Z4844,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2044,(R (R Z5328 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2768,Z6034,Z2768,Z2768⟩⟩,⟨⟨(R u107 Z548 107),(R Z4128 u78 78),Z7468,(R u107 Z548 107)⟩,⟨(R u60 (R u28 Z1423 28) 60),(R Z4979 u90 90),(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u43 Z2212 43),(R Z5442 u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6466,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3372,(R Z6925 u16 16),(R u1 Z91 1)⟩,⟨Z883,Z4472,Z883,Z883⟩,⟨Z1755,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1755,Z1755⟩,⟨(R u109 Z2363 109),(R Z5617 u90 90),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z261,Z3632,(R Z7184 u16 16),Z261⟩,⟨Z1042,(R Z4756 u78 78),Z1042,Z1042⟩,⟨Z1943,(R (R Z5227 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2574,Z5745,Z2574,Z2574⟩⟩,⟨⟨Z395,Z3874,(R Z7341 u16 16),Z395⟩,⟨Z1254,Z4882,Z1254,Z1254⟩,⟨(R u56 Z2061 56),(R Z5350 u90 90),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2795 56),Z6182,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z604,(R Z4188 u78 78),Z7576,Z604⟩,⟨(R u94 Z1494 94),Z5000,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2233 107),(R (R (R Z5519 u23 23) u87 87) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3134 109),Z6677,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z162,Z3433,Z6963,Z162⟩,⟨Z956,Z4554,Z956,Z956⟩,⟨Z1784,(R Z5133 u78 78),Z1784,Z1784⟩,⟨(R u128 Z2475 128),(R Z5646 u90 90),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z298 u78 78),Z3680,Z7225,(R Z298 u78 78)⟩,⟨Z1099,Z4783,Z1099,Z1099⟩,⟨Z1979,Z5247,Z1979,Z1979⟩,⟨(R u60 (R u56 Z2645 56) 60),Z5778,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3998 u90 90),(R Z7383 u16 16),(R u65 Z440 65)⟩,⟨(R u28 Z1310 28),(R Z4920 u78 78),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2086,Z5381,Z2086,Z2086⟩,⟨(R u56 Z2859 56),(R Z6274 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u109 Z663 109),Z4286,Z7661,(R u109 Z663 109)⟩,⟨(R u94 (R (R Z1570 u78 78) u90 90) 94),Z5021,(R u94 (R (R Z1570 u78 78) u90 90) 94),(R u94 (R (R Z1570 u78 78) u90 90) 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z5540 u23 23) u87 87),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u94 Z3191 94),(R Z6766 u16 16),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u94 Z3200 94) 128),(R Z6775 u16 16),(R u1 Z8 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z4324,Z7676,(R (R Z694 u16 16) u30 30)⟩,⟨Z1576,Z5034,Z1576,Z1576⟩,⟨(R u107 Z2272 107),(R (R Z5545 u23 23) u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z167,Z3455,Z6971,Z167⟩,⟨Z970,Z4568,Z970,Z970⟩,⟨(R u107 Z1819 107),(R Z5140 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2483,Z5656,Z2483,Z2483⟩⟩,⟨⟨Z328,Z3688,Z7236,Z328⟩,⟨Z1108,Z4801,Z1108,Z1108⟩,⟨Z1985,Z5256,Z1985,Z1985⟩,⟨Z2670,Z5797,Z2670,Z2670⟩⟩,⟨⟨Z460,Z4012,(R Z7389 u16 16),Z460⟩,⟨(R u28 Z1321 28),Z4931,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R Z2098 u120 120),Z5390,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2893,(R Z6285 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3263,Z6857,(R u65 Z31 65)⟩,⟨Z773,(R (R Z4392 u23 23) u87 87),Z7834,Z773⟩,⟨Z1614,(R Z5065 u78 78),Z1614,Z1614⟩,⟨(R u109 Z2315 109),(R (R Z5579 u23 23) u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z188,Z3501,Z7032,Z188⟩,⟨(R u28 Z998 28),Z4656,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1866,(R Z5165 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2514 113),Z5682,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z357,Z3760,(R Z7300 u16 16),Z357⟩,⟨(R u94 Z1135 94),(R Z4828 u90 90),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2022,Z5283,Z2022,Z2022⟩,⟨(R u113 Z2720 113),(R Z5966 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4082,Z7429,(R (R Z511 u78 78) u90 90)⟩,⟨(R Z1410 u92 92),Z4965,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2178,(R (R Z5425 u23 23) u87 87),Z2178,Z2178⟩,⟨Z2965,Z6344,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3324,Z6905,(R u65 Z64 65)⟩,⟨(R Z826 u78 78),(R Z4438 u90 90),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u45 Z2334 45),(R Z5602 u90 90),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3591,Z7161,(R u65 Z231 65)⟩,⟨Z1022,Z4740,Z1022,Z1022⟩,⟨Z1890,Z5203,Z1890,Z1890⟩,⟨(R u49 Z2532 49),Z5712,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z384,Z3831,(R Z7326 u16 16),Z384⟩,⟨(R u56 Z1221 56),Z4858,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2050,(R (R Z5334 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2780,Z6058,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4140 u78 78) u90 90),Z7484,(R u107 Z558 107)⟩,⟨(R u60 (R u28 Z1431 28) 60),(R Z4984 u90 90),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u43 Z2221 43),Z5483,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3044 107),Z6506,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3385,(R Z6930 u16 16),(R u65 Z118 65)⟩,⟨Z907,Z4492,Z907,Z907⟩,⟨Z1772,(R (R Z5117 u78 78) u90 90),Z1772,Z1772⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5626 u90 90),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z270,Z3641,Z7191,Z270⟩,⟨(R Z1068 u23 23),(R Z4761 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1962,(R (R Z5234 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u113 Z2602 113),Z5756,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z400,Z3879,(R Z7351 u16 16),Z400⟩,⟨Z1279,(R Z4905 u78 78),Z1279,Z1279⟩,⟨(R u56 Z2066 56),Z5358,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z6234 u16 16),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z614 u92 92),Z4210,Z7613,(R Z614 u92 92)⟩,⟨(R u94 Z1500 94),Z5005,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2239 107),(R (R Z5525 u23 23) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3147 109),Z6725,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3211,Z6782,(R u65 Z19 65)⟩,⟨Z724,Z4364,Z7716,Z724⟩,⟨Z1585,Z5042,Z1585,Z1585⟩,⟨(R Z2294 u124 124),(R (R Z5551 u23 23) u87 87),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z175,Z3462,Z6979,Z175⟩,⟨(R Z985 u87 87),Z4592,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1837,(R Z5147 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2496 49),Z5664,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z335,Z3710,Z7276,Z335⟩,⟨(R u94 Z1123 94),Z4812,(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1989,Z5260,Z1989,Z1989⟩,⟨(R (R Z2679 u120 120) u124 124),Z5806,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z472,Z4044,(R Z7395 u16 16),Z472⟩,⟨Z1360,Z4940,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5402,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),Z6300,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3306 128),Z6870,(R u1 Z36 1)⟩,⟨Z808,(R (R Z4404 u23 23) u87 87),Z808,Z808⟩,⟨(R Z1622 u87 87),(R Z5071 u78 78),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2319 109),(R Z5588 u90 90),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z192,Z3521,(R Z7056 u16 16),Z192⟩,⟨Z1002,Z4688,Z1002,Z1002⟩,⟨Z1873,(R Z5172 u78 78),Z1873,Z1873⟩,⟨(R u113 Z2518 113),Z5691,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z365,Z3764,(R Z7304 u16 16),Z365⟩,⟨(R u94 Z1139 94),(R Z4832 u90 90),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2029,Z5296,Z2029,Z2029⟩,⟨Z2734,Z5986,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z522 43),Z4100,Z7437,(R u43 Z522 43)⟩,⟨(R u28 Z1415 28),(R (R Z4969 u23 23) u87 87),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2201,(R Z5432 u90 90),Z2201,Z2201⟩,⟨(R (R Z2994 u90 90) u124 124),Z6418,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,Z6915,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4448 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R (R Z5102 u23 23) u78 78) u87 87) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2338 45),(R Z5608 u90 90),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3613,(R Z7174 u16 16),(R u65 Z239 65)⟩,⟨Z1031,Z4744,Z1031,Z1031⟩,⟨(R u109 Z1918 109),(R Z5209 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2552 113),Z5727,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z388,Z3859,(R Z7332 u16 16),Z388⟩,⟨Z1241,Z4866,Z1241,Z1241⟩,⟨Z2054,(R Z5340 u90 90),Z2054,Z2054⟩,⟨(R Z2784 u120 120),Z6086,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4152 u78 78),Z7552,(R u28 Z573 28)⟩,⟨Z1466,(R Z4990 u90 90),Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R (R (R Z5510 u23 23) u87 87) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 (R u28 Z3068 28) 60),Z6528,(R u60 (R u28 Z3068 28) 60),(R u60 (R u28 Z3068 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3395,Z6938,(R u65 Z128 65)⟩,⟨Z925,Z4516,Z925,Z925⟩,⟨Z1776,(R (R Z5121 u78 78) u90 90),Z1776,Z1776⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5632 u90 90),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z283,Z3656,Z7202,Z283⟩,⟨(R Z1090 u87 87),(R Z4771 u90 90),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1967,(R Z5238 u90 90),Z1967,Z1967⟩,⟨(R u113 Z2613 113),Z5766,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z404,Z3883,(R Z7373 u16 16),Z404⟩,⟨Z1296,(R Z4910 u78 78),Z1296,Z1296⟩,⟨Z2071,Z5368,Z2071,Z2071⟩,⟨(R u56 Z2843 56),(R Z6244 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z618,Z4232,Z7623,Z618⟩,⟨(R u94 Z1549 94),Z5012,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u43 Z2243 43),(R (R Z5531 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3158,Z6745,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3236 u64 64),Z6800,(R u65 Z23 65)⟩,⟨(R Z749 u16 16),(R (R (R Z4372 u23 23) u87 87) u90 90),Z7730,(R Z749 u16 16)⟩,⟨Z1599,Z5050,Z1599,Z1599⟩,⟨(R u45 Z2306 45),(R (R Z5560 u23 23) u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z179,Z3467,Z6990,Z179⟩,⟨Z990,Z4616,Z990,Z990⟩,⟨Z1853,(R Z5151 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2506 113),Z5671,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z348,Z3716,Z7281,Z348⟩,⟨Z1127,(R (R Z4816 u23 23) u87 87),Z1127,Z1127⟩,⟨Z1993,Z5269,Z1993,Z1993⟩,⟨(R u49 Z2694 49),Z5837,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z483,(R (R Z4066 u23 23) u87 87),Z7409,Z483⟩,⟨Z1371,Z4947,Z1371,Z1371⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5417,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2942,Z6308,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u128 (R Z3314 u120 120) 128),Z6879,(R u1 Z40 1)⟩,⟨Z812,(R Z4421 u90 90),Z812,Z812⟩,⟨(R u94 Z1653 94),(R Z5076 u78 78),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2325 109),(R Z5592 u90 90),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3546,Z7071,(R u1 Z200 1)⟩,⟨(R u28 Z1006 28),Z4708,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1879,(R Z5182 u78 78),Z1879,Z1879⟩,⟨(R u49 Z2523 49),Z5697,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3810,(R Z7312 u16 16),(R Z375 u16 16)⟩,⟨Z1201,Z4838,Z1201,Z1201⟩,⟨Z2038,Z5305,Z2038,Z2038⟩,⟨(R u56 Z2750 56),Z6012,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4120,Z7441,(R u107 Z542 107)⟩,⟨(R u60 (R u28 Z1420 28) 60),(R (R Z4974 u23 23) u87 87),(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨Z2205,(R Z5437 u90 90),Z2205,Z2205⟩,⟨(R (R Z2998 u90 90) u124 124),Z6434,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z87,Z3353,(R Z6920 u16 16),Z87⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4464 u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1742,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1742,Z1742⟩,⟨(R u109 Z2358 109),(R Z5612 u90 90),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z255,Z3618,(R Z7180 u16 16),Z255⟩,⟨(R Z1039 u92 92),(R Z4752 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1931 109),(R (R Z5224 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2556 113),Z5737,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z392,Z3866,(R Z7338 u16 16),Z392⟩,⟨(R (R Z1251 u87 87) u120 120),Z4874,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2058,(R Z5345 u90 90),Z2058,Z2058⟩,⟨(R u56 Z2789 56),Z6174,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z593,(R Z4168 u78 78),Z7571,Z593⟩,⟨(R Z1490 u30 30),Z4994,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2229 107),(R (R (R Z5514 u23 23) u87 87) u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3115 45),Z6658,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z158,Z3415,Z6957,Z158⟩,⟨(R Z933 u90 90),Z4536,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1780,(R Z5127 u78 78),Z1780,Z1780⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5641 u90 90),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z3672,Z7216,(R Z294 u78 78)⟩,⟨Z1095,Z4777,Z1095,Z1095⟩,⟨Z1973,(R Z5242 u90 90),Z1973,Z1973⟩,⟨Z2628,Z5773,Z2628,Z2628⟩⟩,⟨⟨Z429,Z3976,(R Z7378 u16 16),Z429⟩,⟨(R Z1305 u90 90),(R Z4914 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2080,Z5375,Z2080,Z2080⟩,⟨(R u56 Z2852 56),(R Z6265 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u109 Z657 109),Z4274,Z7638,(R u109 Z657 109)⟩,⟨(R u94 (R Z1567 u90 90) 94),Z5016,(R u94 (R Z1567 u90 90) 94),(R u94 (R Z1567 u90 90) 94)⟩,⟨(R u43 Z2247 43),(R (R Z5535 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6762,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 Z3241 128),Z6824,(R u65 Z27 65)⟩,⟨Z758,(R (R Z4380 u23 23) u87 87),Z7819,Z758⟩,⟨Z1605,(R (R Z5060 u78 78) u90 90),Z1605,Z1605⟩,⟨(R u45 Z2311 45),(R (R Z5570 u23 23) u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z184,Z3495,Z7024,Z184⟩,⟨(R u28 Z994 28),Z4632,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1861,(R Z5158 u78 78),Z1861,Z1861⟩,⟨(R u113 Z2510 113),Z5675,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3739,(R Z7294 u16 16),(R Z352 u87 87)⟩,⟨Z1131,(R (R Z4824 u23 23) u87 87),Z1131,Z1131⟩,⟨Z2017,Z5275,Z2017,Z2017⟩,⟨(R u113 Z2713 113),Z5855,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4071 u90 90),Z7417,(R Z507 u78 78)⟩,⟨Z1404,(R Z4953 u90 90),Z1404,Z1404⟩,⟨Z2155,(R (R Z5421 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u60 Z2957 60),Z6334,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,(R Z6901 u16 16),(R u1 Z44 1)⟩,⟨Z822,(R Z4429 u90 90),Z822,Z822⟩,⟨(R u128 Z1660 128),(R Z5080 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2330 45),(R Z5598 u90 90),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3557,Z7113,(R u65 Z221 65)⟩,⟨Z1016,Z4736,Z1016,Z1016⟩,⟨Z1886,Z5196,Z1886,Z1886⟩,⟨(R u49 Z2528 49),Z5708,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z380,Z3827,(R Z7320 u16 16),Z380⟩,⟨(R u56 Z1217 56),Z4847,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2046,(R (R Z5329 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2769,(R Z6038 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u107 Z551 107),(R Z4132 u78 78),Z7469,(R u107 Z551 107)⟩,⟨(R u28 Z1424 28),(R Z4980 u90 90),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u43 Z2213 43),Z5453,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z6470,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3373,(R Z6926 u16 16),(R u1 Z100 1)⟩,⟨Z894,Z4474,Z894,Z894⟩,⟨Z1756,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1756,Z1756⟩,⟨(R Z2381 u78 78),(R Z5619 u90 90),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z262,Z3633,(R Z7185 u16 16),Z262⟩,⟨(R Z1063 u23 23),(R Z4757 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1946,(R (R Z5228 u23 23) u87 87),Z1946,Z1946⟩,⟨Z2575,Z5746,Z2575,Z2575⟩⟩,⟨⟨Z396,Z3875,(R Z7345 u16 16),Z396⟩,⟨Z1255,Z4887,Z1255,Z1255⟩,⟨Z2062,(R Z5351 u90 90),Z2062,Z2062⟩,⟨Z2827,Z6186,Z2827,Z2827⟩⟩,⟨⟨Z606,Z4190,Z7584,Z606⟩,⟨(R u94 Z1495 94),Z5001,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u107 Z2234 107),(R (R (R Z5520 u23 23) u87 87) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3137 109),Z6694,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z163,Z3434,Z6964,Z163⟩,⟨(R Z957 u23 23),Z4556,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1789 43),(R Z5136 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u128 Z2477 128),(R Z5652 u90 90),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z299 u78 78),Z3682,Z7227,(R Z299 u78 78)⟩,⟨Z1101,(R Z4786 u90 90),Z1101,Z1101⟩,⟨Z1981,Z5248,Z1981,Z1981⟩,⟨(R u60 (R u56 Z2646 56) 60),Z5789,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4000 u90 90),(R Z7384 u16 16),(R u65 Z446 65)⟩,⟨(R u28 Z1311 28),(R (R Z4923 u23 23) u87 87),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2088,Z5382,Z2088,Z2088⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6276 u16 16),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4294,Z7663,(R u109 Z664 109)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z5022,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u43 Z2251 43),(R (R Z5541 u23 23) u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u94 Z3193 94),(R Z6767 u16 16),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u94 Z3202 94),(R Z6777 u16 16),(R u1 Z9 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z4340,Z7678,(R (R Z695 u16 16) u30 30)⟩,⟨Z1578,Z5035,Z1578,Z1578⟩,⟨(R u107 Z2273 107),(R (R Z5546 u23 23) u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z172,Z3456,Z6975,Z172⟩,⟨Z971,Z4572,Z971,Z971⟩,⟨(R u107 Z1827 107),(R Z5141 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2490 49),Z5658,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z330,Z3696,Z7244,Z330⟩,⟨Z1111,Z4802,Z1111,Z1111⟩,⟨Z1986,Z5257,Z1986,Z1986⟩,⟨(R (R Z2675 u120 120) u124 124),Z5800,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z466,Z4016,(R Z7390 u16 16),Z466⟩,⟨(R u28 Z1322 28),Z4935,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2099 u120 120),Z5395,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u49 Z2902 49),(R Z6286 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 Z3293 128),Z6859,(R u65 Z32 65)⟩,⟨Z774,(R (R Z4396 u23 23) u87 87),Z7835,Z774⟩,⟨Z1617,(R Z5066 u78 78),Z1617,Z1617⟩,⟨(R u109 Z2316 109),(R (R Z5580 u23 23) u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z189,Z3505,(R Z7053 u16 16),Z189⟩,⟨Z999,Z4674,Z999,Z999⟩,⟨Z1867,(R Z5166 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2515 113),Z5685,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z359,Z3761,(R Z7301 u16 16),Z359⟩,⟨(R u94 Z1136 94),(R Z4829 u90 90),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2025,Z5284,Z2025,Z2025⟩,⟨(R u113 Z2725 113),Z5970,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z512,Z4084,Z7430,Z512⟩,⟨(R Z1411 u92 92),(R (R (R Z4966 u23 23) u87 87) u90 90),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2195,(R (R Z5426 u23 23) u87 87),Z2195,Z2195⟩,⟨Z2978,Z6350,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3325,Z6906,(R u65 Z65 65)⟩,⟨(R Z827 u78 78),(R Z4440 u90 90),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u128 Z1671 128),(R (R Z5089 u78 78) u90 90),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 Z2335 45),(R Z5603 u90 90),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,Z7165,(R u65 Z232 65)⟩,⟨Z1025,Z4741,Z1025,Z1025⟩,⟨(R u45 Z1892 45),Z5206,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2549 113),Z5716,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z385,Z3835,(R Z7327 u16 16),Z385⟩,⟨(R Z1222 u23 23),Z4859,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2051,(R (R Z5335 u23 23) u87 87),Z2051,Z2051⟩,⟨(R Z2781 u120 120),Z6074,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z559,(R Z4142 u78 78),Z7499,Z559⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z4985 u90 90),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u43 Z2222 43),Z5498,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),Z6514,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3390,Z6933,(R u65 Z125 65)⟩,⟨Z908,Z4494,Z908,Z908⟩,⟨Z1773,(R (R Z5118 u78 78) u90 90),Z1773,Z1773⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5627 u90 90),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z272,Z3652,Z7196,Z272⟩,⟨Z1076,(R Z4763 u78 78),Z1076,Z1076⟩,⟨Z1964,(R Z5235 u90 90),Z1964,Z1964⟩,⟨(R u113 Z2603 113),Z5761,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z401,Z3880,(R Z7370 u16 16),Z401⟩,⟨Z1280,(R Z4906 u78 78),Z1280,Z1280⟩,⟨Z2067,Z5361,Z2067,Z2067⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z6236 u16 16),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z615 u92 92),Z4214,Z7614,(R Z615 u92 92)⟩,⟨(R u94 Z1501 94),Z5007,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2240 107),(R (R Z5526 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3150 109),(R Z6732 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3232 u64 64),Z6787,(R u65 Z20 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4369 u23 23) u87 87) u90 90),Z7721,(R Z746 u16 16)⟩,⟨Z1588,Z5045,Z1588,Z1588⟩,⟨(R u45 Z2299 45),(R (R Z5553 u23 23) u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z176,Z3463,Z6980,Z176⟩,⟨Z986,Z4596,Z986,Z986⟩,⟨Z1841,(R Z5148 u78 78),Z1841,Z1841⟩,⟨(R u49 Z2497 49),Z5665,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z341,Z3712,Z7278,Z341⟩,⟨Z1124,(R (R (R Z4813 u23 23) u87 87) u90 90),Z1124,Z1124⟩,⟨Z1990,Z5263,Z1990,Z1990⟩,⟨(R (R Z2680 u120 120) u124 124),Z5816,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z475,Z4048,Z7399,Z475⟩,⟨(R u28 Z1361 28),Z4942,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5403,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2928 113),Z6302,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u128 (R (R Z3311 u120 120) u124 124) 128),Z6871,(R u1 Z37 1)⟩,⟨Z809,(R (R Z4414 u23 23) u87 87),Z809,Z809⟩,⟨Z1625,(R Z5072 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2322 109),(R Z5589 u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z193,Z3524,(R Z7063 u16 16),Z193⟩,⟨(R u28 Z1003 28),Z4690,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1875,(R Z5173 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2519 113),Z5692,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z366,Z3769,(R Z7305 u16 16),Z366⟩,⟨Z1140,(R Z4833 u90 90),Z1140,Z1140⟩,⟨Z2032,Z5298,Z2032,Z2032⟩,⟨(R u56 Z2736 56),Z6006,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u43 Z525 43),Z4104,Z7438,(R u43 Z525 43)⟩,⟨(R u28 Z1416 28),(R (R Z4970 u23 23) u87 87),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2202,(R Z5434 u90 90),Z2202,Z2202⟩,⟨(R (R Z2995 u90 90) u124 124),Z6422,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,(R Z6917 u16 16),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4450 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2339 45),(R Z5609 u90 90),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z244,Z3614,(R Z7175 u16 16),Z244⟩,⟨Z1034,Z4749,Z1034,Z1034⟩,⟨(R u109 Z1924 109),Z5214,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2553 113),Z5730,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z389,Z3860,(R Z7335 u16 16),Z389⟩,⟨Z1244,Z4868,Z1244,Z1244⟩,⟨(R u56 Z2055 56),(R Z5341 u90 90),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2785,Z6094,Z2785,Z2785⟩⟩,⟨⟨(R u28 Z579 28),(R Z4156 u78 78),Z7554,(R u28 Z579 28)⟩,⟨Z1477,Z4991,Z1477,Z1477⟩,⟨(R u107 Z2226 107),(R (R (R Z5511 u23 23) u87 87) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u60 Z3073 60) u64 64),Z6630,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3399,Z6940,(R u65 Z130 65)⟩,⟨(R Z930 u90 90),Z4520,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1777,(R (R Z5122 u78 78) u90 90),Z1777,Z1777⟩,⟨Z2435,(R Z5636 u90 90),Z2435,Z2435⟩⟩,⟨⟨Z285,Z3658,Z7212,Z285⟩,⟨(R Z1091 u87 87),Z4773,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1969,(R Z5239 u90 90),Z1969,Z1969⟩,⟨(R u113 Z2614 113),Z5767,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z405,Z3884,(R Z7374 u16 16),Z405⟩,⟨(R Z1301 u90 90),(R Z4911 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2076,Z5372,Z2076,Z2076⟩,⟨(R u56 Z2844 56),(R Z6248 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u45 Z622 45),Z4252,Z7625,(R u45 Z622 45)⟩,⟨(R u94 Z1554 94),Z5013,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u43 Z2244 43),(R (R Z5532 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3179 u64 64),Z6752,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3237,Z6801,(R u65 Z24 65)⟩,⟨Z750,(R (R Z4374 u23 23) u87 87),Z7797,Z750⟩,⟨Z1601,Z5056,Z1601,Z1601⟩,⟨(R u45 Z2307 45),(R (R Z5564 u23 23) u87 87),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z181,Z3488,Z7010,Z181⟩,⟨(R u28 Z991 28),Z4620,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1856,(R Z5152 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2507 113),Z5672,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3719,Z7285,(R Z349 u87 87)⟩,⟨Z1128,(R (R Z4817 u23 23) u87 87),Z1128,Z1128⟩,⟨Z1994,Z5270,Z1994,Z1994⟩,⟨(R u49 Z2700 49),Z5841,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z489,(R (R Z4068 u23 23) u87 87),Z7411,Z489⟩,⟨Z1397,Z4950,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z5418 u23 23) u87 87) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2946,Z6322,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 (R (R Z3315 u120 120) u124 124) 128),(R Z6885 u16 16),(R u1 Z41 1)⟩,⟨Z813,(R Z4424 u90 90),Z813,Z813⟩,⟨(R u94 Z1654 94),(R Z5077 u78 78),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2326 109),(R Z5593 u90 90),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3547,Z7089,(R u1 Z201 1)⟩,⟨(R u28 Z1007 28),Z4732,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1880,(R Z5192 u78 78),Z1880,Z1880⟩,⟨(R u49 Z2525 49),Z5700,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3813,(R Z7315 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1214 56),Z4839,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2041,(R (R Z5313 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2754,Z6018,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z545 107),(R Z4124 u78 78),Z7442,(R u107 Z545 107)⟩,⟨(R u28 Z1421 28),(R (R Z4977 u23 23) u87 87),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2206,(R Z5438 u90 90),Z2206,Z2206⟩,⟨Z2999,Z6438,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3357,(R Z6921 u16 16),Z88⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4468 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1752,Z1752⟩,⟨(R u109 Z2360 109),(R Z5615 u90 90),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z256,Z3619,(R Z7181 u16 16),Z256⟩,⟨(R Z1040 u92 92),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1936 109),(R (R Z5225 u23 23) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2557 113),Z5738,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z393,Z3868,(R Z7339 u16 16),Z393⟩,⟨(R (R Z1252 u87 87) u120 120),Z4875,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2059 56),(R Z5346 u90 90),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2792 56),Z6176,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z596,(R Z4172 u78 78),Z7573,Z596⟩,⟨(R Z1491 u30 30),Z4995,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2230 107),(R (R (R Z5515 u23 23) u87 87) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3117 45),Z6662,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z159,Z3417,Z6959,Z159⟩,⟨(R Z934 u90 90),Z4548,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1781,(R Z5128 u78 78),Z1781,Z1781⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5642 u90 90),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),Z3675,Z7222,(R Z295 u78 78)⟩,⟨Z1096,Z4779,Z1096,Z1096⟩,⟨Z1975,(R Z5245 u90 90),Z1975,Z1975⟩,⟨(R u60 Z2636 60),Z5774,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3980 u78 78),(R Z7379 u16 16),(R u65 Z434 65)⟩,⟨Z1306,(R Z4915 u78 78),Z1306,Z1306⟩,⟨Z2082,Z5377,Z2082,Z2082⟩,⟨(R u56 Z2853 56),(R Z6266 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u109 Z659 109),Z4276,Z7639,(R u109 Z659 109)⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),Z5019,(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z5536 u23 23) u87 87),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z6764 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u128 Z3242 128),Z6827,(R u65 Z28 65)⟩,⟨Z762,(R (R Z4382 u23 23) u87 87),Z7821,Z762⟩,⟨Z1608,(R Z5061 u78 78),Z1608,Z1608⟩,⟨(R u45 Z2312 45),(R (R Z5572 u23 23) u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z185,Z3496,Z7025,Z185⟩,⟨Z995,Z4644,Z995,Z995⟩,⟨Z1862,(R Z5159 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2511 113),Z5678,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3756,(R Z7295 u16 16),Z353⟩,⟨(R u94 Z1132 94),(R (R Z4825 u23 23) u87 87),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2018,Z5276,Z2018,Z2018⟩,⟨(R u113 Z2714 113),Z5856,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4072 u90 90),Z7419,(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1407 u92 92),Z4954,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2175,(R (R Z5422 u23 23) u87 87),Z2175,Z2175⟩,⟨(R u60 Z2958 60),Z6336,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3320,Z6902,(R u1 Z45 1)⟩,⟨Z823,(R Z4430 u90 90),Z823,Z823⟩,⟨(R u128 Z1661 128),(R Z5083 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 Z2331 45),(R Z5599 u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3560,Z7126,(R u65 Z225 65)⟩,⟨Z1018,(R (R Z4737 u23 23) u87 87),Z1018,Z1018⟩,⟨Z1887,Z5197,Z1887,Z1887⟩,⟨(R u49 Z2529 49),Z5709,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z381,Z3828,(R Z7321 u16 16),Z381⟩,⟨Z1218,Z4848,Z1218,Z1218⟩,⟨Z2047,(R (R Z5330 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2770,Z6042,Z2770,Z2770⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4134 u23 23) u78 78) u87 87),Z7474,(R u107 Z554 107)⟩,⟨(R u60 (R u28 Z1426 28) 60),(R Z4981 u90 90),(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u43 Z2214 43),Z5473,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),Z6476,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,(R Z6927 u16 16),(R u65 Z115 65)⟩,⟨Z904,Z4476,Z904,Z904⟩,⟨Z1768,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5623 u90 90),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z263,Z3635,(R Z7186 u16 16),Z263⟩,⟨(R Z1064 u23 23),(R Z4758 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1955,(R (R Z5229 u23 23) u87 87),Z1955,Z1955⟩,⟨(R u49 Z2576 49),Z5752,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z397,Z3876,(R Z7347 u16 16),Z397⟩,⟨Z1275,Z4888,Z1275,Z1275⟩,⟨(R u56 Z2063 56),Z5352,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2830,Z6206,Z2830,Z2830⟩⟩,⟨⟨Z609,(R (R Z4200 u23 23) u87 87),Z7586,Z609⟩,⟨(R u94 Z1497 94),Z5002,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2236 107),(R (R Z5521 u23 23) u87 87),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3139 109),Z6713,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z164,Z3451,Z6967,Z164⟩,⟨(R Z958 u23 23),Z4558,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 Z1792 43),(R Z5137 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u128 Z2478 128),Z5653,(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z300,Z3683,Z7231,Z300⟩,⟨Z1102,Z4789,Z1102,Z1102⟩,⟨Z1982,Z5250,Z1982,Z1982⟩,⟨(R u56 Z2647 56),Z5791,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z449 65),Z4004,(R Z7385 u16 16),(R u65 Z449 65)⟩,⟨Z1315,(R Z4924 u90 90),Z1315,Z1315⟩,⟨Z2090,Z5383,Z2090,Z2090⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6278 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4316 u23 23) u87 87),Z7669,(R Z665 u78 78)⟩,⟨Z1572,Z5023,Z1572,Z1572⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z5542 u23 23) u87 87),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u128 Z3195 128),(R Z6771 u16 16),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39108 ok39108)
