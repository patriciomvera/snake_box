import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846315707) (lf 57349) (lf 57349)) (node (lf 10478164980977407000588) (lf 927820693310242832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107974297) (lf 9298167918430513791028) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002143725928598) (lf 9002677717688710758412) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 79791760605869320014209028) (lf 3227941) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061861) (lf 7600878297068635340824) (lf 31339370061861) (lf 31339370061861)) (node (lf 1144019321196298398) (lf 123159127523406) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1826975) (lf 6789140490831622602772) (lf 1826975) (lf 1826975))) (node (node (lf 87420906365067) (lf 3228003) (lf 87420906365067) (lf 87420906365067)) (node (lf 792728653582860428) (lf 927851479636181020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214411) (lf 14161362986) (lf 13893214411) (lf 13893214411)) (node (lf 13282128667113555558440) (lf 134152767569976) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46732801187861) (lf 837764099630121004) (lf 46732801187861) (lf 46732801187861)) (node (lf 7852171315) (lf 100066832859176) (lf 7852171315) (lf 7852171315)) (node (lf 12396576851988690042896) (lf 130856850538606) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958121) (lf 9002839863767970807850) (lf 1958121) (lf 1958121)))) (node (node (node (lf 1335443) (lf 1720444884563640414) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 7084360451406527102992) (lf 319523) (lf 319523)) (node (lf 105015911276699) (lf 9298113876334496874550) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007709) (lf 855775198061051916) (lf 1007709) (lf 1007709))) (node (node (lf 7379454313395251101828) (lf 3408183) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (node (lf 55531042086981) (lf 1004399483054063624) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 93469494558756) (lf 1925351) (lf 1925351))) (node (node (lf 44531361898509) (lf 3309941) (lf 44531361898509) (lf 44531361898509)) (node (lf 1360147563826987022) (lf 1144052852273938460) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 100344827939109294114897932) (lf 1004396186398179364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 7674593222366639472676) (lf 15906726091) (lf 15906726091))) (node (node (lf 2080579607) (lf 12214362166) (lf 2080579607) (lf 2080579607)) (node (lf 134702591025317) (lf 7600959370658021179432) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432081) (lf 6493893499862860808200) (lf 14027432081) (lf 14027432081)) (node (lf 16846332147) (lf 8707800052675719594040) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 10000375941) (lf 139654889996480) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 109960827043856) (lf 99517145063557) (lf 99517145063557)) (node (lf 3959857197) (lf 123157785346106) (lf 3959857197) (lf 3959857197)) (node (lf 1728715) (lf 1071961174314958860) (lf 1728715) (lf 1728715))) (node (node (lf 13624500363) (lf 3195205) (lf 13624500363) (lf 13624500363)) (node (lf 129205167022219) (lf 1008898681950502940) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302198343) (lf 950356287794053132) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 114360350015526) (lf 7315693637) (lf 7315693637))) (node (node (lf 97316511015049) (lf 3539327) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 9371720695450234617886) (lf 11879686289) (lf 11879686289)) (node (lf 8707800064226900869260) (lf 1044957720237375526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726061) (lf 6789203550022498926628) (lf 15906726061) (lf 15906726061))) (node (node (lf 31337759285257) (lf 927851487487967304) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015777091763) (lf 102266124582956) (lf 105015777091763) (lf 105015777091763)) (node (lf 134704738771141) (lf 8560027915313891016712) (lf 134704738771141) (lf 134704738771141)) (lf 139104664461493))) (node (node (node (lf 11208351879) (lf 3375385) (lf 11208351879) (lf 11208351879)) (node (lf 819747502366670982) (lf 1134990677302804504) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 11658900736126495391788) (lf 9372081002112122585152) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 6241755165) (lf 9002776797980024717326) (lf 6241755165) (lf 6241755165))) (node (node (lf 774698310208405636) (lf 3359063) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288703013) (lf 1008905279020367900) (lf 3288703013) (lf 3288703013)) (node (lf 99135164195684672269221896) (lf 1004400582968360974) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 107763951239216) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 1597468) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 8265069173412979130398) (lf 133603213615283) (lf 133603213615283)) (node (lf 8191291231262545068174) (lf 1044957720908464176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735147) (lf 8560081975002093977638) (lf 8523735147) (lf 8523735147))) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 8707655911099364409352) (lf 974871) (lf 974871)) (lf 17114783927)))) (node (node (node (node (lf 1106053) (lf 8389615733) (lf 1106053) (lf 1106053)) (node (lf 1288081172555055118) (lf 6346391609265000529936) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 106115288703145) (lf 9372080995515052818484) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385241) (lf 96766418878476) (lf 5973385241) (lf 5973385241))) (node (node (lf 110511187370119) (lf 3162407) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999397) (lf 102264782405656) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691389105) (lf 123159530176596) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457348696) (lf 6567806583544469602324) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 113810124972175) (lf 3211625) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062946280693858444) (lf 13690830876) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893197963) (lf 14966784056) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 15839248492) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108257235091) (lf 13087637548) (lf 117108257235091) (lf 117108257235091)) (node (lf 7852204085) (lf 8264979106917989695528) (lf 7852204085) (lf 7852204085)) (node (lf 114912858316945) (lf 1071984269629177960) (lf 114912858316945) (lf 114912858316945)) (node (lf 15906709681) (lf 936853187909517360) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 872488965) (lf 17114718399) (lf 872488965) (lf 872488965)) (node (lf 1368227) (lf 9371756716550672252944) (lf 1368227) (lf 1368227)) (node (lf 102816351084699) (lf 138550679928886) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007691) (lf 7231889365801174908940) (lf 1007691) (lf 1007691))) (node (node (lf 1006739467) (lf 3178809) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 756691601501437980) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840344261) (lf 1004410478170505224) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 12752027684) (lf 1990891) (lf 1990891))) (node (node (lf 26939175837705) (lf 3219847) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477613) (lf 7084306415907579953182) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871693) (lf 1004403882979688484) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 6789167521225479897124) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691175943) (lf 12483584058) (lf 3691175943) (lf 3691175943)) (node (lf 1098979476296319140) (lf 113260972589096) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 15101206673) (lf 90169080578056) (lf 15101206673) (lf 15101206673)) (node (lf 16846315699) (lf 1071984267414585448) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 113259361976336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389091373) (lf 9372080998813587701818) (lf 8389091373) (lf 8389091373)) (node (lf 1663131) (lf 91268994875406) (lf 1663131) (lf 1663131))) (node (node (lf 15944059559941) (lf 3424585) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 810742494416699420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15503843527) (lf 122608298328076) (lf 15503843527) (lf 15503843527)) (node (lf 6778560549) (lf 96768432144426) (lf 6778560549) (lf 6778560549))) (node (node (lf 114910844559501) (lf 13087473688) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460881) (lf 9297969747952281223198) (lf 12953460881) (lf 12953460881)) (node (lf 1695823) (lf 1004399485335765034) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 1044939578161299492) (lf 16980484325) (lf 16980484325))) (node (node (lf 10330573028832560988168) (lf 13691805772) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015777091751) (lf 8265042159511796252716) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 6789149491433807593480) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041812513980596))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 6641584554839210524696) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140200686117051) (lf 9371900862525073948744) (lf 140200686117051) (lf 140200686117051)) (node (lf 16980386013) (lf 8707655914397899292686) (lf 16980386013) (lf 16980386013))) (node (node (lf 918828891447050372) (lf 3391835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3020201997) (lf 1008906378532012060) (lf 3020201997) (lf 3020201997)) (node (lf 119310502109321) (lf 1044957718626762766) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 130853695766576) (lf 16040927463) (lf 16040927463))) (node (node (lf 12013756563) (lf 13087522846) (lf 12013756563) (lf 12013756563)) (node (lf 133603213598867) (lf 9371900839435329765406) (lf 133603213598867) (lf 133603213598867)) (node (lf 1712209) (lf 1099000916437008432) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 8560118003799113007142) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080595979) (lf 17047249022) (lf 2080595979) (lf 2080595979)) (node (lf 31339772813337) (lf 102266661453876) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777863) (lf 1044939576282251272) (lf 1777863) (lf 1777863)) (lf 8523849851)))) (node (node (node (node (lf 1597573) (lf 16980599021) (lf 1597573) (lf 1597573)) (node (lf 105014032031887) (lf 7084306408210998558736) (lf 105014032031887) (lf 105014032031887)) (node (lf 864792845495992488) (lf 7822284278442500816950) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101272277) (lf 114358605185036) (lf 15101272277) (lf 15101272277))) (node (node (lf 110510650499205) (lf 3359023) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128457) (lf 7600959361861928157208) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115624272048) (lf 139653010145376) (lf 106115624272048) (lf 106115624272048)) (node (lf 843877) (lf 6789194534027151147028) (lf 843877) (lf 843877))) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288653839) (lf 1135020364117164060) (lf 3288653839) (lf 3288653839)) (node (lf 42336231399437) (lf 14966882372) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241449) (lf 129755526299716) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136316053) (lf 12080930868) (lf 117110136316053) (lf 117110136316053)) (node (lf 7852171285) (lf 7379562412976084877352) (lf 7852171285) (lf 7852171285)) (node (lf 15101206735) (lf 76974940848136) (lf 15101206735) (lf 15101206735)) (node (lf 1908945) (lf 8707746005082144538672) (lf 1908945) (lf 1908945)))) (node (node (node (lf 2483134469) (lf 17114833089) (lf 2483134469) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 8264979093723850162192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1126004372998078618) (lf 105565599039546) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827037) (lf 855780695619272716) (lf 1827037) (lf 1827037))) (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 8560081976655523119240) (lf 10603446300) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125908377247941) (lf 1004380791624548364) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 129753378816036) (lf 1990819) (lf 1990819))) (node (node (lf 10035244958226898321416) (lf 3441021) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362477585) (lf 92369580261406) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301325) (lf 1044957720103157796) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 6567833613938326896676) (lf 1941613) (lf 1941613))) (node (node (lf 12282175639) (lf 954868679756480547) (lf 12282175639) (lf 12282175639)) (node (lf 1499191) (lf 9298167911833444024360) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 101164197019656) (lf 1728707) (lf 1728707)) (lf 68727329300565))) (node (node (node (lf 1006706695) (lf 3293449) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 138548129792016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8389140533) (lf 112163071557696) (lf 8389140533) (lf 8389140533)) (node (lf 6510321749) (lf 12751847438) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217805837) (lf 3408207) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703019) (lf 927836086473162780) (lf 3288703019) (lf 3288703019)) (node (lf 1646665) (lf 1062972117002059788) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 107763548586026) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638247921714299016) (lf 94568939094044) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92484965266054652776169490) (lf 102265185058846) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100948774286038799349235726) (lf 1062972119015325738) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484269) (lf 8781695104366632828964) (lf 16980484269) (lf 16980484269))) (node (node (lf 119307280490633) (lf 14228676692) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642841239) (lf 112161729380396) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 8781397851398063046664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1135041811574325428))) (node (node (node (lf 40133852209157) (lf 3359007) (lf 40133852209157) (lf 40133852209157)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911309471) (lf 9372081006510169096264) (lf 105015911309471) (lf 105015911309471)) (node (lf 1135030266232471756) (lf 93468420816916) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 1140973575) (lf 3408225) (lf 1140973575) (lf 1140973575)) (node (lf 97318390292621) (lf 918836583665713180) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 1004392886789505044) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 129754318340146) (lf 16577847527) (lf 16577847527))) (node (node (lf 29138736029715) (lf 878307491728326696) (lf 29138736029715) (lf 29138736029715)) (node (lf 8929061900174174208146) (lf 139648580960286) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 122608298688568) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 6789194546121779052586) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550660251) (lf 9297843639466133225488) (lf 12550660251) (lf 12550660251)) (node (lf 35737953542185) (lf 9371846808334429126708) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023635) (lf 6493893502061884063756) (lf 2023635) (lf 2023635)) (lf 8523833403)))) (node (node (node (node (lf 1597575) (lf 1139548161054703836) (lf 1597575) (lf 1597575)) (node (lf 999903581552459918) (lf 92368640737296) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 864792845361676440) (lf 112162400469046) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101272217) (lf 6272631652368769122316) (lf 15101272217) (lf 15101272217))) (node (node (lf 110512261177481) (lf 3162419) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402149) (lf 9298077831044803428376) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630403) (lf 14966390792) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 9002812830075578630164) (lf 1925349) (lf 1925349))) (node (node (lf 927828394254614662) (lf 3482023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449436175) (lf 1135030259721961500) (lf 7449436175) (lf 7449436175)) (node (lf 59928551661581) (lf 15839518828) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 6272640672762163413028) (lf 7315742763) (lf 7315742763))) (node (node (lf 954862087250813074) (lf 1144013272338382900) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 99517816152213) (lf 105564391079976) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 8559919828922833928200) (lf 14027432137) (lf 14027432137)) (node (lf 1990771) (lf 936853188446388280) (lf 1990771) (lf 1990771)))) (node (node (node (lf 9463472261) (lf 2072801) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 7600923328666862616592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362559541) (lf 9298077849736501100602) (lf 4362559541) (lf 4362559541)) (node (lf 1810587) (lf 8707655913298387664908) (lf 1810587) (lf 1810587))) (node (node (lf 10403045515) (lf 3473729) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 864783491727163420) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 950349690724188172) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 97867675353126) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389090457605734408) (lf 3408255) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 97318390276241) (lf 7527046288075924013086) (lf 97318390276241) (lf 97318390276241)) (node (lf 130305886822541) (lf 1004396186532397094) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429720636300764741676) (lf 7674638258362913259556) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 12282224791) (lf 12886237248) (lf 12282224791) (lf 12282224791)) (node (lf 11437512781245968695318) (lf 9372080988917983051816) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 64327135043605) (lf 6125057697579801018376) (lf 64327135043605) (lf 64327135043605)) (lf 139104664576213))) (node (node (node (lf 10134560903) (lf 3457297) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 810731499300290584) (lf 100616656707719) (lf 100616656707719)) (node (lf 3557138461) (lf 9298113881832055013440) (lf 3557138461) (lf 3557138461)) (node (lf 6241820749) (lf 130851414065166) (lf 6241820749) (lf 6241820749))) (node (node (lf 95117487743109) (lf 3375445) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964965) (lf 1144008871808172060) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 1004392886386851854) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 130853293113386) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 123156241842204) (lf 1204243) (lf 1204243)) (node (lf 102816619602099) (lf 7822320294045380313118) (lf 102816619602099) (lf 102816619602099)) (node (lf 113813078204559) (lf 116011228856368) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 6789194543922755797030) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 972878684850667668) (lf 15033983072) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 974931) (lf 855780695350837256) (lf 974931) (lf 974931)) (lf 8523800631))) (node (node (node (lf 40134926082057) (lf 3490079) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 98966247473176) (lf 57727649128487) (lf 57727649128487)) (node (lf 864796144299327646) (lf 138552156323916) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778271) (lf 12751896596) (lf 778271) (lf 778271))) (node (node (lf 2080497675) (lf 3514795) (lf 2080497675) (lf 2080497675)) (node (lf 130303739125901) (lf 918839882200645660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1062972117538930708) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 114361557975096) (lf 15503777959) (lf 15503777959))) (node (node (lf 46731190542357) (lf 11275624488) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638579221) (lf 8264952085320225423400) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388905489) (lf 1099000916973879352) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040960233) (lf 8560081977201117233194) (lf 16040960233) (lf 16040960233))) (node (node (lf 15944730714125) (lf 837748699420655632) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511056563710617616408) (lf 116560312827956) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1826967) (lf 6272559594774731063308) (lf 1826967) (lf 1826967)) (lf 16980598971))))) (node (node (node (node (node (lf 155653) (lf 16846250171) (lf 155653) (lf 155653)) (node (lf 1302559) (lf 1008885487810871312) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 9371954894725486215220) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 90169349013516) (lf 1777753) (lf 1777753))) (node (node (lf 84122371432583) (lf 3260709) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786647049) (lf 7822239225953552613400) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 138552290541646) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 9002749779680795328532) (lf 1843297) (lf 1843297))) (node (node (lf 113809185431691) (lf 3260771) (lf 113809185431691) (lf 113809185431691)) (node (lf 1062946280693907620) (lf 13422362652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15772262603) (lf 14966669354) (lf 15772262603) (lf 15772262603)) (node (lf 13282128667113555558440) (lf 13154893892) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46732801122309) (lf 11543085091) (lf 46732801122309) (lf 46732801122309)) (node (lf 64324987412501) (lf 7084387486198430908456) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858317001) (lf 1062972120760156228) (lf 114912858317001) (lf 114912858317001)) (node (lf 1958097) (lf 6789203556619568693296) (lf 1958097) (lf 1958097)))) (node (node (node (lf 1597587) (lf 14093884496544902529118) (lf 1597587) (lf 1597587)) (node (lf 352291) (lf 8264952072126085890064) (lf 352291) (lf 352291)) (node (lf 138001528610995) (lf 9371900852629469298742) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 8560036924712169029644) (lf 761883) (lf 761883))) (node (node (lf 7379454317793297612932) (lf 3424567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716705222821) (lf 138548666662936) (lf 101716705222821) (lf 101716705222821)) (node (lf 97926681079912863791333380) (lf 1004400582565707784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 96768029491236) (lf 1990887) (lf 1990887))) (node (node (lf 26939175854089) (lf 3252619) (lf 26939175854089) (lf 26939175854089)) (node (lf 1360147563826954254) (lf 6641584558137745408030) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 114912724082829) (lf 950356289404665892) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 8560036937906308562980) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (node (lf 134702591025301) (lf 7822320299542938452008) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 8559928836122088685576) (lf 15101206729) (lf 15101206729)) (node (lf 16443662515) (lf 1062963874020294736) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 9298059812248247402512) (lf 125906229469349) (lf 125906229469349)) (node (lf 3959857181) (lf 9298167921729048674362) (lf 3959857181) (lf 3959857181)) (node (lf 2056403) (lf 6272559595874242691086) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 837764100167843978) (lf 11274616860) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893181639) (lf 1004399483322499084) (lf 13893181639) (lf 13893181639)) (node (lf 7315693605) (lf 127554489745446) (lf 7315693605) (lf 7315693605))) (node (node (lf 114908697059465) (lf 756694357259911184) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751733905) (lf 7084360459103108497438) (lf 106114751733905) (lf 106114751733905)) (node (lf 8707854109071898132620) (lf 1062972118746890278) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639757) (lf 9002812838871671652388) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10330428896601853558792) (lf 13423370312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107957927) (lf 105564659515436) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307415701) (lf 8781388844198808289288) (lf 119311307415701) (lf 119311307415701)) (lf 139104664330421))) (node (node (node (lf 13355835527) (lf 3408153) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981128999074) (lf 6198817661073102192664) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 11658900732827557789724) (lf 113263120072776) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 8389369885) (lf 855780695753490446) (lf 8389369885) (lf 8389369885))) (node (node (lf 918813498284261508) (lf 3424599) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3288702989) (lf 12080021532) (lf 3288702989) (lf 3288702989)) (node (lf 128106595147973) (lf 1004403881503293454) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 114361021104176) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403094675) (lf 10603487262) (lf 10403094675) (lf 10403094675)) (node (lf 133602810945683) (lf 113260301500446) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125297806) (lf 1062972119417978928) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449960527) (lf 8707655927592038826022) (lf 7449960527) (lf 7449960527))) (node (node (lf 2080612379) (lf 17046683683) (lf 2080612379) (lf 2080612379)) (node (lf 1515577) (lf 9371765743541136310324) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 8781442887394336833544) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16577781943)))) (node (node (node (node (lf 1138821) (lf 8389566573) (lf 1138821) (lf 1138821)) (node (lf 1288081172555022350) (lf 6641539514444890226704) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115288703129) (lf 8264979114614571089974) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288969) (lf 101164465455116) (lf 6510288969) (lf 6510288969))) (node (node (lf 110512261111943) (lf 3326247) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 9297996766251510611992) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575609) (lf 138552693194836) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 6789167512429386874900) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 113810124955787) (lf 3309929) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288686631) (lf 1135019264605519900) (lf 3288686631) (lf 3288686631)) (node (lf 8634004080183119200394) (lf 1728702) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257833) (lf 15973466222) (lf 15638257833) (lf 15638257833))) (node (node (lf 117110136283283) (lf 819754099167117364) (lf 117110136283283) (lf 117110136283283)) (node (lf 64325255864341) (lf 102265856147496) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085573321) (lf 1071986468652433516) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941713) (lf 1044939578966605872) (lf 1941713) (lf 1941713)))) (node (node (node (lf 1409359877) (lf 9408965512754617893054) (lf 1409359877) (lf 1409359877)) (node (lf 1400995) (lf 100065222246416) (lf 1400995) (lf 1400995)) (node (lf 138001260109995) (lf 139650191573046) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 8707628891700623392780) (lf 614427) (lf 614427))) (node (node (lf 2885787659) (lf 3244349) (lf 2885787659) (lf 2885787659)) (node (lf 128104447385737) (lf 774706000279355420) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713432342661) (lf 1044957718224109576) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 107763145932836) (lf 1925315) (lf 1925315))) (node (node (lf 44531361882121) (lf 3375485) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288702993) (lf 7379454321087469649950) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 122608298524708) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 7674611236765148987428) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268893331) (lf 12482797626) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319124) (lf 116559507521576) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8265082710607389065360) (lf 93467615510536) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9224480056519836713138))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 9298086833846011674640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8389091357) (lf 7527172407557188288576) (lf 8389091357) (lf 8389091357)) (node (lf 2056347) (lf 93468018163726) (lf 2056347) (lf 2056347))) (node (node (lf 24740957921293) (lf 3391821) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053944578863022218) (lf 837764092583575580) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893165191) (lf 1004410478438940684) (lf 13893165191) (lf 13893165191)) (node (lf 15906709733) (lf 97867943788586) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559497) (lf 1134996726496591896) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446778294416) (lf 100066161770526) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 61028331806791) (lf 1004403883382341674) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906676941) (lf 1062953976670814244) (lf 15906676941) (lf 15906676941))) (node (node (lf 10330573028832560971784) (lf 13825761358) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105015777091735) (lf 109962706092076) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 855775197792616456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135041812513849524))) (node (node (node (lf 1122313) (lf 3375389) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 6862945483724127797272) (lf 1384489) (lf 1384489)) (node (lf 106115691372703) (lf 123158724870216) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832804045) (lf 9002803819577788989454) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828891648401540) (lf 3440987) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7315234853) (lf 12214255644) (lf 7315234853) (lf 7315234853)) (node (lf 128106595131529) (lf 1062972117136277518) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 101167015591986) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 1135014319085289502) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6863008549520194945170) (lf 123155906297886) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 1004403883919212594) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 1044939578295517222) (lf 16040943823) (lf 16040943823))) (node (node (lf 3959676955) (lf 6346364587667236257808) (lf 3959676955) (lf 3959676955)) (node (lf 35737953558569) (lf 9371783757939645825076) (lf 35737953558569) (lf 35737953558569)) (node (lf 2023641) (lf 8560226073697495678984) (lf 2023641) (lf 2023641)) (lf 8389615675)))) (node (node (node (node (lf 1138823) (lf 139105067245805) (lf 1138823) (lf 1138823)) (node (lf 105014031999119) (lf 7379454313390888255504) (lf 105014031999119) (lf 105014031999119)) (node (lf 864792845495992472) (lf 105565330604086) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564368585) (lf 127552744914956) (lf 14564368585) (lf 14564368585))) (node (node (lf 92919001325701) (lf 3457327) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 109961363914776) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 139654889193596) (lf 565315) (lf 565315)) (node (lf 942183) (lf 8707655917696434176020) (lf 942183) (lf 942183))) (node (node (lf 927820697673220230) (lf 3260781) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449485351) (lf 14227767324) (lf 7449485351) (lf 7449485351)) (node (lf 59928820162629) (lf 14966980688) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638012073) (lf 129756331606096) (lf 15638012073) (lf 15638012073))) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 7600923341861002149928) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085573265) (lf 6124949611188743929864) (lf 123709085573265) (lf 123709085573265)) (node (lf 1908913) (lf 9003074054247129382960) (lf 1908913) (lf 1908913)))) (node (node (node (lf 2483200005) (lf 2089185) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044227608610) (lf 102264245534736) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1126004372998013082) (lf 9298023806540972556346) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810643) (lf 7231916387398939181068) (lf 1810643) (lf 1810643))) (node (node (lf 10403029131) (lf 3375425) (lf 10403029131) (lf 10403029131)) (node (lf 8560118005452542083208) (lf 810740295393411100) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117111747289221) (lf 1004384090159480844) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 134151425392676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389073414974177288) (lf 3506557) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 9297915704756752678942) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306155323533) (lf 1062972118612672548) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 6789194542823244169252) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671546515) (lf 954868679756505152) (lf 10671546515) (lf 10671546515)) (node (lf 31339772796967) (lf 9371954888128416448552) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 114358336749576) (lf 1990867) (lf 1990867)) (lf 68727329169461))) (node (node (node (lf 2617319431) (lf 3326217) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 139647641436176) (lf 1368103) (lf 1368103)) (node (lf 4362444829) (lf 113262583201856) (lf 4362444829) (lf 4362444829)) (node (lf 6510321741) (lf 107761669537806) (lf 6510321741) (lf 6510321741))) (node (node (lf 95117487743115) (lf 3457359) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131661) (lf 954857684640038940) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535120453701) (lf 1071979316256817164) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 114360618450986) (lf 16443613413) (lf 16443613413))) (node (node (lf 936845489248256140) (lf 102265520603164) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 92487031319406406334308386) (lf 7600923336363444011038) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100949364644900102929465358) (lf 1071979318270083114) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 8781713118765142343716) (lf 15906480301) (lf 15906480301))) (node (node (lf 119309428007049) (lf 15033172003) (lf 119309428007049) (lf 119309428007049)) (node (lf 135802505322675) (lf 8265069181109560524844) (lf 135802505322675) (lf 135802505322675)) (node (lf 729159) (lf 6494019600652427411464) (lf 729159) (lf 729159)) (lf 2023543))) (node (node (node (lf 22541666230281) (lf 3408159) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 9297915701458217795608) (lf 57727112241189) (lf 57727112241189)) (node (lf 140200551866551) (lf 9298086866831360507980) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 96766955749396) (lf 794719) (lf 794719))) (node (node (lf 2080514063) (lf 3440993) (lf 2080514063) (lf 2080514063)) (node (lf 130304007577771) (lf 1008908577555300380) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 1004396185324437524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 134152364916786) (lf 16040911047) (lf 16040911047))) (node (node (lf 46731190509587) (lf 900812295390167080) (lf 46731190509587) (lf 46731190509587)) (node (lf 8929061901273685835922) (lf 9372080983420424912926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 1044957721445335096) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773485263) (lf 855780697632538666) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12550627475) (lf 756683904920027152) (lf 12550627475) (lf 12550627475)) (node (lf 35737953542169) (lf 112162266251316) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 855762003921321996) (lf 1728663) (lf 1728663)) (lf 8255332411)))) (node (node (node (node (lf 1204363) (lf 2089087) (lf 1204363) (lf 1204363)) (node (lf 999903581552427150) (lf 8264916043329066860560) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1531963) (lf 7822347328837284118582) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 6493992581253686394892) (lf 14564270233) (lf 14564270233))) (node (node (lf 110512261243017) (lf 3227955) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 113259898847256) (lf 97318121824393) (lf 97318121824393)) (node (lf 1663171) (lf 1004392885984198664) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9002839851673342902292) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3178869) (lf 1187857) (lf 1187857)) (node (lf 7449403407) (lf 1144037459110920220) (lf 7449403407) (lf 7449403407)) (node (lf 100344827939109294114947140) (lf 15973736558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960523) (lf 6494001601647080685604) (lf 7449960523) (lf 7449960523))) (node (node (lf 954862087049461892) (lf 864791188308672547) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573477) (lf 9298023796645367906344) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724066449) (lf 78074452492296) (lf 114912724066449) (lf 114912724066449)) (node (lf 8255348851) (lf 1062953978012991544) (lf 8255348851) (lf 8255348851)))) (node (node (node (lf 10000343173) (lf 2072769) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 105562780467216) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362559533) (lf 113262180548666) (lf 4362559533) (lf 4362559533)) (node (lf 1827019) (lf 9002803818478277361676) (lf 1827019) (lf 1827019))) (node (node (lf 11476787339) (lf 3506497) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 900812289282998300) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670170696942895236) (lf 1004392886252634124) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 101166210285606) (lf 7047258181) (lf 7047258181))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686313) (lf 7600833264370896437278) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629901) (lf 1004399485067329574) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824868412175078228012) (lf 8560081973902582349860) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282159239) (lf 12885450816) (lf 12282159239) (lf 12282159239)) (node (lf 93696104703966975552176150) (lf 98967589650476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726248130400632900) (lf 6493992579054663139336) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664576181))) (node (node (node (lf 11208302727) (lf 3522833) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 900803493189877784) (lf 127005875314855) (lf 127005875314855)) (node (lf 8389042221) (lf 123158187999296) (lf 8389042221) (lf 8389042221)) (node (lf 8389369941) (lf 6493992582353198022670) (lf 8389369941) (lf 8389369941))) (node (node (lf 112709673787525) (lf 3391829) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020251149) (lf 819754091852234780) (lf 3020251149) (lf 3020251149)) (node (lf 57729259970569) (lf 1004393985898496014) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 134151828045866) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422724115) (lf 286748) (lf 3422724115) (lf 3422724115)) (node (lf 100617462112403) (lf 109961766567966) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717199) (lf 122608298623024) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127393965) (lf 855780697364103206) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7969822186296669536392) (lf 16912449571) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651925142) (lf 138550008840236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778263) (lf 7231916385199915925512) (lf 778263) (lf 778263)) (lf 17114783987))) (node (node (node (lf 79791760605864921497911300) (lf 3522847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 9297969744653746339864) (lf 31338833174537) (lf 31338833174537)) (node (lf 1144019871287689398) (lf 139651667968076) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1843423) (lf 129752305074196) (lf 1843423) (lf 1843423))) (node (node (lf 2080497671) (lf 3539297) (lf 2080497671) (lf 2080497671)) (node (lf 97318390243469) (lf 954868679756480540) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 14161313828) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 127555697705016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46730922074117) (lf 11274838056) (lf 46730922074117) (lf 46730922074117)) (node (lf 64325255864371) (lf 98967321215016) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395921) (lf 122609506697296) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958125) (lf 9002803834970951778346) (lf 1958125) (lf 1958125))) (node (node (lf 1946378261) (lf 864770297587531792) (lf 1946378261) (lf 1946378261)) (node (lf 11511025036863824265240) (lf 9298113875234985246772) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2023623) (lf 6493920523659648335884) (lf 2023623) (lf 2023623)) (lf 17114816755))))) (node (node (node (node (node (lf 155655) (lf 9372081034555501134010) (lf 155655) (lf 155655)) (node (lf 10551960965571011592206) (lf 9663905808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288719513) (lf 138550545711156) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 91268860657676) (lf 6510288981) (lf 6510288981))) (node (node (lf 92918464454791) (lf 3309861) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128485) (lf 100065759117336) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362543153) (lf 139651802185806) (lf 4362543153) (lf 4362543153)) (node (lf 12986944728738600517712) (lf 6494001592850987663380) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 87420906365063) (lf 3309923) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062946280693907596) (lf 1135017065582231580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13758980235) (lf 14161412144) (lf 13758980235) (lf 13758980235)) (node (lf 1621353597059530792) (lf 13960200272) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 83418980840614172431630340) (lf 11544059948) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639461) (lf 7600896320263237877800) (lf 3825639461) (lf 3825639461)) (node (lf 123709085573325) (lf 1099000917779185732) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958065) (lf 8560118009296671146032) (lf 1958065) (lf 1958065)))) (node (node (node (lf 7158066364012550996100) (lf 17114816703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 417827) (lf 98965710602256) (lf 417827) (lf 417827)) (node (lf 105015911211163) (lf 123157516910646) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007699) (lf 6494019602851450667020) (lf 1007699) (lf 1007699))) (node (node (lf 7379454317793767399558) (lf 3506487) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121808009) (lf 139648178307096) (lf 97318121808009) (lf 97318121808009)) (node (lf 97926681115941660810297348) (lf 1004403881100640264) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 97867541135396) (lf 1892547) (lf 1892547))) (node (node (lf 44531361898505) (lf 3449251) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 6715371534432717832222) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 1004399484933111844) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 8781397866791225835556) (lf 16846282987) (lf 16846282987))) (node (node (lf 3691175955) (lf 864793393975787578) (lf 3691175955) (lf 3691175955)) (node (lf 134702322458773) (lf 109962437656616) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085524113) (lf 8707502788712033533960) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846348531) (lf 1071971073275052112) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 112159850332176) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389091381) (lf 138550948364346) (lf 8389091381) (lf 8389091381)) (node (lf 1728667) (lf 6493920524759159963662) (lf 1728667) (lf 1728667))) (node (node (lf 1155085) (lf 3293509) (lf 1155085) (lf 1155085)) (node (lf 1053944578930204834) (lf 1134999473395925020) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503794375) (lf 1004403881369075724) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 129753513033766) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316510998665) (lf 13087408144) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953460905) (lf 8264952079822667284510) (lf 12953460905) (lf 12953460905)) (node (lf 8707854107422429315212) (lf 1071979318001647654) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 8560118002699601379364) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330573011789929414664) (lf 927853686511222860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107957911) (lf 7527172396562072010796) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771093) (lf 6272640657369000624136) (lf 134704738771093) (lf 134704738771093)) (lf 134705544077493))) (node (node (node (lf 11208417415) (lf 3424537) (lf 11208417415) (lf 11208417415)) (node (lf 1035920284480454790) (lf 6641539518842936737816) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691405495) (lf 116561655005256) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305045) (lf 7231916388498450808846) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046280383705464964) (lf 3490135) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7315267629) (lf 1144013269854748700) (lf 7315267629) (lf 7315267629)) (node (lf 110514274869385) (lf 122608298344462) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 127555160834096) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 9298086841542593069086) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 1071979318672736304) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735143) (lf 7674647266661679644710) (lf 8523735143) (lf 8523735143))) (node (node (lf 3959660571) (lf 17046986878) (lf 3959660571) (lf 3959660571)) (node (lf 35737953558581) (lf 7379535397975390371892) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777875) (lf 8560117987306438590472) (lf 1777875) (lf 1777875)) (lf 1144050111280365750)))) (node (node (node (node (lf 1204357) (lf 14020088513050675347548) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 7084261372214724771856) (lf 87421577519247) (lf 87421577519247)) (node (lf 101716973658265) (lf 102266795671606) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288921) (lf 12751831052) (lf 6510288921) (lf 6510288921))) (node (node (lf 84122371432581) (lf 3162411) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 7379562404179991855128) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575601) (lf 139652204838996) (lf 12953575601) (lf 12953575601)) (node (lf 1585320401457315920) (lf 9002776801278559600660) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 113810124955783) (lf 3342697) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288686607) (lf 1008919572671741980) (lf 3288686607) (lf 3288686607)) (node (lf 1679437) (lf 1827006) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 16376119412) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516071190661) (lf 1008905283517022260) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557072917) (lf 9297996775047603634216) (lf 3557072917) (lf 3557072917)) (node (lf 14027448521) (lf 1099008066416705644) (lf 14027448521) (lf 14027448521)) (node (lf 1941681) (lf 1062953977476120624) (lf 1941681) (lf 1941681)))) (node (node (node (lf 2483101701) (lf 2089213) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 9297978747454954586128) (lf 1466531) (lf 1466531)) (node (lf 855786745484361882) (lf 9372080996614564446262) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007643) (lf 9002776796880513089548) (lf 1007643) (lf 1007643))) (node (node (lf 2885804043) (lf 3277117) (lf 2885804043) (lf 2885804043)) (node (lf 6789194545579406164104) (lf 810734797835190300) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125908377215173) (lf 1062972116733624328) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 114360215797796) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398541) (lf 3391869) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477609) (lf 7600815249972386922526) (lf 4362477609) (lf 4362477609)) (node (lf 114912724033677) (lf 1004410480049553444) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 8560054952304818077732) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671562903) (lf 13087752250) (lf 10671562903) (lf 10671562903)) (node (lf 1098977826827436180) (lf 9298113868637915480104) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 696403) (lf 96766150443016) (lf 696403) (lf 696403)) (lf 2007157))) (node (node (node (lf 7231862348606289805445) (lf 3178761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 116557896908816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362510381) (lf 7822320312737077985344) (lf 4362510381) (lf 4362510381)) (node (lf 9224371956932425629850) (lf 96766553096206) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42333143965709) (lf 3457357) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 900814488306286620) (lf 1417261) (lf 1417261)) (node (lf 15503777927) (lf 1004417075508805644) (lf 15503777927) (lf 15503777927)) (node (lf 16443580645) (lf 101166478721066) (lf 16443580645) (lf 16443580645))) (node (node (lf 792713258540826760) (lf 89620801110044) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466419) (lf 9297978755151535980574) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 122608298573866) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676909) (lf 1071961175925571620) (lf 15906676909) (lf 15906676909))) (node (node (lf 101715094462601) (lf 13826023502) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505339063) (lf 7600977387255553949740) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 7674593206973476683784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1103514964915290292))) (node (node (node (lf 22541666164743) (lf 3391773) (lf 22541666164743) (lf 22541666164743)) (node (lf 26940786663461) (lf 7084306412609045069848) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117047) (lf 138551887888456) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353237) (lf 90169885884436) (lf 16980353237) (lf 16980353237))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 7315234829) (lf 1135007169977434140) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443769540) (lf 1071979316391034894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 12752142386) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 810740302842593320) (lf 1220629) (lf 1220629)) (node (lf 8929061901273753084066) (lf 9298167906335885885470) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412365) (lf 1044957721042681906) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718439) (lf 8560226090190170095654) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671579283) (lf 7084234350616960499728) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 8781695088973470040072) (lf 1777815) (lf 1777815)) (lf 8523833459)))) (node (node (node (node (lf 1204359) (lf 16980549869) (lf 1204359) (lf 1204359)) (node (lf 999886538786652302) (lf 7527028265980833103888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 833265998702641304) (lf 7822320307239519846454) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564368537) (lf 129751768203276) (lf 14564368537) (lf 14564368537))) (node (node (lf 92919001391241) (lf 3211569) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824421) (lf 9298059816646293913624) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 1004379691844468744) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 9002803822876323872788) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927828394321764490) (lf 3342701) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7449485327) (lf 1135023662652096540) (lf 7449485327) (lf 7449485327)) (node (lf 44535388872717) (lf 15571083368) (lf 44535388872717) (lf 44535388872717)) (node (lf 1049465172316979368) (lf 130855843250256) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 810731505810817156) (lf 13087703092) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 7822284270745919422504) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448465) (lf 6272523563778688778248) (lf 14027448465) (lf 14027448465)) (node (lf 1712305) (lf 8707691962986127622194) (lf 1712305) (lf 1712305)))) (node (node (node (lf 4630683653) (lf 2089153) (lf 4630683653) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 7379562399781945344016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1126002723126591642) (lf 109963645616186) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810635) (lf 7674638245168773726220) (lf 1810635) (lf 1810635))) (node (node (lf 11476770955) (lf 3408193) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034123400) (lf 819747494782369820) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8412670172896167502018) (lf 14161117196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 93469628776486) (lf 1876069) (lf 1876069))) (node (node (lf 10035389090457605750796) (lf 3359103) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11215908654132547092496) (lf 9371702681051725103134) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306960629957) (lf 1071979317867429924) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792429645) (lf 855780697229885476) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12282159251) (lf 1008911880586788928) (lf 12282159251) (lf 12282159251)) (node (lf 11437233557518980268054) (lf 138549740404776) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1728659) (lf 127552476479496) (lf 1728659) (lf 1728659)) (lf 13724936101522781798452))) (node (node (node (lf 2617368583) (lf 3391755) (lf 2617368583) (lf 2617368583)) (node (lf 3691323431) (lf 9372080975723843518480) (lf 3691323431) (lf 3691323431)) (node (lf 8389140525) (lf 9298086860234290741312) (lf 8389140525) (lf 8389140525)) (node (lf 8389402717) (lf 114358739402766) (lf 8389402717) (lf 8389402717))) (node (node (lf 112709673787531) (lf 3539279) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416811) (lf 1008900880973791260) (lf 59926672416811) (lf 59926672416811)) (node (lf 40136939708425) (lf 1099000914021089292) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 127554758180906) (lf 15906676933) (lf 15906676933))) (node (node (lf 936845489248256136) (lf 116559171977244) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929432590) (lf 1099000916034355242) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 6494019617145101828134) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 828746454143238280) (lf 15033720928) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 135802505322663) (lf 113261241024556) (lf 135802505322663) (lf 135802505322663)) (node (lf 974937) (lf 8560054936911655288840) (lf 974937) (lf 974937)) (lf 8523800691))) (node (node (node (lf 40133852274697) (lf 3440927) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061863) (lf 94568200896536) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200551866527) (lf 116561923440716) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 97866467393556) (lf 778319) (lf 778319))) (node (node (lf 43432789811215) (lf 3473761) (lf 43432789811215) (lf 43432789811215)) (node (lf 95119232770189) (lf 12482723868) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 950356288330924052) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 12752191544) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944596496389) (lf 1008898686447255592) (lf 15944596496389) (lf 15944596496389)) (node (lf 1482805) (lf 94569274638376) (lf 1482805) (lf 1482805)) (node (lf 53331750412305) (lf 1062972119954849848) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773452495) (lf 7231916403891613597738) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12550627467) (lf 774698303697944592) (lf 12550627467) (lf 12550627467)) (node (lf 31339638497305) (lf 9371864822732938641460) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827015) (lf 7674485122781442850828) (lf 1827015) (lf 1827015)) (lf 16980599027)))) (node (node (node (node (lf 1335435) (lf 1720444884832141406) (lf 1335435) (lf 1335435)) (node (lf 8191210140077751713934) (lf 94567664025616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3959840811) (lf 113261912113206) (lf 3959840811) (lf 3959840811)) (node (lf 1008925627771322520) (lf 8707601870102859120652) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 6198790635083801870468) (lf 3309875) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 9298086838244058185752) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 1004393985495842824) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 936853186030469140) (lf 1876163) (lf 1876163))) (node (node (lf 9346855575561) (lf 3195253) (lf 9346855575561) (lf 9346855575561)) (node (lf 1360113478563840014) (lf 16912449564) (lf 1360113478563840014) (lf 1360113478563840014)) (node (lf 100344237589254090412032012) (lf 16376291444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 6789149506826970382372) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087250813060) (lf 12214255651) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 134702322573461) (lf 9371810772940340330536) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206733) (lf 6051171642093026263048) (lf 15101206733) (lf 15101206733)) (node (lf 7852679219) (lf 1098982775032021048) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11074084997) (lf 16980385985) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 9298023783451228373008) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362559517) (lf 9298086856935755857978) (lf 4362559517) (lf 4362559517)) (node (lf 2056415) (lf 6789203536828359393292) (lf 2056415) (lf 2056415))) (node (node (lf 13624270987) (lf 3522881) (lf 13624270987) (lf 13624270987)) (node (lf 102815948431499) (lf 918826688060915740) (lf 102815948431499) (lf 102815948431499)) (node (lf 8412670172895966150788) (lf 1004393985764278284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 12752044070) (lf 7047258149) (lf 7047258149))) (node (node (lf 97316511015053) (lf 3473791) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 8264916051025648255006) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 1004403883113906214) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484331) (lf 8707655926492527198244) (lf 16980484331) (lf 16980484331))) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512781245968597014) (lf 9371756731943835041836) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 102762089264516544363790356) (lf 6789140484234552836104) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 134706483601589))) (node (node (node (lf 13355786375) (lf 3178773) (lf 13355786375) (lf 13355786375)) (node (lf 127004935774343) (lf 1008889885857382424) (lf 127004935774343) (lf 127004935774343)) (node (lf 8389042205) (lf 138551351017536) (lf 8389042205) (lf 8389042205)) (node (lf 6241820701) (lf 6494001589552452780046) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552868493) (lf 3424597) (lf 112711552868493) (lf 112711552868493)) (node (lf 7315234859) (lf 837768490630152220) (lf 7315234859) (lf 7315234859)) (node (lf 57729796874249) (lf 1004396184921784334) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 101166881374256) (lf 15369543845) (lf 15369543845))) (node (node (lf 3422740499) (lf 1335324) (lf 3422740499) (lf 3422740499)) (node (lf 133602945179827) (lf 112160789856286) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 950367285326413872) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298226494919463764140) (lf 7231916401692590342182) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 972878684850667656) (lf 16912769148) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076626847213796245654) (lf 139649520484396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 7674638242969750470664) (lf 974919) (lf 974919)) (lf 16577880247))) (node (node (node (lf 79791760605869319544422404) (lf 3178789) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 7379517368183718068248) (lf 57728185999399) (lf 57728185999399)) (node (lf 1144019871287689374) (lf 9372081008709192351820) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1827023) (lf 134150351650836) (lf 1827023) (lf 1827023))) (node (node (lf 5301723143) (lf 3162467) (lf 5301723143) (lf 5301723143)) (node (lf 130304007577741) (lf 12885426204) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181279307) (lf 14966620196) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 129754720993336) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 13087604776) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187621) (lf 7084369471799921393704) (lf 3557187621) (lf 3557187621)) (node (lf 53331750363153) (lf 127558315655272) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960209) (lf 6789203553321033809962) (lf 16040960209) (lf 16040960209))) (node (node (lf 1946378253) (lf 900799095143366672) (lf 1946378253) (lf 1946378253)) (node (lf 106115288719541) (lf 9371900851529957670964) (lf 106115288719541) (lf 106115288719541)) (node (lf 1630359) (lf 6567707499954620760076) (lf 1630359) (lf 1630359)) (lf 17114816747))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 2072701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1288081172555055126) (lf 6198817656675055681552) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 101717107875993) (lf 139650057355316) (lf 101717107875993) (lf 101717107875993)) (node (lf 5973385289) (lf 93467883945996) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001325703) (lf 3326245) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 9297978751853001097240) (lf 31338833158153) (lf 31338833158153)) (node (lf 175926222979120) (lf 9372081009808703979598) (lf 175926222979120) (lf 175926222979120)) (node (lf 12986944728738600517712) (lf 6494019607249497178132) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113809185431687) (lf 3178857) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062944631225090188) (lf 954875276826345500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772278987) (lf 14966718512) (lf 15772278987) (lf 15772278987)) (node (lf 1621353596925313064) (lf 15570813032) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 99516071190675) (lf 11543273516) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639445) (lf 7822257249148155150376) (lf 3825639445) (lf 3825639445)) (node (lf 14027448525) (lf 1062977070374420584) (lf 14027448525) (lf 14027448525)) (node (lf 1941737) (lf 8707691961886615994416) (lf 1941737) (lf 1941737)))) (node (node (node (lf 1089541) (lf 17114783935) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 9297969740255699828752) (lf 1351843) (lf 1351843)) (node (lf 138001528610987) (lf 9298167919530025418806) (lf 138001528610987) (lf 138001528610987)) (node (lf 679963) (lf 6789167508031340363788) (lf 679963) (lf 679963))) (node (node (lf 7379454317793767399556) (lf 3522871) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104984289445) (lf 9372080980121890029592) (lf 128104984289445) (lf 128104984289445)) (node (lf 117111747322053) (lf 122608298295304) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 101166076067876) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398543) (lf 3187075) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288703017) (lf 6862945487022662680606) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 1004400584444756004) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 6494019616045590200356) (lf 16040943819) (lf 16040943819))) (node (node (lf 3691241495) (lf 12482723875) (lf 3691241495) (lf 3691241495)) (node (lf 828761849185206420) (lf 112161460944936) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14027399313) (lf 81372987424776) (lf 14027399313) (lf 14027399313)) (node (lf 16577880243) (lf 1098992671039324240) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 11074183301) (lf 11074183301)) (node (lf 125906229502117) (lf 9298077826646756917264) (lf 125906229502117) (lf 125906229502117)) (node (lf 3959791645) (lf 139650460008506) (lf 3959791645) (lf 3959791645)) (node (lf 2056395) (lf 90169483231246) (lf 2056395) (lf 2056395))) (node (node (lf 15944059559947) (lf 3342661) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053936882281627786) (lf 1144006672784883740) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512007) (lf 116011228561420) (lf 13490512007) (lf 13490512007)) (node (lf 7852564517) (lf 130853024677926) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697043081) (lf 819744752580083736) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879653521) (lf 98966650126366) (lf 11879653521) (lf 11879653521)) (node (lf 8707854109071898083468) (lf 1099000915765919782) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 9002839860469435924516) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330573028832560988180) (lf 13691543628) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802102669491) (lf 7600959372857044434988) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 6494001586253917896712) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513980628))) (node (node (node (lf 13356032135) (lf 3473689) (lf 13356032135) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 86871619387416) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691405471) (lf 9298113886230101524552) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305037) (lf 7674638246268285353998) (lf 15101305037) (lf 15101305037))) (node (node (lf 918828891648401546) (lf 3359067) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 59926672416781) (lf 918834384642424860) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 1004417075643023374) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 129754184122416) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 133603213631667) (lf 116558836432926) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 1098994319367241776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 855785095410679846) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080595987) (lf 17046683715) (lf 2080595987) (lf 2080595987)) (node (lf 31339772813353) (lf 8264979113515059462196) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827033) (lf 936853185225162760) (lf 1827033) (lf 1827033)) (lf 2056315)))) (node (node (node (node (lf 1335429) (lf 16980599029) (lf 1335429) (lf 1335429)) (node (lf 105014032031895) (lf 86871082516496) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115288604825) (lf 9297996782744185028662) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 107761535320076) (lf 5973286937) (lf 5973286937))) (node (node (lf 92918464454789) (lf 3309867) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 105563317338136) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953526449) (lf 138553498501216) (lf 12953526449) (lf 12953526449)) (node (lf 1013431976714764496) (lf 6567833605142233874452) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 711647915559436422) (lf 3178861) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449485355) (lf 13825064988) (lf 7449485355) (lf 7449485355)) (node (lf 44535388921869) (lf 14161576004) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638241481) (lf 114362363281476) (lf 15638241481) (lf 15638241481))) (node (node (lf 117108257235077) (lf 12080021539) (lf 117108257235077) (lf 117108257235077)) (node (lf 7852171301) (lf 9371783751342576058408) (lf 7852171301) (lf 7852171301)) (node (lf 114912858284177) (lf 5239505895649074839560) (lf 114912858284177) (lf 114912858284177)) (node (lf 15906513073) (lf 1071961176730878000) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 4630585349) (lf 17114833121) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 7084387473004291375120) (lf 1351717) (lf 1351717)) (node (lf 1126004372998078634) (lf 8265006138411358617658) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 104576584825608356753915930) (lf 6789194529629104635916) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 80396297311661228071944203) (lf 3326269) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 8560118009301034123428) (lf 927828389891653660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 117111478853765) (lf 1071979315988381704) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 127554355527716) (lf 1990851) (lf 1990851))) (node (node (lf 44533509398537) (lf 3416479) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288670225) (lf 8264898036627138740254) (lf 3288670225) (lf 3288670225)) (node (lf 130306960662733) (lf 1004417077119418404) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 8707628904894762926116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268893319) (lf 1135009371618508858) (lf 10268893319) (lf 10268893319)) (node (lf 1098979476296204436) (lf 123156577386536) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1745107) (lf 97865662087176) (lf 1745107) (lf 1745107)) (lf 68727329415253))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 123154966773776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362510365) (lf 109964048269376) (lf 4362510365) (lf 4362510365)) (node (lf 1810525) (lf 101164599672846) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 3359055) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131685) (lf 918828887084204060) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486430125394151096454) (lf 1044957718492545036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241477) (lf 12752076842) (lf 15638241477) (lf 15638241477))) (node (node (lf 936828446616682632) (lf 92369915805724) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 32439284441139) (lf 8264979101420431556638) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465414) (lf 1004410480452206634) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484301) (lf 8560226089090658467876) (lf 16980484301) (lf 16980484301))) (node (node (lf 101715094446217) (lf 14228414548) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841255) (lf 8265060173910305767468) (lf 105015642841255) (lf 105015642841255)) (node (lf 9002984002601856041108) (lf 8560036922513145774088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9298262528114529304756))) (node (node (node (lf 40133852209159) (lf 3522845) (lf 40133852209159) (lf 40133852209159)) (node (lf 31338833174565) (lf 7527028270378879615000) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117023) (lf 139651399532616) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353229) (lf 91269397528596) (lf 16980353229) (lf 16980353229))) (node (node (lf 1140973579) (lf 3375457) (lf 1140973579) (lf 1140973579)) (node (lf 97318390292645) (lf 900822184887795740) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 14161182740) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 127555295051826) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944596496403) (lf 864783498371137576) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929043885775664726162) (lf 138549069316126) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 1071979318806954034) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040911055) (lf 8781695105466144456742) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579275) (lf 83572547584016) (lf 10671579275) (lf 10671579275)) (node (lf 31339772715033) (lf 109963242962996) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728711) (lf 78074720927756) (lf 1728711) (lf 1728711)) (lf 8523833451)))) (node (node (node (node (lf 1335431) (lf 16980549853) (lf 1335431) (lf 1335431)) (node (lf 999903581552459926) (lf 7600815242275805528080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 864792845495894168) (lf 109963377180726) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272265) (lf 134149814779916) (lf 15101272265) (lf 15101272265))) (node (node (lf 110511187435657) (lf 3244337) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919941079177) (lf 112160387203096) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 1004380791356112904) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 6789203541226405904404) (lf 1892581) (lf 1892581))) (node (node (lf 927828394321764486) (lf 3285391) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449436199) (lf 15033171996) (lf 7449436199) (lf 7449436199)) (node (lf 59928820162573) (lf 15839420524) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 129757942218856) (lf 7449976939) (lf 7449976939))) (node (node (lf 954846693886673028) (lf 1135006073083625524) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025331) (lf 8265006128515753967656) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085556937) (lf 6493884492663606050824) (lf 123709085556937) (lf 123709085556937)) (node (lf 1071986469257216176) (lf 9002839868166017318962) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 4630814725) (lf 17114603713) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414891845003001860) (lf 7527136352371890192400) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9224227823600260169882) (lf 112162668904506) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 8560081960708442816524) (lf 2056413) (lf 2056413))) (node (node (lf 13624254603) (lf 3440961) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009301034107016) (lf 837761893560287260) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7822338331541218279556) (lf 14966423564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 96768163708966) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389090457605750792) (lf 3383707) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751766697) (lf 6641602572536254922782) (lf 106114751766697) (lf 106114751766697)) (node (lf 121509793800333) (lf 1099000915631702052) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590572) (lf 7231916400593078714404) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10671546503) (lf 12885426211) (lf 10671546503) (lf 10671546503)) (node (lf 11437512781245968695334) (lf 139649252048936) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1744981) (lf 129751499767816) (lf 1744981) (lf 1744981)) (lf 13724936101521842143284))) (node (node (node (lf 9597689991) (lf 3375377) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 756688302966538264) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8389140509) (lf 116561118134336) (lf 8389140509) (lf 8389140509)) (node (lf 6510321693) (lf 129751902421006) (lf 6510321693) (lf 6510321693))) (node (node (lf 112711552835723) (lf 3211601) (lf 112711552835723) (lf 112711552835723)) (node (lf 3020251173) (lf 11543085084) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874309) (lf 14966439950) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 129753781469226) (lf 15906676901) (lf 15906676901))) (node (node (lf 936845489248239752) (lf 116561319460892) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 92487031319405306755432466) (lf 7600959365160463040542) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644899552838074382) (lf 1004403883784994864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 8560054953404329705510) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 972861642219094152) (lf 15033172035) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010591510958326464662) (lf 116559775957036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 729111) (lf 6789194527430081380360) (lf 729111) (lf 729111)) (lf 8523800679))) (node (node (node (lf 40134926016521) (lf 3473695) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 7084360455804573614104) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551833759) (lf 123158993305676) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 101165002326036) (lf 1040479) (lf 1040479))) (node (node (lf 5301739535) (lf 3490145) (lf 5301739535) (lf 5301739535)) (node (lf 130303739125925) (lf 900825483422728220) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 1004399483859370004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 107764488110136) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004497941) (lf 11274616867) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639475) (lf 7600869298665473605672) (lf 3825639475) (lf 3825639475)) (node (lf 53331750395977) (lf 1071979319209607224) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144045712696983758) (lf 7674638261661448142890) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 837756402512576650) (lf 810727101253779472) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35737953443865) (lf 113261777895476) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023647) (lf 81373255860236) (lf 2023647) (lf 2023647)) (lf 16980599019)))) (node (node (node (node (lf 1597579) (lf 1720444884832075870) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 9297933711458680799248) (lf 303139) (lf 303139)) (node (lf 105015911276715) (lf 116560447045686) (lf 105015911276715) (lf 105015911276715)) (node (lf 761931) (lf 6494001588452941152268) (lf 761931) (lf 761931))) (node (node (lf 7379382255801213173892) (lf 3359031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 116558433779736) (lf 128105521160359) (lf 128105521160359)) (node (lf 46734412161093) (lf 1004396184519131144) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 91270471270436) (lf 1876131) (lf 1876131))) (node (node (lf 26939175854093) (lf 3277173) (lf 26939175854093) (lf 26939175854093)) (node (lf 1360147563826987046) (lf 17046683676) (lf 1360147563826987046) (lf 1360147563826987046)) (node (lf 100344827939109294114947084) (lf 1004393987374891044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 855775199671664676) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 12215148598) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 7527172394363048755240) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 6124958618387998687240) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896691) (lf 7674728341350577111096) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221568645) (lf 1843393) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 9371810759746200797200) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389140539) (lf 116560715481146) (lf 8389140539) (lf 8389140539)) (node (lf 1826971) (lf 8707691942095406694412) (lf 1826971) (lf 1826971))) (node (node (lf 11476885643) (lf 3547567) (lf 11476885643) (lf 11476885643)) (node (lf 129205167038635) (lf 954855485616750620) (lf 129205167038635) (lf 129205167038635)) (node (lf 1630279) (lf 1004396184787566604) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 107763280150566) (lf 7852630117) (lf 7852630117))) (node (node (lf 114908697059469) (lf 3506559) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953460909) (lf 94568603549726) (lf 12953460909) (lf 12953460909)) (node (lf 8117504253868195217548) (lf 122608298541094) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726093) (lf 8781442902787499622436) (lf 15906726093) (lf 15906726093))) (node (node (lf 1253401) (lf 918844288233209928) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 100067101294636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726248130400632852) (lf 855774098280972296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461525))) (node (node (node (lf 10134610055) (lf 3277077) (lf 10134610055) (lf 10134610055)) (node (lf 127005875298439) (lf 10200776728) (lf 127005875298439) (lf 127005875298439)) (node (lf 8388976669) (lf 139650862661696) (lf 8388976669) (lf 8388976669)) (node (lf 8389369933) (lf 7231889366900686536718) (lf 8389369933) (lf 8389369933))) (node (node (lf 112711552835717) (lf 3539285) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926403964941) (lf 864790088797028380) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877828) (lf 1004399483456716814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9003074085041038983332) (lf 12752126000) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3422773267) (lf 548892) (lf 3422773267) (lf 3422773267)) (node (lf 102816485367955) (lf 9298077834343338311710) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297862) (lf 1004417077924724784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 7674638259462424887334) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850651272) (lf 16912449603) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651826838) (lf 8264961099116549947444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 8560081958509419560968) (lf 581655) (lf 581655)) (lf 17114783975))) (node (node (node (lf 79791760605869320014209030) (lf 3195173) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241161) (lf 7527091320773662916632) (lf 57727112241161) (lf 57727112241161)) (node (lf 1144019871287656606) (lf 116562057658446) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2089183) (lf 6567779561946705330196) (lf 2089183) (lf 2089183))) (node (node (lf 5301854223) (lf 3195235) (lf 5301854223) (lf 5301854223)) (node (lf 130303739076749) (lf 918844280247222300) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 14966636582) (lf 5167996939) (lf 5167996939)) (node (lf 1621353597059760168) (lf 130854232637496) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 46731190509573) (lf 810742501865848876) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187605) (lf 8264961092519480180776) (lf 3557187605) (lf 3557187605)) (node (lf 12396644407632502292552) (lf 129757338910828) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040960177) (lf 9002812842170206535722) (lf 16040960177) (lf 16040960177))) (node (node (lf 1946329101) (lf 918813493921284112) (lf 1946329101) (lf 1946329101)) (node (lf 101717107974313) (lf 123157382692916) (lf 101717107974313) (lf 101717107974313)) (node (lf 2023575) (lf 6789068428839538032652) (lf 2023575) (lf 2023575)) (lf 17114816699))))))
set_option maxRecDepth 524288 in
private def p33454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa488443d98bf6132c264826507b90f5e1eb85ff07b13f1e7e38206a25b06c4895c61503b144a631b86390861427e340909ea24f081c892d087090d42de31c8631216d448e23990a6a243025c7f2511f811a020c012511d8b5a127c2dd511b926e227a470c93711c2178a88cc7db0fbe1aca88bc62d2141173630a85cca22b0df475348bd917e22f2889c93d11a7246446951118e9e16842a1510f80ea0722886c179038d439e33c90e6a217102c0ea5109903a42ac344415d876e0ef40ae8356a20f1a0423a8fc2a20b06442e651038b661932880cfb3004943fe2ca8564a1fb1fa485050fb80ea071287cc6d1049543d634090f4a1cf1fa48738fb8a1ef182c2be8686a1eb119c7e1509d8cae4272879c8b3117624dc47c887111ee431410350658b5e419285dd0bb213921ee45f887aa1e3199c2cf868ea1df0ee4876c925114543ae32b860d213a071c874c8f310cb2494432508f926e423a84cc7f12132439e46b90a0a1cb22cc45d893711f221c447b82070c461a22842d0851269438e3b8855ea17723bc49b81a1217542f685e88708ff71ff43fd86b2a1c316cc3fd87aaa1bf19fc3ff8475105543760848560a1b716bc33585cca1b316bc2e650d7894e172286ac5010a7d434e7748ec9062e3ada84cc1a72131434677a84851dbd433e2d785c8a19b23e447b50cb82ca0daa053cfc9038d02960528009014d43261f68486a18f19e4079820aa18b175c34450c386b210b2860c359086142fe1f483b8a16b19dc85a50bd926e23ba847c677211d42ee4388206a1731a0423590b78372085a85ac68911de24dc847c871126a423a859c1ef02020852848c6090b5a4242453c8bf114d42c647b88f9117542be0b683a6a15b1fa47de90a1215723bc854c9371269429e1ac83daa14b047410050978302425a851c8ef1f79428633b87d91039427e23881b91f8542763068688a137130c27a492d925e24b284cc67903d6081a46ec92511b9425e32e90958b5a18142df90939fc63ef2848c5bf038e236e46d892f10c5423e10385e11039423646d892f10e5422e0d881d890f323e443c486d925e21b2844c06b026d421e4389085926e22ca841c1b10fc20f6a840c871126e21aa83fc1ad1f85403633d900ca0fb07bc10b4235806e08d283dc66b094e172a83cc0b5201d1be637c86f70c0141de35686a100b6099283ac04101d141ce05a80e0a0e3226443e506f8e4602d417c82c8a0831bbc82040eb817e1932073c0e7001603aa836c7230589419e1169066a0d71b643e4429d8dde0a748185069821e017c30048ad922e22b2833c165073a405a832c6650b99418e05d82c6a0c30024087505f845a0e5c3d1836e918b23b4462505d81d2416e294853b0c9941660b290578082065282ac6e50e051cee38c873aa0a71bac3595051898e0092827c4930b721292826c21f0d8e0e3c119504b8e2e1cda824c6130c01411e02485c70335411636187369fd701247f5504383ea07cc012504180c209a2421c843000d40fe0f98430a07b0bd40ab44bd892e14e425e503b8a6a14943264899924e2262434c1c91097212c43450398e2e1b8c39b8695121e249c47e5037892e12f281ac0670c01247e48b891ea0671434071503180c2099248ac26104c6004c35082ca9093212448a4889924e2222817c22700961b7412747218e3e1c84326502d8d66009412f86b3004a1f8c815c1bb07bd40a62668024a04f006c15e8370a04b089c36d87a304a200341b74547852a089c811824d0d2e1a642a350238012002c13286a1058d408639182c6a03f125c02586dd0971407624b804b0dba12ea27bc22504fa0ecc27b800506a9151e1328013058d15062a386350a81406e2828542a033186c27a50178f460dc280ac22700961b741265013922222064918880a0231b0c019823892031cb406082c8908b21144808694a01f1ca4163488d911a249c487500d8cca1844347500b90ae045e49b8870822b04540098116a0131e8c1cd87cca00f289452687b314a140165128a7900ea2fba801c7a30d9a1f1a800c0bd0c993ffe05d872305953ff637a871d0eed3fee33d86170b4a1a3a7fcc27904da37027fbc67b0b0a14042b04fd58cfa3f52273c0b505e20382271c4e709c61802663ccc7199218027fac72b058d3fce21a8ff1900620043594fef83de00927f6c4c5098e09a227bc6e504ad13c627b85e909e13fae24b85c70db212f27f4c7270e4a19327f3c61b03b53f9630d81dc9fc723c4383c92f11b51c1638386910e093f860f780c29fbf195c10086871fbb21b449788f09fb713ec28e4fd98a12159a2edc5e10bb620727ebc67d098614042c185609fab130c2b24fd38ff220627e8c5010a793f3e2078b309f9b371c6eb827d1bbd3f2e39482ca9f9321c449b88609f8f207446bc87911f224fa0efc72d0c9907560ef85ed03a910be460892911ad10b6217864b08593f160d981ed04391d0e3a187550d651d5e33c81e31f711d163a287570d653f0e0f882169f8326544c886b29f7f075c0ec809508213ef633986050ca21a227ddcfbd1f76304c1f48bec9f7b2a3c54283e514f13eee1f983ed17c13ee60d382069f6f194c2bd851c9f6b194c339857b0d0b18343424fb3816602dc3264fb18d5a1a6402382509f5f05941b74fad843e08d27d5c04101c53d4e36086c91ea5) (ReplayFast.packedGroup 6 0x407c1d751af800e23a28d6c8db038940ae12c902aa35702d407451a980961b7412851a589f6153a8ccc39905320f728c7c657234943fe1ac83d6a1ef012425c50f38a021582875c6cf096943961218241206d438e26184eca12b43a484e506d87de4662825c03b007e172a813c05d0c01408e02385cea02306d40124ff98c2a463a7efc67321d524de33990e4925f19cc87949298ce63f7a493c7d9228924963289094923b163487149198cfa43fa48bc67321ed08d63648234922b08ac48a490d8d6e412a482c22b20d9240e13b8ff891ff007481348fd8456408a47cc21f2021082633c82088d1b19cc3464355844a0d521a9c22506a50d5e112835686a308941a842bb84460aea251c4930945129624984a48467087c1194239843e08e22a8c6750aa116fe2d685be8b7716b42dd468b8ce61a2a102c6790409082e33c820a903f19dc40f48238cee208a2abc6750aad155633a85548a9f19d42a745538cea154a11bc21f046d08c610f823090ab23e442a48e79252239a476c9291239230649488c090ff24a443f48cd9232233242cc91910b1178e49285e291c724bc47140af925e02ba465c92f1195239649b88e4912324dc44848b191622432463c8b1118d2146476885090bf245c42f48eb924e23aa421c92710851a56481869491d723f434a48e9920a1a52473c8ff0d2918be475862e91cb239c31748e391d218ba2f1c8e30bc5215647285e2815f215405751a78dca095e1108256840f19e410351a58c1a1a1e3398686a347107c16286a905860f1600d837082cf0e5c3d18167078a0dba86bc6130cd6435a8d0c1ad042d208633b88208b9319b42e450f18cf643c25e7c61b179d41f6340907ca19708b4865507f8d0241fa820c2292081418e1159062a06308a48185079845641e27ffc22b1ffd402636d9008a02f08b480b5025873640927f6c2291fd93fd61158ff49fb319f47ec4fcb84563f2a128c22704a1093e113824e896b125c25a44bb892e12ea3d5c5b30f5505ae2da816a8497089c125424d844e0932124c2270491099e114826684d308a413442c384560b0a347c67b0d1d0996114826484c708a41314261845209822e8c5af0ba1172e2d785ca8b9f16bc2e7450b8936142a25bc497096d12e624b84b88ac319f42b044cf8932133a165c22b05950b1611582c4859308ac16442c784560b1a2b1c67d0ac5157e33e855e8acb19f42b245678cfa159a415c67f10550dc6116837086e708b41b9436f845a0dba1b5c22d06d50db6116836c9f5f08b47d7421b8d02086a10ac68104293f0e3408fc2842f1a0410b42198d0208622cbc6170b2d44de2389136a1c31f6c870506f845641ba14ec2290539240611589008a8f0bbc2a34fc58d023f128cfc1ab03ad0876340821ca33b1314300519b8986163c27a519983461a163068673039243a434251978a02150a434c86911f546568598024a32700e404e45c98b5e1efc2e451918cfa130c300518f83b207740c4911ea1671a04859518d88e206e41ed4d678b72359a2cbc67b0cce165c347514b8ce60fbc8a5518b83c6439a84ec673213946260808105004921c649b88711f711a263398688a30f140433385850a794616324872ea3071a0c420518188020644896517f8cf2068410350f9844e43e28bed085090d45ee3fb87f50d6545e631c864b1031232649288c8926b43a40e148bf8e9245e2437c8bf10dd0f665e183d9126945e639e86b2979f06b404b81d6926b10f45e049238ad62f3a40ec9370cee24d440e489b9246226a8bbc7f1214145d632b87f103ca42d685a91738bae17547e3517183da3fba86ec6810986163c86e516f865e095475b48f78c2a23da8b6c0c50a3d45ae3f891698cee20728b3c0db004916f62d685bca2cb05e484851278cf2449a1ecc83907b1228e43a8925114645128b1c8cf10ad44c63309130a107127c26f43d987b22f62423c89d000f001c4768846913f11cc84143d987b220b45ee43d98cae227c5e181e30cf2113c5dd90bb14ea458c477893710e224d43ab8209040e2efc0cf85e106b21004410875f07b203cc50e50bb8cae078c4c2c67921750f66076898501fe2f5433e83d921fd458e3448fbd0c062f5c47bc7c311ed403e115900ea2c306840e345cd8b5e19b42e6515f812e169c0aa515d86b20ea28adc5ad02da16fa8acc78d02ad455e0ea81d7036210427dcc6791f71438e26190e2a2ab186c04b815702aa02c40748045008213bc6e8c5fd03ad227e41c889e90b722fc42d4dc39bda370c1398dd0919f24dc46751538ff24302810c03901c1072e11590208387072c2eb81c2a2a3219445b514f8bae17541de50d78b5e435a8a6c0cd0ade04d283dc5af20f5452e0d190ea913f20b444f508386b2420a2e4c4ad0b91452623a867f20fd227e5ee8bc3113e2cfa886c32d090d227e84f8bd916ea195c5df83eb113d44164598486a18b182488648f78b5e19b4882489f8cee2efc3ec832d04aa121c45988bb126e23e444f88f7218a0ef27e6cf6105263f328a3c255065e3d6a8a2c2550779450e2c68fd4a28324f4449c919112544fe3a7866f1031420e2009082a27b16bc8824fc78cee3f1a89dd13907561ef43e286b2a273064c0c58024a26f1a040dc81f1043944d62fe85fb07b544ce3368818a2630334100512f8a021932884c6730caa)) (q (ReplayFast.packedGroup 6 0x3ee2990c1a1256d4c1626581070ac14c0635487cca5ef026497b52f9a6020dfc97c53019cea0e3475252d9a6022c4c9909301081e4c1496c532583da06cc10b52d9881e297c2018aeb0ca218141f192d8a6471ecc49251cb8ca2472a96cc1a325b14c86980931f907e2c5a98ed27309454c662d38156a36707b48d95317836643d2989c1a125814c06989840f08060f8c982931726022a140d08fdea6034c4c98b840f260a080c1f192e126323f7c9805319881e4c5c9829319081e4c4c10192e1262e195c98283e3153e181498e883115494c763ec875710e621d438390ed0b7e0e041dc5317881e4c4c41f840307c6309455080a719114c4e989840f260a20fc20183e3262e2dac9688fdea62f4c5c41f840f260a4c4c98c845d263720ec647531983460f8c7ef5317880620fc207930526260f8c6128443181a43d40cf8fdea627103c533931308ce4c562218a88a627103c41f8aa108062a1454f86050cba0f8c9808831154a1f6434488ef2236110c54490f503e21fe40cf8431069a0ee2485c85112154c460f6864ca61f068c7ef530d8072038a985c56d261313ec2a952638c2e498a983c7f908614b460d192d0a60b4c14589817d14bd4c160bb8181153d4c0e3d4836ea38706dc8e140a782f218240f180a6a603117455152ff8ece39628b2c65d0346459297ec1e322fd4bee43c88a4a5f30df473640a7834e029c7dc4fff86023ffc18452f78e26169c27852f58ea20c22712d2f505c20b5c1748e24a5eb4bd470d82db1e4d4bd616882e31c314bce35187cc9ef738ec16d8f7aa5e3011c977c6db04a14bb63a88302a5d70684053917ea5d3012481b468580ea1a12973c7d915094b963108688a5c720848558686a5c3069c0d18a668ddb1bb43758600a59f2a7c3068c88a59b4b34967481d903a1a1a966c38125994b7e36b82ff04a14b76340867f09014b6e0d181c6a59f4b3c77952d9838e43a434452d7893e16f232dc65b0cbe31d296ac4311fea10b2969c00b058d4b460d08b4aa59f0df475952cd871e3a92965c2f9039549ee05a927aa5930cdc18452c7857e1aca962c8a7128143be3ec90ef12754b0e261858d09e94a7e94f84eca58305dc7ef43e982ee0fa295fc74f1fa14af6232835922514aee0d390c6903b207447752b980e6070a0cec66f0e9e14f20ccc19d001a0662494c57b019a24a295bc1791fbd46b69138554a14b1bbc134486f8342078c30481790cba46b42df88d911be045c43790a504094ad602180e0a56702ec01252b181160092957c46b23e121c643888eea55b0d8435943e987d2071a955c0b5058d4aa67de92a7a3ee23ba952d11b10c14a8e2c38562a543016c8c9529f807e40da94ec49b0c994a6e36d87c6a53303fc102529780ee04da94ac6510d0d4a4e3b8855ea523045c4778916a51f17a42af528da17a3ef2945c8d710414a263ec9108a50f1cb4942c0c1058d429e2f685eb08ca429a941c1eb0411445e45290ed10f224ec88b528183e2454a93fc1eb0fe242d293ec04304a149ee34c82c6a4f323a446284a2a4ef1ffc218522381ea488c2a9527580e641b2939c8c7110d1dce3ba87730d6549c636a84b8a4df07bc0858214a4db078c103526b899e1802934c1a721fa1f642f1893aa4cf03cc10452658d461f22916c09b0b461c4c30c926309e23fac91652638e26168c27a52618a0a15127eecfdd0d11497e8668688a4bb1e843e4525b835e028292cc74f0e9212e292bc0b101c149563ff882aa4a717ec27a525183620772927c4c30abd493604381af03ad492e314851ea4934334345524789f6239225bc045096d49163248542a4870114920c6d9097548fe26091a4a38b19443028577093e471291ec1070049472e8e585bea47712ec36a8542a4730184134523781ee154290ad21510313f462c38fd0a46b42f43435233812a0752918c09503b948be1b387aaa45b17a42fe81daa4571c4c2d3834709e20adc02492298dba40da801c3a720060eba913c8d311e948960d681dc8e871d0c40c52238c560812910c05b055d487e4368200a43b11dc10b521b894e438a90cc0450971215633b81a30fb2215449f8822a42f16348f151ada35a16fa90ac6470a89484e12d87e30df5484601f809ea41f1f8423b882aa41b24ec0d185e2a417234c43b5209a2f619328adc7ad22b5481e01f80390a81481629e80450975480e330886d11960804315851ca403010407051ff8fba0d743d551fd8c52208a8fdc62d22d147e625784eea3ef045c8549117a22e3ee28fac6b323e7141c3b5855ea3e307c41ac9137086210b44019062a3df03cc10588d722d147b60f8821ca3d700e429f51e98d461f1a8ddc1b52375479e05d900ea3b3476485051e58ece20827f4c49d0a81156e7f4855b0a15478e2618560a3c3141429f51df89821542473c6ff11ce24228eec03f096d476e281864ca02302c407441bb837640428ecc93f23af21e410551d58342078c10251d3822e23bc3444fe39fc616ea8e8c6570d12078c8e7c8ef022e0812840d081040947368558688a3971c1c4788688a393444c2a751c78aaa444c40f51c58b7a1c1c4788686a38706cc01251c18fd245a28dfc21503e211ea8dec06b09c146ee1ad816aa3731b6425c47d18a02157a3e5c7d10d361f2a8dbc4fb0aa146d63158550a36706cc0b551b18ba2) (ReplayFast.packedGroup 6 0x46217ec05527ca0b341ba82fd1102332c17c8cf319f1332610f8235046208cc82680330d7a1b0c6644d3987fe11fa67cc0b506ea0c4c18a8cf91a72325c67580390d861c5c19a82330236221c42490330e7134e633e8681022a4f3c09d8c9c99e70be41ba8881059a19f43408313062a33e4679811502360cd2679c02d0462221c424867d0cf633ac3618717066a1ce408d8ce70a1a16ac268879119e633a267cc67f0d02120c67c8cdb19ca121423f83c919c533e69e78cfe99cf19f4340811b025e339a665c05519960bf2679c6bd0dc64cdc1194ccb8cfa1a041878313062a34e466e889780c202c408c4881843e0b3444b8881046a08c4119802d00661ad435e86c70d86332417c830f1a9e33cc6aa85390b8e4ba2664ccf91b0d0bf602a832527aa0c041898315197a4f3c6584055a7ca4f5416683750bea17dc33f85f90d02179c68382fd10fa221c444884919920bcc1788cd1198e1b0c02a8cbd27b2334c38b848d08fe0f3c1e483a70752334431d86310f2a1ce466685430a263fac665405585e219fc34093db1962015418d8cd327c6333c19f91a7076211fa9edc67d0d020d0408a4cc99a0e19f43408d83199235343c28d8106324fb46724d83891a335633f868127b611fa659c13b02290bf610f82cd046a08c4119802d00661af436386c327de33e417e8ccb192a32cc9f88cd499f332b467c8d8d1b064fc62e393b6a7df361c17e8ccea7db04f408a53eb880207729edd3db08f94fa63a386b2a7cf02c408853e5a7aa33f29ecc67d0cfe1ca49ec53e38cfa19fc39486e90eed4f8605d8fcaa7bf19fc33d8840a7bb078c32b8200a7b718fc31e93da99cf045467352958c0a4a529edc35908694f6637a8776a7af0c4469c488b9162222a9eac23b196e0bd417d8d031a0e0c3c68d8d07061a0c2c66b8cff27a71bd481853d1806208c29e7c67d0d0202ec9e6c06102310ede1db8d731aae0a1469443b7876e35841448d24876f0a041478d30876b0edc2f083b4a7970ea42e383a69f5b00b47d653c98e460bcc83153c78d864f148098738a78b00c47d64e97a78a3a5c1c68f40a78b0dfc1be8e80a78705dc1fa8fdea1e3186487853c18ece207a9dfc4c10ae215429dec7a306dd4dc601c813b26e14eee3b784c90abd4ee633585010b0e1d2c258853ca41319bc90453b789d61b3c01f84baa76b182c2b88686a767058c05c8024a7630c5418d8f5ea6c3182c9b053af8c161a3281cc6b720714eb62ca83410f2d4eae0309362a753174c2ef8687217a081a9d3c1b908d6086a9d2d2270a9d4e8e49e893f11a643342a785d30d0d4e8630a808d031e075a9cfc2c5059602d4184539d85ea010c0744dc1a73a3d14791827b1b814e769ce826f050e373a9cecde504e23da29cdc00f003a03829c0d381050a09e41488db8a7034e0414582731b8d4e069c08dbaa0c341840714f798db60e843e64f2d9ef20b441708f2c9ef33cec16b8f789ddf36d476182711d5d3ae67528eb904e63bba9ccc3af1e5f05941b94e2b9c560b6c1748f2e9c5738ac16b8e1ca72f04540345395801200540cb4f4ba72a0b841728f4aa72b3cd41758f8ca7271b5c12653918d7a08e4119803300620a146fd538f90b623ea9c6c0cd02714e2e36d824aa713381c16b8e029f2b010c1244e3d859e0b541698f411f2a4b7c71e53879f6648029c2c72905894e0e99e8156a70309fc78d537f84aa3af29becae315ea0d3c575537b8036066a9bccfb3267a0382011c021004644629bac6d704954d7e020819aa4731bd491c53418dd61f921ddc40f08120eec53c52c38aa6187c34352a78e264b0a1ddc3bb08122b8a90dc6530d0d41ee407864c877710241dd907b144928a641a8a28a0f720fc9a0909d11e6219447888cb0776195c306935f25b2103c204840307c64a9c0d18fdf039205b44ca8991168e486c802861320f62fcc0669375093a12bc7ed848b17ee4c947f79377821a042c01253758b9e172c31b86390cda30142258be908ce4c5c82f8430a6e701149b8c0b101c54dbe03a934ca6db02d4071536b8452089c1585369808e17421ddc83507754d9e023804b0b954d9634f800f0d6206543e490d8a6c709a43ef86f510554a9e204840317c10eee204840317c20d0c9af883f268210241f181a3168e2b8c603909d0fb223bc88d90a922ee2fa423383bd10420c4c76f4225a54e1a22110c221044a0eea9afc409081e29e49af917f022e23bc5718409081e29e441f909d26814d8632a8686a6bf10240f18ae2a43715a42bd857d0aea2fcc5f78bf70e26184c90d521fa43e21ca9aec873019a198490f535b8f464d6636987c8a6af433c86c804903294d5631b863908654a2e9458756a6a7169c38984f4a6a345ec92e534f8df209a29a6c0cd0af204ca9a5c4cb0ac14d262fe81b70ac24d1e2848024a68b184c83d4847908e0d5a9a1c1ff1c614d062048bfea67f0c44763533d808201142e551c98ece130427d91c91045462699291891fdf4c9410d8219036e3fba994c08f010a009296fc04325bd4b6696c883f08124ca45ff53338162044a994d2d908124ca499946858afa1a1299dd1a905614ce63068688a66f1c0499ac8b1110d4cce20492d9081e29e2998c7f110394cbe323853ca65b119c0f88430a65707c410c532988062f840d18bf907c64adc5715327a51a))) (q (q (ReplayFast.packedGroup 6 0x4ba49ed80550f0e1e446b48d47209a202c13b8cac9ad300146a986810cfa04543be85f70bf20e6c1ee903d0c7e18f421a92dd092133361cd83dd1999351e6bc82751a8d015600285170efa4ba49ed8cdf1aa6122c3c8815705ea015266fc0050a2e1df497493db1a764fbc66f8ca104e209ec6928d57074235a43c3880b1ac5337e3be851719be4fc64408ccb01761e1c18253ef9a76358413e8d570916356a9edcd0704d64f6c9f78ce90dde098c13283fd00b6338c1468c96a7df09ac147829119c6325c1fe8cf2a7b709ac030903104c21bbc1fe8d15051e34229ebd3db27ae32aa9f2cca7052235f29edc291051a35ca6bfcd531a7632841388d249aa7354c13682771935354e64e82831a3d1df628b86810cfa0d045cb45179aa61df428b8d7b9a9a0c643c28d808a2f0b341ba85f50bee17e42f382ef05e60bc46958d7f198e1b0c01882390f2a1e144438d7b1b02212428b87170e711df66a9877d1ab60c346a6477d9aa61df49ec8d3f0622356a9ebc28f052232929eac26b1ab635c413a828d051e33e469f50c18c7e18f48604d539aa64ba29e3d3c705260a1c69853c799560a2464d5337807602826aac289050e3552974c80727bd354e2458d09000a354c147828d04ea09ac6aa8cfea09b350c4058d46a0671bbc5c34d55993232f468a4d53891a341a1dbc3b7206635546ab826f050e354a819c3b704d634946948275051a347c65e8c9a9aab09ac1368281050634f465e8ca49aa709ac1db8d3b197a32826a7c05b04c933e613182610dde016c6554cf380b60982666c435090132f602d86ef04c9281e503830327c64f644b84a078cfa19fc3bc8ffd12e325c45038d1f050a3502503c27904da34c24b8cd251ac209cc69d4005800a33344b88cbd140e33cc67c80c50f06054a67cc97119da33ce00280c5199a25c465e8a070cfa1a046838cf30232332c030815719fe1e0c1898d1a99e7341c05d83051a061dec1878d1a940f19f43408115140e285c07f8cd6997b19f4340811b197a2e5a4b8c33f12e1339e68f83131a6933364b88005018a08ec964833708120c046668ce719db335c68383151a35339e9e780bb19960ab2669c409092132f633e8681165b03dc0798b2c92e325c400280c519a632f2670c67f0d02107c23e4cd399a633546864cd385e625c400282cd19fa2e6c3c28d1a9737346438b8b9a8efb1df46c04ccd8ef24f64157477d8efa356a664d3a3103d32f633f867b25ea2102626c60b189932ce32a927e99630ffc1ed4b9d8f3a1ed243ec87d11320d4a5cdc795278e145c6894b97822a335a5cac2f714d72064420497194d618fc31e897119aa10ca5c9cd07090a34225c7c63f0c7a17dc33f85f90d022e3621883dd08fd25c631e863112e20bdc5be4b8784ca00643594b858c7a18c45bec81927bd25c64b88a6b0c7e18f42fb867f0bf21a041d0839b086a10c4177847f07ba4f3c9ec8b7d1a0e121418a8ce296fb35942428d7692e329ac11d867d0c7e18f42fb867f0bf21a045948b9d172625c41d0839b086a10c423f80ff0ece0f749e793d919d925c611d867b172e2ae432b86811652078c33f8b9d14d618fc31e863112e22df41c9843505ee20645cd8b838fd242d25bec67b172e18c42f390d9172a181432b8681165219fc5ce83ab06b208945be4971847625c433e8b930cfe2e743408b2914d6091c113863f0c7a17dc2fc839f073210d421887ab057e11fc35983dd01fe1d9c9e786f519d92af60128ab784be0f72535c23b14d62e0c33d8b970cfe2e743408b2922ea2ae2535c23b0bee17e43408a6b156e0bf421e8aa9157a0e7c1cc83da957b19ec33f85e715822b1c93f86550ca619445628abd157e1f0c86d4b278ca249fa55bca6b047610f433f868115522b1c84c8ab494d708ec55b823b0cfe2e3c33e8b850d022c9c33d8b890cae42ec0f190b514d61fa45c688f7170e3ef44778117112f03fc104477d862a0c4c67293cf1a7d050633e86810282045217ec67f0d0211f202ac67d0d023534186830b19ca225c69f4005a7ca4f5416683750cfa19fc02a832505fa00140168231110e22c46588cb30612334c3918779199e1af43bb877d0dc233246664cb380aa0bf4002867d0d0232cc08d812319ce04543c18cec99670b3402a82fd000a0dd49f2802d046221fc44a93d5196201ac1928cb327b24f8c1588335090632f266ec05304ad32f6394867d0cfe1ddc37093e3016a3f2c9ec8375059a00b41188887116232f2664c4dd0e0132f617c85f70cfe19ec2fc8681197a11fc20f83dd08022cc45d78a7121762b0a65ecd7f19c235f2659c2fd1a3532c61928303060219f43408cb1016204640308cff0616340a002c2fd00aa0c949ea867d0d0200141818301196202c44408119193e01841858c9c996319f433f8cb11ffa32cc66e830b19b532ce18693d69963354c1868cec910319f43408cb2800b0bf402a800505f2334c64a867d0cfe1a047fe8cbd062232c405d8880800b0bf402a832527ca4f5416683750612332443e888710fe222444c88b1112a346c05a8c991f961ca433e867f0eee1b849ec93e3199600146a18d4119c31b0c37f400588360dd41888ceb19ca33a4361841f0e0233842688cf304ae00141a84cf38cfe1a041d883b308fe338c241840908160cd408d80a4999719f4340888180ae) (ReplayFast.packedGroup 6 0x281a662c393073e0e846624cdf92e234943c087871aca358c38b9044999f120c666c67f0d0211f46864cc5800a18f43188819075a1d241264cbd801e03a2657c6db049932b60219392994f1a6412646c78c7a18c46b1881905d6337a35ac6b50d921b1c3618d851b1a011425e4ca5816a0b0a651c6d116fb010c1264a078a7a03a2455c67f0d02151c503487d90fa22ac66b8d0d090617dc33f85f90d020bf423f835907ba4f3c66a4a07940e11fa4faccb705d233f243ecd0d1156335c43e83a1090619fc3408b7d08fe120c65b8d0727be0b8c4fa4b7d8c7a18c466a93c916f921f667e88ab10fa335a50dc3c908fd21f6241887d000a19fc340814108fe0f241ff8cb719fe3264138878d143521f664a8cfd10fa341a650c6ef04c521f6650828310fa015464c4ca1800a19fc3408d3916e9327e23f8430992b325466182e11975325617482e31a49318637783c904c52e6e36882ab172b00f41264a1f8f020aba50dcb75121b0ba44864a0986b211fa487d3c71a5232941458d72921b0bb469948ab915632dc48682ed0f1a3462455c8ab121a120c33f867b121e21042418cf713eb120c00283ff13d70f6456b490f996e120c33f86811a124f7c6868cd519c211f45c7854727b233f41d48d1b102a2e6c1a38d54921b03b44558153090619fc33d8b93108232dc68382e306ea18f431888070f161e0c3c88d191032346c68a83a10746243467e9013272122ae65b890f1a361e1468382e31155243e65b890f05d20b8c16d8cfd1a0e340c2a3831b19fd243e65b80051156243c4f590151a2232dc31d85f50c62179c3c9878d0f2a34542768d190a8a344c26b8519178927ae33d85f90d02179c15282a303ba326408e8a0913ea286c85d89ea921f001467e890f04d61e345cd490f89060d2a455c483000a19ec3408b931a0e047c50489f5143642ec22b89eb143e10341ec489b913632ac1418d3091370a1464a405584d633f4136828519fe015468a477d8efa355c69d827d1ac121f65ca8cff04da33f23ccc39907b91df63be8d3d04f235ca3bec275051e35021a9cd2519420a2c6b043518ea220620acc1591aae34941378d3a82b3056468f82811a79056613a826d1a510156377803180b6099a002c00504d619fc340803100aa05641a9826304c21bbc02d835127c90d4e0ac80550062001433f868106a234fc13c8313061635f46c093e31a99056602a8031064a00149ea800500620c9402a867f0d0211fc0ac80050efa00c21a8c48b08fd01560188325000a01541fe835102b34f6c1358315061a05649ec86f51a960994146805b193d05661358d7702b20a346574351800a00c402a83fd0ef905666c4828f1aed01560188005065a328c48783b110fa091c122822700620154002826b059a0dd433f8681194e11f466a8ce108360af415f93d908c222ac44d815904be2e1c3cc8d6906a61eec6308d6e82b309ac13286a50dde00940ac83511ad60a3c6b64ca784d617dc2fc83db06ba35c4147828d1afa329c83b90329947243c5cac3c91a19243e4878a078bee17e41ef83dd19c23352487c87d0c7a17dc33f867b0bf218c41c983a107c22e5466a487d80620c940028a0710fa243c1368ce6921f00140188cff10fb09ac43e826304c21bbc02d890f1a6232561488c9a921f09ac142828319f121f619283b704d60f246958285050632f2018c055059a0dd42fb85f9199a33946a38d0d19aa33841ee93d910fa355c6bb82ef05e60bc46948d75198a1b0c38b80311a8a08e243ecccd1a1a335443e82ef1a0d21f643e8ccd1a1a33546a385f90bee339467083dd27b208ac340867f08fa0afc15e841b0762015400282cd06ea0edc1d383a91a4e34d41798d33192a328c35286ef04be4f1c698803b121a0094487815911320d42651c26b04ca2e1c02d86cd278d325633f867b0f76210243ecd470bf217dc6728ccd1a1a335467083dd04561a0433f847d057e0af420d83b1000a09ac1668375045e0a2414383b7074e0ea417982f1199e4f1c6568ca3192a1bbc36686c300622e1c11c879910f9333e02d803b04ca1a9437780251b0e333c6b681590d8600c41a89071047132f66be8cbd194d351e6668cf78cfe1a0423f8d0c99cb33346728055000a0b341ba863d0cfe19ec31888410ea220646b183a10746281c6928cf71aca1b0c47c87171a8b221c424873699cb1e146728d8119ca1e4c6c480050cfe1a0423f8cd507920bbc6a282731a69318633e867f18c21d9c62a4ce58d0219f41a08115000a09ac31e85f50bee19fc33d86310f1a1e4c672822b05de343423f847d0792100415f88410df620643e087bb0d660064008809d19fe33f41388c9899cb33546a6831919c9338e37a826299bf0e846924ccd867e341a665c187237532be65e8cae992f09ac6718cd905120a1c6748cbd192d1df667f82751a11145e1c984308287018413040558efa145c00292e927b6337c02a8cdb04ea338c2458ce480ab337c00285170efa4ba49ed805502864f5c24593e4828700144b88247048a089c340867d022a09ac31f863d0bea17dc33f85f91102332c02b8143003e02ec18287410ea6351c248877b0df61acc6668d698c7a17dc33f868123fe1eac1b084809a8f17d431885e708160e841cf80a321b240dc27640558efa4fc4340867d022a337c00285170efa)) (q (ReplayFast.packedGroup 6 0x339e04b8cf919cd358e27a84ef0d9e40da6b0c057007202824abc5ad0cb2238a4aac95512ae0092040c1911aa501fe03f80010101357e0d893ea9aaf208488993089aab06c404a840703b9354e20692329aa30ebc1d387a306e535360d7808903ad352e04d840d03a9351e2c791e29a8b1f843ed836e9a87185c2c5868e9a8317a43474d3f8b261a3c2f485ed0ac234f632482149a77196496b4b8784522e1a69cc65704490fa60d183e89a6f069c8ec4cb7881232da69ac1b30429171e36c85c6910f0a6c4434d31816a4e72697c0bb058534b61fe90a69a5306e490e491d88e24a0211ac67f1239087e10f82349a4f06b487a473d8c221cf2692c3a525e1172630985c89a3f0d848704d1b8aca158c2659346967b0d6412182411679156e2d790488a9f15c4260854e817b193405e855a993b1f8489148cd993a0eba290c57b0a42233494a4d1983e21a043fc866f0c9934560f882149a1317ac1ee4d038f22055a67cc6a50d3a333c38a4cf788161242674cce91b8609fc1458f2499e3125c357869d0c2a172c86781910f9133ae152824c99d337b47b782711ea1333e2d38cd492074e0466789031e460a0c6e74ce7892e126430d84f299cb45a466fc5e1040d06762d0819c99b708bc1758e2a99b310943264cc5a73e0c0a4e2c7e1198927062c3819c937f26fc2b68577138126fe4e28571137d067624b849b0339233646688f499ab125c24c80970c3613ba668c595093612649494ccfa702377c79d82711ec133160d88600996f08ec19b82b6972f094419b824e967b0f5c12c825b20863fc421848ab84760ea244ac1030a12158243fc58d21c51cf633285ca8b8f171c25d43358cfa19ec3408b3d01fe2f4a0a0d0ab22ed015602a88ab0282046c33e8681196e341c08f8b9680ab22ac39e8055028200b41ba8cb719fa341c9e8887f112a0cd265dc1e3170532be34590bd041132ae43d894123c932a6310862d130922ae00280550e7a2dd445581410cfa1a04654888101624f341564ca982820014654907919d932a60a0830c99430ebc3698c9d874e1e8c3e34c9b992a2cac5eacbd505a20b846904bd59a4a0b5c6a448ab800a0154455840916ea1cf60a086c680ab050402a8cfd0e7a341a02ac8ab17aa0ff40a0805497ab05041db4ba397460b841758d62974734941728d32972732841a944bd808a1b5425e4b8f9a560b846ad4b858d560b1a455c005005a2f0c0a08d07046e0b441728d031656346211bcd0705c632da0a0c2371a062e1411b8b8f1a1a33540a088ab19ad0a763b38c808283050416d8cb68283001433e868119ae34240a0811519320d0c5ba829304f6345414e8cfe971f343411b848919a92e1611b8d7b046e360a4facbd50ece2f72487c399086108de11b8d0c90fb317c3b38c528d6b0b0c162800b194d08de01680050d6a151c11b848d17462f0a11bc6b50a8e001411b802d120a1c8c1638013016a0984232887c921b243465d82eb19a11ad601680050cfe1a042468bc308fa33845c7878d0d6a0e845d148ab8cfa1a049f64237846e0a8c24688aa846f123411b487d93ea2f0a11bc005005a2f0c3c68ba2805b19fc340848310fa333c0168b93046e243c686834708fe33541ac83a70082139a487c02d1726120c35a8237005a2e4c14a8ccf09060e6c5c74237805a2e4c43e8483000a1e345c28c9d090600b45c9800510fa326c3c98237121d326e0168b930f1a21f42418005170a326c64ec043195d326e5ba8ba39a320bac67e4ba1845a08ac21a4b2b816a4b2a457c2d705d6354244dc72f0d650c366838cd7061a340a428c1470f2d1b1e68382e119f900b601683ff090633da35ac63d0cfe19ec318878d14d500b635a887d090600140168237828a0d2a016c89b0d6a21f424180050696046c0a4813d0d8e22bc3c9878d0f0a2e8c0168d1f19b20c6c69a402d8bea179c27a83750d86344c64c802d046e22144288b2b09ba3504674831b1b112cae33e868116562e8403d80ff00a6336a5d1cd431b160c6c67548af8f2622bc68f8d3104fe326a457c8af193a09cc65548af84e20a2c6a0489b999e120c002863f0c7a19fc340889b08fe098c13086a100260b1c219489b999e120c31f867f0cf60f248a98840910f0514950473d8506326235ac73d0d8e1ad466784830dc20e5c1ac888700ab0154683488789060d4c31e867f0cf618c4420878710310d4e44d835290931a8416346e18c7e18f433f8681143610c2363cccf10fa001431f863d00860e4c126927b08691ad60028b750e7a333c43e848306ea17d433f867b0c62179c42088af0012009c99e8039008a01043638787102a1e2c27a83ad06b2099c37088490d6a08dc44388b119522e8c1708d6097472e8c3804ca985c2357a5d1c4dd09ae32a2424cd371a6233c46968d2f0b72135c5d1473d999e21f424180050bea17dc33f867b1092003c0088039008601046bf8b7510821b1c39e877b0f0e20543a486fb255a0eb2363ccdf0d8d281e24390851041212642488af90fa120c33f867b108233144578a0719bf0b941708d32940f1d3c43e800505a20b848d58d20915f33140028d250d8e0b5c3a791ab1a9121260028b75199e106c43e848306ea18fc31e863b0cfe19ec3188841100e0f6466289710f0e1e442318819115e0e5c3e18849086a337c05a8d53276e) (q (ReplayFast.packedGroup 6 0x537e38984eca547140495154218b5e19f4280858727765082897c67d225d12ce25985caa9bb19f4280858727763f443a5873f2205292e07f8a4aa9b71c0425194d991822422a6bc503058d488e07a92230bbe1552a6ac1eb24cd534e2808583249d534603a8136a99f19f49dd9102a8434ee4a1051038d663fc488154cd8c461a1a639ca470aea31caa65c877022e234c47792c2a527140411a51118b2a4a4a7b6c4c912313d3e337911090e321c43434deb9bd63d3c1388f6c9fbb195c7ee93dca8d31034a3454c98be606bc88054c789921802a62c8d70409530e02484eea457194c91554c1a44e1a1aa5fc447178552f60d5818703ad52ee0bc85bea90b1d6c06e9484a9733ecc07454b78a22255aa5ac0990672510a2f1c6250bc552ce86c85d10c26407a119c6c30465171e02485c6a96315a480654af917643349d754a78cde529aa56cb2b0f2d52ae416847ea3330ad48cc82ac922722b448951b98b9646e486c525fa4be22eaa29c66f01ba1d6ca2954a9808e0922a53c74f1fa51d0e8ff87429aeb061c6ba548d881a5232a52c14d02ae163c08c54a3834e082aa50c61b031e0132a4fc22d04520f82a4ec7b9245d526e1228300a93303b47eb5497845a08ac21654438b36510a899c7c322653dbe3368f6ea92b1d4ca49c3410611524633e850127724eec7f8864d291f4c14821548d847651b2a45c1071af545160d39144a9131b5436990ce9147069c4518fb8a90f01040cb548584760ce4184540d8bf617ac389940ca1e716248795483a0c6054aa40c5a709e951fe0d38204a8fb02541a38156a8f712cc29f4d7781321c4c97b83471aed51e63de91fe930b19544c24ded8caa37b2a3bc5a709dd51d62d08156a8e71864a2354718f5a22aa6bac1f31ae951be2418840a47748ec29f546d812a0ce40ee946b856e0ab40d790a4a8d3024c0c681d4a8cf069c893459f8b3e4032475c8eb1235519602180b505ea329c163546390362102a30c0831af6054aa2fc5a10a8151761988136a8b71a7401254598afa04e2a2bc785105551562d08152a8a714042c48542a8a31af411c508b8802422aa27c6c9047132761ff8c9ca89b02640ab544b80c2043aa24d33d01c50136257904b267a4d9c026523f8ad648faa23c6670b3a1a3aa22c5ef0c99510e06e81569a83199c2c28d410fa146c631591b0a883161434745a58b4a4032a1fc6190d1d50f6821864ca87702c40ab54398c461a22a1bc7cb0c8e18dc92e84b10da614f2a1ac6550d114e9631484c10ae24e92835c5cb20d643628dbc56d236d50ce3b88472a86310349ef542f8e260adaa16c09b254d46763f1919c81cb0bd4072525590821e0c239c7e108e64952a15c6d509694c661a09318a853130c2c78d62a84f06c404d84071fcd50963e087bb0d6545068a08320a2db0c0c180873122d9508e1988134a8433fc4326541f86b222aaa0ec5dd2349162e30b84c30b1613baa0dc23b082d414624c9050a833184499e9064a53f162c2618617253e362aa0bc8b7090d50562c9900ca7270ffc11d83392725504e27d8956941310d45048432a823133437d4d89866236223a4c7bf0e922062a07c58f1fa9503604c84f4a8171dc48a9540980f20722a03c043233d499634b9264a80b0e347a34d039a060adaa01c78b02ad500637a82b4961b1a9435787e5161941061569041056d4ffe3528264a7fb159c3c18560a7f702c49fb53f98c3602829fbc057021d4fd61ef83d70fba0dc298cc09726314fce8548820a453012c91453f1873e4fbe023824ea7db445c1dc53eb81320ad29f2c04723c54f8e0b693df84760eba9ccd39907514f6e058810ea7b31a6434d8804a7af11941b753d582ca0dc2045d07701160ada9e8c79f0f921a5c3f253c784c2098c03286f8a0cb184483291b90e794e8e132806507b5030606082ca898f131c2ad539d8e460b229c9c085272309641565381844e08ac1805347845a0d948164f6f8f863dba77ac48d1de94b2611d92c8a60305941ca836ea5e31c8c16552e98bd617b41ed52dd8f42201296bc6990d521f22965c0f50aa14ac602b809ca55b4ab477e42fb8db60bec5be52ad9cf607046db52a1855e3d4415b528187a60f44300527b8bce1932925c7a3206548f636986d50ba148ae27d856d0ece4e8c41052218ada486a90ec0992455478e36b825081cb02d407251d9820648f28ddc2bd086546c62ef8556a33f1b6c12751538b2a158a892c6d30f8d448e33e84c30ab543962b68fdaa1c312042485077a0ee0ada81ec7dd0d6240f2855c7351019429e1228308a10b1d043594cb7996e08ec83bd221013d41c634b8268a09b1d9c9d1504989862252822c05b01413f8e2bb849f1fc61a1a81ec4c3232222540dd50338db61f227b7d0d90c2646c27a8c05b04d13c9634c93009c77089c1d34deda2c243a499c4dd18c5a08226e1d04b03ad3636004800b021d362e30b858b2135362607991250415361e90585509b0b05b43d683ae9b0718849254d818c2e162c26184ed09ea00fc9584b0d893216c43004b01961a15b45804d7b81a603640124d798c2a06248cf4d77a1ca0ada586c56b0aee2c326bac35f1add35ce71d85b91bf535c634c86a10e2935be0d5816a9adb17942f981d89ad706bc0344d69845a08a41ee4d09836234240ee4d658bd2374267cc4c700d1) (ReplayFast.packedGroup 6 0xcf406c800b06021c8c04b94a51a4e0b2a4bcc44515e92296890840b012e0cf4a21861b03ae034c0cd801b002a50a48af848b264a0462450c1e3264d131e0698097067a510c30d869f001e008481b88a10816131c0cd81d6898f025c30d84c69143025c30d8fe5098f17f4a3b40d3867a025c069822d04524c648af80c501da228445281d521c634240c884c6914b228419e915f01da4c6406285a7012e034c09f94430816101445284c78d621ab411386a70d3e08b44cf8fc112ca25740d384c702da4be2452c40508161ac435682290d4e1a7c1168d270212267c7e089a912f2271c4e5834f0ada09547b248a181a616944ea413f844e08a420782ac81a7333c04b8d79067a510c30d931901b2034c6bd90511a9a06bc0c89121081e55d409f866d2ae63fac3a8830310323f4c3fb82ca898f078c84093dc827f186c04b8d79263235ec6a6819101b2034c82881af2242103caba833d288604fa1a9c65727ba21b4478868a827f06bc8908405081e35340c885af012e186c6b58dcd027e4f1c13186ef06a6229209fc1af22420f8c6a68191018a025c30d8cf901da04fc08384ef201a127445290e51afe131c45050e59832309460e856d1d5a3b8c1418db2914b2ed45bd845d158522860d39145114222944658879040a188c0f18b0f162e43945844d6b8d0204149e38d6a9b9b06bc8908405081e16bc04b861b1f9e2d2c5ae82551b9a2e4e5c993c69b9b33e409f8107201a2d8c5b5856d1b9a3c841418f5eaaeb40bc12786d109e532be0f18caeaae7025c30d9476a217025c88555718af6033cab7d1632adb4e3c09a46939112226466e869306a94ece0ee81d900ae00ec9d9545b844e516c127556b8da2093aab4c5b50b5e066a6e1c615031e370aab3c1ad216608540aa81ed223d55961d293eeaac702ec1654e1d80ae027c00581129c37387470d53ab80ee4d8e2bc8db2a27b4d8c9d581b704393e5e30a913c809b184c02642c188ca2cf41ac842d07ae0e9c1d4825b04b244e43e287bd05821aca59ec46516793d1e7a38f43070a3e5a7a3c37706fa3d1aaa7c8cf2152553aab0c7e9103e235c8bf555fa3ce1ca437a900f0eee14249fe541da152233c3b3941d104555762af85630996043aaadd00f00260992aacc3a1233d555e02d8297014538e67998f4504f23c7270ec2e105d60ba471c4e1b9c3a0b941768e1a9c3b3cf41718e1c9d573acc73685b91d55555637c926aaaa7120c7dd43bd8fb20ef2923c72b0589438e0d68fe48b07160c87151638ca615ec345514d8cea194c923455389f615bc07b855322c64532a68c57d29a155463f0882aaa9f15542a985dd23f934fe0848d3f0c6a18e42b0954d8bfa0852aa5c4052241552641091130aad281e3b38331140d18ae10582090bbe1784315862d0aae444c411402980521adc28c84db09453a6e17b91e29d033a6c1c78e80aa8f1c8c831554582f24baa94dd29b07550a6e0ee849100b60a6c13254cd8cae1a229d1c3d70d461f749d1517383d61fc48b9868c8bb742a408b85daa997082c10485d72999488e467811724454a5e1999296a36b21dca6588d30ba6155230fc575236a23bc30f4d6f83e635baa75c60529d550362d3940ca45f1f749174d3b8c0e34ea6b0c13b1ac1353630d8d4c9a6b07b469a40c18e5a030259ec22716794de62d79378a6cb00849b255438caa2e0a8e4c56b23914d260d99348a4d319dc93455338a061cba3e7c39b0f461f3aa94cdd111dd545632a860d11e62194478892d101a54a41c89160a88b07ac85481170fe23392965c5010ff22e843a78587288a537440c86d9299d482e0d395149ba3045c6e895328c3f03d42ba953b0d1a188c30f85d30412482c965544b8176512a6e8c0f31ba155068fb9530aa7f05b449245db8412082c31685daaa7b15f49d7553b8aea1a2c8da88eeaa7313142765537822e42a440f88210c5a337aa9ac6db0f9d24de45988bb126e42a486692e50bb554ce85481170bb6431aa98c8ef0d1554be368952d808e0942a95d0e9038954a61c4880ca68f0d9c9a34df59bea04a47335527992632a461455258b6a16cc1b7552387d6121a475c8eb0f69548607f8bf6aa3f1fa49e091d7127e175c8669434a3af4f0449f80ff23ad54763f4881e8aa3489c2a8551b87de249aa8cc6550ca2322a3d8c0730f61545e86688792672188c8bf4ca98c1a06843ec82251952188c7e355158fb23f1a6f6c60d1bd94926924893ea0db01e4836551380e205ec0e255118d8246ba474c4bf0acd1ec61f781c88f5f1ebc3d888e8a88b200c3b59444a36b233c08b80f5041608242ef91b4aa1f0684105550d8c1a50d2a22c67d0a02161ca2287d0aa171ebc3d891aea83b15b4a0e55098d7246baa83cd710f2d539e20694e6a84703cca1150498b1e4122a7fc70f29fd039602180e4aa0b165468d550384760e9a801d003056d540639a91aea3a7474ca6a54ff8e121acaa7ec7530a86150428180c1060e0c1419d902e8e871d0c3dd86b30f821d0a94ec5b1253953ee3b892a2a9f31d4c2a154e3a9c624fa94dd29b074d53de9f988ee898f1f4c26354f58e9e166429e4d6f86ca35ba71dc22d1c7553ce0448fe6a9e31624a77c5010ac553b63ad8818a9d719442dd54e98a02161c2a154e781363f9aa72c06b03b5538e866868ca9c3161ca1084990fa1))))) (q (q (q (ReplayFast.packedGroup 6 0x246a26ec04b059a1b7412884db0976407c3358f971ce2070454984dd1da614b4ae544db86ea012c36e84bb0b6e171c1cd8e711d9600ac0e0815b24b61a4c42e402784460bac75088c7054e3b5414a8eb50dca00a46d5805305463b3413582cd005e136c01383750e063b6c692839b1ce23b2c0e0815b11db01f4349884c8e070dd426d86b7101652fc3818e7112120e644768b9d1d95009e39882eb1d4200a411188c705460a9c76a8dab09b63b340138edb07122fba463c2eb1d421cc416688c71daa328cae548c7805236ac1758ea1059a405476884db118e011c124839f1d9a0a4c5d248c7805236ac1758ea1059a405476884db005e088c3988e7105be572a17dc66b26d10b7e80a8ed10d82010c17d82491db60dd42dc904f1186247c40587b6805300a4111c2e51d9100a61758ea1059a00f439882a52b96051401440ab80260382014ce9901c1009e166938b1a4a1b6c977927d04d6009c025803d1c160b9cae89575052a0a8c0148ed71cf63c44ae78f17255a3b1411180ab09261b94029807d109a22244218cdd02b60ec48128ef080530b7c7388ed11daa3b3475a84db0052070402988c710a601f2705c26b059a37dc16a8e151c1e3644aba829505461b047098e051c16136c3728053038201f442988b10e01572eae58e0705ba3852aeacea105ba3ac2ae9c2eb05ae3b5aae8cdb705be36aa675c03d19d5573616d82e91d41222e4458702819f573406580cf1611573e78b84db1e21572e17682db1dad5726ae295cb2b91573652280d11409572e17182d11c0d5726ae28ec905b63822ae3c6a90eb9571616680e685cf571417382df1d91571676b82d31dcd0b567048e1505aa381a199c3332a45223615d86c3111a0b62ae1d0150b9d49ce48e8840894b1b242529273043d56cead98d3aa6d3012c9b455c19a52192c90740a787da029aadfd1c30c0156f61a180950299155626085730aa9471e3b391c6ab771fc440f51fba3f64a5294bd38f252d56e63ec854eab6f194432a8bfaa95f01aca2e51ffa95e121a8fec7f523fd04e619581388a9f4ed43b388ef119e42a48fe854eab6b05e42de54f7a9ee4272ad9c8d9119e48faad8c1a103c63f1a05ed10708ea1ffc2ff80bd043156be19e8490ab5b07c432654bb8cba52eaad5c193009956a600980e2ab4f19740bc8200ab4b1fa4a0e55a38cda1932aa1c1e32a855686268849f0af2384425b8f0eab3f024c0ed559daada1a2aa11c49d0f5a53aa805d2672016508a09cc0cb0271566e04a81daa8b301d4a2c559981da04c2a0bc865282d565e2eb9434a8e3194c2b69470a42b19bc3ad9214aacb1b6cab24f21845a08a41eb4deb83e21ffc23a8432845f08bc790827f1bd508be117828b1bd5565633584a70a79564e2068fe581363f9249ac9350d11457659e915cab230d6423290ff085a0ea4480c547092103ae480872301d60b22ac7c11d038956360f19466ab1710fc22a8bc0ab1308b41158436ab0f06c41ef81dd03b24cde02d9336ab0b06b410a5583968e2dbc3d98b66938b19fc4e2558198ba315c3d98becaaff27444ca87b313c153260d594c8aafb18646aa557b827a0852abcc109274d5016073866f1f653a06233846b06e50e46740839128093d061c78f40aaef0e047a35575854e43e2ab9c1651f5e11941b85567804a410c8dd55518ed6493a935c083012e073493554d98cde1d6c7e954bf80561ae426d85b9094a536438154a5835a3452801c093031a090480154418cce5102a46c5eb276551de0f58984a8e31d9c664c4fb199149e61ac9470a3b7476c35940bd817a20aa64ecc9d24f1019e0338264a8870954459911b076947eeaa788ee926f22cc49b892f215217548fd53ed835e02247f25173a2e65114477488f800e223a3a5c74b0d65412e82591b8a7bb19948259064a7a7035c06f8024a29b15b490d914d11dd49e6aa887e127a60f8277ac49324f13b7677a8edd05a20b941718efd1d9a2cac70553a9887a52fa91ed23d0ba2436429c86132431226e2d885b30c82190c44d5373a6e639dc1c48e7ca6e70e1c1c88f009a1b144c26c84a2829305240734d0b9a1a342c30048f985d623e299fc41d1d9d4c663a985408473404c11c51bfa37e11fa7a1cf431dd24cfc72c4f439e860c5418d8eb69e8739341898e489d33004c00580a086fb3d0c1c6838f06fa3a627a1d31906fe0e447a153199cfe0e0474152f182423822715c0130016027270cce2b05da0b7470c52db8f3e1e9c1d6525b82b606121aac79d06a91a4e1d98692a3c34dcc9b884eea2bf0fb496d510f8692034c8aa50e58c1e443a871c61b20a2009404484eea10304242ca9566a06f015c9994feb83da085237bc3fd06b243fc1ed86f7206134fe2c98d3e9b0f03fc10493a91b0d3d960d781050429373604b861b0cd6129c9a2859b294213bc0c4905101aa47826b5c1d924b6075267ccdd10662441239dc7d927d90b6616c873a99cf0e747d74b07802a006c08948a586024bc418444c782c607da069c0d3012e186c26392d91aaa3f940ea81ab114a0364a46819a914b131c04b833d01a64b647f281af0356438c0ea861b1aaa5234a52800b0335131e2638ce7114a06ac0d78d7b2631272e32886530cae2c1a4e3c1e3239e1a2a452c097067a186c0eb88a501b2011c18480970c36075c4528009008e) (ReplayFast.packedGroup 6 0x2346207923083f348fc46888cb0cc213ec33a849f2b66255c0fc851ca36b0dbc89451a583c608228c7c0031dcd3f9eaa795309d8315b432985d50bba1a1c91391a49c97025c7f34cc98ca63322724d5a511dd273607f8767236a18aa4e4c60b2511271e0b694e493870fb495b49bf82f2457a4bec5ad09821d9c42a419d8cae16c408b88ef26710446088897d092e4c640ce898912c2117c4f0497d92fa27240888e49135a27344df89d90cf6186466789c30ad6271c4b481ad213e452458649c78222273472489ad138e007c00c8203023216a472a49bf92c2273472489ad139225f4725896903c6273472489ad022227244be8e4b12d2194c4df84fb1b0d392e8a489e9213e3b6c4d149c781da03fca52896892fb27344e484fb022239244d686a50032252410289d90ada25848c788ef022e233c2d88969213e268c134897d01da4cac23a8edb13d125f624b93bf1386169c97b8ec104aa25f22d8c1a103c64a62102c961040a20fc4de42059072115c4f04111822208144a2894912c2004400f801925f64c444e480e31386027c06680751b2108164a289cd01ee007c00c81131c9226b41028969139a271c72489ad040a25a44ec8961022225244e689450aea463c47788cf093616c43af9309139234644f0935d0d561a9441a8776938f4cac72c8475244508164a28111129227644e6857501ea06844b081e3239e463a088ce49135a2734725811112d227644b08657128a15d407a89c7128a2584102875f034e268c23992238ece27a2102c65703c615d407a91b524460812088c9451c9625a400c801f0222273407a8e49135a1aac352942113d21ddc97f5421905e25844f08e5108d24d7622b89bc9c9739244d6801f0032044ca524e49a84220eca6f43179c92392c18b8e589eef11bc8d04f2b9eee0b847955311892e004424c80190c2e4c442d1935caa3706b489049c58c362712a6fc9e108962582a5fc7c303294bee24b80110936007c97d5421937a10f44b053198b42037498c54178cd633c29f5c6150cda172a9aec09d09dd4cfe2cc87532b294bee333859d0a7a4bec29f5311892e126430b85a329bd4bee3a980e09fc718147f14eeda67e3bb27a3c3171c913866305857110e1336e66d8e189e833d1c7a083891e8d4bbe9249176a46b48d493652eb8ae2207294ec7f925394b56405851aa58718542e5529d8d0207c494e50258c2a409266ad5d32ba926fe2b48cd5137d4afe0f1935d24d94ab6321863d0c0118c631886330dd94a1606d925b8122055a7d6c7170d861cdc8098faca49f19b486750858e9a42123e7c6db0f9d47f60c893449b5f36ac20e8daea257064489551ada86a17548e051a78c1a4a22250c4a1235d459696a82c70d520dba852c2ad214a0ada669c34319a545469da84c123590d3e3ec834f22ed443e0d1910ea22b1f645ee50e5890e4544872510f80ea183c1f69417039112ae27a84f109564142882c26f1f0943ee3dd91fca1d320e45ed50bfa97656d4475c6c511d5428e324853c869f4b141a75055a4520ac2827c5a920190d3e0d1834f217d40d63ee836707b540960c885ce9de310149284edb8fb248aa761d53721450a6e1ac90ff07b61f8c14d4e9f862a54da738c1a7222e0ef2709d1f707da4412705c3fd2b2133ae3f487d92391339e30790fa99bb4d9c9774bc9a06a55525e2c3ed22c92e962da931083bf077c21b4b9d8cde4afa491c7a319cd248676182891d3d23d60d1951a91db1a0423381f10c9a4a1421948c7a22a3baa462c6a30fc60dc41ed48b181623eaa438c65703c621c2445c34327d521763b4872e90a73da41428f58840b081447785d70d0d1ede0f186092a891ec60a181548e0718341f446b78c1a1a4e0d187b08aa719aca1044f7a28a4bec95d44dd8b4e443a26dc2630286098435280091fdd12ee3af83558b1a493a16fc6a30e290a9e2bd9274854b1834039832f0aea03dc09b885710b2233c47a92c28547078c9754295852a15c44914295979215b45e24223a1d2457a0adc3310ece154a05cc21101720526aae811480fb1b3c90c40298c2a433a013c27f1d75000e16e82eb0e620b34750802709a200a476880031d9a572c02182e51d920a8c1118249073e39c2001c73105d63a8401384d100523b44360807d02b63b6c16695cb0086328c1728389101609341248ed51d921a5c1118e7107323b2c3ce87b5123624844448899118a13dc75a81490946000c01783551b560ec401841498e6200a476882cd2b960b94764850d0a2605247694223806a0b7a0adc2cd0db6093402195ca80fb0bac75082e51d920a9c01482a5004e1e54278402985d63a8416686dd005236ac6758222805301f476682eb1d42012c16686dd04a20dd480a826b004e13440148edb1a4a0e6c7388ecb00560704172815b1d920a5475a805311d901f61758ea1059a4054151822280530bac75082cd202a00a475a8295044500a635f82eb1d420b3480a826b004e134402980291ce200ac0e0807d10a622c41728ec9054e415476a40298d7e0bac75082cd202a09ac02586dd04a2009c26883991d960b941d98ec9054e3b54372888b234d009e1758ea10e620b340148dab0446231c13582a7052a0a8c76a8eb51d9a1adc37280271da21b7402584bb04a216dc1ba84db1db613741cc8ecb10160ecc3db8cdd1112)) (q (ReplayFast.packedGroup 6 0x12647be8110997b007465e4e2d987e2bd491a8a889c4748d484692fc8ceb19d4a094ddf8aee377a6cccf7b05c60b447164d939b2609e413b8d989b27364c1488e229a93365c70f827f1c6d330e32393bb22f532fe65f8cc305b6352265fc2d105c632fa8a9c01b001a03a27c0c03901d13dfe2d795a29efb16542b04ed78b4e455274ad14317dd3a4600a800903353a3ea7082ce9d1b3c84abc811123110dee30a837a859f000c74582cf1dcd3a2e0018ed6859f0b3c7584e89994a386a66ec10922a502fe05f821486f719b48d48cdd249d0b4e1698e8f1d2a0dec748437986f23a2c7c083831ef90de67448e8d06f23dfa744c38b06f63a229f7ccdd219d4176006816920b94f0e37c86ed04d94dee00d800d01c14c0e0d093c296ef15d45bb51ef80164dea1e2c3c5059147a62f985f107b5468601e82489e030eec15b4123864a04bc0918df49de71a5c8f44eeb867e124275dc3a12715248677589211d753bae7758efb04de3aba775c27304fa3a9a752c1a10c1a377a14dcd2d03620a6a73ac19103a9231e02b8115022607bc8d08e2a87130dfc1c4930326e600349de438986fe55cc491869b27de0e3a1c0c7d90fd2069c8f7437f86fe0ddc73a838507123a94ab28ef286ff3bac463837f070239dcab28f009ceb3bac1c38e74a6074dcc8cf8e6ca4c319ac34081ef01ae1414930864d0eb61d1c96e4fd982163f62759c42d260610ca736ce6d1d4e0e3473b4e6d870a0e1c736438f9d660e3c1c48ea69d673c041c28eb29d8f19bca76424f8d36093a462d3250372086c76388c5206157ae1ba840b07760292af4c08d03a953ce0d794f2a38f03dc8e355e7830216faaf2cb8b08962b0aaf1c707246949863359260a337186c8cd54218ea64c6406e85a11e760c1480e80c1284153162af85610ebe03b4a628822abc30d24a3a403f8c9218e406d8589021214fc01f814ea707184c04885a72705577e0848152abbb20b423e51ada15243348d655dbabb6113c21c8af4abb72b8c21e8be8abb310f457555d7984a3ef460f55d5833238cc1d442e7858e4a1c16281f50c990b5617382d4aba7573c1fb83eb15092b261ec8ac8ab3f1034acf527788ea49daae8c0bb0225366eae88127025e366aae8cdad024a3932ae7ca7117320fb45c055b58cde150aad9c13d266556961b187aaab3719ac8cb4dff9bfe3842947c6470c6e4a3c34755918f8a4362abbc60320d64b3e96786050c122a82694c64b1a5155d63a980dd0a8555be12d83deaaaf06c45e483e0a32b3d948ca55558df20f82aa8c499022233449ee87710acd05f60be9322a7f3005400681d927f20752367c6cf0d9a433aaa7c11711de5332aa5c4431889551685e95128143003405055318362552aa89c657122d53d61f883f314e1539630a906aa9c302d470d54df860238945ed52058cae1a243058c6c99bf16142809205232d1ce666f91c08d870e241c3892484731b0c11c873883b710040ed4cb18be217cc65854d5875e205465054bb80160b2aa4ec2af04da2dd2a4ac2971a9d51b601d8e32a4f7179493d4581894610bc2c054218cd6150aa0cd01f2aca433a9fdc24707514fd61fb8b7aa7bb006400f810ea23b181c88e535382da34ea942c3cb079a4ab285ed0bd29a9156633e85ef0ab219327a0c0bb021d3a0e00a801b021d3366abb8f4087230e441c3838507123a0a213c42719b1403e80792870696158c1aa8057017634bc0528d27021d403e8f3900f250e485c74c50538fba414a719c165032d35ce6b98e32a4ef07c493b4a4b81e6292a8e5c0ed29a13da63378f68843f00dc10f485d8c0a472a2cdc59b25091ff63fe885c854f194c15344a5806e129298ec6092b694b2e30893dc9a1b1b0468642d98d860b627f1c6531fc54a5e09d93faa46b1824a5d48f9871a23e2917c5072aa1466601e955698c30a7c6304f1390023c4a656c2ff19593346668811093832704088511386620cac5e15105a0621a8483147438cde1d0a65bc337196d40b6790902ca07b0ffc8cc4fcd9aaa51b27c2c5b320793da64e092ca9eb319aca70408b8012022a290c6530a413d1630495128e77069c39d4b018d062c0279dc0dd29293c8e33794f49e3b02649a94f138fba527271cc66528311d2633687489bcb208c88985549bbf195c91a4dd78af655ba6e7d297122d214e0d693a123111b2601c925689672004917421f8d924c7410f428d9e8a09fc78e42818cd612ca13ac27505023f34147828d1b9d0a0613a8dc91eb20a447b4427584ea0a0413b82791bc90a0613a8dd704fe3e1213ac27504fa09ec6ef426d850209b471c827504fa3cea140cf1310a60a041448f609e273c7478d828f1e4509b6136827322093c3e340864d0be6085a700c22b0016007c05d8fee858734bc1614dff9e2614647874dfd9bfe38041bd8dfc858708640f782c29d8f06e49fa430fa8423b1c1878eb4a8430c4c1858ed892271afc39b891308c132be32b8caea77f441c2ff90dea6bb119c084932aa623066c01281af1ff1032632e80c902fe0802984c23b081a0ab297fc40d2b3533c61a484908d57102c35586af003e1a9434e846521fe4af41ac8cf1085a1f1c5c392fb86b222ac1634d8789f615b46c352998cae03fc6575231a19e0e942e5522387320e6c2e851cb82f2472a8e7c66d2539255e1ac83fd2535) (q (ReplayFast.packedGroup 6 0x2a7e5ac8a9f182a308a54fca9f16b2115c4168c8a953f2d6463a8a9f182a3224646898d193a307c48e8ad2982b115c60a4fcd8b3a53e263ac35320da30fa610c43d187d305641c8c8a8aab03dc2aa4bfd81da4caa5fdc10500d12da623a932a96b3315c1a9c35316251376283872e86a70d4c60a93af229d0d4e41d93b718ea30548a78fcd09ba29341a981e31a4e458c4778117106a30845b490e7183d13768a78c15276e31d47e683531a4e137441a8b590c1615dc43890dc86a710140d89577149a03342bd835302da58045fd845d19152fee41a8bfb2a862ff2b00c46506b2255caffc7dd07b555de2329576abfb186c04b942898431d5c61055fb81364292afcc23b25924db69b68302a87750ec0aa514fa29e30faad6c18d2bd156a62359577880a33c27e6c83f191131a611d8fcc982b20fc6344b59982a2d62ab5c0092b5131a66348b12a5730fd495c4c69907631a2aa6c0cd1bad5496432869298d32a7c6458c890c1a31a441a8c1f25123232634cc69213e308ea928a9e96d32da43ab8c22aa4b2d9c85d8c88a9eb191c3248430a54b1a4c95288f498d331a441d8c8aa90b0cf4a0c4c699626112c61f4c678ee24d2260acc6918ce462c60a429b8816119414d53b7907e4edaa0cc46b07fa12429dbc50d19121c0c58953b3848a4bd2948c7530b420d0498c80dd060a055c0a993b727c21e5a924c33709211ab63568024a2fb031418347038e0641b48a7c83b0896322a836c43d18ad41ae2be906c8e072c4c3818c3e97f34a4493347038e0631d48be8bf920d51d2e39f874aa14f037c853506ba0d6427c5b3506ba9ea41ac4168b6703e23da48a78a4d183e195c6468c7f0fb247942ba9248a29f1fe40f88ba1035a19bc3a78fd3138235d42d08f6521665294012911f031a036c0ea8f4f02ae0e5c281834120c6568a835cb672292460a62cc25507d60ccc45988bb223643348a7868897f345f43818c7520d64ecc5fc889f28312fe662c8bf8a767315c5698401113e06c4337874f1fa632349d9948508a62f5aa42d4852a494ece4e789c1149a374430f88ef18fe5334a9e8f690c0631949d98fd6aa4b3cec98c95651c964072835cc57193a20b460f8657191a1f64112928b0c161d7c3b3906aa9eb2b4c62b50dda1ba308aa2dd319205e3cea62cc44f08ba31628bec7031a4e45f45b35419a83232328bed45b22f9526e065959ca8b720eca0cd54319154ebe6938b66a6d7407479d50ddaa863082835cc6529a631fa826c0df29351c0e3818b12993b115c6454bad86b21ffc64e4ad3889e2fe2381cc3f0e06427c54f90bb16cd1c0e8268703153e437463a8c1f175a2c5457d860d286a23ec45e83ed090e1154196833115a641ac55f516781aa459a5d6cbad08ae315a28bc2b50a2e0ac25d6cc5907da427447d88bd08a6121c5ed832d06622eb4835d06b1499437660f8a9f21ba45f292fc59b231145f641a8c8ca1bb18349448c8aa0d708ec79d470396262a7c3818c1ea09b20ec5898a9f183e20b4646898d18ad1c0e84e88f310ca1c0c5fc4f7d8aea41327b6c62124bd3726198910e9ad3025c8cd4d558a0e158a69ed0a107da45f24bac99712e9287e1398dc8933311ac8c44997a03e48c2462d09f118925d69b39419233e52ca4b9c619035a075a4a1c22704524dac2788903128625cc2be8974931b427447d88bd11de446c1f681a30fb20ef4243831329ed0dae340836f06d654943d495ac931738941808b7493031dbc7b6497f808655aa4b6c577275d053e08485952692053c3c295f892a353d49fa414fa6921dc40a7810929da165469f8d3d12a217f40dc8f7d0c6a191c3248219174211ec41d81950d3e1ac43e48227045a55dc1be898d13162664944899692a3165408494ed1a7a4d243b8814f1a7e0854324819521ba3df42f485fb042a18e410d8d150d62089c114896d068e25448df883b20d64b6450f4951868e08ac11393a710821dec97682cf12fe2604221895092db005c0518155069246fc20c8d68829f0424a7685951a7e06b4a529349042a086c3248f7d0bd2053c69e822d0d3e1ac46aa8229044e0d2441d88d102aa516c0e787810f9209b466c896ca8b706b424581d89aab16543248f7d029e17a49828fcb0ee246fc6aa945b2bf655340a295fd25da2102afec8410ef60b3c1ec8950abf716543c28154829f02349d0814f26be3592afcc1550072054aafbd4ed068e4ca40aa49cb93961a22afad3050a0257b249ac60d126955363c28152a69304242ca856312321924aa64d3d821200949a48d3d26094fd653c93f517d957ce31c84349937326c5ba55f18c2a073c82554138c2a49ae2d7933d29713cae79582d72825074e0e9926a85bf1a6c16f5233881e48caaf7ccad08124b7aaf6c009002603a2717c5e90bd61bea6fdcdfb1b2e07047174e37886a192471b9042ab471fe421a54ed893638daa09cf2b05a23ce291ad23525b70b5c1708ec8a46b3a8c1688ea09f0f126424d855f022138fe7c38e2f05ca38fa7c3c2ed05c63e1a81fc35f207d423624c849b022216547994f81816a3e02164c0b505913cce2af91e7250e1582794d2d304993c6e38586b297a71fe41b087bb25b61eaa5e6c65922392f1e5e38f7105c23ca25e3c2d705a23cca14ac29517a62f342bb8bc69e333c641688f1a9ef70b8416b8f549c6f) (ReplayFast.packedGroup 6 0x18bc1d388ab0c06181c0c6942518d6038c3858599013612aa2c2c585075122661ac90c307ae4ba48f482bf0df22e1a430c45317b2115c647843d188222741ac88db154210044df8d75036243ec44c8b6b03c61fe44ea89d9005a104c32e84830ea20d04485886110e621b438389c3215e09144f28a09060a18e406e8fd318ee1eb4ab2911d1c9631aa4f2c2bf057a1acc01287e3156d270e1ac90c322520f5c97491e9057e1be461149bf8f824fea485c341272608ec6bd92f491b710f4620889d06b222645b5845317b21edc71183f707c61eb44558bae913b22641908457191e114c5ec843d1882580c5508d75184a1f645b5875710f625041a089d513b22ff499191e50ebe103411d809519024bd4820859501b2346a44cc32108ae323c21e8c4108a62f644ea89d906ea2474612815f0e0a2a82194c32d06522cc43178b3e90c3078c4ea89d9234a225c0768c810b2a2604359876b1aa91bf66c28fe282bf10f40af432188263244190843d08a6115c6238bdd192624745b881e30dfa294c94692668dfb104c48e8b7106b2078c209865d1f7a42ec47788f1154a045c38381b10802225c642945318f61bf40b68e4b075631bc3d6911c8643104c6488c2b087a311c2298bdd08ae324c4e18aa50ea2218452986050cba3ef447788f111f6045c448870710b61d5c5b88c5906622edc206833b047618bc9768309083e0c84062932b1e6a3e340768fad0261218e30d942c90c3104c6158c9113ca27a421e845308ae311c5ee8c9313862a9438288a116e11c166ba834103e206b48598f651af64ecc01246fd9f7a23c438385b7124a34ec3d68c6f113257f20fdc18d048a0e9a0d4c6fd02bb15dc84140c79f7a23bc854865d0c5a07ec40f91690ec21d943ea88ea815f09541f587d906ea106c9f188b3116a446c854886d124e0ed485081a503520d3431686290fce1fb4064815d113a001c21a80ef018e0ae405744938fb2479203fc705121601fa110c57900ee4e320afc6770c1216b45e281a3137e0fb43ec88db10c2218c43288e109261b1488d90a90e0e0ef4110815f077158561fb910ca517114c22b8bdaa2b70424a524bfd8fb24a2a190c2b9083e2ff41904cdf80ce0f72373c0dd2429057e373815e9133063444c491b835e020c0ee4899848a0eba3cec66719bd18be11d88ab0b0b456c1d343578b0a1f42033c6010df2019a0afc79d0c1219dc32e85ad217e1ed43f7891b1046226438d835702be18ba6c2cd851a7523ae7de88f10e0e181449288eb0b7905060a08fbcabaf4f0433a8938aa4708a411382aca7d3096c15749bf8c1226fa984c7d70faa1fbc85f519bac2a28aa209c82d082543a68a18c168ee7113c3b94413889e104c3b9c4571809104e41684130ee6227c74e4d1f8ee2450a11cc037047131a630c840d18d11d663ac93e88ee720cc3b9499f88a6115c874492fab3e23323b9d617087a1dcc6068c4111422d423b9c4572c36585c209865d0b6e35d4a918c25133e268caeb8b4b185223bc47881e3125e347c08b886d112e0824933926d183a03b4515819f28a64c2460c8b81065a121c1f187730682466a3b9c9a3133e091c12287732a09466e8cd816d075e392c3d68fe3182d466e32e8201238a031460b8309012e466c3bc940eaa47585c32e96090c0a1a2447781170eae115c4168b6ea15f0c2418180c5083e42bc10053e3865a548a991d323065a2eba984c40d04760ce404a9309214a09743a283090606031415f8201284a4f8a68fc7bb1a3d4c8e6128b6b26462ebab0dd61708a62efc59f88a117b158665df8757167d585e41684570826452421e8c44ac2303b418e559f8d2e1c449505553984a553460c545786620cb450c4d29831a567a5d6c4771759104e4198412921f16148cb4413ac22243c209909f2bb5104e2db890f0332120caa984131a5229e40c08e769a53120c48784132aa616dc0cc81791ced243e4879610814f2dbc0538c28921f243cb098d292c2e5832694c7e108ee34a4a2b5617921e584caec561592523062b09c785277d243e4879610ac07580c6125611905a115cb03490f921e11d423b95d92c19583e22b8aa2ac1b10f4544490f921e115c4168aa2921f243c4168bad1d394ade620844b191d3a7621e845718892eb60dc8bad226d243e0bc85b7259e120c32e95d90ffe07c489e96090d1223c4479870710ca4c74b0681c522be4adc03583e32ba60ad438982ad182e243c26c87911d3958360cf9106ac13115c4168c8eabb357640d183ed2c115766aec8c0cac1710f45a85609a56e53e2b03cc8f2c0b2a8c85d8b6eac07029c5b542a38b6e4b3cb02817925a2580c15192b716d558165508a6711422a12b01c3ed218b309485d8b4a91b7197486288db2639580620990d0a9e353c486f55518a52055aa7cc43d188153c623a85ff23d9501e23a81f1086d14c675b8ee504fe36b205fcfcb27c202fa291c5230a6219324bfc30312fe0c1282ac303280e0c12809cfed20a91dd624d955085b3404c16c4747a78e3ada297c7ff0cfe17cc2fe81af004a410c15e850501ae193421a830701860d843a387590a5e045435987750abd4ede3228214a75f18e410a532387d656328a7d5e5176143ceaf28b32a1bb0604991506d821253c263ac10921e5270e0d189c2984743eca1288bf1fa52d66937810d0049)))) (q (q (ReplayFast.packedGroup 6 0x508c5ce42bb935a26a49488341186e42047608c3a8547269c4d58fbd11e21c1c43688ef0c0a19dc32e85b70b5a38b454487ad2b4e4c74062849d242a30dc28888e50fde1fb485f87d70eca53da14ec6390c960d42027c02d01720c847de88f10e0e23bc302845708a610f4209865d0b6e120c1ac82a3062643ec3fc829d036210046ba8585044e013c3af876705761d4431789bf048a0c7c2ed8dd101da0c5418c831b065229244a2914325462794520901d148a127c768432986b20d04a7689e5141238dc7aa864904be1cbc5c3431f848a0d644df8751044e1fe487d85b712d22d8c4f28a090c7219247e983550f5a2d6c80e911d173a2d7215dc75f044e3ef4477841309060f644c48b3f13ea09042ed8dd101da541450e404f8cba3ef4478870706b218142c282270ff243ec47790a911220dd420984831d86208440f896912c6259c59f83290fa61f5c3ea87ef137e09141ee88eb13ca094c0bf817314120c8c18f9043015a0aec027888e853b0c8422b80b9005a0a8c7de88f10e0e23bc854845306ea0a743af87610ece1d9425084ab2176176c6e88a9b01da0c544f7914325460d042ca8a93152e15dc77144ab8c0a19744b1896714ce217485f879b0faa45a2250cb3f217629d214ecec312c60a72189c32108ae02e401682a306b23ef4478870711de045c30283750cba4a2c4ed89df13ba27845b79607018e3b0c2ed8dd1112e10046ba875f01da294464185850b2a091468d42a386b23ef4478870711de42a4302867706ea19742d6891d08e207c44ed89df0862031c3f388e322d2207c38d87d30fae1f548c690bf08022a8a14ecfbd11e21c1c47790a90c0a19747618821103e259c9848a66805b02e41908fbd11f622f447790a90c0a115c229843d005a0dd432e829d0546576460689ab134e2f0454487d91a7242844108b510fce1fbc3f6875127c61d945c588eb04760cec206816d060635449ef80c1102e2e92151c0b906423ef4477811708ae0dd4209865d090612ac189847f0546525c6ba84a1134626844ce8b4b018e3b0c2ed908f1ba2225c3af87610eca03b418a87ed1456307448c88eb0682132c6bd934289430c8405c83130546120c209847f09563ef447d88bd0c0a34e49f18b31067610348684313864202e4255829d1f7a23ec42d88bd11e221b422b83750cba07c418985150e0a28ac4d0899d0662031c24383e30a322e04250875f0ece30747b48c192aa6088407690e889433ef4478886d1342267406380c9119623bc85488cf0cba208440f85dd0fae1f5431487ef11d605cc0ff8861183a3da460c84a12aa521862ba92368e0b0a74255851503e23ef447d88bd11e221b447790a906ea19743ec90a127c620848f2862d0c521fbc3f687650e0a103428c47059f7a23c4465886d08ae197450c897b12ee2ea4a2b80c911d63da40b981ff174e375c250cfb701de03c425045198ea222d483f45158ff207c45d0915b02221c12189c32101720a743fc81f1174212ac7de88fb117a23c443688ef2152446c22b8375090614541f18417090e08ec19d92f5018a0c4c4d0899d150a031cad34313818a0cc432e87d902be428441091e5129227bc316875f06262a6c06c8201076a04242ca816d069a46cc68d4515864202e4255829d0ea23ef4478870710da181422b83750cba16dc24188611342267454280c702f22174ad3931d0f5a536460c919b1a76145428c8c170b4e35dcae98fa090c31d4419080b91f7a23ec45e88f110da23bc854845706ea19740af90a127c618b4538833b116a4342255c29d1f7a23c446588ef2152045c22b845306ea104c32e8483177e586488a83d9130e260c0af90a103e2208453a86290fde1fb43b289f5035a23ac8ad8f6902da07fc50e8bd129ce3edc24f8bca853b3ef447d88bd11de42a422b83750cba16dc9458c2913b6277c3ec815f2142208455187ef0fda4f8c3b28bb511d6103411d833b02da24ba05cc457087a310464784ab123a2dac05c83e308021edc55040b98906104c2298bd908ae323c21e8c410642218452784ab123a2dac0f1926710e61c1c4368359066200b432e80b9154222743db40b986b226fc3a88a4f123a2dac07981e321f61fe44ea89d90362270c45c88db05de28240fa8649149e2dac07987950f0a02e4aae829d1cb1236e6ba81b106b20e9c0b6818d040227948be48b99aea06c41ac90af1c9a09144f28a09060a410c94b80611a1122d611d833b215d22762db92cf154218bc1fb8bae895721845278457191e10f4620832106ea30940af8aa109560f8c2068c25175e09543ec8331090e281c99188b3117232040f88891223642a442c8f69076a208463b834d0ebe0884ad18c6b057258448a144ab88a62f642098483095611fc991884786764342255c43d1882115c1908375184a057c5508d7510c2293c1988c8f08a62f644ea89d913a6275c0f884ab113a568c15c82bf057a236c5d783eb0666095445988b51122446c854886d063a249c1da90a1019203bc07881a50fda211a46dc23b067622ac1d39425031a1c2c0128087056d2276612834d113a2ebc1f59443066522760d6823b06764bb420f8fc2895710f4620845706420dd4612815f154235d44308c8f08a62f644ea89d90cba18b4850893912821c1c45e93e3175e08ec19d92ed25ea0afc15e907f083e) (ReplayFast.packedGroup 6 0xec403f802d19122d9c64687030cae227c60f8757022e22cc21ec8ef0a1a272c34591630c06182c2b68a4d18ca31fc04b92a727c62eaa1d8c07f090610f440d84a10761146662c8bb4876310f43cd865700fe00b438183b1149a458c47788f111f642a443688bd08a62f5c22b8c8b123a307c1988c592142121c5d5862d07c614621d8c1bf213e456c1d88edb18fd1e6e03f802d191223dc2419463087b01fc0168483087a3234250c8f7108110f68a4807f80fe10f42508aa114ce2a9432b954324fe58143cd8a888943128421e88472176582a423d4f9094310f42508847217621ae2278b46908f02e4250c43d005a2a7c42390bb08a6115c2508b6f10af1d443fc9132908f00b454f8457191e19b442b443d887a5834423843d0f371e6c2278a788f3700b454f866d0f863f4c3a8845314e910f643595db087a21ac03f8847005a2a7c44788b5213a23ec42d88ef21521e6c0dc889d0fce191c325881f27821d7c61d8355186a337451982150662472a45ac43d188d227622991330ea22f02447d4f910d7427c3cd484780fe51ba3cdc07f108e53e421e879a908f211c03f886b111e113c5f0898d180d223e0168a9f0cda1f0c7e9875108a62f744c68bbe90d700b454f866d089e2ffc42bc7c31fa61d442298bd8908f01fc423845719262634614407f905a583c416807f2c124274477811725fa031a03fc07f10d50c2eaa58c0480ff427cb04807f08ae20b4b02407f80fe21ac3ff847503e24cac9df910710ae44f43b881b71d7a57441858ece80ff01fc435c82d1d3901feb0486570ffe11d4b0981f1227a20b44358f5b00fe1a2447d8457117a2184243407f823618343058a851526095453880990e26376403f8f8a90d711d43ff81f1105a44f4196845725161dcc5da851788ea1ffc0f8958919a237ac93b82bd057e0d7c1b093290a2d218655183ed1851145eac485170e223c6a42bc4752c263b7a423c457191d205e6488c2516d6462c64747b7835a3efa3dad2ff04760254a35479b981a2a244c68c4683bf3fc40ef86b28e7703342bd900a8e5f1684aba471b9d3e176a362c56b23bd0a060c782808d5b2f7c8c58c028a2b2c1c7e2450b80e60fdc0e444ab9fe2476a151c56d05464c2a209c3312a99053e44a814e87632a0c8ad8c1b06531d9c760922a863f06b4859868103e21fe48ad8f650c9a1ab428542a3a44e1a2a064d1a9204502be9d7868e814f4c642cb936a805b1c6c3b9802d1072032418f81b1080200b405380af0546115c19881e30c3203cc6e8885710d651cc63c80cd2262271c098431f805a20e42418413015e080c23f802d014e115c4cf8331185256341f183eb108e2ed2057c0af0a2a00b2057c02d08ae02bc1d88839095502be0168457063e00b441c802d0192529407684130c3219ec0d68b0d03e235d405382a31852276c4ef89dd0fb202bc5da95931a5231b45ac8c830ece379426086292a91057e3338fcc81930dd40af80c9005a115c19440c98546078c053865d02f221bc0d092fd08ae4afc439887510da1c1c43280c9263a339c36284a31186247c3da879b0faa56c20fec1e103fa566410e471b907200b2382c3ff25f50fee2278a24814f029c016844f08ae20e460240c788ae2dba053c02d08ae0fec016899f08ae104c0638203014e145419cc6190b521a3c31c8637068231a42418d75107227844ee8bb5065a282476f82bd08fe447c6af40a7818e080c016899f087a104c24180a7151211f43db83e307ee2e2c19c90d0814f031c016899f08ae20e455180a70f6e0fdc5da40a784062a8c0538e2307fe49e2063c02d08ae057c41c8e9d1aea2dbc4ee94a5020a031a0afc02d08ae057c28ac8391d39057e1ba82a3005a20e4551815f09572dbc84f8c2889270d3439d43fb90722942063c1ad216634fc08880c686a3103404a9224865320e4551432187fe507a18fc83916dd057e22b815e862702541a38f1d25ee1c4c80942a3882600b422b88391925031e88f8025031a25ca016c02d018e576a0d4cfeb029d031e01680c70c0a0a8c1898fbd11de23cc08b88c9089e114c22b8bbb168e30147618dd10bb649b43af8a2501da54842ef940f06824a8c2ca8bef0ea22fcc0d48796862700b420982bb889e301a151c0c7005a0a8c84f8fbd11e2232c47790a90826113c6038457180a264c4c781f10cba2f8409a87d92142456c41086290fde1fb4512875f0eca3da419888eb17e607fc7db8dd7093e03b474a42a3818e00b4209844f180e29e44c6909f17c104d65fb849317c1031e01680b9889e2ffa027cbe11a722d1a016c41309060dd4190843d08a6115c05c8fbd11de045c02789ab134e2f04063802d16a211f476185db1ba2225c3af80ed062a28cc61d940f25460d042ca8c35186e15dc7c4402d86ea0c8421e84570172013c74e8453178226ac4d380c7054606fc01683b11f7a23ec42d88bd11e221b43a882bb0ebe1d9c61d934914660cc40648487026a30dc89880cd1bae05cc07680ef01e2450c4218c35115208841fd41358cde161ca6994ef232e30d407680c50afa04d215dc43d08ae3a742298bc11356269c06382a31f7a23c438388cb11de42a4467865d0b6e208440f85dd0fae1f5431487e70fde23ac0bf817303fe0aec519833110c230ec1898c370af6375c7db8d8301de03c4a8843139d8e)) (q (ReplayFast.packedGroup 6 0x290623284908a2314446284167a1ea4c5c2f6816726ad28465208a1100f228d2520c07500e62e4250ec7e307c128660168c1293eb00b461848eb9fe223aa4efc93b21da249a4edc1131a69275e23395ae8fd71fa43f58c4693a74dbc62743678fba0d9c8c649d1805a28ea199c58d0666448a4e7c7670ade03dc6ab49cb818a3fa24e3c7b31925270e0168bec937f00b454749ab8fc655ba4d4c1bb2245269e11d833b0561268611f959e933f0d64317499d8ebe165445a4993880e4874a13498f812e52024c6c59528fa522c48549898cde1d3c5ce94d329d2490c40c49878ea23f4a4c1c111021253b24bdc18706b646ca4bbc6c901624ad4156497381ce19ac9bc4967979e06248284963a4e20c224a8c7910569251686d901e925f0d0406e9474923f2da488393bf036e1dc4ae8490ba8c2055205ec0bd10ed23ae963843291b715b466448c38afa373a45cc3ff22b91abe1ff8b3c8ad71abc2b548b59f0e346a05cc0d5017122762418950911f120cae9486b8ffe501a430c40b2b591b2609d86c8908f0e6c925465d8cba4c723dbc02f1a191ed61a98afa85031854140479b8b1a48ba3b4c76d0ed21dc408886b28ee716dcad0476b881a400a160c3ff05811d262048cb68e2b17e4a6446f788ca1bda2b5c58f1f0907e62b581f889b708a426d422f80d608ba2aac6650c220c24181852f816a512222bc7e30665114e3d194e4887b3ecca24415b83e21994308867b0b5e0d640dc8471292e056c19cc80128f10cce2fd87dd23e9076e38a826c82b7077c3f19554817b234c250404f8362076a016c02d009e02f460a40c781e603dc5b140bd887a3a742aa80c708a6013c33284570ee631e405e815b035a06446e1900d0b4641920adc3391852324c0278aa30662056c8878c831a8631b205ec6650cf616bc05e40c788a6013c33287490a5e031c22b877316de31e47cb81e30eae033408b88b306662ed4206900b0af248b463640c78a5e1d24229804f0cca16bc33d80c708ae267c3b98b6f0ea620cc0c881e30eae324c39e8117241622cc3f38333176a0cec206823b06124f2c181852708521932063c52f009e20cc063876b19264264622476ba316112c623474988a60ce429792e108ae2dbc4308d888a5f0ce444e4453887a013c3088339201a114c5158a510a5e294ca2385a30b221fa43ec8a451482472452440bd83e202f23a2c35f23651cee0c48d6e867310f40168c9d067215560278611288d0ce619c804f087a115c4198c928a5f20cc0274453a09e013a19cc453087a115c63c843d08ae2dbc0f1881b009e0ce452880cd2962402a19cc43d08ae2dbc0f187731d3a0d644f089dd009e267c1a0833915460684297912707c60fdc5da939304760e9c0c591391af60af4a6f452fa5fa21d443287731d3a0d64027899f08ae12141968bb504760ffc9e583a725ee05b4636860f22c114661ac918c88a710f484f8e9c889f1d148bd9132887b20e402743fb8a0640b21d8c7670aa90aee2be92ee826b1d3c03fc5990eea5652027c04f005a30840278e9d00fe013c47b95da8173168480d404f80fe013c0d8843d0c2a16bc1d882bb026a078c05c865707f6114c85a852f0fce1b140798bf9089e1dcc6578bef0e9226444ca8f130ad248bc3594453889e1dcc4168c0687f715d494c42bb87f6146432b807f009e06c421e86150b5e0ec409a81e30a5e50cc36282bb216a1f9c3b98f13089e114c3a48991132a3f045dd88bf09bb1dac15f84dc8d8b19f43f194c687f714641d8813507f6078c32b807f087a0ec4362844f0e751b1622786c48e77361c5f946c593224a646e6857117dd04d609a86c48a5f113c5fb451f8aea1d9c7f344138ece0a8a09ad09f009f1cec09a879b076202e43da83fb089e195c5a3804f17fa550430f860b0ebe15ec5fb8bef29a614ba09ac3b10f6a1cec03f843d0c2a1a040d681f10f360ec428c844f0b5e1dcc3fc866d0c9a13e440386570fb2263c4c98a2518b20cc45bd84530e922eec3a8833b1fa61ee409a912f0a0e2fcc7e0857b22c6104c066870b0df223bc47890a911964284410851f0fda0c6c81c8f60826b04d47be8bf68f370ec43cd87b5889e2f823cdc79b076202e432b873b00fe10f430a86c5126e08945fe844f0c162fbc9f18767012e2dec9538bf68f371cec40d807f087a18541d884830d0206b40f890b30f6e2c347b293a10312009422789908eeb14149a284a70b320624871473b87620aec41683b10ee51b161d8886a8a5f113c5f94519876202e2250c4fb0d8910f61d8802d15a50ec603f84830a32206c25083b1005a32245b3870303c610f439d8a4c887b01fc01683b10a3232245b387030cae10f460f840106b206c4aa18c8b03c6120c40d90b50fce273c4e88d751b0e31fc2298bd703f60d644df859521f627948ec8a091a36260431c876b184510f649b91f7087914663cd851900fe23dc22b8c928a33211c32b807f0f3623dc1d8889f0f6a14bc44e84570a322942297c3b100fe35d43cd8847113e223c3da87750cae064447b8615081a08ec19d94691a9644ac71d81d521a20e9c2fe852f083e412c180863526e24ff422b8b6f14a254ec64147b5911e01fc47b83410f6a227422b8b6f176a078c19683eb28cd227622b8c288f6b064430a840d0f69223e03f88f72515211eb048c908f37) (q (ReplayFast.packedGroup 6 0xa963b382a49877119ca4b898319e2462487a83e301b209140cf81c9061201aca014c378b0618340fe901b186b4a245e0c45f177d160e2c1833f08be29d22c1c8350b0529fe07b85750cae032c195959c9467119c2484949950251c453f458383fa119c32b8683154a25243f483fb19a627bc4d68a8525ce4a248b486030c164b3c49f8a93219a1c4c8b1868b152e15d42538583153526b620481fd08ce525c403802d255e0c8416083670f5a1ed4a9f895687f72a94233901b0b1229c454292e704aa45a47ad893b065e43b44f78cf121ea0f8c0cf892683fb20d40fe83fd135a40da0fec835206e112c0fe83fa93971a8c35492a10f0e33120fec1fd068a2f2a0fec835206e07f44d6c44b07f718341d8cfe9188d07f62258c47206e11ac6788a33213a23ec42d88ef119e23c4225846b19e206e44d68b8b065e01cc81c8c3708be07f45e0833f0ea60ec4268859913960d4c61f90d7094e4cfc0c581930f8a1ef47bd83fa93971c1c43695a7139619721d8cb8b065e30d405283b10afa30ec2c38ddca07315ec9c64a33889628ca81bc44b15110d5e33383568d7b09cc35e4d878166361a1fac26b07e928e628294d693830d1c51c477589361dd209ac9c102693bee1fb8efa92eb19944ba421380be084a5a9c53316a5137640184dc931f186c4c75027abea02aa1bdc8f706f52a3629c8a8ca0472dd41a28bc293cb08ac4f24993a622065218fd29d063d0c4e4c9831287130dd41c44f7b8b5e49826c9c01b20b91dd614087748827194c2094135850204d24a1c56912851dce1a094208b3f14343b942a38ca60a8a053c59f014d35266c98d489e333dec78c4e8d88d63a321f5c02d07d5406e0dc86f7226d07be233823b066e429482081eea02703b484490408b13050c13081ef836e47b201fc5010b124c1489781ef03da00fc0124141963e2c4c0a08aeaa017000c7844b9f905a317a545d1cd22ed1536545844714c1152e3a980dd0b422e7a09bc54d0a9604da801c5952bbd3fe60168b1e9fd700b457a4fe9a51230327dfc34101b23efa7f3c79312413f363bb87969f8b0444089806119c924ce49591ad12653f063b3914127813efe2d3925a99cb3c84a4683de926f22cc49b81172152188c3108ce49f5b2bd484f8ab09f27550c5aa4f91a2ce054a749c1ad225531367498f910b723e4a4d2c605189921ae116822b10d626927d0c5a12bd93e3630980991e3a1c4c7f689a69f0b20a43cb4c4b8afa15ec6254f798d2e4bca1f5caeb07d62b0a03bcf7914da01dc52d4b6796ce2f0a7bec3ef28113de60df807314d9315654f8b1295f72bec58e4b11962200b462a4f61a42247aa7aac3ff0a313ca66288c4f179a315a02ec05d1fed303e02d80a2921f207c41087e90fe21f646074357921e1dec1ab4f1b897e5312517c60902f2071239ec0f31c99156e33d873d259613942ad49f9945e00b44fc4a35946a00b44fe4f13a2ce150277dc3ef18253b066098bed07ce2e6275ec61924493a7e6d68ee505163a8a4d4d04913513a76943864c9d2b421ca874e59805a297a61fcc35268a30fa256c02d16390cce25683329c97141406b815e9be305b4ac846778cee1f6490690fc82573e24718812b1bb1363e093812d1b1d368e0958df0804f36c40138efa8f6b2a7c3da4d9f9c9615926cecda31b3e09cc6ce4e4b8ac617a431a868e9c6f2c7c3b38b0e9c5b2c0c03c8a5e9c4700b45814e0f805a2b5a6fbc02d158537960d0860d23a1377e34b86a10eb926d639182f70dae3ca24acc9b512b104ee09d90369b9f316c6c4c02d162d361e9bd81f6936b00b44da4d6f8e4635bc4824d8588ca0b126b7c7f905cd129626c84a48f3f1e7c8194d578dea556a60fd55900960e84ab28c1e815700240554d55859a0b1a17ac0b505ea4ad268dc60b1bbd343602c902699cf18e48514cc98496092434c92d2973f18e49224a6f98d641a21b6d39906d9285650a8b9f00ea29ba65bc0612b650fd644e83f5151d329e8318d8d194d1bfe13182610d2e002412646bd8dca1af437f933527892126130826300262122655cd712ac525d63088974991b32345624c9d89864782646c25515d91f9607b8c828f4b1e943f24c8ba33e52ec82a4c89a03e566c80e49f399120cc419689f299132ae419789fa9903201496e93d90f520eac93e4c7f859a0b12635c6812b7d31968e1821c842702ec109811898471e949564bdf97be0ada610d5e51589307e7bc93eb0831087e26b821e85e30bc495540018002128a5a9c2ff028e039a55dc0612ba1087e289821e951b1b5490c4a6d93e6295c03a8aba9473026497b871326751cae395956293db27b4546807714d9283650680f301fe28e2506ca0d01ee2d4a500c0f301fe2802523c0cb01a2291a60dcdf71c1e16e470b4c178e56201260ac81f0fe230c2601c02d18ad2fe630c81ad03b12f7e01c907697af0b9c66d4bd1a342092402381d481934e2c0648248979711ac2484bc5876e019a5ddc69b2b8d2eae0d58ff8975318541a94ba78b121404a47912e972332ac44b47b38f662a8a5c3c16526bd2d9e01680cb01a228da59ec0d51ff206ac0d7916680ff0a0403f4b0d907e4c6a57dc02d18b92b4e101881688a718542294ab7880a0cf45204a83a61a0ada526d043004a3fc48dd445388a64362522c34101ba515221ec5af0879) (ReplayFast.packedGroup 6 0x2a4c309938326ca2662288c6570d060d4c96787b32bcd11de05f8a78854b427447988650c1a0fa42218c0c83fb459475940ef805a05bc61840bf817e160c152891d03fa427447988650c1a03bc0168857153e21740bc87ad29b20a9c8e28a190346452c98781c5189e2e641f1806b04760ceca1742a5817e15346f5891f0a9a03bc05f96130b0637ac15f927706c21ffc5d681f108ea44f420d802d10d607f484e88f310ca183428b8cd1082e304c5cc81a31df60724035807904ea53fc627421998a6507462840bf81de00b405f8c3084030eb4a0d83aa817f02fc41680ef02df112c57d40bf8a9a02fc2c180ef08f607f43a8816f08ee4c9454f87c322660a743fa87f704320dccab18eec82df15342c180ef017e07f43a8909d11e221b423d81e50cae1b9c1a08a9f0f8619b48998885053a1fdc662823b296605b410080c5060a1cac10e819f02de3f7a05fc0ef13ea0a9441680be854b02fc2c18751037203bc01681fd054a11dc54f87c322660a743f3821501da317c84e88fb10b623bc854802d22d21da44dc89bd14761f4c2c4912313a6314223bd09d11e21c1c43688ef03ca195c339802d0b5a21740bc95a70cba1eb4062849d242a144423b8c7a854b02fc0fe909d11de42a42c1875121f606e4077802d13060d0415286e7153e1f0c3369133110a1f9c32387f7198a089ca59844f073e0e643f183dd0dea337462f876990fa207a373d09d11e21c1c43688ef03ca195c339802d0b5a2174ad3865d0f5a12743738c5f0a231fc428888e488ef44c451f40bf81de00b461881b90b0603bc8c184770fc2527cae08785017e0a94776835d0ed1221698c84a70ee5219e80f89628b07160c077882d15f603bc016845f1785160e2c181f1005a03bc340885903fa4274477911b23061fe44338a9f0b5e1f0c3369133294e1e343c38d6f2b46317c1a6802d1432068c3ec83bf0772094c1f18efb1ede2e641cc82ae90cf4274478886d11de00b45e1885d0f5a529c15380d12b4e18b462f90a92142304a42cc47123e11626336874f173a12c42c38cc31031160e01680ef1786111c618454d81de460a153c02d18a105d6016845f02e907f607789be82eb111c619416f9df6573a077c83b106a03bc649854d01de05bc2338175054d05be0b7834503fa08ec204854d2b3e03bc32b8cd3054e183484e8a5111e21c1c0ba81ef119a10240ba81ef00d6427447d885b11de42a461489e10fb224b44108c790af603342c18315026515362a6816e83fb20ec41a80ef19260a9c077816f0a9a07f4233817483fb03bc0b782a70a9a2f6c1a2840919a62944065832b14fe07f46368c831c62039c7eb94d3247225da2a6c34508122f2a1f7c35d2bfd05be41d816f01de1ada152c699048e070e3a68cc482df20ec0e1816f067e03bc1528467203616244f38a7313e2451c54342a5838603bc152846b13ce0a9a193c75f25450a9e0778aa2854b070c0b780ef067e2a8c84e88ef215231145da8a510fe20cbc1528073103e320c2c18dd90ebe31e4a6980a4838705bc19f80ef0cae20eca4289830386119ca4b935d1876462454e92e71f7e153c54a41c382de03bc0e194851076427447790a9121e1d7c3b39349190505be077868507de05bc1fe80ef0a9a119c41a85891076195c5538bb9185a18341938255110a295406581fd00e61a4c93a82a718e2219c2ba8c7d10b2321ca4c8130910b0d2475b454d907620d444243ef81de1a1441d816f07fa03bc1f784670b12153430689e3176a0d241938ede8a9b2a1c539832704aa123c7ad43ef8a9a05d63068657188a2a2c614416f81de05bc95788350d0a05d441d8aa707de3b720bac83b01de05bc95789ad069205d44f3c60d13c730a452892a5176926b6519816e87df30b41f78bb8910b111c62446b7906a324a0b7c0ef02dd1a1641d8bda8b073ed49c7903883fb544c9c79458838703bc0bac83b154505be41d8bdb088e3112078d015244503be0e181fd0b061a1411d82cd08ce0d14204909d11f6216c479886511e21c1c6698375106a1834a4b81f1100e195c35b8a5313d2278c4f389ad03de567c615806b119a068c49681c518f605b40ba816f0af6033481c83af02661ef418a80f701e203bc4758c85000e1c2c3b788851f5251447a646b7838607f42c1868504760d14204909d11f6216c478870711de42a430688070cae1fa435b81ef2b3e2334944840903de01ac2338cd3134628ac4968c190af6033481c8133062a207a496c467292e07c43a985532592035c06f813b18c9233611d840906a62334a36862e8d6f1fa40fe858303861a14233834508124274478892d0e0e23bc8548cd30c1a525c0f886571eaa430c190913721fe26b44cf87d30f5a2aec0088353104620343af87311eb257e2342c835255e30743068c348387160c0e181fd106a0d2480d8685186e2edc84e88f310ca1adc5294c37906a30aa342c5830c1a4a240fe901b03860cfc5e041c383fa119c80d85890b06195c0e18c37187620d45db8c2b14a60fbc12a81a3065e01cc15392750d0a371c63d85690aea31bc3a98c851fae481c9584c3b8c1a425461d4c37906a307622f8bdc838707f42c1860d286a23cc4328c3718764a2447d885b11e62194233901b292e07c44d18a2b17020cbc039903918320a9460e855306a605e40e183e31465)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6140d288e080a3033432b868911f6216c47888cb01520c2c0168fe3238a127c3ba817f02e63edc29082cd027218a424a84fd09fe1afc2c48051103a1f5c3ea87d9133646ba3e8c30b005a1cac62847b3805a0c2c28f872b1896152c4038657134a1a2447888cb015203b43b48589059a0a9c62b8775819a00b43b18fe3093e3edc29084fd12251da6016830b189d1d8e0c091c48e5712ec260854b03e23da2381c657031a0c2c2c145898cae00b45e191132935147e25d80bf061600b428f84c0857719b401682bb130e2d9a260c4c10975152e40d841289e715ec2c6954d271a03b403591430f02426a15dc6150b9a493c0b6849d2405012605f84f309760aec8ad80bf0982186c185909f2a3610441898681017e06b4a8d909f012e07c47b28bcf0c360c2c2088049296a2702260c30b0cae00b484f84c089e70c2c05f802d097613cc28fd15b147513ce05f84bb08260c2c016811109e605bc51d44f3923a0c2c32b802d0981137e0d691948983304c62995b9189d12ee054830b13e903f68fe80fc88270c2c8c142218aee4d820c6c0f70a3d03f630d81350b3219ac25390d70eea14fca1b933f12e502a60c680a9061603f405f40a98616112c054882d15f502a6054802d0616079432b867318ae317c2d68fbd0fe223bc85488e509f2317c3f8841b182a12ec3b4418d861600b42a540a9805a0c2c2a5830b005a26e418580bf01fa0c2c0168c57005a0c2c4d286570d1223c40548447178623ec42d8707017e06346278c511e5247143d6816d28622e641978220815302a415dc30b13a106360c6882d08360c2c077418d8a1a1c0c18580a9031a195c0168a3b189e317c15d8c12831b02a418580bf035a00b44bd84130a0249bc2c384c1031a26f40128b59269513062c380bf035a49bc280897b08360c2c016908b137a17a48f985610fa2111c1658b590f0a41345e144139476313c62f8c5310fa15f407b91fa87632f3c0c480972a36333c0d693a10c2a42cc429896707623c741e48412815302fc0548ccf061600b44dc854b02df025ca8d8bcf0c3606b48599593031a061c2008588815302fc185802d0152152c07ec8f702dd02a6185802d01521cac6278c57238a3142054c4f3061600b44d281e50cae26dc4dd8c4f18ae304c2d6817f02e61cac628857724363f8c24f88ef11e223cc46790a9119623248bb8c5f18ce314c260923f229a12847ed84df0dc61d8c3f980a901fa5422395c30b08364a449d444f3861600b462b84f30a97110c5f644f3861600b405f8c4f137a26e40d690b312f613cc0b6818d238a00946288f650a964ea22c4c413076113ce0d690b3080225ec4c181d51c76447a14fd36d0611012614f8fed269e13cc0249568876300948288bfa861720d441d80bf1a4e0c2c1d885888a9b117462243b18616112c2218c04861720ec05f830b035a102c89583530c0a153469383b11889153641d80bf035a102c8958353061618142a686f58896324a2a6c657151615322c4c58918891b9e22e8c068b37272c3e393988b1311745f4454d889630a2187c30f21a511de00480151325104e3408143276e4f1a1f4c22d0d3e089c35887c707510c2e05f95a9054b11ac20281c5118a11ac202821b868a12420e2d0b90c9206b4235907d04361014a0c87850f2a0d147c38fc519ca4eec81840bf817e04cc1528fbb038a0c2c0bb802d0b110a96099802d038a427c152430b805a04cc54741c5826600b405f8bec826720d441d8132835308fc35941338266324c0e281330616104c84e88f310ca183423b83e91852104c84e817708b22f6c19f846703e223cc432814f017e195c0dc913701da147c2a6840313560d9c0d48c8302162784a4b88eb210a154c388823f15060c220d4d49706a606643e5885d072255fc0d4454da5722ed223bc0bf18090716099814f14a104ce22e8133017e301a099c45d061611dc209860d017e4a245f081f10826427447d885b11de42a40a780bf0d02195c0dc913701da147c0e283530b361d7c2d7899513222fdc7ac8bf3019a15ec09990050a9a184c8ce83328b371fa4411899513222fdc3e9855322462fcc802934d17dd071632b851f213a23cc43288f10e0e18340bc865d17ee12742a681c50bc244222a6c06b00e640145bd87130b1a13c223bc45d017e053c512430b88ee02fc1854477817e11742258be8882720ec551845d08ed06a611f88ea829f06a40a780bf005a15347dd841302ee16269878c128a9b427c0d4814f005a0a92209c14f137d06a605f89c3029f20d42a6814f005a06a4306909d11e6219420983e91825153684f854c8b0700b4629454d829e00b41528413817e053c4e142a5888630c20d4c9bf029f02fc0d48413029e119c87a819f25820f8c678414f829e0a92209c0bf0352053c41d8c070c1a30149448be0829f053c41d909f274e42e4076854d0886117461e8c4908b2104c5ed854b1871153684f814f10761534604844b17d5153684e88ef21522fdc60287672a3906a623b89830a9a4c545528467017e053c1a4883b0cae4b9c0d48a9b1db6153c22e894b1532497c54a41a9928e2a1c54091890a9e1fa453e859b1291053e2ca81a90bfa06cc0a741a9821242cc0d4454d930611dc5529579213e2a6c54480bf08d642dc1a4883b0cae1fc49e08939127e1c1c86693b50a22) (ReplayFast.packedGroup 6 0x13f68179565233e172c00693bd2251093e30a902f0052173c894818f049e3eba279c78727d2421226ad4970f221e043c3870b1f0e1acc4758ff1057e461215dc1e3057513061b78cd888d320d40c082a7003202fc234804f8816064471d861506b24af4355804f074e56441608b9488d3078c5e090e718390066153840b0302064405f8835003213040c08191025211a40f18495034e439c5298c6f01e6182c8e844c1830202fc15381910816006419f883508d2001471d85af0c2a4f1c0f180350cae12548738fb914a62edc08b832f01e609544778e851cba245c0ff811518de387c2c680fd193912ee24a918b14a6451c5db4495aa8630aa00cc46506b2540c00c4469881606040c881e30cae442c895819f170649b408b88ef286a182c63741bb875e06ec1d542a788d220d4153446983c62612209d4972acd0c7e30681a110d24ce215dc985054f550c552429b8c1a0684a95933884330e644a285ce83770e64ae1401986b20f5c0dd801927fd06ee86182bf057a0d6419c81bb074e0ea40c9818b0f8a40b20ddd0c3057a4304a4b8245048e06ec44c41b587fa11941ac94f52186525c95e85a10e5e423409c82c1202a4f2a09cc53d165614fa05fc0bf027206d48ba80bf0d6d06d662280bf817e112c41a9543188d06a63058a8a830320ec0544129881608ec19b94f32bf5028600a80a0815300d41a980a902520dd40c081a9106a060430286570d1224944778dd1138d06a6ac18924825320d41a980a9035204a410c8c06835306a4094c3530c0a02a415386570d1223bc08b92bb053606d40c2889f025230a20c2c3530c0a02a409481850cae0694153c1290271069634488ef022e4aec6e88c2c830b04a40da840b0536119486180a9023600d487f944b06b253d489a83530c0a195c34488ef022e4ff40c281e3149608220c2cb73031a2d92094c835030a02a41a986050cae1a2447781172576195c1a980a9030a1814344812911de3744615412986a6181432b80a90d1223c438381b508160a6c1ac84651a5a43040d881a507ae47a421693a30b0a1bdc37c89570a8e52544da816d124a3f7440580f31b4a04a47344185836a0a6c05483530c0a00d432b82a7030a4a245b842a78c0a1a24478870708160d6423281b1034a44d4a7a86f727fa2dc40c68b62853702a41a9829b054e086441a8c46854f181432b91d28433181432b95290d1106d61a9860501520a9c7de82bb063e29e432b83530c0a02a40f18fbd11de0aec47887070432045c0da431f854e0d4c30280a91f7a0aec85e8a88857723cc43288f110da23bc08b81e302f206848ea958f2b4d0a9e14d803506a60a9c532958310b90a9e09c8835006a0a9c5b8429b827202fe01a844b16a102a641d80bf01520d4c8039097063d02fe05f835305363ef4478870710760c7c86e84590d862f6c99082bb10762adc288431f815220ec41a829b180a550c60342bb86a643747de88ef022e078c18f429b815200d441d8b6f08ba06a601a8b46815320d405481a914a620ecaa18a50815302a40d4c0bf106a06a20dacfb9150906a61a982bb1f7a23bc854811703c620ec1a481b508160a6c24881a90e720c7e7dc8c28836b0aec41d83531f7a23bc08b81e30c0a195c0da831f1f7230aa18fcd3921762a120dac46503690aee41a883b06920aea0dac3530c0a0d6469683fd21fe43048f4868911e21c1c0d28585274606d44ab42bb86a6181401a865716e225a44b28b6f0fd20a9c20588611aea0a6c5a587d9103a15a415d808327da05545ad91d90a9e2d8a15dc56912ca25a4012943b012e2d6c2a7857716c62d748ec8f90854f00d44b483530c0a195c5338689251221744788b4b0f5a1c1c1ac84651a5a0ff487f90c1117247a42c283ab036b4e540238265032e06d437c421986b211941fe90ff218624042c241a988d24c9c61541a587fa0d642c284652186267c357801f1709061601a8b4a827300d45b740bf906a04e41a980bf107631147de88ef2152045c0f18739188d04e641d8835027245d437a4139907600d42258b6e817f00d45a840a9806a283a028d08509ba06a201ac02d061600d45cf84bb017e45242094049873a0e5ca794035903602fc0d6830b0d02195c01684bb03e200d430d804900a2046c2a587f9239e19b42e48f7f09f204e405491630af6033447788f1057621b446587b90a3a12742e5816d226218b45d082192246163443f8457268102a605f84bb03e200d4024854b015204e63fc8ba10269014602480bf006a12ec185802d0a9604e42868051147504e609c8051146d04e64dc813480a319b4a5085af012e35e418f4049861600b462b80bf006a0124028813910c63ef447d885b0c360c2c01684f3065e2e6209cc30b054e12ec0f8854b1ed201463818049897607c440d830b0d060124116822b2b46210201ac4bb03e202fc0d6830b0d02195c016851f098200d430a805118961a2c47888cb0a961fe48e7866d1efe13e43e880cd0a3a12742e58189031e2e849bb8d14815300b41858c5080a316bc40d85011a32104a01ac4bb017e147c0df830b0cae19cc01689a50d1223bc47888fb1196216c2a588070e56312c3d991370ed21f440668051136626c460887d9103a4b8c31686250c521fbc3f68d830eca24a428e86c1006a211434a891110be1cdc09c845909aa)) (q (ReplayFast.packedGroup 6 0xe241c087350e7230a4612801917c11ce68c5816714a11cd66488c930032301a1c0cb1f140a2bac1c08b1c8e5700143958733867e2902395cd270e562ac4054883f16d51cae1a9883f106a1cac0548ad28e572c7c5758b1d215a2c5a381cac301521aba0eec5e90bfa07720e1c699047e070a036cb6f2132324a002c00500da1bd6135840308120eec41f883b0a9a1c0c41a8af5069f0d3c575444595ea2bac52f834f869e2c7a036c83f107601b4222800500da1b9e05f86c1889631022a6c0bf0dcd11160028443817e323a036c06d1639091637a8ac080db2b0c22183fd15d6110c036840b14be13fc58f406d80da110c2228005067a25844ae8244888b1b0458e8b171562195441a927f163d110e3608b1d088a2b8a122c46f2312002c12280d9114901b6395883d00da0eec399800508861532036c72b107a1ccc036873508962ed239ac06d000a2e2a399c7390f661cac41e872b0e72103c1dd800515ea1ccc41b834f088a2c82399c44514c11cae036872b0fa21cd4399840318491cce0028b8916fe0ff439947358e6a1f4639587390f67100c575473980da2b0a395c06d000a1cac39c883b0f660eec2218c408f672ec43bac44b17111ce63958735800a20ec05f472b8e5601b4002873915820eec57988350e691ce639c83bb0e56001457a834f0ed320d458f47398e5601b441d8ac5106a1cde8d38ac68e5720ec03680050e551cd61a78b1a8e67110c5bc472b8e061cac05f8aa08e5702fc2078bae8e07297c2078ac280db20ec03646f78c1a2c5a360c00515e9136e360917681c709ac26d401d803a003c113822b2702038c3a9830280db20fc247806c8d83549449d417795b62964572860d151501b6002806d0d8205dc1fe86e68d8301b41fe80050dee05de20283fd0e0611ac236817689b70cbc12a873280db122c002872b0e6a20d40368c0b0896309a036c06d04aa09ac26d86c11eb60cbc2258a308e6b09ac5018ae904aa0cbc24587339eb6245467181431ee63e3c18c8e628a43281452f852115611cae24580050e073b7c05f832f14091bde58c8af3088a2b8237acb1b16322ba427f8a5c8dcf1b9c621844318011b9e22e844b17cd1b069bf8c2680e7293c550807316d50a464bc8b1c85073a7c1418da905223aba35bcb7914d22acc85d8b22800b20ec0024585814235e220acab10b0a2baa039c073065e03cc6d684151c991ab61318f428d5739cc6d382771cdd001641f80048d271a6c1b744159c564fda1fdcc730af615dc521416781e645bc19781431c990016002909f07f6323c1fd8c2502ce00142c48005082a0fec27f8d27154110561fd883519210fee0028035163a0cfc0b38005006a20d4349841507fa0fec306928915d50fee3f48d2707f51a4e0028625906a00d458f44159a4e427c20a4585834e43bc87e454b88ba1ab45a244f796e613dc61645218c1a4aec7e4869289ff23d496290fc89ef078c45187570baa553a127c4f7158505c60d389df21f9001641a8005162e01b629083fd102d0016002824f02ce01b459883e30b0a11a485d8a7280db20d4002824f00da05c41fe8b7114ce2d2c8d38b6e82e320d412780050a9601b603683fd08d2147a036c06d2a861a52036caa52606301a002c167158620d41278b1d000a0ff4015cab1163e297c6548aea800b20d40b3800528b6093c20a841b07c63eb458f86550fd2297c571895f12b62c243068ded26720c7ca8a9109005605c403687330e6a26143eb87d503d246ba127c005106a059c20580d328b613fc1278ac10a3b2ec422e8b78849f3f3c561824f176d13fe202840b09fe2c5c28e86ad191d13fe202840b07c613dc27f854b96de11745a344ff8a9613fc61482551ce113fe27f8c2c8a971174aa18be309ff069c63d8d1b18dd13de5588b1d163e1fa457590a10fb224ec8769144800b059c0028baf000a059c41a86aa849f550c5da400582ce20d4127817707fa001440b8b168977462c5b54005906a059c127817707fa0014247848b07c6189405486570b5e12ec9e386030c2613dc5ad8b4b14ce41ac50744f78cae00640d241778a960f8c27b865709fe299c5078b4702ee01cc49a44ff89fe1a5685d8aa289ff550c37344f7963a281455884ff14bd093e247848b07c6102c20286950b5e185412784f70d5e1aae5db86ab16611abe5d98b2f16fe2b048c58bb089ef18943578817097712ec5a5916f141d12ee25d8c93185213dc52846af99e62e4a356c45d0d5906960d28a55044a28b234ac7cb0d2a3c34ac18bb7175e1aae5da954315851a5631280a90a41189658f8aeb140a2ac427bc7d909ed16265d78035158505f61a9854b03022c74571817d14bd16165d78b3116f62b0c9898a708a9f2ebc0c08ac28a972c5c290cc8f09fb11745ff401f803e1482127c61509fa093a290c0130016006c20942839d3e0a141418db48a3b2d1422e8b6c89ff1954039831e82cf20fc96c851d03e2119c27f866d0ff2059a27fc4ff081e100c41a8b1f163a297c57591a7162d147627f840f080620d428e451faa4e2a8a28ecb1f1562297c5758ca9162d059e218840f0812059c96c44ff907613fc1dd883f08ba323a27fc40f0776100c1f1851d1076103c1dd840307c620d40f184fe8a3b00d453392d1258113fe98984fe8a2339f40ff8e1689ff2a8c54290e71549) (ReplayFast.packedGroup 6 0x2c0c58781e903ce183499c910911de54543eb87d52a6e0a6c1df81e10aa601bc3b080712a022c2214dc65505360e1c18f42b7800a11947908011067a4bdca0687130132222c24b902b069e0ada1c2c769107e01cc399434f847a08fc12d808b00360d3a039c83b00e60e1441d8073180a004441d883502ce02546938073125e034c57180a90c2a23440cf8b472a862fc468d8bf480e720ec03980bf163a20ec03980bf12f101ce008883b067a20d40b380951a4e2adc069813f125e48cc1f38443015218540c488d1033e081c4b58b73169a2d7c4c68072840f078c103811711de4812221c83b16390f9e22e801102ce0254069892f156e20d458f824f95d61fa4850893f219a088658182211611059e41f883b02ce323c0b3824f057720fc27e410380361654081890a82cf093c008883b017e00d40b38ab7057658121c4c035088629ea15dc0111076093c05f8167156e00d422e833e82cf20ec1278005106a00d40b382bb16de2ed42368c0482cf0014127883502ce195c01a8389168e32ec603429194be2ac4a3b8af4849f0f9c008833d000a124441d824f08ce0a421f3c011067a0014248846510760a461488ae2849f20d441d8ac3049e2bac1f38ae289e7301c5a38be1195229e226dc011000a275a26ac815005107d60fa82bd2b4512ee335802889371c1c43695a7296e197224cc1e3243e4bf2221d0bb16910fbe0f1947e877f27844ec8969054e25821c2c0bf15c50cfe60282a7168d0cde74b8385070e0ddc73f42ff81e603dc55742a1940a060452741ef8c2a40bc9b3919f005107169b3933d0611070e5028035149d06a61858a5e834b18849054011907600420c6c51f16dd01ce76d8b64802320fc008406d988a01b46144011831a00442218521031a0044039830b191d01ce0088c8f00e60634008960480e701cc0088443031b004458e407380222c7464788350cae349c008807316de06943058a5118da187c4318c82825302fc58e411399b2432c1c840e3a03a14f417f923a81173fc4821802508620da44754011907e004200ec18902d5004600e86e701c601cc00281291a4e119c04590ff1a5a430c1b3913704b20af4089818d0d3a004424b81a8831b119c86182bd000a43fc12c91370226096c1ac950306ce0c8495e949703e20cdc11d84f3067e4b2436c94dd1f55022e071812900e60cdc41a800508ce525c69381f1003a0c2c11d89a103de01ac4ec8c2519222a8419f87d903461c2c8e082af011624ec129886521da0efc517834d06a6540c21682bd227104a60398337000a290441a801d025205dc15382bb14ce469c5b84129906a01cc071801d02ee0604234819102520aec5b889c916b505de61284bb1921038e00e854d00e60cdc0028a4101c5044624c849b02224f749fe40e3803a153441a801d00e60cdc002849108ce152c0398337000a12442338835003a11743318b4703c62e0c39a401d962e038c41a8073066e05dc00e823b000a195458f84d5038a1d1c0dc846b07de26ac0e18a5f0dee50d447790a9140a258457a84f30d6606348b592c9161e1f4c3cd83df16062f7c150857d00ea1e446f341c580e605dc41a80e309aa07143a344d5866e007411d800508ca0d641908d2d2a061eb40b6892506a60644160833927961f140c981110353135443f874881c72c5c0d4883501c601cc0bb874704760cdc0028e930386166a071cb1701c606a641a873681c720d469380e282ef2c5c002817709b611ac924807282ef20d426d8073000a1d640bb81ad163e19547f28aeb15ea06a4581417795ea05dc52f47599a4e1cde58f873395d6297c37b928889b720d43a384db0a4301cc19b84f7800a290226dc83501c512561d7816507510d3ea4b823f047a29320dfcc8b198905de0df8655069e05da1d5c7ad07550e063ac90a6867f119ca4b8ff111d60d84996432f830e0d6c94d42bb9696125461442459ab6356403340e387022ac2039c005048a01cc19f8a41065d01ce41f8245000a01cc2358eea80e70aec12280e3000a0cfc52080bf00e50aee41f8245000a0cfc15d846b2832231215dc2bb106a1d1a15dc245000a1cca122c83f048a20d415d8bb115821dd4002833f0922119c35742bb906a091407182bb006a136c30690bb166a2ccc9448b2489b700d453182a714e50aee41a824501c6295c56287371569091612284db0576309226dc0e3048a20d426d8c91154213fc64744db817e2bd452f8a05163e1bdc26d42bb817e2baa122c005048a119c7754245906a091407182bb218a2a1215dc8172c0a0aec5b884ff14cd091600280e3106a091419f849108ce14845754493946203cc5a7446d87ce0dfc24984f6865f2b0c05f883f175d038e41f80e3065e059c235846d02821d1e58b8b1d0e572bd45588cb3163d059e0028eea81c720fc0b3832f01c6162487940e3865e038c0a0c0bf256d038e5758167065e2ac458b8a0515ea001412a80e308de2c7c8bb893b21da0504749937d15c60f9c1da40e3867e038a0b3c32f000a080c0b3833f0e561ce68a780bf1841059e41f81668e57124441b848082cf0cbc19f872b017e30940b38a4e8e5728140b38aea865f00143998d27106a20fc19f87391662349c39585af0c2a20d441f833f0e722d2c5078255065e341c3a347398e722b0c5c08bb723162ed239cc0050922))) (q (q (ReplayFast.packedGroup 6 0x16bc30a81b10fc6180426687510d4e1a94350822f06120c0c05a80250e764e7a117c5af0c2a06c43f18601099a1be437686a70d4a1a8c47b866d03de101c1ee82b5012a08bc127818927aa4f4c3fc843c849f06c42d786150fc61804266919d0d4e1a9410d866d0b9646e429393d302d241ea117c615036216bc37c84070fc60f744d587510d461a8447b8305083e23fc1654221845e36ca10dc66d0362370a10cc3f1158507a630a8f7f198e0ba469541b5836a0bac1748e14836b380c1768eb083270b446fc85b91c5105f617182db1d0e16e47ba4177898e416a00cc83b0031059e8c782d11d15044613d8e048033006405f816681e3123c03fc07f05c20bac773407f9d460b947584019907601fc232801919a605da00cc07f06920062054d1a104924dd487c804305aa0534882853105c6352200cc01901520ff408840a9803211940028177257a05f407880a882fb11941ac91e9257a4304861800500322f6c03f83a7075205b43d6892506a606d40c987c5063d05de00c811182ee001458e811117b505deabb807f906a01fa054c0a9163901fe232807f07fa0d6486190ff02ee382c24887ad0f86151c1a9953f074d05de232807f07fa0d6489a90c3000a43fcaaf92af289653d42b392bd1a5a00645ed8e0b09221eb42a383a702da24941a993cb03262c7427387930f2a1e342a184ed148e0fec708407f907601fc0b3c019163901fe00c80050d0a20ec03f8019022311641c4407f80320014342883b08ca101410d80190302001430a80c9080a1194248878d00fe039c5238e0305d63852027ce0905c2380a00cc167009e006440380a90222427c1a494190441044600c8807015204441488111009e0064232817707fa33c20bbc8070d0605f2088c01902ee201c0884177aaee013e0278167900e0064054800515ad013e00c8807009e04460548218809f1a0c403804f054a006400292af02f9013e41a801906a6201c0548fbd11de2c7c5588dd11409006600281e907fa04440278349106a2f2c00c84652186525c0b3908d058100660028655100e00620b3c111000a07a402783fd06922f2c8c0883508ca43fc8618359036a355c882913512322b5c403800508d2059c5a08b391c922cea027c111000a013c1a2829b056d013e0888005053604440f48807000a1a0c15b824f1a5a4af40bb804e849f201c002824e809f00145ba83fd08ca34b402790ff21860d6495e8d5711fa139c9439105279644d42b3878d0f261e542a284ed014a0a547568ef9050e36ca15bc11103d219544038005106a00641fe8a40822304440f48005255e0c2c10c40f182ee03c4974421988922bd2088c1e908be086400284652186525c15b82c1211a044215bc465257a0d6486090c307fa43fc40380051a5a16bc0bb910507520e9c3e28193056e0d240da831f863e200c7fa875d29c10c7ea5c82e70e46386a15dcb1f161238dc58787e911b50ade23283fd06b244d4a7a90c3106a43fc002955f0ace124450282ff09ce391c1748dee849f02fc56b41e983d2093c002829b86162b5a127c1e9000a2b5c0f48005106a117459b95431779088622d844915b9086641a872a842702ec9438ff50c99081e2d7866b01b650f20f4c45f08b62b8a0f0ce1b20e60b3a03fc66b08ca3c842d78005036218545e88dc3282e40d40f0807f26b2435a0f0c465036240d492881d91e420014ac390451d3217dc3f183d724021d2c66d842b08523a720d4c39b0431067e74482ce82ef40549184167a13a29d2094d1a927dd034eae69388803302fc5658019155501ce306860b14b501be99b83dc803349fc56c40118c1e3df2002c005107620fc647883f000a0044360801880230044037833d09ed01be0378019000a20fc360406f8032001441f883509b605da00cc83f162e001641d801906162c7400c84db00220cf40379419061600143b9824f01a5001600c8011000a0cf403794190616059c03980d315d613fc56140d38c4a0062039c07303520062039c655003200440028835067a01bca0c830b1076260ca8d8e9307d2420458f8aeb160656e45874019803220ec094800500220cf441a8019107629040c68011107601bc002801901a62c74054912b033e081c5b740199076006405f829100e620d4008883b003202fc32a806f000a034c8c0877306a6181458f8af51606088458491c5093e23cc2bb816d11924cc40ea85dd237901ce41d8019017e0a44008801900de0cf441a848119ed0066008833d000a290441a801900e607841538a67234e2d2a0f0c073107e1cca0b3c23b1e763e346bb4073963e0a9c5b8401980de0014008833d106a20ec0698d7519ee01cc3f4816703c202a400c81911cea38ec4b48b5d223e51c40818b6283c30044069824e82cf037479d85a126321d4c5228c89203a0c14109912a80e720ec0378b1f00322dc2037c83f00de01cc047cae110760aec600407380e601bc586407380de20fc22e8b1680df01bc039883b011e00d419f408f95c601be41d806f017e110c008883b00de02fc0398167067a001414881e11d1a0364047823d1a050786039806f107602fc41a844480df01cc037883b09b6110c5b7883b0d2901c632a87e912662032037c45d09b62ac4002883b107e195426d807302ce1da43f4838508ca3c8415b951f1706256c4af8a5f02fa) (ReplayFast.packedGroup 6 0x54ca073c02d12b902e66fb8b9881370f341e3842c80df25bc016894e80d308ac963401f843606c430a85af0d4a1a9c3f1801f00d2467431e863f00de1cec05c809b080e039c09a82bd004a097c13d413588660f04ad140e7898a1a9c35286a30d42039a04dc0b900d2131400f86a70d4a1a8c350813506f6039c12d809b0e1a0aca073d4ff01cd04d6037821b003e01a42d786150362467431e873b017204d431f87e30d4a1a8c34b8245079e09ea09ac4c50fc61a940d889ab07be097c377841301cf263c1a540b980de16bc30a81b100d2467431f863d098a007c3f186a10d2e086c47b8005080a2e5c00c8465135610cc1ef82f1279e02e431f863d0c7607a2037c06900de54c420280050b5e18540d8919d0c7e18ec34086c50d4e1a8410d88f7026a0b1408a80e7018644b43f186a70d4a1a8c0d8818927aa2af2037c0690b5e18540d88ccd233901a635188f700d205640df806f0b0a0dc2037c06f037e23dc336815903de007c3f186a70d4a086c0d886150b5e1fe439d81f5079e107c3a8827b060e18047d9902883eb1fe43f186a50826097c266827b0c0101be00f806f02b201a41a541bf83621f8c0df85af0c2a1b14aab85f51a1506fe037815900d2007c1a5824f079201bc00f87e30d4e1a9410d81b10c2a16bc416827b0c0213340df904322e211f20dfc21b036216bc30a87e3003e093c1e4806f04f61804266882d0d4e1a9400e802503ea11f435386a5043606c42d786150fc61804266802502b21d4447b866d03de1a5c14283071f664f4c40781be850b1a840d89563042909ee2fa87850f261bea127c06f02b201a400f87e30d4a1a8c34b821b036218542d783dd0df218fc17e834b003a09164f295a280df056403487e30d46086c0d8861511ee101412782451de201bc6b5424f880a056403486150fc6561a122d5731ad505660ac833b003d056641c801f00d21c2c20387e30362096c1ee89ab11ee468c1358615043619b412285cb24b205642e6837b0c2a203c4b98cdb1c1e408a122c01f00d21a94353825b06f6101c38582b3010e1f8c0d883dd135623dc8d1826b0c2a16bc36286a30d2e086c336818927aa00943fc842102b250143268505097216ac3c68cdb20460a540168dff159d05662fa87850df501a600f8347107601a205ccb75066a325a034c8f70cda07bc35386a5003e18542d787e30d42086c05c85cd237209144078815049e17d4266806902b2009439d866d0b5e0d041738cdb07b22f0c56484391595093e0d886010c763d3a122c14522ad02e60c488f70cda07bc00f86a10d2e086c2d783410f1a02e425c89eb0052203c122890d05e222bc69082dd1a650916a5c8bd6837f12e401440b98fc61a9c35287850f2602e4012825f2821056606a85052b69052e594802d155101a60a58d64803f1f8c35186a1043606c430a88f70b5e007c1bd8069037e0f7c1ee8159233a1bb4300949d099a091420f83c4848b1a9c35286150cda16bc71282cf151a00a42e58813031244020acc7e3036216bc30a81bf07ba0f7c0ac822f16ea1c2ca4e422f992a2e8c5ea841f20dd06fe3f186f904b62f143638b7480d3007c1bd87e3036218542d7840700d21be437783c91a5609145c78d7d050a2dd2034c407080a007c1bd86150b5e06c436286a70d4a1a8c350866d00d206fc117824f1afe25c40e784eb0b95093e35086a30d4a1a9c30a85af03621b1400f837b080a101c0348c9b037d08be1bd866d045e2dd464a8a8d09a908be3368d7f0e9e57c20dfc67b17460f645ba89710f2253fc5668ad515a215c46894069880e101400f837b037e01a470d89ea80d3086c00f84070b5e18540d8919d0dda1f8c30084cd00d2203c0df821b003e16bc30a81b10dda1f8c30084cd0de61a9c352866d1f66504c01281890b9614b43cb41bf8436007c20385af0c2a06c48ce86ed0fc61804266881500d30dec34b866d0b5e17340148189039e43dc4818b7500d214e46b7898a80d31a9c3528e1b22ce078200fc7e30d4e1a9435186970362185447b866d0b5e1d4400f8fd30b9a00a440c818927aa18f4956919d0df2133487b83dd27a6101c9f88308803f1d4400286150b5e06c436287e30d461a5c10d88f7045e17d400f8407183e0c240df83c300d222046bf827b0df61e0c27a824e84f718542d781b10d8a1a9c35286a30d421a5c10d879129fe093a034c1bf07860c2420390550bea18542d781b10d8a1f8c35386a50d461a8403486fb29fe09ea034c309016a17d430a85af03621b143f186a70d4a3f2c39d8025050e022403441bf8612101c82a80b50c7e17d434086150b5e06c436287e30d4e1a940df801d004a0a1c384898f01124e5a143c3090d2e09ec3c0878312e2093c67f8d070622335a127c681059a16dc440824f022909ee2fa8681059a1a5c2db86fb0f2233b444081151afe093e06e84b91a26344467e84a5193106fe00286a10dc206fa00fc22f0cfe1a043a880050fc61a943518697043606c447b801f07b60f7412d847d20aa1cec4f2401f845e18f43a886a50d421a5c10d88f7049e096c1e781bf003e4d1a127c7510fc606c447b83df049e1c2c4bf841f20ce44b2127c7e303620f7c127822f000a1d4447b8ce120aa0ad4440830c849f08bc00287510cda1f8c0d888f725ea0c140f7825b135633841ee422f8436)) (q (ReplayFast.packedGroup 6 0x9ec6938465055a02041a9808308be20ec018801d012a0d0c09f840f092211941568081106a48cc0b6883f1a4e0d4c0418185191d020e58b8b1d0c0a19442d68ab115d62c7c93490fd0fd21f6449c881d0e0e16f424e84d325ee2c0a018c01d006255f400c800504f6116458b4031803a0dd41a182d480530dfc1c789231cd9007641a80a9107e153c00e822d044e0cfc2058191074d007610280290c2a168441f883b069202a4002827b00622cf406a840b080a032400e8d7902aa459c0d780630e72020c24581fc810718542d7863f0c024f4425d8539059e10947a5401d840a102c014866b107e20ec05481cf039a447c229801d03e61ce2018c205005219ac14086150b5e168441f883b069202a4002827b2bc200c42058405039e032486d93d1286e499439c8ba7192a074a018c0292bc2020c2d0834902a60a04002827b0286389410280bb17560c1a014c029107e076a014c029069200c408c81438c2a00145e88861032206ec3e2824c8233001413d8e8f1c36099483a95e8806300a41a480051dae185441d80a91bbe0464af481d5225a49c401885cf0da62e543ae87230e3a262c8088f428233001441d8bbb04c206440a18faf0231050e41f883b0152006428e4119840a00a430a8191069600140c7883b1bbe246c41f80a90e72410c08c8205086a3fcc31b948882330d2414d814280530d240028ed70c2a20fc41d80a90816101408c827524e2122c5dd93590e72173c01481cf260218dc31c84370536053213ac1190816101441f883b015202340c787390c2a0eac17894e482331854002840b019220ec1a4827b059e386c05a80e920ea01142e792d702310996002827b1d1e03a470d426181522b0a0edc0a90a9d050e00283c523c63ec45e883870549046600292aa816f081478940a9815220d420281b1107e20ec1a4826b000a09840a181db092221848c081190ce2093436886b50d2e1b5c9ec82a52bda03a413280b3016e1df493d864d211617c43cc4261aaee02a20a1c2050b4202a441a840510760d24135800503b61244430918102320fa412686d10d6a1a5c34c869b0dae0a94197879722ce409c3bb40a9869209ac00280a919ee218420588350232093436886970d321b5c0a1826084c72bac58b87eb163e2c0c58787d925d50986102822704d6120416286ff21020a9413a877710a1050e1028349015233dc135840b0232089c6ba800510c2093436886ff04ea447c0418d270dae1a6434b86db202a409441a883f10760d4c2d68143028e1e5c3bb8895097e098458b8b1f163a18145759269156109861ba800504c209ea0a1c34906ea20ec002827b054a517c18381530b2a050c130c18508be323a0a1cb1705762c72054c34904d60014131814304c602a41a4800504f60c0c7128f1904d61e1c3bd8f2d120609e413980971ac20982131c0a9069209ac002830481530d24135800504f602a41a4800504f60f0c135800510920d240ed800504f6098c147878701e10a3e83c94ac84c71e440a3890283b70d24135800517a2076a130cf271cb60c6479f419f800a067c13d4143828633cc42481550f160c0a0edc491023320ec002827b078a046423281b12a620edc6528303178e1e1c3c58a8d1e5a09b4795829305120a3c1e783d51e6e348c7938dbb1e62337c26b8d4f06ee107430a81d10d464a6c5f24119878a046404b82610d3e1a9c11481da82330f1400283c7071602d416386a102321e441314119800a0b1c396872902aa1e5c6978d711a4e0d549f68118878f1e1c3c587b104d90f16002827b1c4a0f0e70d87230f16520a130c097010620ec00281470786006c130838b058e1ca4a8342618f0e098413643c3840a020c88f9167016a0c0c3c38ddf04ce09b21dfc29529260b1a1d5c6a90d36001441d875c8717001466a827a870708142fc85f300be410c800802486f322745cc42d386f20e0c169426384c609b21c4cd5d1ace33d2160c2c117fd0e1633593590ba108369958f0f041a3f0a1c1c38b07060e12169c2d31bf90e1e83195bc870b38f47c1437b8076530a1b8c75104f50d3e016894c86970cfc073c0e713710c0e18182cf04f50cfe002827b132220ec115822d067e10b422d8441135d0cfe41d8991000a09ec358822b044e08b424682cf09164d6466c433da9b209ea19ad0c91eda34f218fc8b31176045c866830dab2e082a185c637265d0c1e102822b25650c169ba824900860a9216ac40f012a548c15642c183022b8a0a6d54702990ab6002840f068648cc04a82c1055a0b5485242f9a0ce4f543d4881885e3075c0ea81ab091646d2175cbed05bb00b457142d5a0e254b2160c205002611da156c2b52a5e0ab215bcaeb15ea45dc58f4205840a276415b89610582278401a896908d211744ca42c18582276441e82b68583258415b8019006a195c41889a312d227a4aa08bfd0ad21d7c7c342b792c200b44de42b3893621ca152c2d5060a09ea14dc2f923550a561838cdb04f50a4628187210a790a1e0b683aa850b045ca87427b84f62b5c0168bc300322efc1428bdb006a2cfc0f190e717ba00b441a8bc2850b2b5c016883b178509ee5ec8ad7005a20fc5e1425ba782235c315424f89be08448c4424589ca13a430041f5859e0c0c5e141ef8cda1efc36784b10dbd07a67f58c30837f00b450241598f0a) (q (ReplayFast.packedGroup 6 0x211c8d940c38202041401281ed0bd617a42f2873f0e9e1a04061814d23661d142e88363207602a4402876d0df5030e2f585e90b4248ec323877b0df6569418240958202114c39f874f020a168411380c30352190429292f7025209d401e8095288e04cc2a9c8350aa600b42ffc03518b5154e57d845515f904ce96781091082154c1978031026654642a5c26316390d461d287cf236509d608280c3020216841a382752aa206a213ac5a1068e14ec0ab41a98d022e941138025067e1b8a061c5a1068e030c04c92f70a72055a061c5a10eb6191c1a38453044e030c3bc84e90e1633742a582ad01aa04040a840c388a61b5c2d0875b04a20d443238347044e1a0406185fd0bfe0ab406a810102a23f848cc81a90ef61bea0d4c4530dae192c32386370e7e089c13a8c7e8187114c36b86470e9e089c061854b0ef63372061c5a10eb6192c32386430c6e0d1c34086a30df206a406a8101018608742138825182d1d6e323863700861b8e025853e8353192c3238637044e0944012839f056a06a491d85f7042906a6113814d035246ca1cfc39f072646ca2a5c305099e308a0bac17515f6152c57e44138d76135c37194da840b424ca7540838cd64ee42ca8501260a4eec33e80c901060814a3d42cd859a104a070c2cd01c104a6166812887af0b3475d427b87ae09ea3acc2cd17751d4e1668f9484270b3410941c5838a09ea081c10304f501a6034827a83c30b340f04381870209ea045c08b04f51d464d0827a81c7038c13d474d9ffe09ea028c05104f50f1e1e3827a8e5f1cbc13d429f853e09ea002c00504f50806100827a8e97219c13d4749859a21623a3c2cd1bbd1d0e7df827a8e833e3413d4737859a408239ace4b04f51cce1668cc88e570b34653471d859a3e0238ac2cd273502ae16680aa8e1b0b346c246ff859a2e52377c2cd16f91b9e1668d868dc30b3442446db859a28e2367c2cd29511b2616692008d830b3464046b5859a49aa26ec4dd04f51ace522827a8d63269c13d429d853a09ea352c92f04f51a764c3827a83f707ec13d4695933e09ea1bfc37f04f50dde1bb827a8aab155413d45178a2e09ea190c32104f5029e053827a83970b340e5415f82be09ea342cc6904f519c616690108c7b0b348a9463b859a32f2317c2cd204d18ae16695ec8c4b0b347994621859a4e1a2fcc2cd25690b9e16682e68bef0b3436445f3a8a609ea2e7c77304f51736166937a8b7b0b346c942c3859a0b0a075c2cd01d516de166900e8b570b349ce42d585aa09ea2cdccc504f5161616695468adf4c6413d4567859a46a22a9c2cd11d9152e166958a8a8b45b413d4543859a49f2298c2cd248d148616692868a3f53f413d451da96a09ea282c2cd23c513f616693e489ef0b34482424f849e09ea275c8ab04f513a61668b9a89cb0b3465144df859a1ad226dc2cd2709135616691e689a74eb413d44c7859a495a262c2cd26e912e61668d2e89570b3469244a5a5ea09ea24dc2cd22a9125e166907488ef0b3480a446d859a23f222dc2cd1fe911661668fb0847b08f413d4251859a094206fc0df04f50bde17b827a85df0bbc13d42f385e609ea15fc2bf04f5035e06b827a847708ec13d424b859a092a126c2cd04990926166824888af1d0413d4341868209ea19dc33b04f5114e3a9827a889f0b343ae40e9859a03a2184c30904f508fe11f827a888b1d3413d4247848e09ea180c30104f5036606c827a857b0af413d44438c5e09ea220cec704f510f63ad827a81bb037413d443788ca430a209c6450c7e192c0599387204207521f3c00504f6173c1f340e1815603840f980b50865103e2b789cf0bba471a203cd0105a20b5c6914129a46204a21fdc2ed1dcd0b9670482e51c290fc61fd83f105c60b446ca43fb880e0b8c16d83fa880f37ec1688e27038237e21fdcf7103823a1a1f8cd9705b6374a065c353000a09ec15080cb162e2bac58f92a915610b26002827b0592402a0bec17d1b310fa66cc817d06a50f9e1a9819398360b8c62682ed1ae505f60be81931ae50f762238a0287b717a42fe85fb19bd0f6606d81d287af08ec1ff83a687ab001403f827a840f1ca40544205840a081a081c205020501a61028068870308141c0408b840a022a028c20500a10f1e10293d2878b08149bb416f840a05ba01fc205007d0f0e10289a88667081419943b7840a29ba1d5c20518d50e3e10284aa870f081422b437f840a242a0efc20503bd0dde102844e82b708140ad433f840a459a197c20513310c16102874a85e3081482942d5840a4212167c205117d0b1e1029328858b08148ec42bb840a5092156c20523850a9e1028714851f0814a7f4279840a1d0a13ac2052205099610294ce84c308146c0424f840a35ea0fec205241107ce102904283b708149a841d3840a46220e6c2051fdd06ee102917a830b081488f414d840a44e20a1c205227505061029118827f08143fd4119840a40b2064c2051fe102a610286b2804b08140124083840a168433585af2921020600c8ca9054e2b9a018c83f162e20fc41d8080803b081400e8343081e20d404a813f2466001424880310106006424082ad035a21840c390b3049e0094ade8fa102a9020e98f8031107620fc0a04081991e001422f827a806300742078343092220ec41a8095107e48cc0b6813f000a) (ReplayFast.packedGroup 6 0x114440f8ae30ebe0ffc2b1872d01820ecc34a8339162505460a68e390ab60542090c1211b410c4614f877b29aa061c45a421f8662087a130c1250bd2510210fc0f30af2399a033c59100ce03043c2856280cf1e1409285fd0bd217ec33d85ef0676019c1a08325107202bc2c888330ac6087c188841f04c20f6a188c21f07be09861f18ff909062bec0168487140a22cc08b90a9238217848638ab0843f00b4241847f07d62c7c58e94f5069a1052092c5910ac218d434785910aca1e043bd87850c22185c7fb80af106609840a98d3102aa47740168b0916062c4c092849f043d09860168253140a0cc439e4253805a2ac2120cee31dce144c770421f89063b84729848506223bdc50d8ebe824b3b7c7848f071d523c14781832d043d02be41c84ad024a164430c81ad015e04340768d3f005a20cc15c8b1f140a0cc40ef909f15d643f4228893d15c6224c6ba831d060e09546948ac283bf120c0d94125895a120c09281b3887e07a2092c02d10662c7c3f48d3f14be28141988d3d15d606e42c8867b045607c489b8471017604941f1824107ee0d9c5718ac306b21d2411d84eb196226ac894843103be0cec16a83090d9a1b641858a82824b00b44198b1f0fd234fc52f8a05066234f45759137017603b423881b909060ae4115848711662244854831d2382094c3e985e107be049487283f306ca2c0c3898260820304040d943f388320d6420b409f813e4fd21bcc379085e1eda027c3f305c6013a1f9c04f05d23a8a1f0ce1b03c25714022918687b31c8c365844e874b13241d243b385aa02a43888796874b1c2c909439f8b560bda1bcc51309b215fa030c0b100c200921a8c02f082509ee0f98434824709ec0918db2865f17fc57e427b8246363a103c6e9040d09d61ac827a84870d6420083a6848300b41f98a5e847f1e2c2c28152813f0dd41fa837880bb38441748eac80af015c7b0809e80af015c02e423d806a2bf210cc11711de21dc46992210ba646da109cecb07663b320dbc1b71f1507b63d48804836f38c479a86bd1eb5049623883e08243049c0908d968203049408041b39bea04bc6d141a98aee15b45ab418b8aee15b45484189888a0b5406487aa823f3b8c708811f1ca905d60168218829f1c8436a844e8267062401241298b4e513208ec03515c50416231802d08c104060918df5023a38d2061cc2f005a2bca05bc60d14bd0256ad1843308e24ef2045c6a10a0607f2011c0230d661684045834708ee025405b957b195a339a05bc08b068e11dc3c6945e812b022c1a384770b42089c0db81b30f1a02da045c0230b42089c69a815302aa04042d08023012a089c045821508ee030c673410180b20cfa045c5a102a603540454095808600f40a8408b9a6a57da011c1010046114c04585350a7619ac33786670c9e04242d08227012a0d1ca3e92f702ae00f41638553029d025604580230a76114c36b85a10dfe4562011c5a1044e02540ba802308ee150409e83d909ca3e12011c08b0cd6025408281750252199c31a8633021204041138681068e090c12082ad004a441c1cf813309720a943fe85f70a6e008c97b861d07562f242678631056905d604a808b0cd616840ba853708ee40741a3944c82eb04a42d08105011619bc04a866b0cce193c08482270a8202dc06d813d02ea1bbc27286970d323f320bac10925ee04cc0a7c841259e0cbc01893170302152a094c095011618e42d085670a82150c09e86990da209d43cb4095811619ac2b7901d0a3a040408282270ade012c01282ad011619ac80e80dd068219bc33386370c6640bc1cf816f06a20a9404a81292ac611d481f412981ba0d0415280950ade00142d086810d421ca48188797241e138c413812918b6053c57e4129805a223c7b38f9d1f36202c6464095800a2102045c08b012a00340618129000a0d04397856f01ba191c281902f054a558c81f874508ea0e940538a6a8253022c04a800d018607b42da81090b42089c3408477049a150414886970da204f43cb81a903a5030e36b824d08a5025608081050b42089c012833f009615043c685a1044e041419f810101860092045c101020a168411380950116009402580b6811702541a385a101161e5c36881290556003412886a482530414080809504760904113802503da1a042da8213068e059c11d408b812a0d1c0848101020a16841138175011608ec121824109aa0094152839f0bee062c3bb80a9028204fc416836302521eaa0c5c70b2801022e2d08175012a0404113818b0c82192413a823d01161bcc3b686f1075615bc00280950316191c053851d108240742e08818811702542d081750316192413a823f047a089c2d0817502121ddc080810501ba20a4045851e84eb042408285a1044e159c2a080b70a8606cc34b8217035320a43bb418b8b421cbc2b3853c82eb040408287270e4a06a204ac453068e168404a92df0a0a030e01e8156812b1e1c3a78101020a089c120802502520e7c0f680950bca1cfc2298681018614e482d92f70fce04cc0ba87450d821744419861c82eb180c229874f0212062c30e883f106605d484f82750dc72bf422f8afa84eb00b422a8b11162a2c145908a6112fa2bb2099c1871aa5030e1a385a1289a0254113874f02020414120802502521b5c1a385a101860a5c0ab4129874a))))) (q (q (q (ReplayFast.packedGroup 6 0x40650889ec81cb10ac60b40afab9e223c77d8a8e80a320fc0038afd1072001c62e800716aa0144003883318be078c28085910fd228ec933887b08be250439a881f0ebe5572028c83f000e28ec2c880af0c321a3c31a900d107e20e4028800715f6315c6288afd019a117c225859f03d2313c15e8d8b27ee485a057c83f1072001c2c8900d0f6a2bec51d8b5518a22bf4547865b019a05e424c405f823e017c6f7812d1c99017e09392f080a320fc3c9883900a2017c0578d8d0f0e0a7a057c781015d03662008bec815f16446cf405f87b20f82028c839000e164407280510a4213a431284cb1e82019c51e845f13f5014602880e51072001c2c8822b00be02bc01e87811faa028445a40af81ca001c2c880671475017e38982ab0476017c03380af1441019e0808066815f117451e40679b66048c090405f95f22bdc4fd810126c501460728839000e1644419822b0176043c03191f32ac6017c38582a904760144057861100ce1f2c748937315bd02be2d9810f00c63634368867b076e0bc43d3847f22521a3a033c6110f963a44ac0851080bf164405d810f00c647ccab1944b1b1a3a0c9fb86d101ca20e4003867b0456017c3a5897505be081c03481490dd63bcc32083b70c321ed40cb8c1b00ce07fc3558b9880cf2be457b89fb27562ae202fc617201a358a003c15f1a86001c08381030b2202ec057813909061e040a486490c8e190406c810f00c647cc6aa8d8d0f260a7c368956300be512c41c93f700ce20cc076802d0cf604ac034870b0dda27cc30c8e591bee0fdc0b5412b805a120c16f82a904760664259847f025628120ccc8470f3e2e320afc139000e164405780bb020e040c31a87812ab904e600380bb015e041c08193f71b161644a2588330272057c15a83e3031104ae198812a831300b458f8a0519f22ac20afc02d1bee06fc71193ab161104e62c88007017602bc083810327ee362c087806323e63554a25802d06760bbc561802d044206fc71185791611036600380bb0b2202bc0838103021e018c8f98d5528964fdc01682f305ee1e1c06c410780ce001c05d85910cce14040af81cb232d040e03380af000e02ec07685910456040c083813d21d606641a08839027251f40c48caa827302bc00380ed00ce040c09e810721d606641a08591027106660838793000e02ec25c8107020604f48758067015e03b41158198827b164480641078b22403424181071072115457d4107820e040c03380af000e02ec076822b068204f417b84d327c2066641c8189805a120c2c88157027206146ba8ae308a22bea09ec341020e040c03380af000e02ec0768591045612943a68309027a055c34786350ef64eec2af82d50bf604e40c28d7506d21f2c0c44139805a04e452f860f160505ee1fb8a5e82d700b452f84871d2a094a09ec0670682001c0838103015e03b42c886030c3204e6016815714be01ac12981a104162c245818c5510ea127c4328ee1090a0722083c103000e164408380bb1aaa1a6480684b4820f040c80f806706820c24827942a8207001c03380bb0b22185c3cd900d1a8618d41aa87810ef621fc91483be80cf001c0578591252e019c30b84c31b16162c022807d23c21694a14407d8f02534a033c007015e4a5c05d802d0b22019c33385010272011403e944b05ea5574273878101b30ac44818ac280fb037426a8d4080cf001c0579297165620cc05d80ed0906164433d822b1a6241840838839201a04f425b80670f2e4f842ae84d501b2093c0f985b500fa18640d58d750d1e075c30087cb0c6e2e1c36f8387193d01f624181030cb62bea033c07d0b22001c05780bb20c2403441c8d31252e2cac076806701b2010429084b908b63d2c31284251aca1564327810280cf01f42c88007015e02ec830900d1072041c6989297165603b4016830700ce193c08186190356075ca5e8b870f964b345714125805a2c4a081c02d0906297c12981a104162bec5848b0318aa21cc307849f0e0e3c4440585ba80cf001c33880af017641840838307107220cc2c8900d1a624a5c595802d09061524341868f0bd217b430c878123e6297c2af928f2ac61924081903f06be019c0b58c6102da57543d6825303422bec5848c550cb6424424282408207120c0cc816b083e0d94b0040678bda17ac016848306ea40fc1af847f02d640f4561832d00ce378c6ee8de11b76376c38b85130471019e03382711ec63d7c1bc8f5c80cf3ce479e83791e6d001e41c84ad08aa00b44198b1f04c220e40578067024a130c01684830b2208ac57d8ab116122c0c10f8a05000e0dfc0818d9f1f9635d40a8c45115c5001e057848310722bec01682611612197c09284c316062ac403384c9099612fc2c8867b0456297c30781eb1c2610fc5758af5057a0afc2288ae304ea0a1407d80f9005a297c21f8af51c262bac581860f03422c2410f8a050cbe1fa44af895b0bf617f433d8275022e42a4a9b917f23821d843b281e70faa001c0a88b12800f197c0bd88df11ba212c4988f45000e46bc3d790aa82f7127c307865f1a7616ec0bd950a84eb0d642f788b311b2121c1f1814307b6110c62a41eb805a08ac1968ac306ce0c54ab095370c4e07ac46c867715ea114457582bd15c60ffc13a8695029a2c4a1b3c7e9005a08aca878d3710e621ec57587071282) (ReplayFast.packedGroup 6 0x802004c2eb0012123c02e82eb00120eec0ff800503c2159c1eb87530d9e002a02ec2eb00120eec5bd82eb00120eec00284c50f1a1e1c0f582eb000a046c10f8283016a1cda004c06705d6001400483450e6607ec3708521036a4f241758345000a07ac3c7877f0f12158c490805d16ee2de2033c00903fe07ac08d84e7007201040ea400985d600140f081eb0656072c00482510d32355405a811c801700140c98ba907cd0026175800503c207ac39981ff011e07ec08d80090016363404980431aaa019c350826912a1072e0e5800b1d350786175883510760bac00281ef011e0bac00281eb03fe046c10f81e103e5087e1758207809e00120f0cb2b2b8a0a040f0420185d6153404781fb15ba2ab456d909915c907ce0fd82eb06a60604adb860503e507fe175800503f607fc59580b51aaa1a642a1807f068a1b84175808f000a01fc1a2848f0f26248435b41ff85d600140f5832b023a072c00585050f1a013a08ec005036a1ccc1a283fb1c11023e08e808f05d507ee175883f05d6001400c8ae108be20ec60041f583c60acc97e41eb85ba07ac5f641f3955a2b941128ada83df07cc57041eb83d620fc41d8005106a2b8c0f781f388be30020f7c01d006a006427941eb85ba288441f81eb1416288c01a89f683d70b7451081eb1076289a0f5c1eb14460b7441f8a2083d70b745108a292a8627da0f3c57d2ada54f20efc487116622ec85490cd25ca42820edc60d044654320ebc4fb0ada03fc10c820b2996177c2a841c98f3616bc30991230d8a1f74199828f10fd071e25390d71e4617243dc8503015106662b894e327810576305815c81171a6404541718bea0f6a09ac7f90269044e1ba8112801f003c1c0416b86761d420afc72b05dd036620280d882530d1c0944011834600420adc75503dd05464038468827b1b6c00241398696076a072c7a901c900de01b944e80c308a4030412d8e1a0012095c45709b9049e6aa80048247389418041219c760d2a081c22d0f4602a207ac61b0625031e2da85bc817b03fc3b3825a814f02f4a8740878ede0e9203ace1b0611015e0638a4901fe283a003c0a7000e040c80640079072120c57d802d09062c4c04381b3005a015c558807512ba029c30c881b00a219ec07a81b108020d640918a0508aa07ec07981210b22001c09281270c86191c325880310020f6c36282650abe0b5412387850605049e13d8435002655ac324955d0f0a1dec15241258c6e57ca091c359080235d4016895d0c3216a448d925121161a3c01d81850c6e09ec22a82bc81eb00b4561805715622bac1f58170810f00b45898057156201d44ae87e9014e20e440d805103be35d40438aeb08aa08ec19d86850ed6281414f8d370f161dec07680f5116a2c3a043c40d005a2ac44ae861900a206c4abe8d29140a03cc22a812104760cec0438591000e0c449ed830080af120c0d98075035a029c02b881b005a120c84f8d1503e22bac07690fd127224ec49e870721da224c0918ac307d6095419683b5063a0c8c1a682b90ebe38dc21a8591251d048e0d6840d2b262fe49a9807c814f048c0534075907212b403a8123805a054203ac02d00ea297a081c6110cca01442d4878b0b461e544cb83030aaa14bc70d4075814e120c0d98075024a413c09180a70fd200b4241815b226e11c486186990f8a02ec38289f3020504960168075014e094c0d087e923ae04f4587412380ea413c05387e9005a2bac50283311a79029e241883915f501d641c848315f6015c092865900ea206c01684830fd2029c6fb83ff14be18240d9845506b20cec11d84430642236446e87ad215224c4406881f0e6238dc0038302814f00b452f812507ee18243f4881b005a585445988b7022e42a443291c1103e17843af81c90a1638b450280a71562543c07691431c6d029e69f8e3680eb00b4589883909062bec22a802d15d6297c3ec83ed034643f44a088a707720d341de893b10ca24e438386090b5a19dc25f87e900ae120c69e81c7039205b4035827704022b0c3d69263179a2c0a02bc02d1612014602b805100ea20fc51d407580ae20fc57e883915f6117c05340579072120c57d845500a2029c0df4051907e51cc0938a8f024e20fc0958123024e511c2f485e50b2e16748068051107e199c33d845300ae14047fb8d4106ae47cc7e8879d021a1e1480e869f078e07d42cd84272649015e41f812715fa167441c8051107e51cc09394470bda165c62780750b2e046c0778c531a2a15cc02b8db2825720e441f8afa824f014441f94730b2e511c2f6812b024d015e02b8e1c825700b47e1847100fa297c6e48aea824f20e441f81b315f5048e22f8afc823f1dbc7e89191225e12a41c387a481c709cc6e5407782360404016807680a3047c08d805080fb388c62740518b3a199c0288123232d01460288ff70bd2511a028c0b10b3a01f42808667029236343c2877b00a2131c071830280fb167430b8fd7098601f427a929706ad048e3bd8d4081c7403407140578a02199c02b411f824620e408f883f18b9048e41c84ad023f20cc08f802d05fe0482043c401067608ec043939082432c7c71b8ab1161e1fa412d411f907e20cc62f8c5316aa2bf43f481e323ae17845c840898112481c0124107873213f2081c02d06b211c489b842d01da0ae40038fc1161d)) (q (ReplayFast.packedGroup 6 0x12247064047800a000c089804680e301c457f857d13fd01c62bd857713f9011e00184910f1620d4002803d0dae003401c95c902ae1bfc0948031003202fc039815f0902194c8018b010d0e23bc85482b6807b03a4002400d800a00e406980050dae00f41268345022600e40028759008e1b5c01e824d068a1244233844f001a1e2c41f8835044e1d1c06495c90252055c0a980310102021413d835f058a028c0388ee2807b00f40018039000a1e2c0ab95c8801b00140048459098a14141a2800d2066366424893d705a5011e36b8145024a011c1d087c8824b1b5c0a2800d000a0e4c1b784030989011e092842d0912011a0a2c00504a210241264047824600149b4804b008e0fa2089c01d2b9103a60698039800a0534ae285f7028a1dec01c8cad052e3d0a051cb01031642ec0d44039800a57140a681450c7600e438e817709221e1c41d87590e8e03a40a3801d0c7a18ac033846b08ce42cc74092a1022617b42fe80a3224a4d649e584ec82ef57bc24581d300cd057e5788449161505360a680052b8a32b41a1804301d21e2ca1d414d800a18ec0a6883b0e8e1d640bb95c50692057c5e5806682ef1c8c14d80a900821b4c036415f800a20ecae28349029a18f45ea840700ce1e2ca1d849102aa125c233821100da35440bb414d9656123caf792350009036e966800881270eb41be800880e30b8c1688e0716a63b4a033c003000a0e2c5ea8123080e019c40a883f0f0e024c03886a70e8e499429d85390302057c06a80db0b8a05341d1819303220974157419384da01949e140db907e024c1c58067102a01c49328003024600143a3853b0a7206040af883501aa036c3c3877b268a172c2f485eb0df6064c0c88c0f0505064e1ba86a708123c0490983a7058e334c1af848083232b0c5d78b3102a22ed20c0c1912585057e049807107161e2c001812300ce205400287470a524eec29c92650f0e3cac41a883f080e2f540af84370006001405585cd037a064c8c982830301064e20482af17be184c37c4181a7ce1abc8c984f11b36285c2b88a1282bf048c3a386a30d42101c5ea88050dce416a049c38b106a20fc03386d3102a000c002840702462f543e587c701261e843d1853b20b600ac3108ca1091610b4373402b800a00740af8019030200aa038c38b00ce205441f8071000a057e647845f162d01c61c58067102a20d4002800317aa048c203815f02ee064c00e87ad00321cc40c68071163e05445b84081803a02020c9c0052b8a1ef40028715060905de369935924ba416c3ac415f800600141c5878b1e561e1c41f8067080e048c5ea86390c96057c31081770a720174369873f02064d143de83a7060a57ac4a1417782465714002415f800600141c5878b1e5620d441f80670da61dec40a87ad02462f54398815f089e4b5c00e808102ee323c6488b6b0cbe1fa4406892b215242846128437288a31020bbc0b30c96192431c80050aee15b407486b52b5617a42af8c62810331e463b8c7b16ba020454b415f907e0e2c0338005102a000c0af83050f7a01720afc34b12ca27744ae815113a9049e091800506a6521c09340678006001402e815f09160e2c001812300ce0014ae2853b01561e1c41d8835107e102c20483fd23260a0c56187390d5e10b40c083952479057e1c580670006048c00295c50e7e14e429d883b106a101c5ea815f075e0ea431081ed084612420afd5c50012015c1c884bb23de1b22036c3af07220022033c06d0006048c1c5800500ce14ec29c923d06a6049e96d8eaa80cf0014001838b0f0e3cb441d883500ce01b41d783fd024e0eec24583ad107e048c3a387590c5618f41b9826726aa3c6491e84bd0e060d4c1398eaa80db019c41f8003000a101c0918bd507160104036848b075220d43bd883b0f0e057c3a387590ce205dc9cc83cf00320abc1368bae82ef119495086ac82bf035439f815f0846108482d406d8006019c2488395085a000c24883fd107e20d441d8eed00da2bd45a881511881057e0f6817680cf000c0334127800600141ba805c80af0dd466c90590721000e1a48002808b3b3c78583191ca1000e41f80570006123c002878d068a1e4c3ca8cd5000a571429084e7008a11b429e89210cd6153a08ec0f301ee2d82070d0fb0231034629082c31c02116c1064057800600143c681b480071234247883f068a0d243c687850f261e5402b8003000a11dc09386ef0086038434c82c8800700141a2847700d613c41a4854728ca1504001811d142a29b40688e0c823b0d141a4800509be1ccc29081dd1cea41fc31282a102be2cb4728400380d6000a02bc193000a51942a3805705da36442db88c71c42390418d8df280af36dc00284df044e16dc01e88c7023a015a070c227000a038418595c48327402c0024127ab96001208ecfc31c020ab2088cd0f19de16e468e405780ae395a013cd0d0139000e01380031d8a09f478b400380060bb417a81111b21044e002811300124e64354875918fe001414a830306925712049c7592249023e16e8ade80130bac41f800880171c8c0934009801600241758067800a01760b3805d05c60b841688ea125be381a02ecec905b60b5c70492df1d45002e005800903f60bac002834500ba10b4033878d19a9019e124824b001a1a4a02ec48d05d5002e17588351076) (q (ReplayFast.packedGroup 6 0x1c0448389091112230400082568033000c0028167001632b4135800d0a1a14cc29c8ee11dc61e1c3bd8ee51dd20d440238dac8017000c002800b01920b8c16d8ec8801700140018031046e006400d804f0dae003409e801d107e1e2c01e866b001602ec02f403d884e14fc248804b028900c665a82e31a090076002800309ee006a00cc0050006006c018883b00060014027801b001a0174011801d107e20d400c4031800608fa012c0030ace20ec41f8835004a007400cc031010a00640c6860d00e500960b382f50037006c77382e31c29006e17682e48027004c0b4803d0036010c11680b3004a001400695ef000602ac01181f708421242009c01b000a00f40068041020e14ec91e85390a524b7c65695ef045a000c02b835906b641bc009835301621934390883510761b02009d06f001a14ec91e853900060014033801304b202ac163807e80cf19f433d8681000a0cfc9f383530032019c249811d07b9015e41a883f00ad02c668082d10711015e02b800d003614cc01e92df2bde000c058877b29dd02c6002862f008608b405884c7004a008c1af90e080af00f4002800d0036010c65695ef0006015c05885f7098e008c9e6807f8f0e0ad202bc03d000a0034020801b1656041c29d923d06a614e4001806700fe20ec02b800d003614e401e8cad25ee035401180050082041c29d923d259e0d4c29992df045a57dc018835f017e0634328826280ff20ec00d8005007a003402081070a7648f402b92cf00fe1f94528407f80e6001202bc01b000a00f40838cad2bde007417a877b00ad019e03382d11cd639942dc8e4480cf397c73085b91c85015e00181d5008f0a5c187401b907601fc002803d00ae11dc025800d0a56011c1cc83930082000c41a8787107e1dec063801b0b660d843d387a901a240746a5812900ce12e402fc05f0541019e006852b0a6a000c0028cbf0196053c108820f048a019a068c01b0f52011c1b08003000a00f4006804107260e6402b804b08ee01fc3c3877b018e20fc41a852b0a4a14d486d927b0902008c108805f0385006e0018005007a0034020804707260e6402b804b08ee01fc3c3877b018e14ac2928535045a0c149dd801b01a6436c7cb8e2f052e055c068811500cf017c03340d3907e20d4002803d08ee407409480d10195006e20f801a81a33a045838d348197000c00280cb0193381c1688e08818f003439f852b0a4a14d4116800506ba04b41e783d107a60c1465f80c9056a1bec12285e921b648ea042ca6714be2a840a88aa280cf0fc44f74057807a0034023806707320014020800306a605f402b80d30009015e001803d008e0e64002800d0082019c1a9817d00ae006c20f807f808e00f41c9811280e7117c5758b1725122c7a00dc37300360e7a033c66b2445015e02383610109011e006803d000a010428282fb09fa159c00183e903960012020c4ab0f460e6c40a95350ace0e1201ec003000a00f4020812300ea01cc64a8723102a00343698103106a3bcc072866b05cd010601e87a3000600140208815008e12441178b2b00ce11bc2338e810352031a023c815072e4d6a020c00307a900fe595807e807b03c400680470cd616bc0e98003000a00f403387230082433c01f85e70922077420f87a901d5010629c804e807f19ac2e88165072a415c027403d801a19ac002803f007a034201fc681001a19ac2d7822d000a048c29485390a6648f486790590bda50641ca90f51e5e124435186a90f5211bc93d8041042200fc0aa87771ea23d0a023c1d3107e03c400180470222124402b8b2b00ce07841608363290e0eba088c0f1001a011c29c85290a760d4c0e98003000a049c033906f0856067c36380c70c9a521c0884127891603c400680470a7214a429d81d3000600149928127033e41bc2158f0e83c3119c235836c83bb124420f812d06d9074e078800d03a614ec02341d3800600140e9812303ba10ac29841dd81e2074c00181230e46001464a807305cd074e0788b2b001a14cc29c81d3000600145ea8067080e0a446938f7720b620440f641d3803a000c00286390c9205a40cf806702460b34202840b06d5067e325863f0c8a18e421480ea81e3001407880030606067c20f8112833f000c0cf414d9b820a240a6414fa076053a0e3cabb05610696aa086230349063e30981c7094e1c24a9c4133831e04ca0e0cc03162506f6628802d161106d63df87b9003e02a20d4c71f1009064e266928082bf3f4c17c40e381c6057a080c2cf103101e62d785870a024ee49dd81fc80ef01dc08089ef146a00b403c8a6c83230cdc1d3800882731e8409c801f0f99062e57d84550dc5060620083a88073104401c84c1001105de0bb8f5704e237520bbc28b04e63712071c0e31ed609c46f440e38516038a0afcf491e3e09fc6df4041808218843358e3282a70ea4004414d84fa0a4c6dc407380e60b8c1748d22828f234c2ab4125941a00b4500411380061242074c1c114bd033e2f785f1019d034e1ac84f6819f1bec44d40c99a020b6c1688cc081470b7453b408589ee0012040cb1f006a3242039ccc105c232e201cc06d092a059466c8008801b00e4002800d0e4620ec22786d7008f000c103403d800a119c27b400d90761e2c023803d000a003437a86d70dfe00e4039834902ad01ce00295c9019e) (ReplayFast.packedGroup 6 0xcf4009800500320e5cad1842d03e2006c12194aa803710f43fc80050606005419e8019072e10b402887852a66568c0f8829501ba192432287c10f86004c5e98055003617ac2f6861d29a620b419d87931e46286c08a8e2f048a02a4037805d19d23d1c00e401b867a00543e18019072e568c0f8843d052a037400286490c8a10b402a87f901be035c1819533004a105c04d83c90f2a1e4c4c4801b004e052402e806f1dde36741458e46804b10f419d83028037568c32287f904f6008415d4019867a00543e1841b002610f414a80df0a1a201c09083a706be0d641e38019074e006c7548375000a00a401b802504d609bc05781d50092016c9208ebe804b08c411980331cf5006e73b8efd1d4e3b3416c88f8803310f4009801506ea106c403801919de33ec68b802911f1006621e83030cde0a5406e8013067a005402a8bd30f820e9c090835f078e006421083590ff2148c326838f0a4e006c3c98005099a13b419d80a500ee02bc6d84021899a180403286fa803710f414a801500aa1fe43378013074e1084326852717a60cf43e08121071e148c181835f078e00641ac87c301be001400d80210f0a38ba010c5ed110e018427891bf105e187200dc43d0f260c0a00cc421024206bc6b681d903aa0e3c02d87850f2638ba00ac7f9002610f414a80df0696006400a827b06ca006c18180050676104200fcfbd0381006619e87ad002610f414a80dd0606001400c8025003e0084736802e80430014010402f811e028c16e8a21153e21bc5a1401f804a0cf421e829506960f1c00980df060600c46a69241005e007a018c025067a10f414a834b078e004c1818005277a568c01894f30c3649342084031867a037c21e9241005f1e546734025867a004c0028025277a4be41754025887a0d2c19e80130ff20c0c01281590369009600282eb1cda008619d8418803f04d400dce6d001100663fc81f10129004e21e829501be008400c868100360d2c0cd90572ad2004c19e81f10116568c0da89228027006400d843d052a0c0c010805101be066c82b80d706960ab419d80250c2a056c1a580050882004c01c801f008d0096002843d208e203c416834b0f2a1e146739533036a11ec10b401b80a20064010843d06060a54002801b01ce110421e8795061645e419e882d01be035c00282ad078e00bc0128395042e018c23d8181250a170c0cb402f878e01ec06b80df088210f43ca830b0fea1fdc321879322f20cf419d8681005e4e6401884b10b860ddc0c981188063521c2c4807f2b09006e3e1843d0f5a0c0c19d801902da0014039803500620064002843d052a035c06f816d00421eb43e1805f003210f414a8021078e01ec06f8053035a0e741d1830301ae1e543c28793101e54cc15d807f0036022410a85c719cd006e2668019087a0a5406f802100a606b441680050036406412f85c719ce568c23d821c80ff32dc09d801a80f71404265810d27f901ce6c4832e80bf005c4ac8035124a2552014c883115a041200cc43d052a008402f83c701be19bc00c802900e6014c1d193ed0b8d01ce21e829501ba001400c852d0a4e0c0c41680d7067a1e1423e8149008901a623e814b024a3942033c9210296049418b40298012411c0af92cc803310f4181833b00be001414a80dd0042037c06b80670336415c00480190c2a056c01481b502720562014c4110051019e5ce8115067620b4002843d0cde1e54185853d19ce44fc2818a090f0a577483383a30f821eec776811900760fac618405f80be08a400b8005087a0a5406e8303067601bc8c981cf1fcd017e1a58229045a005c002843d052a037401080df01ae1434403882d00ae0cf4a4b80530746342423f405d941a04941a7402180a220b4010403b9dfe3b3418c8e4e8043058c0b295a3002a10f414a80d701ba1434403805713b619bc002843d052a0374403850d01ae00540b281632b46015c18185b50676008419280c50a0244bc2c3880f0f0a158ca6980ed0076061c06d403b80ee36bc02e402182c2058c2da8021002a028401d8d350b324ccc08f94d280bb030c4fc803503ce2bba02bc005021e11f47768ecf1d523c247288719015a2232029d4bf032d013e0b6804f1072080c197802d0dee2c5c58486530d1223cc432915f15d610ec7d6404f905a20e4101816d065e020414e802d0dee2c5c58486530d1223bc47988fb2152219445e915f15d606e484f8fad042a56ec3af8e372c2a4d2456188b1067608ec3a6404b8f5a1f0c49281c0808f06ec09f88408087010c1c98e3f048e01a2021c3eb065d00ee01d81d10139010609d81c6807f0b2c0a090de807b460416e4031924a2afa017ccd902a500ae0a48501022900960e68215079611ea00ec1771d41006e0a68dc10036287c6de401b85160a3200cc1950976066a009c6a30d3606ec220400d8bd6494a005c1e9088e10ec57e40038f721efc0544001907620d400180050016000405a85f91a62008c41f8b2b0b420094015866b027a14f2001c0030016000401f80048003000c0028167001a143400585330a72004c91a8cad2bde09ac248801905a23b4c76880011b5604bc01784d900363ad414c8ed50d760d442c08ed90a9220a47fe401b805e014c109807b109a213c44488c104ae1a44251400184d60aac14b8ed51d6a1aec26b86e50426)))) (q (q (ReplayFast.packedGroup 6 0x12fc3039269009320cc62f40478002164ca1f86690c661864abe80ef00022fb406c83591aea357c0b8889503090096000801f1476000c2c9803915fa00dc5aa81e303424bf40bc887310ea21b438388652b4e197451780c5093a01ac2c580291a76008c33390d480070004012803100724a54478870711de045c01b8b5515fa18144388c13003e28ec4db89bb0b2a000c0248029004647143b1849f02f205fc0b98bed151e100402386fd01f203ec80f88431f3e22a41fc4039800200dc5aa801f147600e4014858f0005014e2c784c3009a1f841e1404d8c2602448fc403980020704012803716aa007c51d8afd282a00c43058871182600e44168afb2866011622581e88073000400f8a3b00722a3ca0a80310c16009457e86570d0e23bc08b803716aa21c460981e301ce317caa1820918ba03b410d944503d21cec4ce95368073000401b8b55004a2bf47528001003e28eca0a8030804b0134419804d0072000401b8b5518be013402280290ad22bf40f1801f1476039c41c8afb08ba2fb40128a8f0c32505434781c10c6a18e42d6860700a6304c6af908b199602340b682c5116a34ec3af88d921525472029c7e9034e49a43ec8f1a804b0004026803716aa15a441c8afb0fd22bf433081e30cf2039c0d092fd004a462c22f8fc710e6070460985d90896184433288e303d213e4287812b06724eec24c8df10151013602280290ad200c42bb860b004601260008afd006e2d540f1801f147653344778117009203b4104404980021404a77940b0ebe54dc62f40478002469457e4045800215a401b800316a900ee1bd804c806f000400f8a3b1a7e0cba001c001003e28ec0018031209e000400180311066317c41c8afb0fd201440118679003e28ec57e81c103ea2a3c6b495fd0e861e4c24d400380022bf40f182030f36130c33e801f1476039c00191110ee2347c31a86410c8e03b44168afb1bca2a3c30d89c5012e35a460984ef0e1e0504993882b09c61e1c3c9845f038211e40d581c50705000e0008c5f00022bf4aa18c5d03c61e6c261801f1476039c85d9175151e07a430d8863012e35a427780130e120a3c24e80030966304c9939117034e249c0e088f71d81000e00080e70f5a000c10281c0803f000457e80e7006e00c41978b5503c600ec02285690af615f401180292526317caa1926718ba045c0c788ef003d01160008037065e2d540798afd195e00c201dc001006e0cbc5aa80f3023600c457e8035022a15d472a803b0b32008c10c91a48077000401a8afd006e0cbc5aa80310aea273462f80f30236045472a80290c165514416887103d249546094037800200dc01a8051004620e44198afb18be1fa42074037806e00e60288022806f000408d8afd0a1a03342c8900d0382167c01486171a86130c31a855f0ac247843bd87810f0a21fc94f86dd00e900d60008583161d00ce0168b1f164e2ac2018c0011b9d008e00081bc800b41b42f9802309b60012017c02f002200044198c5a805f0044000823c802300bc0148833000200b458b8655087e115422881e9011e1ffc0f88475175a2bac89e80312292297ca8688f311f6219445e80112192004c1928516806300b45d68aeb162e070c5b4857d2a7a316419891ff11f6004c1f1885b04760cec809402f805a00ae4168b1c8053000403e40258cf24bf401281f4804f05e430486790cc61d5c43981f50e0e20242df402590e62024af1401d800223bc2d3802d162e039ca1a8fbd0d122bec0e08653031e2c2200dc02d016e0cd452f4019805a281400c80b714be0fb419881de803300043ec802d140a23dc04783e5087207a400c8a07161d006600081f1005a28144318f6900fa01c419891fe802b000401681bf0c3e00545878aeb1952069452f857d10c601f200ac0010c3e0054336802d01ce2c3c33e808700320b743e190fb0202192c3fc81bb00f207a42e4807122e5006630f802d161e021c00bc00106ea039c336844d2bb61a740958002802b0004a314013800202e2004c937090d0016002874f19a900164168005087a45e400c801306060a5406f80d701ba1e543c28093045a0024015804480130ab410b4005887a0c0c19d8017087a203c18187852a66006400a8013052a037c06b80dd0cde001411682a700364fe41cb80091cf20e34754401b8f46006a002c005005d005e21e880f06061e14a9987930f2a006400a829501be035c06e8005005200ac01292a3110e02740348067003a005c02c8417004e287415d4029887a0a54002880f06061e14a998019002a037c06b9325005200be77681e880531e8c0138373202e1f040704025887a0a5406e8005101e0c0c3c295330f261e5400c80150026037c06b850d00564a8c03480250f46009c01d809f015e1f041ad8118804f0e5c20c4025800a201c0c880570832105c00b87c10f7602a412f80e2804300b40bd401d8832248200dc373202e1f041cb80e08033005400280512bba0064aed832e803300144168015087a0c0c23d82fd2bba1e4c3c2833b00a2004c14a80df01ba006c1d38093236610041e683c9101e1f0400c83c7013a256403780351d72007420e8952803354cc00b8018803700144168015087a0c0c23d82fd0f261e140098295045a0d6c1e083cf07a60f1c036880f0f8254cc00cc279019e38bc0104015802a) (ReplayFast.packedGroup 6 0x260008033038200943af82030062000c0168b1f0012062400a801307d605d401e80208013000c49b802d002e002430580b7004e00a200bc001002200d4001802d01ce1954329802a8013000400880350b2a000c01680e724fe089434481e915d623bc2ed871b01da00244c089190ac60f8c26585090a0e00dc0478451002e2c7201bc359028500ce00080250ebe080c0188011006a000c01686050ca23ef44778037163e00cc1128dd10bb61c6c0f48aeb140a03b40048595228653bc1f186c30052008c16e91c51fc60d641434037800200c47de88f1119623bc08b8651000600b40088035105a2bec01c80ed01e653ec68f8a05004600a4a058577093e3f8c27c92d4804b0004001802d0062004401a8025163e1dc401b8d1f29a603b4011882d15f600e418f811711de3ef4a1a9163038202dc0138a04806f000c0168031004a2c7c00080310052182c001802d105a2beca1a88ef022e00e407680f3006e281201cc001002200d4001802d2506528c0f4943315d500de00880350b2a00a43b894fb004615dc78a40258002000c0168011006a039c76189372a6e0704477801f127e21e4a8b8a5f004a03cc50280270052182c4b694350057008c58e85f3010610ec0f440278002004401a85950c2a000c01680e7098635a404b879b254e013414780130ad64f8c5754025841608242eb9438803f208440f85d525c90046001802d0a92004400f80010cfe000c01680250062004407f882d15f61954015875f087e07a42398aeb2946045c47793b5004e00a2015c01101fe009401880370caa00ac014802711de045c10591b1112d009e0008003005a0094018801103ae008c0738fbd004e50d201bc8d5119e21ec477830c805715c48a840259066000c01680110a92007e71b8b1f017a18b401b40118a92000c01680111c6e20cc2a48003005a004471b802b00021524001802d1562004471b875f003e03b4a7881b2803f000c0168ab100221d7c2a48e37003e00c40178025004615b401c8001000611cc0d94039800200c4329868b11f6216c45e802f000600b457593e30026003486f81b2801b1c4c001940d001a52bc0e1401f800200c4001802d00222ac42a48e37005e1d7c2d385990386008c19880f71bae55c48b180c511de23ec467885b236e04dc035882d15f610fc0f481f108ea37ac93b87ff24aa437c28a913d1a8a1e2c3c887950fb61f7c3588043036d0046001802d1562007c01c80110062169c2cc81c3004603dc1514039800600b4558801f007220b400080310a920044012802300062bec0d9856d00061ffc93b84751f4a1dec3c284511f463e2416e880b090a40fc5d68fa720be3e62012c00100621a04001802d01ce20b457d8041268a00940b68a5f03b62bac21f909f03d1010600081c1000600b44168afb006211447de82dd11f622f402281e903e211d46f587ff175a2bac89e93e308aa004c229833b0e2608ec5b48517008201d2022c43f000500e60008003005a2ac400f801109a200c42a4895b01ce02041948023008a00e48f2951d278256ec3eb87d50fb22c743f387ef03d22bac3a7818f227e07c448e847103821eb47928f79011e4c1c49282050eee060c8048f531de901160008003005a039c32a8651163a063c0e04039927e43348548003006200b4040832900461a0401c8575140a011405b8688808b000401886810006039c01281c10c0a007201cc001000600b407392950d0e009e0e080b7004b373407e40118062000c01480110ae2182c0408199274a1a3200fc003005a001e0038833163d000e000801f147600940018b550b520cba001c001000600d407f80250ad2007c51d8afd0b52169c2d080310052008c32b860b29821282012c001000600d457e802718be21f4012832f00722d52012c839004900e60f1803781fe02f444b8b910c5221dc2ee8146804f20b4012c001004a009c0d88afb000600d400f8a3b15fa00dc62f887d0fd200e4878845d0046403406c81c1224207e4014403980022bf4018832f1f2500de0008afb15fa01140008025004e2bec57e889f08ba2fb2013c001004a2a3c01b8833000200dc57d8003006a007c51d8afd18be1fa402880bd00462d5484f904f03d2009c0e04037800200e2013c1e52bad00960008afb182600dc0238051004601240128037004d0126000801f14762bec6098037008e40340e08023004a2a3c30485ad000602640248c5f10fa1fa493184bf10a9012601b8833008d009e0008afb1826011c00f8a3b004e2d547fd86330c2e19ec5478afd002602bc20b93c709fe09547b38c5f08ea03ba013c00115f6304c0238a8f000600d400f8a3b15fa03fc2d8845d10ea2fb487680490046009c053845f038200a4419874118be23d4009404980a2011e0008a8f0073000c01a8afd00620cbc0ce8b54806f00046098003006a007c51d8afd01ce00dc018832f16aa03fc3ab8219004622840e08dcd1c3200a201bc00118262bec00f8a3b01ce403487881c10046009404b803716aa3af40b780f5082100de0008003006a2bf40f180ff07de21cc33a88330fd2317a012c001000600d4014883319d6317a001c001003e28ec57e80e7006e2d5401c80030b260094547943f0cd22bec22e80471826015407683ef10f6250487e804880ab00042c9943f0c6a16b46a385610052)) (q (ReplayFast.packedGroup 5 0x4401a800d0212070c19880ed2ae200540149273002200d4001802d15d60fac431801a802b194446186fd0476004a006c001006200140e08651000600b40048ab1002200d44af895b002e02047de88ef11e223cc47d90a91196232445e800d03d207c489b8aeb214243f43ec93e30c521fb43f78b1d10423da43af87650046450c014849f1fc615dc28d87ad0e621afc7e988e70c6a23a40ae400d9f7a23ec45e88f3119223bc8548003005a1814008803512be256cadd916b0ebe1d843b285dd0faa450c95180290046127c7f1815d0aee138435c88e705264432002c001000600b40048ab10062004401a800503860cc40068081002a22f400e8487003e00a4a9e88ef2152006489b81e900420c9cadd4019800600b457583eb21fa006458e40218002000c0168009156200140e18331001a02040188015117a121c1f181e92bb610fc58e88f70f863dbc0278a5e803f00042d78011006a039c261858d242e3f543098fd70c6a14243af80230076458c1d588ef0fa64fca00ac011006a250447d801f2a7a458c3af8014803b004401a8003005a0024558810d021603b400281c3066200c445e885b090e0f8c010802909860072010c001000600b4198803101ce15f4a68945d14be01ac09981d4803b00040088035021603b4001833101ce163400e806b28ba04c42bd80c50046566c3bd94d2803b184c2c684ef254e12bc1f582ad0391003600080e7000600b40048ab1000a070c2d78031002200d433e802f0ee2005c2619293046a16343098fd901da008c31a86470af6458c01d920f11f60edc57588bd10b6003401040058002000c01680091562004401a8109002e02042ca80310ce60074014860b004a17a425f800511de23c447990a91196009c0f495bb08761d7c2e7834119ba008c31a84f90182194c2bb8545132e576a013c011006a0424001802d22b644dc52f8aeb21421f640d185e2800b00043058011006a000c01680e7286a25b458e802301060012012c0010c16000c0168011006a042463a856500461d7c329896d0aee23bc97190a90fb256ec575913703d100760008003005a004401a8109002e02042ca85af0062039c26183b1281e4124309804d016e1d7c1d587d327e6007200bcd1f005d00260008031002200d433e8003005a00943af8033038216bc004882d15f6195400b8a050b2a009c014860b0d1223bc08b803901da53ec48c843f004617a42fe84cb031607a42bb834128664d3c9d84027800220b457d8003005a004401a80e70986347c029861301da2bac78e831f00434f8c00940178062004401a80f30072045c477953d22c6005601494d30045) (q (ReplayFast.packedGroup 3 0x23ec58e800b2bb642a438388bd10b60dc424383e3105a020415b95bb22d606e487d875f0fa6006401494d11186005452f8013004625ec043833b001e0f1200cc001002200d4001802d29a60d5401186350c82191c2bd881923225174025861b01d1005e0008005038200c47de90b10002000c01680091562004401a800d0212070c198810b000a070401880e7090e0f8c36182dd002e00bc3b8882d1bd650cc3cd818b007e05ac1f5401780020f8c001802d00122ac40f88031000a07043028011006a020400b80231ed22bec88492890fa6146457540178002000c0168009156202041f18031000a07047de88f10e0e) (ReplayFast.packedGroup 1 0x3005a001c0008003005a005c0f480091562004401a800d0212070c19880ed006200140e0865101ce3ef421f88ef11e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33454 : (runProg 6 (evenMask 217) (s33454,get4 s33454 0) p33454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h60 h64 h78 h80 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3150 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),(R Z4761 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1442,Z5645,Z1442,Z1442⟩,⟨(R u107 Z2241 107),Z6915,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z167,Z3491,Z167,Z167⟩,⟨Z1000,Z4995,Z1000,Z1000⟩,⟨(R Z1624 u87 87),(R (R Z5844 u60 60) u124 124),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7192,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z328,Z3769,Z328,Z328⟩,⟨(R Z1142 u94 94),(R Z5158 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1918 109),(R (R Z6242 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2651 u56 56),(R (R Z7360 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z478,Z4326,Z478,Z478⟩,⟨(R u30 Z1314 30),(R (R Z5360 u60 60) u124 124),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2072 u56 56),(R Z6620 u31 31),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7595,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3236 u31 31) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4828,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1504,Z5696,Z1504,Z1504⟩,⟨(R u45 Z2300 45),(R Z6951 u31 31),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z190,Z3574,Z190,Z190⟩,⟨Z1025,(R (R Z5048 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1748,Z5984,Z1748,Z1748⟩,⟨(R u113 Z2511 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z357,Z3848,Z357,Z357⟩,⟨(R (R u23 Z1172 23) u31 31),(R Z5192 u78 78),(R (R u23 Z1172 23) u31 31),(R (R u23 Z1172 23) u31 31)⟩,⟨Z1969,Z6300,Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z7405,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4503 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1348,Z5383,Z1348,Z1348⟩,⟨(R u120 Z2091 120),Z6736,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u113 Z2924 113),Z7755,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u128 (R Z3313 u124 124) 128),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z923,(R (R Z4873 u60 60) u124 124),Z923,Z923⟩,⟨(R u30 Z1524 30),(R (R Z5744 u60 60) u124 124),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2322 109),(R Z7013 u31 31),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3633,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1088,(R Z5083 u78 78),Z1088,Z1088⟩,⟨(R u43 Z1789 43),Z6054,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z385,Z3886,Z385,Z385⟩,⟨(R u120 Z1243 120),Z5221,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1992,Z6384,Z1992,Z1992⟩,⟨(R u120 Z2764 120),Z7434,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z579,Z4596,Z579,Z579⟩,⟨Z1387,(R (R Z5461 u60 60) u124 124),Z1387,Z1387⟩,⟨Z2195,Z6788,Z2195,Z2195⟩,Z2990⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z983 u87 87),(R Z4919 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u30 Z1541 30),Z5788,(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2338 45),Z7105,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z294 u78 78),Z3716,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1106 30),(R Z5122 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1859,Z6128,Z1859,Z1859⟩,⟨Z2575,(R (R Z7336 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,Z5293,Z1287,Z1287⟩,⟨Z2044,Z6476,Z2044,Z2044⟩,⟨(R u23 Z2802 23),Z7507,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z618,(R (R Z4724 u60 60) u124 124),Z618,Z618⟩,⟨Z1412,(R (R Z5595 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u43 Z2224 43),Z6825,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u30 Z3165 30),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z4769,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1450,Z5652,Z1450,Z1450⟩,⟨(R u43 Z2246 43),(R (R Z6920 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z176,Z3498,Z176,Z176⟩,⟨Z1004,(R (R Z5009 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1656,(R (R Z5854 u60 60) u124 124),Z1656,Z1656⟩,⟨(R (R Z2458 u16 16) u64 64),Z7216,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z335,Z3794,Z335,Z335⟩,⟨(R Z1147 u94 94),(R (R (R Z5169 u60 60) u78 78) u124 124),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 Z1931 109),(R (R Z6256 u16 16) u80 80),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2660 120),(R (R (R Z7373 u16 16) u31 31) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z489,(R (R Z4360 u60 60) u124 124),Z489,Z489⟩,⟨(R u30 Z1320 30),Z5368,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2079,Z6680,Z2079,Z2079⟩,⟨(R u120 Z2879 120),(R Z7661 u31 31),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u128 Z3246 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4837,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1509,(R (R Z5705 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u45 Z2309 45),Z6964,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3581,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,(R Z5057 u78 78),Z1030,Z1030⟩,⟨Z1769,Z6004,Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R (R (R Z7299 u16 16) u31 31) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z365,Z3868,Z365,Z365⟩,⟨(R u23 Z1203 23),Z5198,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1979,Z6312,Z1979,Z1979⟩,⟨(R u113 Z2720 113),Z7413,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4542 u60 60) u124 124),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1355 u94 94),(R (R Z5400 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u120 Z2095 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u113 Z2937 113),(R Z7809 u31 31),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3328,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z930,(R (R Z4886 u60 60) u124 124),Z930,Z930⟩,⟨(R u30 Z1528 30),Z5752,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2326 109),(R (R Z7054 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z258,Z3654,Z258,Z258⟩,⟨Z1093,(R Z5089 u78 78),Z1093,Z1093⟩,⟨(R u107 Z1827 107),(R Z6072 u31 31),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2532 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z395,(R (R Z4112 u60 60) u124 124),Z395,Z395⟩,⟨(R u120 Z1247 120),Z5245,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1996,Z6404,Z1996,Z1996⟩,⟨(R u120 Z2771 120),(R Z7463 u31 31),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4640 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1391,Z5476,Z1391,Z1391⟩,⟨Z2202,Z6796,Z2202,Z2202⟩,(R Z2994 u124 124)⟩⟩,⟨⟨⟨Z139,Z3439,Z139,Z139⟩,⟨(R Z988 u87 87),Z4939,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1602,Z5806,Z1602,Z1602⟩,⟨(R u109 Z2358 109),Z7114,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3735,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1112 30),(R Z5133 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1878,Z6152,Z1878,Z1878⟩,⟨(R u113 Z2602 113),(R (R Z7340 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4244 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1299,Z5302,Z1299,Z1299⟩,⟨Z2049,Z6488,Z2049,Z2049⟩,⟨(R u120 Z2815 120),Z7526,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4728 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1416,(R (R Z5605 u60 60) u124 124),Z1416,Z1416⟩,⟨(R u107 Z2228 107),(R Z6858 u31 31),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3186 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z764,Z4789,Z764,Z764⟩,⟨(R Z1461 u124 124),Z5666,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u107 Z2269 107),(R (R Z6926 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z180,Z3536,Z180,Z180⟩,⟨Z1008,Z5022,Z1008,Z1008⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5867 u60 60) u124 124),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u49 Z2490 49),Z7228,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z348,Z3813,Z348,Z348⟩,⟨(R u23 Z1154 23),(R Z5176 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1950,(R (R Z6268 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u120 Z2667 120),(R (R Z7379 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z501,(R (R Z4458 u60 60) u124 124),Z501,Z501⟩,⟨(R u30 Z1326 30),Z5373,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u120 Z2083 120),(R (R Z6715 u16 16) u80 80),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7669,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u128 Z3294 128),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z904,Z4854,Z904,Z904⟩,⟨(R Z1515 u94 94),(R (R Z5714 u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2313 109),(R Z6974 u31 31),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1038,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1038,Z1038⟩,⟨Z1774,Z6032,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3876,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1209 23),(R (R Z5205 u60 60) u124 124),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1984,Z6332,Z1984,Z1984⟩,⟨Z2734,Z7423,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z548 107),Z4565,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1360,Z5410,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6769 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2963⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3357,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,(R (R Z4901 u60 60) u124 124),Z934,Z934⟩,⟨(R u30 Z1532 30),(R (R Z5765 u60 60) u124 124),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u45 Z2330 45),(R (R (R Z7060 u16 16) u31 31) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z267,Z3682,Z267,Z267⟩,⟨(R u30 Z1097 30),(R Z5095 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1837,Z6088,Z1837,Z1837⟩,⟨(R u113 Z2552 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z402,(R Z4130 u78 78),Z402,Z402⟩,⟨Z1275,(R (R Z5265 u60 60) u124 124),Z1275,Z1275⟩,⟨Z2018,Z6436,Z2018,Z2018⟩,⟨(R u120 Z2775 120),Z7480,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z606,(R (R Z4684 u60 60) u124 124),Z606,Z606⟩,⟨Z1398,(R (R Z5485 u60 60) u124 124),Z1398,Z1398⟩,⟨Z2206,Z6803,Z2206,Z2206⟩,(R Z2998 u124 124)⟩⟩,⟨⟨⟨Z156,Z3460,Z156,Z156⟩,⟨Z992,(R (R Z4949 u60 60) u124 124),Z992,Z992⟩,⟨Z1610,Z5816,Z1610,Z1610⟩,⟨(R Z2381 u78 78),(R (R Z7175 u16 16) u80 80),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u23 Z306 23),Z3759,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1124,(R Z5140 u78 78),Z1124,Z1124⟩,⟨Z1886,Z6176,Z1886,Z1886⟩,⟨(R u113 Z2612 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z462,Z4276,Z462,Z462⟩,⟨Z1305,(R (R Z5311 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2054,(R Z6540 u31 31),Z2054,Z2054⟩,⟨(R u120 Z2821 120),Z7568,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u109 Z660 109),Z4749,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1424,Z5624,Z1424,Z1424⟩,⟨(R u107 Z2233 107),Z6889,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3209 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R (R Z4796 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1465 u124 124),(R (R Z5684 u60 60) u124 124),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2275 107),Z6933,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z186,Z3553,Z186,Z186⟩,⟨Z1019,Z5034,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5968 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2507 113),Z7246,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3830,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1164 23),(R Z5185 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1962,(R (R Z6280 u16 16) u80 80),Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z7398,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z508 u78 78),Z4466,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1341,(R (R Z5379 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u120 Z2087 120),Z6726,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2893,(R Z7742 u31 31),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u128 (R u120 Z3304 120) 128),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z4861,Z908,Z908⟩,⟨(R u30 Z1520 30),Z5730,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2317 109),Z6978,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3617,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1042,(R Z5078 u78 78),Z1042,Z1042⟩,⟨Z1780,Z6042,Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R (R Z7309 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3882,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1239,Z5214,Z1239,Z1239⟩,⟨Z1988,Z6352,Z1988,Z1988⟩,⟨(R Z2757 u56 56),Z7428,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4578 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1383 u31 31),Z5417,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨Z2175,Z6779,Z2175,Z2175⟩,Z2978⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3395,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z970,(R Z4908 u78 78),Z970,Z970⟩,⟨(R u30 Z1536 30),Z5777,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2334 45),(R (R Z7065 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z285,Z3707,Z285,Z285⟩,⟨Z1102,(R Z5101 u78 78),Z1102,Z1102⟩,⟨Z1850,Z6112,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R (R Z7329 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,(R Z4170 u78 78),Z406,Z406⟩,⟨Z1281,Z5279,Z1281,Z1281⟩,⟨Z2035,(R Z6462 u31 31),Z2035,Z2035⟩,⟨Z2779,Z7502,Z2779,Z2779⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4700 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1408,(R (R Z5500 u60 60) u124 124),Z1408,Z1408⟩,⟨(R u43 Z2217 43),(R Z6821 u31 31),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨Z161,Z3465,Z161,Z161⟩,⟨Z996,(R (R Z4988 u60 60) u124 124),Z996,Z996⟩,⟨(R Z1619 u87 87),(R (R Z5835 u60 60) u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7180 u16 16) u31 31) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u23 Z314 23),Z3763,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1131,(R Z5149 u78 78),Z1131,Z1131⟩,⟨Z1890,Z6220,Z1890,Z1890⟩,⟨(R u113 Z2617 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z472,(R (R Z4302 u60 60) u124 124),Z472,Z472⟩,⟨Z1310,Z5347,Z1310,Z1310⟩,⟨Z2062,Z6564,Z2062,Z2062⟩,⟨(R u120 Z2867 120),Z7573,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z676,(R Z4757 u78 78),Z676,Z676⟩,⟨(R Z1436 u60 60),(R (R Z5640 u60 60) u124 124),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2237 107),Z6904,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3151 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z724,(R Z4763 u78 78),Z724,Z724⟩,⟨Z1444,Z5646,Z1444,Z1444⟩,⟨Z2242,(R (R Z6917 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z172,Z3493,Z172,Z172⟩,⟨Z1001,Z4996,Z1001,Z1001⟩,⟨Z1625,(R (R Z5850 u60 60) u124 124),Z1625,Z1625⟩,⟨Z2435,Z7200,Z2435,Z2435⟩⟩,⟨⟨Z330,Z3771,Z330,Z330⟩,⟨(R Z1143 u94 94),(R (R (R Z5162 u60 60) u78 78) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1924 109),(R (R Z6244 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2652 u60 60),(R (R (R Z7370 u16 16) u31 31) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z479,(R (R Z4357 u60 60) u124 124),Z479,Z479⟩,⟨Z1317,Z5363,Z1317,Z1317⟩,⟨Z2076,Z6640,Z2076,Z2076⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7633,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3237 u31 31),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4833,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1505,Z5697,Z1505,Z1505⟩,⟨(R u45 Z2301 45),Z6954,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z191,Z3575,Z191,Z191⟩,⟨Z1026,(R (R Z5054 u60 60) u124 124),Z1026,Z1026⟩,⟨Z1754,Z5988,Z1754,Z1754⟩,⟨(R u113 Z2512 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z359,Z3854,Z359,Z359⟩,⟨(R (R u23 Z1173 23) u31 31),Z5195,(R (R u23 Z1173 23) u31 31),(R (R u23 Z1173 23) u31 31)⟩,⟨Z1973,Z6302,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z7406,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4504 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1349,Z5384,Z1349,Z1349⟩,⟨(R u120 Z2092 120),Z6743,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2928 113),(R Z7804 u31 31),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,Z4874,Z924,Z924⟩,⟨(R u30 Z1525 30),Z5745,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2323 109),Z7040,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z244,Z3637,Z244,Z244⟩,⟨(R Z1089 u87 87),(R (R (R Z5085 u60 60) u78 78) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1815 107),Z6056,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2529 49),(R (R Z7315 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,⟨Z1244,Z5237,Z1244,Z1244⟩,⟨Z1993,Z6388,Z1993,Z1993⟩,⟨Z2768,Z7442,Z2768,Z2768⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4612 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1388,(R (R Z5470 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2196,Z6790,Z2196,Z2196⟩,Z2991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z984 u87 87),Z4921,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u30 Z1544 30),(R (R Z5799 u60 60) u124 124),(R u30 Z1544 30),(R u30 Z1544 30)⟩,⟨(R u45 Z2339 45),(R Z7110 u31 31),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3719,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1109 30),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1866,Z6132,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R (R Z7337 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4241 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1290,(R (R Z5295 u60 60) u124 124),Z1290,Z1290⟩,⟨Z2046,Z6480,Z2046,Z2046⟩,⟨(R u23 Z2803 23),Z7508,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4725 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1413,Z5597,Z1413,Z1413⟩,⟨(R u43 Z2225 43),Z6826,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u30 Z3176 30),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z749 u16 16) u31 31),Z4771,(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1451,Z5658,Z1451,Z1451⟩,⟨(R u43 Z2247 43),(R (R Z6922 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z177,Z3506,Z177,Z177⟩,⟨Z1005,Z5010,Z1005,Z1005⟩,⟨(R u128 Z1658 128),(R (R Z5860 u60 60) u124 124),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7217,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z341,Z3799,Z341,Z341⟩,⟨(R u23 Z1149 23),(R Z5170 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1939,(R (R (R Z6262 u16 16) u31 31) u80 80),Z1939,Z1939⟩,⟨(R u120 Z2661 120),(R (R (R Z7374 u16 16) u31 31) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z495,Z4422,Z495,Z495⟩,⟨Z1323,(R (R Z5370 u60 60) u124 124),Z1323,Z1323⟩,⟨Z2080,Z6692,Z2080,Z2080⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z7662 u31 31),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3263,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4846 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1510,(R (R Z5706 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u45 Z2310 45),Z6967,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3601,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1031,(R Z5058 u78 78),Z1031,Z1031⟩,⟨Z1770,Z6012,Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z366,Z3873,Z366,Z366⟩,⟨(R u23 Z1204 23),Z5199,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1981,(R Z6320 u31 31),Z1981,Z1981⟩,⟨(R u113 Z2725 113),Z7417,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4543 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1356 u94 94),(R (R Z5405 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2097,(R (R Z6766 u16 16) u80 80),Z2097,Z2097⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3339,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z931,Z4887,Z931,Z931⟩,⟨(R u30 Z1529 30),Z5753,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2327 109),(R (R Z7055 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z261,Z3672,Z261,Z261⟩,⟨(R Z1094 u87 87),(R Z5091 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u107 Z1828 107),Z6076,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2549 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z398,Z4114,Z398,Z398⟩,⟨(R Z1248 u87 87),(R (R Z5255 u60 60) u124 124),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2002,Z6412,Z2002,Z2002⟩,⟨(R u120 Z2772 120),(R Z7464 u31 31),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4662 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1392,(R (R Z5478 u60 60) u124 124),Z1392,Z1392⟩,⟨Z2203,(R Z6798 u31 31),Z2203,Z2203⟩,(R Z2995 u124 124)⟩⟩,⟨⟨⟨Z141,Z3451,Z141,Z141⟩,⟨Z989,Z4941,Z989,Z989⟩,⟨Z1604,(R (R Z5808 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u109 Z2360 109),Z7116,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3737,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1113 30),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1879,Z6156,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R (R Z7343 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z4248,Z455,Z455⟩,⟨Z1301,(R (R Z5304 u60 60) u124 124),Z1301,Z1301⟩,⟨Z2050,Z6496,Z2050,Z2050⟩,⟨(R u120 Z2816 120),(R Z7541 u31 31),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u45 Z634 45),Z4736,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1418,Z5607,Z1418,Z1418⟩,⟨(R u107 Z2229 107),Z6869,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3189,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z767,Z4790,Z767,Z767⟩,⟨(R Z1462 u124 124),(R (R Z5669 u60 60) u124 124),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2270 107),(R (R Z6927 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z181,Z3540,Z181,Z181⟩,⟨Z1009,(R (R Z5026 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5872 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2496 49),Z7234,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3814,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1155 23),(R (R (R Z5180 u60 60) u78 78) u124 124),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1955,(R (R Z6272 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u120 Z2673 120),(R (R Z7384 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z505,(R (R Z4459 u60 60) u124 124),Z505,Z505⟩,⟨Z1335,Z5375,Z1335,Z1335⟩,⟨Z2084,Z6717,Z2084,Z2084⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7683,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u128 (R u120 Z3298 120) 128),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z905,(R (R Z4856 u60 60) u124 124),Z905,Z905⟩,⟨(R Z1516 u94 94),Z5715,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2314 109),Z6975,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3614,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1039,(R Z5075 u78 78),Z1039,Z1039⟩,⟨Z1775,Z6036,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3878,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1218,Z5206,Z1218,Z1218⟩,⟨Z1985,Z6336,Z1985,Z1985⟩,⟨Z2742,Z7424,Z2742,Z2742⟩⟩,⟨⟨(R u107 Z551 107),Z4567,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1362,Z5411,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6773 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2965⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,(R (R Z4902 u60 60) u124 124),Z936,Z936⟩,⟨(R u30 Z1533 30),(R (R Z5771 u60 60) u124 124),(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2331 45),(R (R Z7061 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z276,Z3684,Z276,Z276⟩,⟨Z1098,(R Z5096 u78 78),Z1098,Z1098⟩,⟨Z1838,Z6092,Z1838,Z1838⟩,⟨(R u113 Z2553 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4146 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1276,Z5270,Z1276,Z1276⟩,⟨Z2020,Z6440,Z2020,Z2020⟩,⟨(R u120 Z2776 120),Z7483,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z611,(R (R Z4697 u60 60) u124 124),Z611,Z611⟩,⟨Z1399,Z5489,Z1399,Z1399⟩,⟨(R u43 Z2212 43),Z6806,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2999⟩⟩,⟨⟨⟨Z158,Z3462,Z158,Z158⟩,⟨Z993,Z4950,Z993,Z993⟩,⟨Z1611,Z5821,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7176 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3760,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1125,(R Z5143 u78 78),Z1125,Z1125⟩,⟨Z1887,Z6184,Z1887,Z1887⟩,⟨(R u113 Z2613 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z466,Z4278,Z466,Z466⟩,⟨Z1306,Z5312,Z1306,Z1306⟩,⟨Z2056,Z6552,Z2056,Z2056⟩,⟨Z2827,(R Z7570 u31 31),Z2827,Z2827⟩⟩,⟨⟨(R u109 Z663 109),(R Z4752 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1425,(R (R Z5629 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u107 Z2234 107),(R Z6893 u31 31),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3211,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z775 u80 80),Z4808,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1466,Z5687,Z1466,Z1466⟩,⟨(R u107 Z2277 107),Z6934,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z187,Z3557,Z187,Z187⟩,⟨Z1021,(R (R Z5039 u60 60) u124 124),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5972,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2508 113),Z7255,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z353,Z3842,Z353,Z353⟩,⟨(R u23 Z1167 23),(R Z5186 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1964,(R (R Z6284 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u49 Z2693 49),Z7399,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4473,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,Z5380,Z1342,Z1342⟩,⟨Z2088,(R (R Z6732 u16 16) u80 80),Z2088,Z2088⟩,⟨(R u49 Z2898 49),(R Z7744 u31 31),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u128 (R u120 Z3305 120) 128),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,(R (R Z4865 u60 60) u124 124),Z920,Z920⟩,⟨(R u30 Z1521 30),(R (R Z5735 u60 60) u124 124),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2319 109),Z6980,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1067,(R Z5079 u78 78),Z1067,Z1067⟩,⟨Z1781,Z6044,Z1781,Z1781⟩,⟨(R u49 Z2525 49),(R (R Z7310 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨(R u120 Z1240 120),Z5215,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1989,Z6356,Z1989,Z1989⟩,⟨Z2759,Z7429,Z2759,Z2759⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4579 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1384,(R (R Z5440 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2176,Z6781,Z2176,Z2176⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3399,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z971,(R Z4912 u78 78),Z971,Z971⟩,⟨(R u30 Z1537 30),(R (R Z5780 u60 60) u124 124),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2335 45),Z7070,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z286,Z3708,Z286,Z286⟩,⟨(R u30 Z1103 30),(R Z5115 u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1853,Z6116,Z1853,Z1853⟩,⟨(R u113 Z2557 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4177 u60 60) u78 78) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1283,(R (R Z5282 u60 60) u124 124),Z1283,Z1283⟩,⟨Z2038,(R Z6464 u31 31),Z2038,Z2038⟩,⟨Z2780,(R Z7504 u31 31),Z2780,Z2780⟩⟩,⟨⟨Z615,(R (R Z4721 u60 60) u124 124),Z615,Z615⟩,⟨Z1409,(R (R Z5506 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u43 Z2221 43),Z6822,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨Z164,Z3467,Z164,Z164⟩,⟨Z997,Z4989,Z997,Z997⟩,⟨(R Z1620 u87 87),(R (R Z5836 u60 60) u124 124),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7184 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u23 Z317 23),Z3764,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1133,(R Z5151 u78 78),Z1133,Z1133⟩,⟨(R u45 Z1892 45),(R (R Z6234 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R (R Z7357 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z474,(R (R Z4303 u60 60) u124 124),Z474,Z474⟩,⟨Z1311,(R (R Z5349 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2064,(R Z6608 u31 31),Z2064,Z2064⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7576,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u30 Z677 30),(R Z4758 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1437 u60 60),Z5641,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2238 107),Z6905,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3143 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3153,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z746 u16 16),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1445,(R (R Z5650 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u43 Z2243 43),(R (R Z6918 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z173,Z3495,Z173,Z173⟩,⟨Z1002,(R (R Z4999 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u30 Z1636 30),(R (R Z5851 u60 60) u124 124),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R Z2456 u64 64),Z7203,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z331,Z3773,Z331,Z331⟩,⟨(R Z1145 u94 94),(R Z5163 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1925 109),(R (R Z6246 u16 16) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z7371 u16 16) u31 31) u80 80),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z483,(R (R Z4358 u60 60) u124 124),Z483,Z483⟩,⟨(R u30 Z1318 30),Z5366,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2077,Z6648,Z2077,Z2077⟩,⟨(R u128 (R u120 Z2875 120) 128),Z7647,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 Z3241 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4835 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1506,(R (R Z5699 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u45 Z2307 45),Z6959,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z192,Z3578,Z192,Z192⟩,⟨Z1027,(R (R Z5055 u60 60) u124 124),Z1027,Z1027⟩,⟨Z1755,Z5992,Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z360,Z3861,Z360,Z360⟩,⟨Z1201,Z5196,Z1201,Z1201⟩,⟨Z1975,Z6304,Z1975,Z1975⟩,⟨(R u113 Z2718 113),Z7408,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z528 43),Z4514,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1353,(R (R Z5387 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2093,Z6744,Z2093,Z2093⟩,⟨(R u113 Z2930 113),(R Z7805 u31 31),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z926,(R (R Z4880 u60 60) u124 124),Z926,Z926⟩,⟨(R u30 Z1526 30),(R (R Z5750 u60 60) u124 124),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2324 109),Z7041,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z247,Z3639,Z247,Z247⟩,⟨(R Z1090 u87 87),(R Z5086 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1818 107),Z6064,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z391,(R (R Z4040 u60 60) u124 124),Z391,Z391⟩,⟨(R u120 Z1245 120),Z5242,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1994,Z6392,Z1994,Z1994⟩,⟨Z2769,Z7448,Z2769,Z2769⟩⟩,⟨⟨(R Z587 u16 16),Z4624,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1389,Z5473,Z1389,Z1389⟩,⟨Z2197,Z6793,Z2197,Z2197⟩,Z2992⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z985 u87 87),Z4924,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1599,(R (R Z5804 u60 60) u124 124),Z1599,Z1599⟩,⟨(R u109 Z2356 109),Z7111,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z296,Z3722,Z296,Z296⟩,⟨(R u30 Z1110 30),(R Z5126 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1867,(R Z6140 u31 31),Z1867,Z1867⟩,⟨(R u49 Z2579 49),(R (R Z7338 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4242 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1292,Z5296,Z1292,Z1292⟩,⟨Z2047,Z6484,Z2047,Z2047⟩,⟨(R u23 Z2805 23),Z7516,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4726 u60 60) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1414,Z5599,Z1414,Z1414⟩,⟨(R u107 Z2226 107),Z6843,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3179 u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,Z4774,Z761,Z761⟩,⟨Z1453,(R (R Z5660 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u43 Z2249 43),(R (R (R Z6924 u16 16) u31 31) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z178,Z3517,Z178,Z178⟩,⟨Z1006,Z5012,Z1006,Z1006⟩,⟨(R u128 Z1660 128),(R (R Z5861 u60 60) u124 124),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7225,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z344,Z3800,Z344,Z344⟩,⟨(R u23 Z1151 23),(R Z5173 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1943,(R (R (R Z6264 u16 16) u31 31) u80 80),Z1943,Z1943⟩,⟨Z2664,(R (R (R Z7375 u16 16) u31 31) u80 80),Z2664,Z2664⟩⟩,⟨⟨Z499,Z4450,Z499,Z499⟩,⟨(R u30 Z1324 30),Z5371,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u120 Z2081 120),Z6696,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u128 (R u120 Z2881 120) 128),(R Z7663 u31 31),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u128 (R u120 Z3292 120) 128),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4847,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1513 u94 94),Z5707,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2311 45),Z6969,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3602,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1036,(R Z5060 u78 78),Z1036,Z1036⟩,⟨Z1771,Z6016,Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z369,Z3874,Z369,Z369⟩,⟨(R u23 Z1206 23),Z5201,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1982,Z6324,Z1982,Z1982⟩,⟨(R u113 Z2726 113),Z7418,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4544 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1358 u94 94),Z5406,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6767 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2946⟩⟩,⟨⟨⟨Z87,Z3351,Z87,Z87⟩,⟨Z932,(R (R Z4891 u60 60) u124 124),Z932,Z932⟩,⟨(R u30 Z1530 30),Z5755,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2328 109),(R (R Z7056 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z262,Z3675,Z262,Z262⟩,⟨Z1095,(R Z5093 u78 78),Z1095,Z1095⟩,⟨(R u107 Z1830 107),Z6080,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2550 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4122 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1254,Z5256,Z1254,Z1254⟩,⟨Z2015,(R Z6420 u31 31),Z2015,Z2015⟩,⟨(R u120 Z2773 120),(R Z7465 u31 31),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z599,(R (R Z4664 u60 60) u124 124),Z599,Z599⟩,⟨Z1393,Z5481,Z1393,Z1393⟩,⟨Z2204,Z6800,Z2204,Z2204⟩,(R Z2996 u124 124)⟩⟩,⟨⟨⟨Z149,Z3452,Z149,Z149⟩,⟨Z990,Z4942,Z990,Z990⟩,⟨Z1605,(R (R Z5814 u60 60) u124 124),Z1605,Z1605⟩,⟨(R u109 Z2361 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R u30 Z1115 30),(R Z5136 u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1884,Z6160,Z1884,Z1884⟩,⟨(R u113 Z2604 113),(R (R (R Z7345 u16 16) u31 31) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨Z1302,Z5305,Z1302,Z1302⟩,⟨Z2051,Z6516,Z2051,Z2051⟩,⟨(R u120 Z2818 120),Z7552,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u109 Z657 109),Z4741,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1419,(R (R Z5614 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u107 Z2230 107),Z6875,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3195 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z4791,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1463 u124 124),Z5674,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u107 Z2272 107),(R (R Z6928 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z184,Z3546,Z184,Z184⟩,⟨Z1016,Z5027,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5956,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2505 49),Z7236,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3817,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1158 23),(R Z5181 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1956,(R (R Z6276 u16 16) u80 80),Z1956,Z1956⟩,⟨(R Z2678 u124 124),(R (R Z7385 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4460 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1336,Z5376,Z1336,Z1336⟩,⟨(R u120 Z2085 120),Z6718,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u128 (R u120 Z2886 120) 128),Z7693,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u128 (R u120 Z3299 120) 128),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z906,Z4859,Z906,Z906⟩,⟨(R Z1517 u94 94),(R (R Z5722 u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2315 109),Z6976,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1040,(R Z5076 u78 78),Z1040,Z1040⟩,⟨Z1778,(R (R Z6038 u16 16) u80 80),Z1778,Z1778⟩,⟨Z2522,(R (R Z7307 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z377 u16 16),Z3880,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1227 u56 56),Z5207,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1986,Z6340,Z1986,Z1986⟩,⟨Z2751,(R Z7426 u31 31),Z2751,Z2751⟩⟩,⟨⟨(R u107 Z554 107),Z4570,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1381 u31 31),(R (R Z5415 u60 60) u124 124),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6774 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2968 u60 60)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3363,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z941 23),Z4903,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u30 Z1534 30),Z5772,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u45 Z2332 45),(R (R Z7062 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z277,Z3688,Z277,Z277⟩,⟨Z1099,(R Z5097 u78 78),Z1099,Z1099⟩,⟨Z1841,Z6096,Z1841,Z1841⟩,⟨(R u113 Z2554 113),(R (R Z7327 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4166 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1278,(R (R Z5274 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2021,Z6444,Z2021,Z2021⟩,⟨Z2777,Z7489,Z2777,Z2777⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4698 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1404,(R (R Z5491 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u43 Z2213 43),Z6813,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨Z159,Z3463,Z159,Z159⟩,⟨Z994,(R (R Z4963 u60 60) u124 124),Z994,Z994⟩,⟨Z1614,(R (R Z5825 u60 60) u124 124),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7177 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z309,Z3761,Z309,Z309⟩,⟨Z1127,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1127,Z1127⟩,⟨Z1888,Z6186,Z1888,Z1888⟩,⟨(R u113 Z2614 113),(R (R (R Z7354 u16 16) u31 31) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z470,Z4294,Z470,Z470⟩,⟨Z1307,(R (R Z5324 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2058,Z6556,Z2058,Z2058⟩,⟨Z2830,Z7571,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z664 109),(R Z4753 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1427,Z5631,Z1427,Z1427⟩,⟨(R u107 Z2235 107),Z6895,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3234 u31 31) u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z776,(R (R Z4810 u60 60) u124 124),Z776,Z776⟩,⟨(R u30 Z1471 30),(R (R Z5690 u60 60) u124 124),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R Z2294 u124 124),Z6942,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z188,Z3560,Z188,Z188⟩,⟨Z1022,Z5040,Z1022,Z1022⟩,⟨Z1731,Z5976,Z1731,Z1731⟩,⟨(R u113 Z2509 113),(R Z7266 u31 31),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z354,Z3843,Z354,Z354⟩,⟨(R (R u23 Z1169 23) u31 31),(R (R (R Z5190 u60 60) u78 78) u124 124),(R (R u23 Z1169 23) u31 31),(R (R u23 Z1169 23) u31 31)⟩,⟨Z1965,(R (R Z6286 u16 16) u80 80),Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z7401,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4501 u60 60) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1343,Z5381,Z1343,Z1343⟩,⟨(R u120 Z2089 120),Z6733,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u49 Z2902 49),(R Z7746 u31 31),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u128 Z3306 128),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,Z4866,Z921,Z921⟩,⟨(R u30 Z1522 30),Z5736,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2320 109),Z6982,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3619,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1076,(R Z5080 u78 78),Z1076,Z1076⟩,⟨Z1782,Z6048,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R (R (R Z7312 u16 16) u31 31) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z382,Z3884,Z382,Z382⟩,⟨Z1241,Z5217,Z1241,Z1241⟩,⟨Z1990,Z6364,Z1990,Z1990⟩,⟨(R u120 Z2762 120),Z7430,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z559,(R (R Z4580 u60 60) u124 124),Z559,Z559⟩,⟨(R Z1385 u31 31),Z5442,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2177,Z6783,Z2177,Z2177⟩,Z2982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,(R Z4916 u78 78),Z972,Z972⟩,⟨(R u30 Z1538 30),(R (R Z5786 u60 60) u124 124),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2336 45),Z7083,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z289,Z3710,Z289,Z289⟩,⟨(R u30 Z1104 30),(R Z5116 u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1856,Z6120,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1284,(R (R Z5289 u60 60) u124 124),Z1284,Z1284⟩,⟨Z2041,Z6466,Z2041,Z2041⟩,⟨Z2785,Z7505,Z2785,Z2785⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4722 u60 60) u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1410,(R (R Z5507 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u43 Z2222 43),Z6823,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨Z165,Z3488,Z165,Z165⟩,⟨Z998,Z4993,Z998,Z998⟩,⟨(R Z1622 u87 87),Z5837,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7186 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u23 Z319 23),Z3765,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨Z1137,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1137,Z1137⟩,⟨(R u45 Z1898 45),(R (R Z6236 u16 16) u80 80),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,(R (R Z7358 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z475,(R (R Z4304 u60 60) u124 124),Z475,Z475⟩,⟨(R u30 Z1312 30),Z5353,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2067,(R Z6612 u31 31),Z2067,Z2067⟩,⟨(R u120 Z2869 120),Z7578,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u30 Z679 30),(R Z4759 u78 78),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1440,Z5642,Z1440,Z1440⟩,⟨(R u107 Z2239 107),Z6906,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3158,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4768,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1447,(R (R Z5651 u60 60) u124 124),Z1447,Z1447⟩,⟨(R u43 Z2244 43),(R (R Z6919 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z175,Z3496,Z175,Z175⟩,⟨Z1003,Z5000,Z1003,Z1003⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),Z5852,(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,⟨(R Z2457 u16 16),Z7215,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z333,Z3793,Z333,Z333⟩,⟨(R Z1146 u94 94),(R Z5166 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1930 109),(R (R Z6248 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R Z7372 u16 16) u31 31) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z488,(R (R Z4359 u60 60) u124 124),Z488,Z488⟩,⟨(R u30 Z1319 30),Z5367,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u120 Z2078 120),Z6676,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7648,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨Z35,(R u128 Z3244 128),Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4836,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1507,Z5700,Z1507,Z1507⟩,⟨(R u45 Z2308 45),Z6961,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z193,Z3579,Z193,Z193⟩,⟨Z1028,Z5056,Z1028,Z1028⟩,⟨Z1768,(R Z6000 u31 31),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z363,Z3866,Z363,Z363⟩,⟨(R u23 Z1202 23),Z5197,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1976,Z6308,Z1976,Z1976⟩,⟨(R u113 Z2719 113),Z7411,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4541 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1354 u94 94),(R (R Z5394 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u120 Z2094 120),(R (R Z6748 u16 16) u80 80),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2934 113),(R Z7806 u31 31),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z927,Z4881,Z927,Z927⟩,⟨(R u30 Z1527 30),(R (R Z5751 u60 60) u124 124),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2325 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z249,Z3641,Z249,Z249⟩,⟨(R Z1091 u87 87),(R Z5087 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1819 107),(R Z6070 u31 31),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2531 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z392,Z4074,Z392,Z392⟩,⟨(R u120 Z1246 120),(R (R Z5244 u60 60) u124 124),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1995,Z6396,Z1995,Z1995⟩,⟨Z2770,Z7451,Z2770,Z2770⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4638 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1390,Z5474,Z1390,Z1390⟩,⟨Z2201,Z6794,Z2201,Z2201⟩,(R Z2993 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3436,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z986,(R (R Z4934 u60 60) u124 124),Z986,Z986⟩,⟨Z1601,Z5805,Z1601,Z1601⟩,⟨(R u109 Z2357 109),Z7112,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3733,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1111,(R Z5130 u78 78),Z1111,Z1111⟩,⟨Z1877,Z6148,Z1877,Z1877⟩,⟨(R u49 Z2591 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4243 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1293,(R (R Z5300 u60 60) u124 124),Z1293,Z1293⟩,⟨Z2048,Z6486,Z2048,Z2048⟩,⟨(R u23 Z2807 23),(R Z7523 u31 31),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4727 u60 60) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1415,Z5603,Z1415,Z1415⟩,⟨(R u107 Z2227 107),(R Z6857 u31 31),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3185 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z762,(R (R Z4781 u60 60) u124 124),Z762,Z762⟩,⟨Z1456,Z5661,Z1456,Z1456⟩,⟨(R u43 Z2251 43),(R (R Z6925 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z179,Z3524,Z179,Z179⟩,⟨Z1007,(R (R Z5018 u60 60) u124 124),Z1007,Z1007⟩,⟨(R u128 Z1669 128),(R (R Z5866 u60 60) u124 124),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R Z2483 u80 80),Z7227,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z347 u87 87),Z3810,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1152 23),(R (R (R Z5175 u60 60) u78 78) u124 124),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1947,(R (R Z6266 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u120 Z2666 120),(R (R Z7377 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z500,(R (R Z4457 u60 60) u124 124),Z500,Z500⟩,⟨(R u30 Z1325 30),Z5372,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2082,Z6713,Z2082,Z2082⟩,⟨(R u120 Z2882 120),(R Z7664 u31 31),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u128 Z3293 128),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z4849,Z883,Z883⟩,⟨(R Z1514 u94 94),Z5712,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2312 45),Z6972,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z218,Z3604,Z218,Z218⟩,⟨Z1037,(R Z5066 u78 78),Z1037,Z1037⟩,⟨Z1772,Z6020,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z372,Z3875,Z372,Z372⟩,⟨(R u23 Z1207 23),Z5203,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z1983,Z6328,Z1983,Z1983⟩,⟨Z2731,Z7419,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z547 107),Z4546,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1359 u94 94),(R (R Z5409 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6768 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2952⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z933,(R (R Z4895 u60 60) u124 124),Z933,Z933⟩,⟨(R u30 Z1531 30),(R (R Z5758 u60 60) u124 124),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨Z2329,(R (R Z7058 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z263,Z3680,Z263,Z263⟩,⟨Z1096,(R Z5094 u78 78),Z1096,Z1096⟩,⟨Z1833,Z6084,Z1833,Z1833⟩,⟨(R u113 Z2551 113),(R (R (R Z7324 u16 16) u31 31) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4126 u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1255,Z5263,Z1255,Z1255⟩,⟨Z2017,Z6424,Z2017,Z2017⟩,⟨(R u120 Z2774 120),Z7474,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z605,(R (R Z4682 u60 60) u124 124),Z605,Z605⟩,⟨Z1397,Z5483,Z1397,Z1397⟩,⟨Z2205,Z6801,Z2205,Z2205⟩,Z2997⟩⟩,⟨⟨⟨Z150,Z3458,Z150,Z150⟩,⟨Z991,Z4944,Z991,Z991⟩,⟨Z1608,(R (R Z5815 u60 60) u124 124),Z1608,Z1608⟩,⟨(R u109 Z2363 109),(R (R Z7174 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u23 Z303 23),Z3758,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1122,(R Z5139 u78 78),Z1122,Z1122⟩,⟨Z1885,(R (R Z6170 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u113 Z2605 113),(R (R Z7348 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z460,Z4274,Z460,Z460⟩,⟨Z1304,(R (R Z5310 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2053,Z6524,Z2053,Z2053⟩,⟨(R u120 Z2819 120),Z7558,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4748 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1421,(R (R Z5622 u60 60) u124 124),Z1421,Z1421⟩,⟨(R u107 Z2232 107),(R (R Z6885 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3196 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4792,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5677 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2273 107),(R (R Z6930 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z185,Z3547,Z185,Z185⟩,⟨Z1018,(R (R Z5033 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5960,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2506 113),Z7238,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3823,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1161 23),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1959,(R (R Z6278 u16 16) u80 80),Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R (R Z7388 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4462,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1337,Z5377,Z1337,Z1337⟩,⟨Z2086,Z6719,Z2086,Z2086⟩,⟨(R u120 Z2889 120),Z7695,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u128 Z3300 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z4860,Z907,Z907⟩,⟨Z1518,(R (R Z5729 u60 60) u124 124),Z1518,Z1518⟩,⟨(R u109 Z2316 109),Z6977,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3616,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1041,(R Z5077 u78 78),Z1041,Z1041⟩,⟨Z1779,(R (R Z6040 u16 16) u80 80),Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R (R Z7308 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3881,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1238,Z5209,Z1238,Z1238⟩,⟨Z1987,Z6344,Z1987,Z1987⟩,⟨(R Z2756 u56 56),Z7427,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4577 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1382 u31 31),(R (R Z5416 u60 60) u124 124),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2155,(R (R Z6775 u16 16) u80 80),Z2155,Z2155⟩,(R Z2972 u60 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z960,(R Z4905 u78 78),Z960,Z960⟩,⟨(R u30 Z1535 30),(R (R Z5776 u60 60) u124 124),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2333 45),(R (R Z7064 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z283,Z3690,Z283,Z283⟩,⟨(R u30 Z1100 30),(R (R (R Z5099 u60 60) u78 78) u124 124),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1849,(R (R Z6108 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4168 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1279,Z5278,Z1279,Z1279⟩,⟨Z2022,Z6456,Z2022,Z2022⟩,⟨Z2778,Z7496,Z2778,Z2778⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4699 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1407,(R (R Z5496 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u43 Z2214 43),Z6819,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3016 43)⟩⟩,⟨⟨⟨Z160,Z3464,Z160,Z160⟩,⟨Z995,Z4981,Z995,Z995⟩,⟨Z1617,(R (R Z5829 u60 60) u124 124),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7178 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u23 Z310 23),Z3762,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1128,(R Z5148 u78 78),Z1128,Z1128⟩,⟨Z1889,Z6188,Z1889,Z1889⟩,⟨(R u113 Z2616 113),(R (R Z7355 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z471,(R (R Z4301 u60 60) u124 124),Z471,Z471⟩,⟨(R u30 Z1308 30),Z5345,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2060,Z6560,Z2060,Z2060⟩,⟨(R Z2839 u87 87),Z7572,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4755 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1430,(R (R Z5635 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u107 Z2236 107),(R (R Z6901 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3235 u31 31) u64 64),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4811,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1503,(R (R Z5695 u60 60) u124 124),Z1503,Z1503⟩,⟨(R u45 Z2299 45),Z6947,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z189,Z3572,Z189,Z189⟩,⟨Z1024,(R (R Z5044 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1742,Z5980,Z1742,Z1742⟩,⟨(R u113 Z2510 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z356,Z3847,Z356,Z356⟩,⟨(R (R u23 Z1170 23) u31 31),(R (R (R Z5191 u60 60) u78 78) u124 124),(R (R u23 Z1170 23) u31 31),(R (R u23 Z1170 23) u31 31)⟩,⟨Z1967,Z6296,Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R Z7403 u31 31),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z512,(R (R Z4502 u60 60) u124 124),Z512,Z512⟩,⟨Z1347,Z5382,Z1347,Z1347⟩,⟨Z2090,Z6734,Z2090,Z2090⟩,⟨(R u113 Z2921 113),Z7748,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u128 (R u120 Z3310 120) 128),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z4867,Z922,Z922⟩,⟨(R u30 Z1523 30),(R (R Z5740 u60 60) u124 124),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u109 Z2321 109),Z6997,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3620,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1077,(R Z5082 u78 78),Z1077,Z1077⟩,⟨Z1784,Z6052,Z1784,Z1784⟩,⟨(R u49 Z2527 49),(R (R Z7313 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z383,Z3885,Z383,Z383⟩,⟨(R u120 Z1242 120),(R (R Z5219 u60 60) u124 124),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1991,(R Z6372 u31 31),Z1991,Z1991⟩,⟨(R u120 Z2763 120),Z7431,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z565,Z4592,Z565,Z565⟩,⟨(R Z1386 u31 31),(R (R Z5451 u60 60) u124 124),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨Z2178,(R Z6785 u31 31),Z2178,Z2178⟩,Z2989⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z982,(R (R (R Z4918 u60 60) u78 78) u124 124),Z982,Z982⟩,⟨(R u30 Z1539 30),(R (R Z5787 u60 60) u124 124),(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u45 Z2337 45),Z7100,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z292,Z3715,Z292,Z292⟩,⟨Z1105,(R Z5117 u78 78),Z1105,Z1105⟩,⟨Z1858,Z6124,Z1858,Z1858⟩,⟨Z2574,(R (R (R Z7335 u16 16) u31 31) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1286,Z5290,Z1286,Z1286⟩,⟨Z2043,Z6472,Z2043,Z2043⟩,⟨Z2787,Z7506,Z2787,Z2787⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4723 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1411,Z5593,Z1411,Z1411⟩,⟨(R u43 Z2223 43),Z6824,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨Z166,Z3489,Z166,Z166⟩,⟨Z999,Z4994,Z999,Z999⟩,⟨(R Z1623 u87 87),(R (R Z5840 u60 60) u124 124),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7191,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3767,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1140,(R Z5157 u78 78),Z1140,Z1140⟩,⟨(R u45 Z1899 45),(R (R Z6240 u16 16) u80 80),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7359 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z477,Z4318,Z477,Z477⟩,⟨(R u30 Z1313 30),Z5358,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2070 u56 56),(R Z6616 u31 31),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R u120 Z2870 120),Z7586,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4760 u78 78),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1441,(R (R Z5644 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u107 Z2240 107),Z6907,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3147 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33454 ok33454)
