import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s31725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 8560262142083443769540) (lf 139649520484396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 1044923083876270092) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122371432583) (lf 3391835) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550774955) (lf 86871619387416) (lf 12550774955) (lf 12550774955)) (node (lf 114912858284177) (lf 131955220676686) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114734831) (lf 747687708834709540) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671497359) (lf 878300893584719896) (lf 10671497359) (lf 10671497359)) (node (lf 31339638579221) (lf 918821190502694940) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777877) (lf 87970057707528) (lf 1777877) (lf 1777877)) (node (lf 17114783975) (lf 9003074047650059616292) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 1135014320024813612) (lf 1253401) (lf 1253401)) (node (lf 140200551866527) (lf 94568603549726) (lf 140200551866527) (lf 140200551866527)) (node (lf 8302034753247350751392) (lf 1098994319501459506) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1974497))) (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 837748699420655632) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772246155) (lf 138550545711156) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 8707691942095406694412) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3342691) (lf 1138699) (lf 1138699)) (node (lf 11611234469) (lf 8855247886883911794712) (lf 11611234469) (lf 11611234469)) (node (lf 680003) (lf 954865381221597242) (lf 680003) (lf 680003)) (node (lf 16175194345) (lf 1062940782262845478) (lf 16175194345) (lf 16175194345))) (node (node (lf 149534722326536) (lf 1134996726496591896) (lf 149534722326536) (lf 149534722326536)) (node (lf 16443187381) (lf 1144008871808172060) (lf 16443187381) (lf 16443187381)) (node (lf 1810635) (lf 1098994316951322636) (lf 1810635) (lf 1810635)) (node (lf 8389615731) (lf 8707908139066776682552) (lf 8389615731) (lf 8389615731))) (node (node (lf 972878685320454294) (lf 13087752250) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 46734412161093) (lf 9371783745845017919518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 936825697433911304) (lf 1892515) (lf 1892515)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174565) (lf 9664200720) (lf 31338833174565) (lf 31338833174565)) (node (lf 121509793800333) (lf 9372026952319524274228) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 7010528438015769264142) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 1368207) (lf 8264979098121896673304) (lf 1368207) (lf 1368207)) (node (lf 729159) (lf 1008918473160097856) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 1044932980823097394) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 116561319460892) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115755) (lf 102258876825628) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 122608298491966) (lf 8389402717) (lf 8389402717)) (lf 1711436586065756268)) (node (node (lf 12550627467) (lf 16107462768) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 774711499179786280) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1071944681372106760) (lf 6778560549) (lf 6778560549)) (lf 3178773))) (node (node (node (lf 13356032135) (lf 3490125) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402121) (lf 1143993478645547024) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300615) (lf 16107044928) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127590605) (lf 801730896981164052) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918813498284261508) (lf 3539325) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174620817) (lf 7822347312344609701912) (lf 16174620817) (lf 16174620817)) (node (lf 1728711) (lf 1144052852273938496) (lf 1728711) (lf 1728711)) (node (lf 16443662517) (lf 1062977066146562152) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801122309) (lf 954870333990141982) (lf 46732801122309) (lf 46732801122309)) (node (lf 16980074669) (lf 927853678659469340) (lf 16980074669) (lf 16980074669)) (node (lf 778319) (lf 1099000915631702052) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 8191210140627843104918) (lf 1135014320964337722) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 7822320299542938452008) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463)) (lf 3359007)))) (node (node (node (node (lf 90119) (lf 3260715) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 1144030866671910996) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443769480) (lf 8855392013067104190508) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 6789140486433576091660) (lf 15638257865) (lf 15638257865))) (node (node (lf 110510650499205) (lf 3375457) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 6641584554839210524696) (lf 1417261) (lf 1417261)) (node (lf 132505178579145) (lf 131955623329876) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040911055) (lf 855774099891798052) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124955787) (lf 13087473688) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 1134993975837704220) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272217) (lf 116012436488200) (lf 15101272217) (lf 15101272217)) (node (lf 2023657) (lf 8560118005998136262698) (lf 2023657) (lf 2023657))) (node (node (lf 10330428896601853558792) (lf 13087703092) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 175926223028280) (lf 109961766567966) (lf 175926223028280) (lf 175926223028280)) (node (lf 827459) (lf 1044951124375568440) (lf 827459) (lf 827459)) (lf 3195139))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 1143993478645252112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928551710733) (lf 918833285130879028) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255299691) (lf 1071971069919608844) (lf 8255299691) (lf 8255299691))) (node (node (lf 1812062219) (lf 3342697) (lf 1812062219) (lf 1812062219)) (node (lf 15906218149) (lf 109961363914776) (lf 15906218149) (lf 15906218149)) (node (lf 1728659) (lf 1144016568389730362) (lf 1728659) (lf 1728659)) (node (lf 16175177961) (lf 828755800662409258) (lf 16175177961) (lf 16175177961))) (node (node (lf 114908697059465) (lf 107213926793244) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737953542185) (lf 1135006070465789980) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 116009885581332) (lf 2056415) (lf 2056415)) (lf 17114833147)) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 954849988058808350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 87970057191432) (lf 1990851) (lf 1990851)) (lf 3178765))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999399) (lf 116557896908816) (lf 57728185999399) (lf 57728185999399)) (node (lf 8117504253868195217548) (lf 112162668904506) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722662989) (lf 91270202834964) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 15944059559941) (lf 3342709) (lf 15944059559941) (lf 15944059559941)) (node (lf 1958031) (lf 954846689523925016) (lf 1958031) (lf 1958031)) (node (lf 974931) (lf 954876376337989696) (lf 974931) (lf 974931)) (node (lf 68727329415253) (lf 882806692772347960) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 945853788618670227) (lf 138546787147804) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124557991190806554) (lf 1135009369000722460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241820701) (lf 14966980768) (lf 6241820701) (lf 6241820701)) (lf 2072827)) (node (node (lf 1279072873654468628) (lf 16912769148) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 6912860231) (lf 7822230227550390878248) (lf 6912860231) (lf 6912860231)) (node (lf 15638241445) (lf 6789167505832317108232) (lf 15638241445) (lf 15638241445)) (lf 3375385))) (node (node (node (lf 13745036271621) (lf 3457359) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168319113) (lf 9372080975723843518480) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405532684431) (lf 116561655005256) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167084) (lf 1098968476816801812) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11289920815357093109794) (lf 9371900836136794882072) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 2023623) (lf 9298167931624653324364) (lf 2023623) (lf 2023623)) (node (lf 16443547829) (lf 6272640672762163413028) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 1080971123556745246) (lf 1237015) (lf 1237015)) (node (lf 16912957620) (lf 1135019264605519900) (lf 16912957620) (lf 16912957620)) (node (lf 1827023) (lf 950360687853895722) (lf 1827023) (lf 1827023)) (lf 17114816751)) (node (node (lf 88521357598865) (lf 112161125400640) (lf 88521357598865) (lf 88521357598865)) (node (lf 12101532535098123534344) (lf 98967589650476) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040911047) (lf 738667307118788620) (lf 16040911047) (lf 16040911047)) (lf 3522847)))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 1144052854756982908) (lf 55528357437477) (lf 55528357437477)) (node (lf 7181295691) (lf 102266661453876) (lf 7181295691) (lf 7181295691)) (node (lf 15638241481) (lf 6789167508031340363788) (lf 15638241481) (lf 15638241481))) (node (node (lf 110511187435657) (lf 3490145) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403915789) (lf 94568200896536) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178579089) (lf 138553498501216) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946281) (lf 1062939682751217700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892837519) (lf 83567178965016) (lf 13892837519) (lf 13892837519)) (node (lf 64324987297813) (lf 918826688060915740) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 1004392886252634124) (lf 761931) (lf 761931)) (node (lf 16443580633) (lf 8707691962986127622194) (lf 16443580633) (lf 16443580633))) (node (node (lf 10330573028832560971784) (lf 1008913530995081268) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 21475369016) (lf 123155906297886) (lf 21475369016) (lf 21475369016)) (node (lf 876611) (lf 1062965523690389572) (lf 876611) (lf 876611)) (lf 3260675))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 756683906530738192) (lf 1368103) (lf 1368103)) (node (lf 12249124504285601153036) (lf 1144013269854847028) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040960235) (lf 747685508603494414) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3342701) (lf 10403029131) (lf 10403029131)) (node (lf 15906218149) (lf 123155503644696) (lf 15906218149) (lf 15906218149)) (node (lf 102762089264516544363790356) (lf 9372026955618059157562) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974505) (lf 1044928582776586282) (lf 1974505) (lf 1974505))) (node (node (lf 9731940489) (lf 548892) (lf 9731940489) (lf 9731940489)) (node (lf 1405158271937314840) (lf 13422362652) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728667) (lf 129756532932628) (lf 1728667) (lf 1728667)) (lf 17114816755)) (node (node (lf 3959660571) (lf 14228414548) (lf 3959660571) (lf 3959660571)) (node (lf 112713432342661) (lf 1144001175226941470) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 747685508200841224) (lf 7852597349) (lf 7852597349)) (lf 3244303))) (node (node (node (lf 2617319431) (lf 3490121) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 139647641436176) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898083468) (lf 131953878499386) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 104464342564884) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417385) (lf 7527172385566955733016) (lf 1417385) (lf 1417385)) (node (lf 581655) (lf 1008922871206674496) (lf 581655) (lf 581655)) (node (lf 68727329300533) (lf 1098979474886524984) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 46732801122323) (lf 10603487262) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550824091) (lf 116553870213148) (lf 12550824091) (lf 12550824091)) (node (lf 15101305045) (lf 1004396186398179364) (lf 15101305045) (lf 15101305045)) (lf 2072813)) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 116559507521576) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 936849886690082824) (lf 16443547845) (lf 16443547845)) (lf 3490073))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749897) (lf 918817891967795224) (lf 15637749897) (lf 15637749897)) (node (lf 8781650092566125265038) (lf 139651399532616) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1098976173398310932) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 878285499884830736) (lf 43432789811215) (lf 43432789811215)) (node (lf 133603213615283) (lf 9298239960631389061144) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510288981) (lf 9298167936022699835476) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 6789203550022498926628) (lf 2023543) (lf 2023543))) (node (node (lf 2080563219) (lf 13087604776) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 1080980466318344220) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1062965521945559082) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 88521290481808) (lf 131952334995520) (lf 88521290481808) (lf 88521290481808)) (node (lf 128107132035271) (lf 11543248940) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129454243913) (lf 1098955282677137420) (lf 62129454243913) (lf 62129454243913)) (lf 3260709)))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 684626312492679184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15772262603) (lf 113261777895476) (lf 15772262603) (lf 15772262603)) (node (lf 16175145129) (lf 8707664920497642422284) (lf 16175145129) (lf 16175145129))) (node (node (lf 7379382255801213173892) (lf 3195235) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 7379508360984463310872) (lf 11611234469) (lf 11611234469)) (node (lf 8855446076609906966672) (lf 139654889193596) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 202317723713640) (lf 801732003874881574) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1224988445433233416) (lf 918841536568459288) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12148170917) (lf 1144006672784883740) (lf 12148170917) (lf 12148170917)) (node (lf 614427) (lf 950360685840629772) (lf 614427) (lf 614427)) (node (lf 1908921) (lf 9003074055346641010738) (lf 1908921) (lf 1908921))) (node (node (lf 119307817394313) (lf 1144021519816441908) (lf 119307817394313) (lf 119307817394313)) (node (lf 1614019) (lf 837756396404949022) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1099008065611399276) (lf 1990885) (lf 1990885)) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3506497) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 6862999522521609830416) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886871693) (lf 8855355988668131672116) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 882793497424855054) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 1564843) (lf 837753097870065688) (lf 1564843) (lf 1564843)) (node (lf 990910679573217476) (lf 1008916274136809536) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8255348851) (lf 828760198708920370) (lf 8255348851) (lf 8255348851))) (node (node (lf 114909770817673) (lf 109964249595932) (lf 114909770817673) (lf 114909770817673)) (node (lf 12416622745) (lf 15033171996) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956932425629850) (lf 116009886548010) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 16846250171)) (node (node (lf 10671579283) (lf 15033720928) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 9371954882630858309662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 882793497022201864) (lf 7315693637) (lf 7315693637)) (lf 3440913))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 12416524455) (lf 918813493921579024) (lf 12416524455) (lf 12416524455)) (node (lf 12322848423038629232654) (lf 13690830912) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 130307900154029) (lf 129753110380564) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (node (lf 1974441) (lf 7822338305145354944536) (lf 1974441) (lf 1974441)) (node (lf 1827033) (lf 1135030259721961536) (lf 1827033) (lf 1827033)) (node (lf 13724904574675183108148) (lf 1098986071956291652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 878304192522305566) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276715) (lf 139646432968732) (lf 105015911276715) (lf 105015911276715)) (node (lf 16980353237) (lf 116012436717604) (lf 16980353237) (lf 16980353237)) (lf 16980484317)) (node (node (lf 10551960982613777367054) (lf 102259078201402) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1646665) (lf 139649252048936) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1044949471886901256) (lf 7449944167) (lf 7449944167)) (lf 3440925))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736881380184383522) (lf 1143997876691763224) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 132505178595533) (lf 138552156323916) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 1062957271447273492) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593097067841052682) (lf 13087408144) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8929061900174174208146) (lf 10603446300) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288921) (lf 9298240000213807661152) (lf 6510288921) (lf 6510288921)) (node (lf 2023667) (lf 9002839860469435924516) (lf 2023667) (lf 2023667))) (node (node (lf 10268893319) (lf 13087637548) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705567) (lf 1144052852273938460) (lf 69823216705567) (lf 69823216705567)) (node (lf 193520556818520) (lf 1099000916034355242) (lf 193520556818520) (lf 193520556818520)) (lf 2089185)) (node (node (lf 1008894837821472912) (lf 139648916504640) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128106595131529) (lf 116559775957036) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129453998121) (lf 801728703997820940) (lf 62129453998121) (lf 62129453998121)) (lf 3211559))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 90117) (lf 90117)) (node (lf 417827) (lf 1144026468625399884) (lf 417827) (lf 417827)) (node (lf 7969930299079227113608) (lf 7822320301741961707564) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960348811304) (lf 1062937482385784844) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 92919001325703) (lf 3490139) (lf 92919001325703) (lf 92919001325703)) (node (lf 12550758539) (lf 711652308303462424) (lf 12550758539) (lf 12550758539)) (node (lf 123709085573265) (lf 138552290541646) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194319) (lf 765702107344224292) (lf 16175194319) (lf 16175194319))) (node (node (lf 113810124972175) (lf 10200834072) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325255864371) (lf 927828389891653660) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564368537) (lf 87970057805832) (lf 14564368537) (lf 14564368537)) (node (lf 2023669) (lf 6789167522324991524902) (lf 2023669) (lf 2023669))) (node (node (lf 31337759301653) (lf 12080021539) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325151) (lf 98966650126366) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1099000916571226162) (lf 843877) (lf 843877)) (lf 139654890127584))) (node (node (node (lf 1597579) (lf 3359035) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 79169132396560) (lf 125906229502117) (lf 125906229502117)) (node (lf 8634004080183119200394) (lf 139650057355316) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 8781478918390379118604) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3178857) (lf 1006739467) (lf 1006739467)) (node (lf 95119232770189) (lf 9297969744653746339864) (lf 95119232770189) (lf 95119232770189)) (node (lf 1745107) (lf 1008908577555349562) (lf 1745107) (lf 1745107)) (node (lf 16175194345) (lf 1071947981517602854) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956877) (lf 1135014318682636312) (lf 9731956877) (lf 9731956877)) (node (lf 16443154597) (lf 12080021532) (lf 16443154597) (lf 16443154597)) (node (lf 2056413) (lf 950352989393338382) (lf 2056413) (lf 2056413)) (node (lf 8389615723) (lf 9003074058645175894072) (lf 8389615723) (lf 8389615723))) (node (node (lf 972878684850667656) (lf 524323) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 55530505183301) (lf 900806791725056030) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990891) (lf 8707493781512778776584) (lf 1990891) (lf 1990891)) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 109960827043856) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 9372080995515052818484) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 1062963870799069198) (lf 1941613) (lf 1941613))) (node (node (lf 15944059559947) (lf 3195253) (lf 15944059559947) (lf 15944059559947)) (node (lf 1958055) (lf 9297996766251510611992) (lf 1958055) (lf 1958055)) (node (lf 974937) (lf 1080976068271767616) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 1062947379332612146) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 123158389325852) (lf 3422724115) (lf 3422724115)) (node (lf 11585104751532957909018) (lf 900822184887795740) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321693) (lf 116011631378500) (lf 6510321693) (lf 6510321693)) (lf 1711436586065756252)) (node (node (lf 837756402512576650) (lf 16107044931) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 9371720700947792756776) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1098966279136378888) (lf 15906709733) (lf 15906709733)) (lf 3227925))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 12416524453) (lf 7822320286348798918672) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967755) (lf 16912449600) (lf 131405666967755) (lf 131405666967755)) (node (lf 130307497500845) (lf 828752495148040212) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131952939434128) (lf 9298086838244058185752) (lf 131952939434128) (lf 131952939434128)) (node (lf 2023635) (lf 7822338331533634011208) (lf 2023635) (lf 2023635)) (node (lf 16980549845) (lf 1099005863165591656) (lf 16980549845) (lf 16980549845))) (node (node (lf 83418980840614172431630340) (lf 1008893184392323102) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16980025517) (lf 954875276826345500) (lf 16980025517) (lf 16980025517)) (node (lf 1040479) (lf 950352991003951142) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104910) (lf 1144021520219095098) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12101532535098123534404) (lf 7822338313941447966760) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577798375) (lf 720654015100207116) (lf 16577798375) (lf 16577798375)) (lf 3408159)))) (node (node (node (node (lf 155655) (lf 3309867) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443753096) (lf 9371900847131911159852) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257833) (lf 936838891842076684) (lf 15638257833) (lf 15638257833))) (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 24741897609229) (lf 92369177608216) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724066449) (lf 138552693194836) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718415) (lf 882795697656070180) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706443) (lf 837753097467224088) (lf 13892706443) (lf 13892706443)) (node (lf 31339638464533) (lf 1144001175226662940) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777865) (lf 122609506254856) (lf 1777865) (lf 1777865)) (node (lf 16577798329) (lf 8707691958588081111082) (lf 16577798329) (lf 16577798329))) (node (node (lf 10330573011789929414664) (lf 107214463828020) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028280) (lf 112160789856286) (lf 175926223028280) (lf 175926223028280)) (node (lf 876647) (lf 1062965522885083192) (lf 876647) (lf 876647)) (lf 3219847))) (node (node (node (lf 1089541) (lf 3244351) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 86871082516496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551661581) (lf 927840484519837748) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960523) (lf 9003074034455920082956) (lf 7449960523) (lf 7449960523))) (node (node (lf 2885804043) (lf 3178861) (lf 2885804043) (lf 2885804043)) (node (lf 1417357) (lf 112160387203096) (lf 1417357) (lf 1417357)) (node (lf 1744981) (lf 9371864826031473524794) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 855777398426681386) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715087) (lf 107214463729692) (lf 10805715087) (lf 10805715087)) (node (lf 35737953542169) (lf 1144013269854748700) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 116010825220116) (lf 1826971) (lf 1826971)) (lf 16980599027)) (node (node (lf 2080612379) (lf 13691805772) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 1008893184392560670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 114358336258056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301))) (node (node (node (lf 13221798021) (lf 3408201) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 123154966773776) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707800064226900869260) (lf 113262180548666) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 93469226123284) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040419471) (lf 1008889885857677336) (lf 16040419471) (lf 16040419471)) (node (lf 679959) (lf 1008919572671742016) (lf 679959) (lf 679959)) (node (lf 68727329415221) (lf 114361558630456) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15944596496403) (lf 138551552344092) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819325107) (lf 1144016568389681180) (lf 12819325107) (lf 12819325107)) (node (lf 8389369933) (lf 129756533358700) (lf 8389369933) (lf 8389369933)) (lf 16980599029)) (node (node (lf 1279072873654468620) (lf 16913031292) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302181895) (lf 102265856147496) (lf 5302181895) (lf 5302181895)) (node (lf 16443613413) (lf 936842190108573704) (lf 16443613413) (lf 16443613413)) (lf 3408153))) (node (node (node (lf 22541129293829) (lf 3490127) (lf 22541129293829) (lf 22541129293829)) (node (lf 128104447385737) (lf 711652306021744664) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092566125297862) (lf 123158724870216) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368015970476) (lf 828755793682972692) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 11289920812058490978322) (lf 8855446045267516456984) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1630359) (lf 9372081008709192351820) (lf 1630359) (lf 1630359)) (node (lf 16443416757) (lf 6789167521225479897124) (lf 16443416757) (lf 16443416757))) (node (node (lf 1677910035) (lf 1134996726899245086) (lf 1677910035) (lf 1677910035)) (node (lf 16912957612) (lf 1144026463994478620) (lf 16912957612) (lf 16912957612)) (node (lf 2089183) (lf 950367284923760682) (lf 2089183) (lf 2089183)) (lf 17114783983)) (node (node (lf 123705863954585) (lf 112155286855744) (lf 123705863954585) (lf 123705863954585)) (node (lf 12101532535098123517960) (lf 7527082324569524437036) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16577781927) (lf 801717702841499660) (lf 16577781927) (lf 16577781927)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 1144052856904466556) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302214667) (lf 12080119860) (lf 5302214667) (lf 5302214667)) (node (lf 15638241449) (lf 936842190377009164) (lf 15638241449) (lf 15638241449))) (node (node (lf 110512261177481) (lf 3514795) (lf 110512261177481) (lf 110512261177481)) (node (lf 1351139264859291684) (lf 7527046284777389129752) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 123709085524113) (lf 139653010145376) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792662171752) (lf 1071946882005975076) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7600770206283894702214) (lf 89620398735384) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416622771) (lf 927833887449874460) (lf 12416622771) (lf 12416622771)) (node (lf 1007709) (lf 950352989259120652) (lf 1007709) (lf 1007709)) (node (lf 16443580601) (lf 9002839868166017318962) (lf 16443580601) (lf 16443580601))) (node (node (lf 88520954929289) (lf 1135014320561684532) (lf 88520954929289) (lf 88520954929289)) (node (lf 1597507) (lf 131951999451166) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1098994320709419076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 1324080283297005574) (lf 7822176171160722800656) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100344827939107644646129676) (lf 7527172400960118521908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846266603) (lf 765699907113009166) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3285391) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 131951596797976) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 918844280247222336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175145169) (lf 1062942981286101034) (lf 16175145169) (lf 16175145169))) (node (node (lf 10805715085) (lf 1597468) (lf 10805715085) (lf 10805715085)) (node (lf 1405154423310975000) (lf 13690830876) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 2056395) (lf 134154579509268) (lf 2056395) (lf 2056395)) (lf 17114816747)) (node (node (lf 2080595987) (lf 14227767363) (lf 2080595987) (lf 2080595987)) (node (lf 117111478853765) (lf 8265060166213724373022) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 765699906710355976) (lf 7047258181) (lf 7047258181)) (lf 3293455))) (node (node (node (lf 2617368583) (lf 3162443) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 837748699823554576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 138550948364346) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 107762877497364) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417361) (lf 7822320290746845429784) (lf 1417361) (lf 1417361)) (node (lf 974871) (lf 1080980466318344256) (lf 974871) (lf 974871)) (node (lf 68727329169461) (lf 1062953976402378814) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944596496389) (lf 10940039198) (lf 15944596496389) (lf 15944596496389)) (node (lf 16845856947) (lf 123151745286172) (lf 16845856947) (lf 16845856947)) (node (lf 15101305037) (lf 950357388916310052) (lf 15101305037) (lf 15101305037)) (lf 2072797)) (node (node (lf 10551960965571011592206) (lf 17047249022) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503843527) (lf 123156577386536) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 8707691939896383438856) (lf 16443547813) (lf 16443547813)) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 927825091356753944) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8781650092016033906830) (lf 116561923440716) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574827) (lf 114361557778452) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 43432789794823) (lf 9663963152) (lf 43432789794823) (lf 43432789794823)) (node (lf 837768498751226002) (lf 9372080980121890029592) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 5973385289) (lf 9371954912317672259668) (lf 5973385289) (lf 5973385289)) (node (lf 8523800691) (lf 9002812838871671652388) (lf 8523800691) (lf 8523800691))) (node (node (lf 2080563207) (lf 11543085091) (lf 2080563207) (lf 2080563207)) (node (lf 35738356244511) (lf 1135023662652096540) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457348696) (lf 1062972119015325738) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2089213)) (node (node (lf 1008894837821472912) (lf 131954482479168) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912455614601) (lf 109962706092076) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129454243881) (lf 738678309214519308) (lf 62129454243881) (lf 62129454243881)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 7526956208386795044880) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980235) (lf 116560312827956) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 9002812825677532119052) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454313395251101828) (lf 3228003) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417387) (lf 7527082313574408159256) (lf 1417387) (lf 1417387)) (node (lf 8855446076609906933904) (lf 900822184887844922) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 202317723697256) (lf 828753601639153702) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 1224988445433233416) (lf 954870333587488792) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443154611) (lf 11543085084) (lf 16443154611) (lf 16443154611)) (node (lf 1007643) (lf 950367282910494732) (lf 1007643) (lf 1007643)) (node (lf 1108019664322756792) (lf 936853188446240824) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 119309428007049) (lf 12482723875) (lf 119309428007049) (lf 119309428007049)) (node (lf 1630403) (lf 8264979101420431556638) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1099008066416705644) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3522881) (lf 2483200005) (lf 2483200005)) (node (lf 1324114368157466630) (lf 810727102059282448) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323589) (lf 8265096207105371308084) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 114359947870222) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3482023) (lf 11476885643) (lf 11476885643)) (node (lf 1400975) (lf 7379535382582227583000) (lf 1400975) (lf 1400975)) (node (lf 1098999269854716114) (lf 1135017065582231616) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 7852679219) (lf 855781796473192498) (lf 7852679219) (lf 7852679219))) (node (node (lf 14026940553) (lf 112155286593564) (lf 14026940553) (lf 14026940553)) (node (lf 12416524441) (lf 16107044892) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 122606956314666) (lf 1810525) (lf 1810525)) (lf 9372081034555501134010)) (node (node (lf 10671579275) (lf 15033172035) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 9372026940224896368670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 114359947821064) (lf 7315693605) (lf 7315693605)) (lf 3457297))) (node (node (node (lf 13355786375) (lf 3375437) (lf 13355786375) (lf 13355786375)) (node (lf 11342766217) (lf 927820693310537744) (lf 11342766217) (lf 11342766217)) (node (lf 12322920488879339945998) (lf 13825065024) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057823949) (lf 130852622024724) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112709673787525) (lf 3441021) (lf 112709673787525) (lf 112709673787525)) (node (lf 1974417) (lf 8265060162915189489688) (lf 1974417) (lf 1974417)) (node (lf 1777863) (lf 1144037459110920256) (lf 1777863) (lf 1777863)) (node (lf 112434676543674628493180980) (lf 127557308776552) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 29139004465157) (lf 89620801388574) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227823600260169882) (lf 954873077803057180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353229) (lf 122609506484260) (lf 16980353229) (lf 16980353229)) (lf 2089087)) (node (node (lf 86441664369572064459407374) (lf 918841538850160698) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259987013) (lf 900812289283194920) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1062963870396416008) (lf 7047274535) (lf 7047274535)) (lf 3473693))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736873683535806474) (lf 6198817661073102192664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858316945) (lf 139651667968076) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438324303) (lf 130855843250196) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 87420906365067) (lf 89619861864464) (lf 87420906365067) (lf 87420906365067)) (node (lf 1089973376418857106) (lf 837756396002066460) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973286937) (lf 9372081019704308629600) (lf 5973286937) (lf 5973286937)) (node (lf 2089207) (lf 936853187104063524) (lf 2089207) (lf 2089207))) (node (node (lf 10671546515) (lf 918841537910636588) (lf 10671546515) (lf 10671546515)) (node (lf 1432213954964701214) (lf 92369580261406) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 15101304993) (lf 950360688390766642) (lf 15101304993) (lf 15101304993)) (lf 2072817)) (node (node (lf 123156108083344) (lf 139651063988288) (lf 123156108083344) (lf 123156108083344)) (node (lf 128107668971721) (lf 123156845821996) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960349040712) (lf 828750301762093068) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227943))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 8560226109437932765320) (lf 7822338316140471222316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960214593576) (lf 1071944681640542220) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 110512261111943) (lf 3539291) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772115115) (lf 8264852997332330070040) (lf 15772115115) (lf 15772115115)) (node (lf 132505178595473) (lf 139651802185806) (lf 132505178595473) (lf 132505178595473)) (node (lf 17114718443) (lf 801730904363253796) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892722831) (lf 10939990040) (lf 13892722831) (lf 13892722831)) (node (lf 29140480991253) (lf 954849988058529820) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 950352988990685192) (lf 15101272265) (lf 15101272265)) (node (lf 16577896681) (lf 8707691956389057855526) (lf 16577896681) (lf 16577896681))) (node (node (lf 31337759301641) (lf 12080930868) (lf 31337759301641) (lf 31337759301641)) (node (lf 139650796044446) (lf 102265185058846) (lf 139650796044446) (lf 139650796044446)) (node (lf 876645) (lf 950367285863284792) (lf 876645) (lf 876645)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 125906229436549) (lf 918813493921284112) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 9371783757939645825076) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 9002839847275296391180) (lf 7315742795) (lf 7315742795))) (node (node (lf 2885787659) (lf 3211625) (lf 2885787659) (lf 2885787659)) (node (lf 1417381) (lf 102264782405656) (lf 1417381) (lf 1417381)) (node (lf 1728707) (lf 1080966172667019322) (lf 1728707) (lf 1728707)) (node (lf 1974511) (lf 1098969579281874982) (lf 1974511) (lf 1974511))) (node (node (lf 88520417992841) (lf 1144021517937393688) (lf 88520417992841) (lf 88520417992841)) (node (lf 1098979476296319140) (lf 918833285130780700) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810587) (lf 14161281044) (lf 1810587) (lf 1810587)) (node (lf 8389615675) (lf 1098992671039324222) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161576584) (lf 1335360) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734143692805) (lf 918821190502973470) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925315) (lf 720654014831771656) (lf 1925315) (lf 1925315)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 112159850332176) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629901) (lf 12482773050) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930667) (lf 1071971070053826574) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42332338626571) (lf 3277173) (lf 42332338626571) (lf 42332338626571)) (node (lf 1564815) (lf 918817891968090136) (lf 1564815) (lf 1564815)) (node (lf 729111) (lf 1135019264605519936) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 1098976176351641650) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 131954482479132) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 918836583665713180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820749) (lf 122608701145156) (lf 6241820749) (lf 6241820749)) (lf 1711436586065690716)) (node (node (lf 1279038238836817932) (lf 16107724912) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5302198343) (lf 98967321215016) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 936838891573641224) (lf 16443580645) (lf 16443580645)) (lf 3277077))) (node (node (node (lf 13745036271623) (lf 3408207) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342749833) (lf 7600977371862391160848) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967695) (lf 17046683712) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127393965) (lf 114360215437332) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401546) (lf 3383707) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 8855392002071987912728) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 9371954905720602493000) (lf 1728663) (lf 1728663)) (node (lf 16980549813) (lf 1099008062188847212) (lf 16980549813) (lf 16980549813))) (node (node (lf 83418980840616371454885892) (lf 1008893184392585246) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12483723436) (lf 1008918473160097820) (lf 12483723436) (lf 12483723436)) (node (lf 778271) (lf 116012436733990) (lf 778271) (lf 778271)) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843072142) (lf 109962102112320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12101460469257547055112) (lf 9298167911833444024360) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15638257863) (lf 6789041407241773760524) (lf 15638257863) (lf 15638257863)) (lf 3473695)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326251) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1144037463741677664) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 8855446056262632734764) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 9002749775282748817420) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964965) (lf 756688304577249304) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353741) (lf 139652204838996) (lf 132506252353741) (lf 132506252353741)) (node (lf 9372026984762366017742) (lf 114360216453156) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671480967) (lf 837759151089598488) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 11274616860) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564270233) (lf 116007872135180) (lf 14564270233) (lf 14564270233)) (node (lf 2007273) (lf 1062963872678117418) (lf 2007273) (lf 2007273))) (node (node (lf 10330573028832560988180) (lf 918833290969448500) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 21475369022) (lf 113260301500446) (lf 21475369022) (lf 21475369022)) (node (lf 942183) (lf 1098994319904112696) (lf 942183) (lf 942183)) (lf 3227907))) (node (node (node (lf 872488965) (lf 3309887) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 711647910256951312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124504285601153092) (lf 1080962874132135988) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7449960491) (lf 87970459844622) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033517067) (lf 3244397) (lf 5033517067) (lf 5033517067)) (node (lf 1941677) (lf 113259898847256) (lf 1941677) (lf 1941677)) (node (lf 64327135043605) (lf 9371900854828492554298) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974509) (lf 882798996190953514) (lf 1974509) (lf 1974509))) (node (node (lf 14026940559) (lf 286748) (lf 14026940559) (lf 14026940559)) (node (lf 31339638497305) (lf 12482723868) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 116011630624788) (lf 1728715) (lf 1728715)) (lf 16980599019)) (node (node (lf 1946378259) (lf 13826023502) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115943859833552900) (lf 1080950779504230430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1062924286098046984) (lf 1876069) (lf 1876069)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 31338833158153) (lf 131951059927056) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132620) (lf 116560715481146) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 97867272699924) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 42333143965709) (lf 3277175) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583311) (lf 1134990677303099416) (lf 16040583311) (lf 16040583311)) (node (lf 778263) (lf 1135020364117164096) (lf 778263) (lf 778263)) (node (lf 64329148440629) (lf 1044936279357980728) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 29139004465171) (lf 139651063988252) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325099) (lf 112155286831132) (lf 12819325099) (lf 12819325099)) (node (lf 6241755165) (lf 129757338665068) (lf 6241755165) (lf 6241755165)) (lf 16980599021)) (node (node (lf 10478164980977407000588) (lf 17046683683) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 11274813480) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 936846588155150344) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524425) (lf 10200776728) (lf 12416524425) (lf 12416524425)) (node (lf 8191291231262545068174) (lf 131954818023496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298226494919463764140) (lf 828760191729549332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43431850270731) (lf 3539327) (lf 43431850270731) (lf 43431850270731)) (node (lf 92487031319405306755432466) (lf 9298167903037351002136) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2023575) (lf 9372081009808703979598) (lf 2023575) (lf 2023575)) (node (lf 139104664330421) (lf 936842191987621924) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 2080579607) (lf 1135014319085289502) (lf 2080579607) (lf 2080579607)) (node (lf 138550948823212) (lf 1135020364117164060) (lf 138550948823212) (lf 138550948823212)) (node (lf 1826975) (lf 116012436766762) (lf 1826975) (lf 1826975)) (lf 17114718399)) (node (node (lf 123705863954577) (lf 113260637044800) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595147973) (lf 9371756731943835041836) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 828739301008375820) (lf 15503777959) (lf 15503777959)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 684626310076760080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291179273090748661770) (lf 109963242962996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108474212521) (lf 9002776796880513089548) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (node (lf 1351139264859291660) (lf 7600833261072361553944) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 132505178546321) (lf 138554572243056) (lf 132505178546321) (lf 132505178546321)) (node (lf 1657386792662171752) (lf 1098968479770247204) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 83567380529176) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 1008898681950502940) (lf 101716973740197) (lf 101716973740197)) (node (lf 761883) (lf 1004396184787566604) (lf 761883) (lf 761883)) (node (lf 16443449529) (lf 936853188043587634) (lf 16443449529) (lf 16443449529))) (node (node (lf 101715094462601) (lf 1144013269854748707) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 138549069316126) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 129756331606099) (lf 1892581) (lf 1892581)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 1324114368224616482) (lf 94567664025616) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114912724082829) (lf 7822320306140008218676) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 828750301896310798) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3375473) (lf 13624254603) (lf 13624254603)) (node (lf 15906218125) (lf 138548666662936) (lf 15906218125) (lf 15906218125)) (node (lf 102762974726246480931749908) (lf 927851479636181056) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1974481) (lf 1071950180540858410) (lf 1974481) (lf 1974481))) (node (node (lf 14026940557) (lf 10939269148) (lf 14026940557) (lf 14026940557)) (node (lf 101716973658265) (lf 13825064988) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 116009483894820) (lf 1663131) (lf 1663131)) (lf 17114816699)) (node (node (lf 2080595979) (lf 14228676692) (lf 2080595979) (lf 2080595979)) (node (lf 125908377247941) (lf 8855392005370522796062) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 801728703729385480) (lf 7047258149) (lf 7047258149)) (lf 3375377))) (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (node (lf 11342766245) (lf 9297996761853464100880) (lf 11342766245) (lf 11342766245)) (node (lf 61028197556295) (lf 139650460008506) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824868412175078228012) (lf 13959954452) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1974445) (lf 9371846792941266337816) (lf 1974445) (lf 1974445)) (node (lf 103367511432038938879508502) (lf 1135023662652096576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 64328208916533) (lf 114362363936836) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 29139004497941) (lf 10603749406) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550758555) (lf 131948912050204) (lf 12550758555) (lf 12550758555)) (node (lf 16980386013) (lf 1004400584444756004) (lf 16980386013) (lf 16980386013)) (lf 16980549869)) (node (node (lf 10551960982613777399830) (lf 102258876825635) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893165191) (lf 131952670539816) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 936853185225015304) (lf 15369543845) (lf 15369543845)) (lf 3375389))) (node (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438613270539) (lf 954846689523630104) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912858317001) (lf 123158993305676) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574823) (lf 1062950674377408532) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9961376916589078724614) (lf 10939924496) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1089973376486105250) (lf 756691601501437980) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 5973385241) (lf 9298239993616737894484) (lf 5973385241) (lf 5973385241)) (node (lf 8523800679) (lf 936849888569131044) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893331) (lf 11544059948) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 1144030862041055260) (lf 69823350956091) (lf 69823350956091)) (node (lf 1585320401457348696) (lf 1071972721200316458) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17114833137)) (node (node (lf 123156108132504) (lf 138549404860480) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912455598217) (lf 112161729380396) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454227529) (lf 747685508469276684) (lf 62129454227529) (lf 62129454227529)) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 7822104113566684741648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15772278987) (lf 123157382692916) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 7231952416195958210572) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454317793767399558) (lf 3260771) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11611234445) (lf 7822230218754297856024) (lf 11611234445) (lf 11611234445)) (node (lf 8855446076609772716176) (lf 918836583665762362) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192107241) (lf 114360350670886) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 149534722342924) (lf 1008913529116033048) (lf 149534722342924) (lf 149534722342924)) (node (lf 134702322573477) (lf 918828887084204060) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608356753915930) (lf 116012436520972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056315) (lf 8707746009480191049784) (lf 2056315) (lf 2056315))) (node (node (lf 828750302635278472) (lf 12483584058) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1663171) (lf 8855274911780210950174) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 720652915320127496) (lf 1925351) (lf 1925351)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3547567) (lf 4630683653) (lf 4630683653)) (node (lf 1035920284480454790) (lf 9371756716550672252944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 9298167918430513791028) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 1098966279539032078) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3506545) (lf 13624500363) (lf 13624500363)) (node (lf 1958059) (lf 7527109335172172431384) (lf 1958059) (lf 1958059)) (node (lf 1098997070630109380) (lf 1144024264971190336) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 7986896947) (lf 882803394237464626) (lf 7986896947) (lf 7986896947))) (node (node (lf 14027071633) (lf 112155286855708) (lf 14027071633) (lf 14027071633)) (node (lf 101716906541208) (lf 16912449564) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510321749) (lf 116010423418930) (lf 6510321749) (lf 6510321749)) (lf 2072701)) (node (node (lf 12550660251) (lf 15033983072) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 94569274638376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 1044923083607834632) (lf 7852564549) (lf 7852564549)) (lf 3490065))) (node (node (node (lf 13355835527) (lf 3391821) (lf 13355835527) (lf 13355835527)) (node (lf 15637749927) (lf 1008885487811166224) (lf 15637749927) (lf 15637749927)) (node (lf 12322920488879339913230) (lf 14227767360) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091597) (lf 134151156957204) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112711552868493) (lf 3473789) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611218065) (lf 8855355973274968883224) (lf 11611218065) (lf 11611218065)) (node (lf 2023641) (lf 1135039055815114816) (lf 2023641) (lf 2023641)) (node (lf 13724936101521842143284) (lf 129756332032108) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 46731190509573) (lf 900827138461597726) (lf 46731190509573) (lf 46731190509573)) (node (lf 12550840493) (lf 1135017065582231580) (lf 12550840493) (lf 12550840493)) (node (lf 1135030266232471756) (lf 1062972118612672548) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 14093884496544902529118)) (node (node (lf 88521357615255) (lf 1008913531397734458) (lf 88521357615255) (lf 88521357615255)) (node (lf 40136939708425) (lf 954855485616947240) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1071971069651173384) (lf 7986864231) (lf 7986864231)) (lf 3490077))) (node (node (node (lf 79791760605869320014209030) (lf 3424599) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884532266470469812234) (lf 6346391613663047041048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 123709085573321) (lf 116562057658446) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291535) (lf 134154378182676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731956875) (lf 107212584484888) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 86865713807388) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 9372081028500401651824) (lf 15101272277) (lf 15101272277)) (node (lf 2023655) (lf 1062963872275464228) (lf 2023655) (lf 2023655))) (node (node (lf 10671546503) (lf 954870334929666092) (lf 10671546503) (lf 10671546503)) (node (lf 12819325087) (lf 756691603112132638) (lf 12819325087) (lf 12819325087)) (node (lf 15101272225) (lf 950367285460631602) (lf 15101272225) (lf 15101272225)) (lf 2072801)) (node (node (lf 303139) (lf 1135017070347386952) (lf 303139) (lf 303139)) (node (lf 128107132035209) (lf 131952938975276) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960349040680) (lf 882793497290637324) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260711))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 1080980471888609364) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 8265096202707324796972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145191) (lf 1098966279404814348) (lf 16175145191) (lf 16175145191))) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633913990596238000266) (lf 9297870665461944008728) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085556937) (lf 123159530176596) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114718439) (lf 828752502127525924) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480971) (lf 10201096216) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412517) (lf 1008893184392282140) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843417) (lf 950360685572194312) (lf 1843417) (lf 1843417)) (node (lf 16577896633) (lf 7231952432688632627242) (lf 16577896633) (lf 16577896633))) (node (node (lf 31337759285257) (lf 12080144436) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926223028280) (lf 10603724830) (lf 175926223028280) (lf 175926223028280)) (node (lf 942181) (lf 116012436881464) (lf 942181) (lf 942181)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3506491) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 1134986279256293392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336231399437) (lf 900818886352961588) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 1062963870664851468) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 3309929) (lf 5033271307) (lf 5033271307)) (node (lf 11611185293) (lf 10201071640) (lf 11611185293) (lf 11611185293)) (node (lf 1990867) (lf 1135009369000771642) (lf 1990867) (lf 1990867)) (node (lf 16175194321) (lf 801734202898137130) (lf 16175194321) (lf 16175194321))) (node (node (lf 9731956873) (lf 107212987154460) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 927840484519739420) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 14966587412) (lf 1827019) (lf 1827019)) (node (lf 8523833403) (lf 9003074065242245660740) (lf 8523833403) (lf 8523833403))) (node (node (lf 972878685320454280) (lf 1597504) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 46734412128261) (lf 927828389891932190) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 936826796945555464) (lf 1925283) (lf 1925283)) (lf 3326217))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 31338833174537) (lf 113259361976336) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132676) (lf 109963645616186) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930661) (lf 90170691190804) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 24740957888523) (lf 3309941) (lf 24740957888523) (lf 24740957888523)) (node (lf 1958079) (lf 927825091357048856) (lf 1958079) (lf 1958079)) (node (lf 680007) (lf 1144026463994478656) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 855785095008075832) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 138546786885660) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 927843783054671900) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8389369941) (lf 14161674400) (lf 8389369941) (lf 8389369941)) (lf 1711436585663037532)) (node (node (lf 10478164980977407000588) (lf 16912449571) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6912811079) (lf 7527082322370501181480) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 936839991085285384) (lf 15638241477) (lf 15638241477)) (lf 3293461))) (node (node (node (lf 40134925950983) (lf 3440975) (lf 40134925950983) (lf 40134925950983)) (node (lf 15637749925) (lf 8265060158517142978576) (lf 15637749925) (lf 15637749925)) (node (lf 131405532717199) (lf 112163608428616) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167116) (lf 1062939679260966932) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918828891447050372) (lf 3408255) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11289668610479358230546) (lf 9298113859841822457880) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1826967) (lf 9372081006510169096264) (lf 1826967) (lf 1826967)) (node (lf 16443547861) (lf 1099009161700474990) (lf 16443547861) (lf 16443547861))) (node (node (lf 83418980840616371656237060) (lf 1008913529518686238) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 138550948823212) (lf 1080976068271767580) (lf 138550948823212) (lf 138550948823212)) (node (lf 1843423) (lf 950357389318963242) (lf 1843423) (lf 1843423)) (lf 17114816759)) (node (node (lf 8191210140077751713934) (lf 112155286831139) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527523827993837576) (lf 9372080988917983051816) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257831) (lf 87970325626892) (lf 15638257831) (lf 15638257831)) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 1135039060579942512) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302231115) (lf 9371954890327439704108) (lf 5302231115) (lf 5302231115)) (node (lf 16175145189) (lf 6789149493632830849036) (lf 16175145189) (lf 16175145189))) (node (node (lf 92919001391241) (lf 3473761) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 7822176175558769311768) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556881) (lf 131956428636256) (lf 123709085556881) (lf 123709085556881)) (node (lf 1974385) (lf 1044925284241702948) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 837753098071392280) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 92363272028188) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777817) (lf 116009215295500) (lf 1777817) (lf 1777817)) (node (lf 2007225) (lf 9003074050948594499626) (lf 2007225) (lf 2007225))) (node (node (lf 10330573028832560988168) (lf 954870335466537012) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028280) (lf 116558836432926) (lf 175926223028280) (lf 175926223028280)) (node (lf 942187) (lf 116012436979780) (lf 942187) (lf 942187)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 92368640737296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249052438445024641036) (lf 1135006070465888308) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7181262891) (lf 738678309348737038) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 3309933) (lf 9597722763) (lf 9597722763)) (node (lf 11611185293) (lf 116558433779736) (lf 11611185293) (lf 11611185293)) (node (lf 102762974726248130400632900) (lf 9371954898024021098554) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177937) (lf 114360619106346) (lf 16175177937) (lf 16175177937))) (node (node (lf 88520417976457) (lf 1335324) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737953443865) (lf 524316) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 127557509644308) (lf 2056403) (lf 2056403)) (lf 16980598971)) (node (node (lf 1946378251) (lf 14227767331) (lf 1946378251) (lf 1946378251)) (node (lf 117111747322053) (lf 1134993975837982750) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 738678308946083848) (lf 7315726437) (lf 7315726437)) (lf 3162383))) (node (node (node (lf 1006706695) (lf 3457353) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 138548129792016) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854107422429315212) (lf 123157785346106) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 101165807632404) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176328683662) (lf 1143997876692058136) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 974919) (lf 1144027563506122816) (lf 974919) (lf 974919)) (node (lf 68727329300565) (lf 1062950677867495480) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 46731190509587) (lf 878300893987373086) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550824107) (lf 113254932676636) (lf 12550824107) (lf 12550824107)) (node (lf 8389369885) (lf 950352990869733412) (lf 8389369885) (lf 8389369885)) (lf 2072821)) (node (node (lf 1279072873654419468) (lf 17046986878) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15503794375) (lf 112161460944936) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 8707664918298619166728) (lf 15906676901) (lf 15906676901)) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637881001) (lf 83567178907672) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125297806) (lf 138551887888456) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007367613317292) (lf 1062947375842476052) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 43431850270727) (lf 1597475) (lf 43431850270727) (lf 43431850270727)) (node (lf 102816485367955) (lf 9371954879332323426328) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798002143725928598) (lf 8855446078252865290324) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9298262528114529304756) (lf 9002776810074652622884) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677910023) (lf 1144021518340046878) (lf 1677910023) (lf 1677910023)) (node (lf 16912908460) (lf 1144027563506122780) (lf 16912908460) (lf 16912908460)) (node (lf 1843297) (lf 1044951123436044330) (lf 1843297) (lf 1843297)) (lf 140204310388927)) (node (node (lf 123705863905425) (lf 116561319460928) (lf 123705863905425) (lf 123705863905425)) (node (lf 110514274869385) (lf 102266124582956) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1062926485121302540) (lf 1908841) (lf 1908841)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 83572547584016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893214411) (lf 112162266251316) (lf 13893214411) (lf 13893214411)) (node (lf 16175145161) (lf 6789203536828359393292) (lf 16175145161) (lf 16175145161))) (node (node (lf 6198790635083801870468) (lf 3162467) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1351139264859242508) (lf 98966247473176) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8855446076609906966728) (lf 139654083887216) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 202317723713644) (lf 765703206855852070) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 9346855575561) (lf 107212584779800) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 1134999473395925020) (lf 134702591025331) (lf 134702591025331)) (node (lf 1007691) (lf 950357387305697292) (lf 1007691) (lf 1007691)) (node (lf 1908953) (lf 8707746006181656166450) (lf 1908953) (lf 1908953))) (node (node (lf 101715631349897) (lf 1144013269854871604) (lf 101715631349897) (lf 101715631349897)) (node (lf 614467) (lf 139648580960286) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 129756533751916) (lf 1925349) (lf 1925349)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 10847144904496058220550) (lf 98965710602256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713566560397) (lf 9371846808334429126708) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 855771899660582926) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3408241) (lf 11476787339) (lf 11476787339)) (node (lf 1400999) (lf 139648178307096) (lf 1400999) (lf 1400999)) (node (lf 9003002018649834406084) (lf 954873077803057216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 1098971778305130538) (lf 1990771) (lf 1990771))) (node (node (lf 10805715081) (lf 13086752796) (lf 10805715081) (lf 10805715081)) (node (lf 12416622761) (lf 14227767324) (lf 12416622761) (lf 12416622761)) (node (lf 2056347) (lf 122606553661476) (lf 2056347) (lf 2056347)) (lf 16846315707)) (node (node (lf 3959676955) (lf 15033172003) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 9371900839435329765406) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 828750301493657608) (lf 7852630117) (lf 7852630117)) (lf 3408145))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335525) (lf 900799095143661584) (lf 101716168335525) (lf 101716168335525)) (node (lf 12322920488879339946054) (lf 13422362688) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057873069) (lf 127554087092244) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81000834017453136196747268) (lf 3391869) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1384593) (lf 7600977376260437671960) (lf 1384593) (lf 1384593)) (node (lf 1777875) (lf 1144030862041055296) (lf 1777875) (lf 1777875)) (node (lf 13724936101522781798452) (lf 1062957274937262148) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 46731190542357) (lf 13087522846) (lf 46731190542357) (lf 46731190542357)) (node (lf 16845856939) (lf 138546787123228) (lf 16845856939) (lf 16845856939)) (node (lf 14832804045) (lf 950360687451242532) (lf 14832804045) (lf 14832804045)) (lf 16980549853)) (node (node (lf 10551960982613777399822) (lf 102265520652346) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486430125394151096454) (lf 138549740404776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 936856483759947784) (lf 1892455) (lf 1892455)) (lf 3391773))) (node (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520700901422022666) (lf 1134990677302804504) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 123709085573325) (lf 131955086458956) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897103) (lf 1098979471933243412) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9961593089371192508422) (lf 9664225296) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089970077883973778) (lf 810734797835190300) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510288969) (lf 9372081013107238862932) (lf 6510288969) (lf 6510288969)) (node (lf 1684415537856004198) (lf 8707691955289546227748) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 10671562903) (lf 11543273516) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 1135039055815114780) (lf 69823350956063) (lf 69823350956063)) (node (lf 193520556818524) (lf 1098994318964588586) (lf 193520556818524) (lf 193520556818524)) (lf 2089201)) (node (node (lf 123156108132496) (lf 138551552344128) (lf 123156108132496) (lf 123156108132496)) (node (lf 128107668906181) (lf 113261241024556) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129454227497) (lf 765699906978791436) (lf 62129454227497) (lf 62129454227497)) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 1597575) (lf 1597575)) (node (lf 99517413531813) (lf 9663905808) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893197963) (lf 131953475846196) (lf 13893197963) (lf 13893197963)) (node (lf 8855486620552901755048) (lf 8560117989505461846028) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379454317793767399556) (lf 3309923) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15906218155) (lf 8264952076524132401176) (lf 15906218155) (lf 15906218155)) (node (lf 696403) (lf 927843783054721082) (lf 696403) (lf 696403)) (node (lf 16175194349) (lf 1044926383753330726) (lf 16175194349) (lf 16175194349))) (node (node (lf 149534722342920) (lf 1080971123154092056) (lf 149534722342920) (lf 149534722342920)) (node (lf 12416622757) (lf 1080958476085461020) (lf 12416622757) (lf 12416622757)) (node (lf 1810643) (lf 1062972117002059788) (lf 1810643) (lf 1810643)) (node (lf 8523849851) (lf 1098992670636671032) (lf 8523849851) (lf 8523849851))) (node (node (lf 972865490711134344) (lf 12482797626) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1613893) (lf 9297996769550045495326) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 6789032397843495747592) (lf 1892547) (lf 1892547)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3178821) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 102264245534736) (lf 1384489) (lf 1384489)) (node (lf 121510062301325) (lf 9371954894725486215220) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 6789167509130851991566) (lf 15772246187) (lf 15772246187))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564839) (lf 7600896311467144855576) (lf 1564839) (lf 1564839)) (node (lf 1098999269653364932) (lf 927853678659469376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846332147) (lf 114361155977266) (lf 16846332147) (lf 16846332147))) (node (node (lf 1204243) (lf 116559171977244) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 17046683676) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 122607493185586) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675347548)) (node (node (lf 12550627475) (lf 16107044899) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 6862963506918730334248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1062937482117349384) (lf 7852564517) (lf 7852564517)) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3457357) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 1134986279256588304) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644899552838074382) (lf 15033172032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 765702099425329172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 774698310208405636) (lf 3506557) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174653609) (lf 9298077831044803428376) (lf 16174653609) (lf 16174653609)) (node (lf 1777815) (lf 1144046255204073536) (lf 1777815) (lf 1777815)) (node (lf 16443662549) (lf 134154378543220) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801187861) (lf 918841536971112478) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980074677) (lf 1144024264971190300) (lf 16980074677) (lf 16980074677)) (node (lf 794719) (lf 1098994318561935396) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 8191075032088930599054) (lf 1080971125435793466) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57730333745221) (lf 1008898681950699560) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 1098992667415445512) (lf 7449927719) (lf 7449927719)) (lf 3522845))) (node (node (node (lf 79791760605869320014209028) (lf 3359067) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10994736881380117200906) (lf 6641539518842936737816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132505178595529) (lf 123159127523406) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 1099008059235991572) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113809185431687) (lf 878296495538143256) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339638579237) (lf 900806791724777500) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368585) (lf 116007603699720) (lf 14564368585) (lf 14564368585)) (node (lf 17114783987) (lf 1098992669294493732) (lf 17114783987) (lf 17114783987))) (node (node (lf 711652314142883974) (lf 1080971124496269356) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325179) (lf 6641602572536254922782) (lf 17114325179) (lf 17114325179)) (node (lf 15101206689) (lf 1062965522482430002) (lf 15101206689) (lf 15101206689)) (lf 16980517089)) (node (node (lf 319523) (lf 1080976073842098252) (lf 319523) (lf 319523)) (node (lf 128107668906121) (lf 138550008840236) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 114359947853836) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p31725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8946e28037055a376c2dd8f29048209146e887191bb1195e3f582251b8a00dc6ea8fc91bb23f346e68fcf0cad3f463898dd09f9f08946e28fcf044a1c1c6e24fcf9bbe1c4c6e88705861636aa32bc5e7040e08946e281fd1a12342c10e82150b5a16ec2df85c1047e376c6ef8dd70d820e642d586570c3e1c141f6805f04793f363f582251b8a00dc0fe83411f9a08742c382e89f9b3f246ec82251b8a0bfc1838dd11f971c4c6ef4fc98fd608946e2803703fa16d4794821d047e093c6e882fd044a37146848d0b1f92373419e850f0036377c383c3111b550186030823c8037081c360870705ee006c0a2823d0bda13ba7e4c2251b8a23261828daa8f371e6c4644fc7838206fc0144fc5814a189c13d4fc384021fdc4018237001209ea7e0c8071f3e3da27dfc62d1bb91e163c2800c8eb31e2400642cb83fe08d411985df00a637741658da68e9b1d643a680b09187230c46988a49f7b0e542de84ad0759204627f84ba8fa72344408479f8f3e1f4a7ddc6db02ca3ee63cb88c69f6f205446588069157164c45588d1112d3ed61cc83c09f67178430f4fb1908a3ebe45988c48f0f050c35d8203107e1e1c40882ea9f5b029413d88070f1e205417542af840a011c15782269f571d446ed4fa98f0e200c13d48b18f3622c27d3c8d10fed3e96102804b0baa08b27d1c70d1bb13e8645586529147228c3fb4f9f8f1e1fea7cec5930f3622827c1c39b00ba11a42f483d69ef70d3c6e546358c4e09e2319c6330c6a14e2451c787114617f27b8c2051ee1089610282a51ef637446d5822505fa0c041878dcd1bbe3dc636085d3045e004c17b463d8ff2234c40242258c7a3e0c31e8f9f04aa08947ce8f709f3f08043c54f9d84aa08943c583411f3908961528f791bae08141148225044d3e7618c8dcc9ee30a9431e82551ef2375c7b883191b56377c25685bd1b9a1aec7cd88110f0e230436c4f718c7a09547b7c2a517d708142e9832304511e2e15b8dca8c7b36ac15282051b8e07fc7b78ddf0ba62fac6ea8323045208bc11f82670022004c023804b1bb236842ed863d046a1fe43c5880510263e646e58f9b1ee237327cdc14305cd3e66052827f0c4218b43138ddd1bb61a7c61cc7550cd118f66eb8da1067e3df46e683411b960a1c31b863d05b2376c2258ddd08561a4461c4f898c6e1ab433447938f26205a5f5cf6f1bbe3e646ed85d3054a0814191822f008e012c6d08dd7089610ac5f5828f1f113e667b78ddf0ba6371c0ff8dab054a0814191875504520d9c11f8267067e0d2c6ec8dcd0bb6050c17388130f161fe411a4f979022234440e4f959f161ea27c7c399009617541de4f8d8732012c2ea83be9f130ae46e54f6f9b8e07fc6d58f8d047e099c6ec85b10bb63e2425584ad1bae0e6402585d5077e0f643008f6f11453e266e382a51f1237341028f8f1bae012c2ea8319045d3e3e7c682671bb2176c15285b1047e3e246e68f8f0d1e17f4452878b11861b7439e831906dd3e3e6d5803d1f1a099c6ec85db054a08fc0ff8f6f1f1d3e4e28084bc9f1f0e542d8883f114623041d685fd0dba1094325873d1f293e366d582a51ef637447bc8dd7072a16f401e84ad1f1a37642ed82491f1e1b7439e8f930fee1e1c41f88a3075a17f4212868f0c963e563358dda9f27374412485db1f2307fc11a47c782c61e5e3cb87c69f1f09242ed81ff1ede23027c6c2a51f12373410285c9063208a27c5c8d110053e260ff8dab054a050c35d82eb10221e1c4608f891ef2375c2de84ad0db13e260ff86bb1b56050c17588130f161fe411f82671bb2176c11a4f878ff23e1646988129f070afc6ea4f818ab20dba228c1331b75112e228852108951eb644387ac9eff1eac421c8cb10853df636082f89ef7098c1028f791bae3dec112831f045108966d580471b4200ac0098395040a16642d685c90b9e174c1128dd91bb6377c21584ad075a20fc42187870f1e200c44b88ad1efa372c1008627014a0a3c13e8655067e1cf41b64f7d857a0adc6ee8dc70c4617640ff85930d760bdc6e64f7b84c6081418f82269ef3081402585d504553dde46587ee9eeb16ec01d821c9ee718fc05e82869ee31b041a782f89edf1e1c3fb82349edb1e3c44d85929ed7154427e85808cd719ac2cb866e9ed3080402982369ecf23943f0440b80a2102a7b2c395007e0eb46ef84ad1b55213e45d884e9ec7159c28284930b013d862b38477082e11b27afc5691e813ba60ff81fd04023ba21fbc0b3053a037a1f6c3f707da13ba7aec6390d191cde39c87370b553d6e79b81e70c7706ec014440b8bb608e2202c40b09b6101231cc63b0c7214e220ec41d0a7218e42394f598a1a068a7abc50d03493d56445860591b221c2301c6050b06180a7a9c5490962071c43988cf0fb13d462a181c70ae63d3e3eb8f4d91b2222a7a5c40f085d3d2620f84729e8f098c745486b84c637ca3cec79d10d5133626984cd0ebd3d162b483cd082e11d42364f438ace11f47a0c3cd08e13cfe1e6856708fa11b279ec37d15713cee3af8f398fce224c47541a783620d0a0cec1a709be067205dc35501760a1a79bc17b0372079a79ac0cd02393cce0de81e09e6313a426e8095080d3cbe2af84f10a7a15d2796c53f085d3cae2af84f90af115c62af80b589f215c2058c0b1016a14e2794c1fd0431) (ReplayFast.packedGroup 6 0x6c6e682251b8a07f46ef80e70d76164a109c2251b8a0ae46e58007051a376c10a82bf1b8e09146ec86ab058e37742ef862d058a369c029828b1b420844144801b1b9a07f419f82171bbe1aec0738593114220bc400823a81cf170c6848d0b072a375c22180490cde1d340734007800e232c40382ca800f085400d8dcd044a37143f7889b04260afc1638dc71bba0904122862d0bbe37446ec8fcb03fa0c1c35d80070439084e40a8215003637341128dc503fa161c2dd85bf0426376c6ef8dab02860bb419f82178eaa08541128dc5057e0ab46e3836704820c846e84215842e08946e281fd0572372c10a8ddb0b76189c14682371196201c13d80030012086438a8232846f07f43f787fb0432000411942158572372c1128dc503fa085419f82c5058e369c6ee80ab0c5a177c7e0827e842b006c6e682251b8a09e410a82fd060e377c3aa8368842b0ae46e582251b8a085411b87eb1b4e23441668fc284f30ae46e5801b1b9a08946e281fd05120b141638da71bba18b42ef8f690fee1fe446888d30fd6226413c83591bbe16fc35d821b000f001c2c943598eaa0daa13cc01b1b9a08946e282fd060e0d9c3aa8dde842b08946e281fd1f920852074c5df0e0d006e7eb82251b8a09e46d08037003603a40fe8439067e0d644568dcb088a085221cc2251b8a09e46d081fd1b562efc6ed82911eea1fac46887f710062f0a13cc01b01d216141128dc504f23f5c15c8dcb08720a346ed836506363f946ef87f31b56221c01d88471b7604cc072842508863ef46eb443981d20ae46e58fd7003608946e282bf058a371c11b8da685970b1c7df82251b8a07f41628fdc84f30d2c074401b81d2006c6e882251b8a090410bc2bf1b8d03a61658217115a36842c282251b8a3424685834f06a60d446e5828d1bb610e422880e581ca00440744217844a37142c282170caa377c2df827905fa0b2c19f81fd1b5600ec1a7821d1b961fac4688803177a006c6e882251b8a07f41208dc70582369c05582768cab0c6c13cc01b04f2374210bc2cb067e16141128dc503fa08fc32a8dcb042e371c3c788d10fd6006c6e8827905fa3f9213ccbc117d1085e11f86551b960b2c19f801b1ba208946e281fd04ba37642da82c31bba18b413c880711961fbc3828216978308946e2830d1bbe1e2e3a7836e8cab0d3c165c2251b8a0b2c32a8dd90b6a006c139823f1fae2f043f588d110061e2c5df8ddb044a37140fe82b70582372c6d386271fb12f0e1128dc503fa3f6c7e28dca977f16147f0478b9fae0b2c11f82251b8a19546ec85b517821fcc4438847003609cc2c2878b1bb60adc6e5828b1b421ab43a88bbf0cd60c6c21284431ec92f061128dc503fa3f2410d4655847e09746e38fd70b0a3eac1128dc503fa08d411985df00a61952165c2cb0b0a3f7c7f14bbf8ea20d9a165cdd50b0a08946e28d091a160b2c6e58bbf051a0a2c6ed8da11b7604cc171836b0cba1d340724bbf8b0a2efc5e0837517861dcc1b542cb8036374416585851fae3eae3fb88d10fd63f941128dc503fa36ac01d821b06ce16ec7d54fe5844a37140fe831b1bbe36ac2df803b04353f8e6ed8fe18ea20daa410c1fd103a208446888b30fee1fc411a82330b06000410d4fdf844a37147eb801b1ba207f41208dc70582369c3c582b71b96189c055827b100e232c3f78f751b551e2e1128dc5051a1e2a7eecfd91b4d3f6e00d82cb1ba13f5e00d8dd1044a1c146e246578c5a3f622c2c5851b8e0a6c6e582bf0cad161614d8dcb0512006c6e882251b8a090432b82c51b4e1c1411bc05303fa161411b85830b16085c7eb8fd88b0b07f43fb87f911a2234c3f58805042e16147ec4657851208946e281fd055a0aac6ed86571b413f66055827a9fab154425d4f7b8a16187438d470783fa090411a42cb844a371415b8dc704820b2a21bc58b04750f061ca842b0759006e1e082251b8a3f546ed801b051a3dea00dc2251b8a3f2400d43178a7202c421b401b80360c5c6ef82251b8a1c1c7ec4437886e039a7ecc2251b8a006c18b8ddf0b7e0f040fe821d1fb23dea7b2cf651bad3f663f588d110063f546ed82251b8a0f0419f81fd0c693f5e7c587ea862f082c18b86c105ed3f5618982ad0ea20dba7e7c887108d22b61128dc505163dea38acfa70fd511163f588d1100608946e281fd058e3efc13c401b878208946e28d091a160084009814700360a241a783531b960a2c1468da11bb6039c21cc439088a14e200dc2251b8a36ac01d83c105de0cfc0fe8d091a163f3c1a78dcb115a0c446ef8fd51bb618d440388cb0fde086411f87130e2a376400d82451b8d3f5615688c58eaa0dba456c2251b8a07f410e87eb11a2200c13c82770c5a02ac32acddd0592369a1e0c20b044a37140fe83131faa0bd417985990b521adc36080131bbe36ac2df803b062208743f787f1119622cc45688c506ca0da414d82ad0e7a372c6ed86db0c4e12ac25686550782375a7d4c2590479195e31380a51f52195a7eac31305120d921e0c42507810a7614e828687a30f440144fd3872a12b41d54fcf844a37142df8ddf044a37142da87131bb13f361128dc51f9300ec6d54fc39bba177c3168fc28f1f200c3fb827904ee162c00482368caf02941128dc503fa195c13d8627055a376a32bc8070f1e205432b8dc70fd6)) (q (ReplayFast.packedGroup 6 0x47a7f8c7dd1126237a79dcf3b03a93fbe20b849c9fdb0f5404d4087859a0e32040c087010200a2412c8d910493fae24f83a1095d21ee472887b09a93fa637f87010b5512ee28184ba9fcf20f441d4fe591d221a645d88689e5b3cb47f1c51903953f86037818e9fbf055c0c648058ebe20142ba4fdd8ada0e047994fdb861e062a7ebc5e70c3d3f5603780049fa305540e44fcd80de062a2d3c5c904510a7e0d5871f06f2072414f85a69f9706e40144fc989ee15ca7e2c559097502d62a180b4918b04040fd47e1906220e447288930fc2224446281d49f870dd41a24fc189463f527dfc0b502da22540ea87e9907a1fa27d5c553091e16027d1c54309f202d47cfc18d1f3322343e6c8cf0f993e4e37e86f90b553e2646c88d70e893e1e418883911ca224c3f0889103aa14542ba435986b20752166c2cd11c53dae2b6837d1e6536862b185431b413d962b68f4d86fa0a726efc7330e6216aa6eec4a70e621b126edc4a31f2537662b5873507021dc26ebc10308d9375625185570975374625184ba896f0ebc25b4dcd88f6105c2244dcb8b8619a26e3c40d089d36ae25184b69b4f224c4484da189f2204c2ba4d0b83620722684c1c9187310e43e542c5835605b416281d4978705b43c74bc1864e0e4204fc3710719027604e800f013d2efe3f088e5119320c41c648c5898a15d2456c6df0dce228634286870b55226e37086e90b5521ce0ab859d893e1672438c7250e85212e28781a0908f158c42345a78ac6169a423c575111223942d3c7e111c6169a3f7c5630fdd17ae2a785ea81f706ec07d81de8c4313d424f8620902f3cbc409c38b1013224444988388ffb14f43fe48059112200e47288e28ffb056431b47fb91123cba2f5c3770bd51fde3af88e311ca20c41c547ef8a820b2c31a88d70986236444585748fcf0f3420447d191b2235a3c7c56506e606dc0ea478991b619bc259474d91163cba388c8771126237c3a1470790e2236442547058e861a7e2c78f2e8cdf233c43946558a9218de24f84f109663d5479746358ac61c7c165875f11ae23644734621896606342f6c87111b21f2a2f5c5630e3e0b2c46b88d90fc6239c2d3c1d509a61d7a2cec4b310e6233c3ec81c88b231d0c2ba858f9e9a235a2c3c4a30dce18e42d545858a361d0a228c6c70e85111644987e688873d3c0e4443991b21f5a21bc063023d0d661c582e98fc20b36472883085971c7c3a142c583920ae63f0829f91ca1f5214ec1771e6509e62b38f6a846f155c1d784b8846b107c79f421780f21fdc46887a0842b17b42f584ee80c3081c2f680608423168c2d3814705f1039e44987d080131f4c3f54007841202cc14e4005800e375400d8dcd044a37140fe80051bbe0c1c35d80090682372c15d82b7057a369c6e38ddd00a6177c11d87f911a6204c10b82ea8013006c6e680051bbe1aec1128dc5060e07f41088dcb0012371c16080e71b4e02ac13f88071196205417440098422372c00d8dcd000a377c35d82251b8a0c1c0fe82e9102e22cc3fe8809042a369c1648ddd0c5a177c00442158156014c21b827e8423006c6e680051bbe1aec1128dc5060e07f415d82b7057a369c6e38ddd00a6177c1748f87047500161128dc5042200142da8fa28423001c6ea801b1b9a08946e281fd0c42162c0738dc70422377415e82c9042a372c6d38ddb0682014c05585cb0d3e08ec3fc88d3100a09dc1448c388423006c6e680e71b8e162c2c88621044a37140fe862d0c46372c6ed820905760a7c7e68da700a608ec3fc88d30f12084419f82870142003410bc1431b5508461128dc503fa039c6e3858b003637343168dcb0576369c029823b0ff2234c40986231bb60a7c2c782e905fa2312073c2b705863efc6e54005800a001c6ea801b1b9a08946e281fd01ce377415e82c30592372c6e38da70682176c02980ab1bb209fc40388cb0ff608cc1208fd081cf16340038dd5003637341128dc503fa177c2ec8dc71bb20adc1608dcb1b4e0d04055827f100e232c40a821105d100160738ddb042a00146ee4215800e375400d8dcd044a37140fe82bd05860b246e58dc71b4e086402988071f3e08ea002c0e71bb6001c6ea801b1b9a08946e2821511a61fb440288130432372c002833f0e9e0a6c1b54005803637341128dc503fa0014144874f042e3e6c6d54005803637341128dc5000a0bf43a7829b06dd00160fe82e7000a087210cc1fd06820a3431a42159f4622940738ddb0d2208946e2870f0bfa093c6e840e7800e375400d8dcd044a37140fe8fcd0b96039c6ec82ad0eaa3e246e58341042a371c1608da7015609fc40388cb0fde0864127870f1ba108661128dc503fa086c10bc2fd06dd085600d8dcd01ce37647e682251b8a07f412282350fee23443f588c90435084e09180de81cf1aac2e58fcd000e375400d8dcd044a37140fe82ad0eaa19a431b8dcb0682039c6d0828b1f32201c46587ef043a084617f8fd081cf0ab435585cb0eaa19a431b85a70b3a19ac22180e71b8e0974388861f00c2100a073c0071baa006c6e68dcb068208946e281fd1b560c147cd881711661ff440480098476002413f4007844a37140fe82150572372c0038289051a0a2c1088ddb1b420afc16282c71b8e369c6ee8241048a02ac31685df1ba23764355821304fe201c465889b0e26) (ReplayFast.packedGroup 6 0x236602d84ee91a7190c3a248d18c9610b422b886310b5233e39e90528b0f1b7c2c348cd8ac24172465c32b20711c162a08704853f153c14f48bb8abe3e8a459c55f1f0d0b162b282c490e7152443947e18abe1f823c3c3030f0d22a62b68f5a913f127c7a9489d8abe3d4231bc53d0c6d22662a78fd0883b15a420e489783fe3f621e0c5b90781224e1038fa8910f080c7cd440b8496102a43fc1fd1ee9075e2b281d6846707fc11945798abe15e2175c20305d50bb610182ec85cf080c173423b83fe08ea13dc20104f509de100827684fb080413e427f840209fa1d4c39507510eae1ca83aa875b0e541d6421d83fa087222cc56108b112ce24f84b2895f127c25744b5893e12d22bbc55f0aed1d7e2b1875e83b715940ed41d38aca074a0ecc56503b11d862b187608ebb158c3ae47658ac61d9222fc56108bd11762b0845c88af158422b445b8ac2116a10dc1fd043521f6449887c8f7b224c3de47dd91261f72428c89310a11e36465878c8f87232c3e1485f91a621fa3acc8d30eb1210646988408fdb234c3f6485d9176217a407c8bb101d1eee45d87ba89ab233c26a485391b2214a42cc8d910b920be4728858904723944114799905e1e62442c82f11512126417884890af221c42b47b3910e1eca3d2c8870f491bde45986f68f8b22cc3e2488391a2220a20ac8d108291e1646887849053234441447af91a21eba37bc8cd0ded164e44e85929107225c2c94881913e164a43fc8990b251476442851c90fb220c28e485990fe1472429c8810a39135643e84d4882b214c20a485790ae105242ac85508291e6642c8414801b1e6400647918f2200323c6c78d00193f262ed823983fe08e27dec55f1f9107562b281d49f57008417c44b789fe155c25b47638ac61d8a471c5671f55224628688e288ff11fc4484f7d807a3ef232bc2010cad3dc61058f7c9e930c747b84dc58ad23d22117c205045d08b6102822c87730e641dc43bf87320efa362c4a70d8902ee10480ba829312a40a44229840a08a2115c2050455089e1028226847b081c11e45818ace160225fc4a3097d12e625184b8897b128c25e4423873a108a1ddc39907750ef61cc83bc88db15a423643d787360f5a143c209050d11be2b4846e88d715a423544718ad211c2239c56908e51dc62b58770844b08946e242f984160be217dc20b05f50bde10582f685e7082c17942f584160bd20f2c56d03c9077e2b681de9e6715b479941e18ada07820f1c56d03c53776282904c8dff1bfc6ee4f7384123dca79bc56d1e6d079e2b681e6a0bb074c28c8458a0b70f342408408a0b3192c207842ca0af105c22650558ad20f3427750538eb61c7c3c187430c2e1b1c38d5051904a1f8a07dc56d01f5413e060839f0c86112a3c4c6d30f1141362b38553090e1602825c54f1a151676369859ca093237c430c89310c11e2624f854f0f11411e43b88dea08b06ac0e450438ce21a4a805c71f0a9e1d0a2c8c55f0b211e263a1815f0f111c1e38383e2816b157c05a46818d0237622cec54f0b3934260bb8fdc8aeb157c2ba48d79a12062214ec56703d60a7241ec8d911ae1d0a35ec7730d7920ee2b2816d03a91cb62a481571a15169e10285a68d7b1af43be8bfa8d7b2fc48058bbd17de30042af872706ea1af41c684c310761d7c41e88ec8e571cb439585aa909b233c4265029a026063a7d6c4c30fed3d0644a8d0b0fbf20f43ef48e382ee07a4048819e91231a0c7a047d791ca158c471875e8d7b06c42a1855f0e4e0dd42ba88891116224447288d91126208c47187d710720d0c1a2875f0ec2342c0e590290406050c35e862d1f5920564658814a083150c39381b106f2211e423903f898a130c79d4dd78ada0f342408dd6a07b0e841f546ed8a061bb27a0c56d02223d02258c49f096140ee2b6837102020792805c77d201540e60aa9037a02a0e4281ac439106540ce2a49000a0630f141f44ff78a9a3fda817c1ef1ec540b62808fc4a0172fec8058bf1177a40b41af8be8a05b40b43b98c00a05b150c0d5856506ee1f84814502b82be07222cec15f0b391e5600688870f2940262a181ab1f7f15947df46ed8dda4022814c3290715409e0b6818c8977128c2ac84baa04b0ddc1c55023946a03345fa5021911623643eb81caa03f13ac0cf501d88721eda79fc1051e7d402e3be900aa02315348084877912621da3dfc83d0f7d1ee63e687b8a0371f24431c8e510c5064602080de8313064426281889e9b159c0f58f4ca033146c28981c8a02f0c240e45015831a404e3e688349f8b128c7e245738a86157c2078f350f6a1eec47288bb10c6223c22c84c10ae512de25184b6846f128c11b48b9917622e2808c0cd039d402e3b9900a9023128c2ac86ed1021402e6008bf120162e027e2c6e31f89402e1be8bfb037a15b45de900b064e0cbc1948a9117d205dc14e850f0dca079c0f4900901d628d45fc8f2f112a20f43df900f886e068a806c1bd0ada3ccc46281e6a017158c2a190050aed3f7e27a8fdea013128c7e2500782ee07a40d050059122224c41c8390a0073f9c1c7500182ae07221acc56506b13ffe08b81ca85d30dcc0b6838b05d21e3a7fec7d110653fee2a781551fa230e40c64f3b8ac63cea3fbc5630fed3fe60d88fd09fef03340e34ff5882e14e2402c55f0a821c7c4024ff3830e))) (q (q (ReplayFast.packedGroup 6 0x1e0a8e8c7830d621c6a6a4c6b51a9146ee35582e29a8346ec6a051c586724712097c1f7025e068a5d1cba907422e8a8ddd1bb0ad615b48e7cb8718ca47361bc8c449f6f3edc17551cb8bce472602c823ca38f189c13d51c58ace15b40fa51c3822e013c03a51b38e2a46ca8e0c4f7196d46fe39e85bf0d761b5a8ddc56d237646f61bb8375170946ee2b5856d18aa0dcc5cb51b98ad615b41c248158d76205417551b78fc20e328d6c051235946d60288238a367014c8d651b180a608ca8d7c053047146b62ef8238a35706ac2a181c6a353068c0fa51a7a04215da8d2c5670ada07da8d1c239234317fc8cfc88510013dfe02a811281a700e41d48f7f01a546760188f28a337055419688baa33314240f788e2a32f1b0417b51958c62199a33fc5010ab21b8c6d5446b8cfe0f4c235465b8aae105c23c865b076a111a8c9c3f90b8e01141df4fd98a163f628c8c4f70af1463e33c918d0eba130c2678575218e115a8c6c8e911d621a46d38457098215d28c5c543102615d28c4c6130e35461e38d81a3077b01142e383f90779461645c888ea30745bc4474fb58ab2156c7da4e999d0a3a641228ec0a303173c1155023a0462c6a8bfc7bf112945f60668120a2f7174c114507f81a2032c5224f13808e089a779c43920fd3bc61468e589ce3444c7fc4e6d84ca089a730ce6d1ce23bcc1878e609ce30c341858e709cdb3c4c73683111de1073e2e78228838b071428a81cea2f3116c8bbc5110ae945d629f8574a2e703ac0b481de9e5b222c42c84390a863cb28b8c04b097145be45c8696a2db15042ba516b8a2e115a8b4c8e910d23dd230dc4950c3610228b3c3cd08ca10228b2c49b046e126220fc41f0051458e238846f09d614d40f3423789fe08da31dd15903ca078c0be863aa2c31cfc06790dca21344242ff515f90b241fa8aec1bd03c5456e26f84eb080d03fe1ea80ff08d941468288342a2b306e40bd81e0a2af1b4c31b4f558a7a3d52832c1b920c9447e064911ea2ab1e944535153911602d28a8c04101c1453e207845aa29b3f8c218462182b2188283ec17d20f93dd620783c51ee9452e08081e4a29306ac41d51478c96450a8a2c0cd0a9a072a8a1c7250e8921f643e88de8c43151c31047118e2212ca8a0c7330ee144fe32887448bcb174c11743fb8a2615d21f8c3fb07e213ba2f1c5e50bc613ba89ec53d096544ee1d084b0a08f411c1654277815609da89cc1b10a9e072a822c543208944de459838aa26b055445d51338362072a898c7cd1fbd44be3eb88888cbb156c32e8446a25b055c45d512b82223d12894d0c708b9449e28586170801443e2a4910f1e5d44963e887e2a247004404c5121905e1f5288fc0cd018600361d488490019447602380de816f02dc0144085810a00a242acf6d10a9446e406827aa233119424d51178e3e1e2242fc85f0c01445682591139e9e02d2888c1570a9202d4887c88b08724112886c1570a9206ac5fd8443888602d2885c39d0a7110160318404a2132214006510780e2047a882c6d310e1440e2f78698a20313b40f34615808e08ba306c60d0c2a16aa87fc8811f9e0ea285ec0f1217a116a87ec0f103a542de0db90b6a1f7192c58e470782be1c1a084c1bb0212077a87cc6790e3e200c85d876101d60dc40f250f78356075287ac643073e113a879c7d51ece218c861d0c303a543c605880dea1df0f540878f60a1db01741eb50eb86e23cca874cda70ae9439e0bc809a9c7703c471d50e5815e037a871c7350ee143861e6846aa1bf222c83bc4390fa241da86ec5170861436e46f8da70aed020e041817921911be637c86c4877701241dd50d989da068286bc0f103ad43561e29038a1a714f427883a1210143460f390cf820e0434014508588f2105c8424fa191063e82866c625105d432e30985aaa193143c19d81a29db717547da4e9d9db63a741228e8ca18f21a444750c582ee0692861c4d108b143061cf8406a17f19e422e845b09a242f628c81d2a177200c431871f0cf21d74267845ca17319c43b8508ba1163d6285bc379107542d602483bca167411c39f50af88ae3f943ae505382b2414c85750b1909a0f92845c50b09d613b4203908b0e3542be2a381590da612ca856c4d1031d42ae060844ea15303ac0f350a78862429642e87daa14721a43f250a18e3e1d722f6c5ed0311427e28b875ca13b146c3af509b8162038a84cc1bd03cd425e26883e4a12b190c34b50938d8e3742233c63908ce108a845c6c7211542461e2845890bf217c452508f808a0eea846c5cb0e35422e1cf84aea113106429c5087820a11ba842c68308dd420e2a18575035622247b381d2a0b7024c285861d20b54206258860520ff222c2ba47078a8a0e8438384b08f3b1e7445e507d82f600a283dc71f0ebd41e629a8472a0ef40643a150758c961a5a839c50b0c3a3f667ec8406a0e3236c3a1506f8bde1c6a836c5d1077941ae20b846aa0d30f1422e50678a3211627aac5751eaa12ca832c17b0291418e1b881e6a0c31e54440505f8a9e21c282ec33f06d5414e2f6818aa09b012c2ea822ea073103c22b4fd989d21c6a7e8c71b073e17bc1f14fa9885a145c3a24fa38faa07227a9cf5301a93e6e20b846c9f0f14640e44f758cf2115a7adc61d08091bde37b85929ea71e343d54f519f3202d2472c0450971) (ReplayFast.packedGroup 6 0x19343a252bd80c6068a32dc47908d60e6c835446b894615a420b847908d6196a7fac5691fe94aee07890c390c63d9c28d851721854ae61db84b8a17f03c485f50e19082229284ac0f1217911d620b847521c211343389094a17b42f4268845ca56f193434d50e1882e11d4870524380de047a8bbc7e51ece21a4444917708b1196e32d9242a56b103c959c0f121854ac60e990bd0a2a218c4448570a2f31f947b38869111245e220cc4191f794abe1e984eea55b19e45a752ab82ae12ca7f4c6711fd21dc2954cdd1097e13fc7c752a7806216ec10d5295a52a0e2a952cfa704714a8e2888456a5433f9c1c8506d897241b46e8529f878a4644444886320714a768748838a5370dcc1bb8b4aa53320cc1c8529786ee2cfa94ac83308724062949cf2f166d2e861bb8ba0a52306ac1ac528f8d8e1412946cb2b02b22dd2945c6c71ba94a2644584392089213e4279030a50f0e8476a528590da1fa40e945cd8b9a19a2852d28324d6429430652838a9e194493592819fe21d127cdc47b1f3549fe36384bc8e23151c3884fbf8a823efa93ec6ad0cd5015602a8028a06b0e3481a81caa4f705b455a52798062086a0dfcb7316ba0e845b44149837e052293bd035071949d628881caa4e70d745ff5271887a0eea937d03524d549b624782789183220c460526b8a9a03440e552698922112a3e3c1430f8d499e6ea8c74a4bb034454843b5876a12fa0a0c1410286497291dd23b111549967f3838ca4c719443258bfc8f8f1f1c40c50d7836e435a930c0cb0395497e7c488328e7f10b491a873e977f2efc0ea50dd8c96153c06681cb0fb61f7c42e88e121b94976828878ea4b71f4c44352598a8e21c292bc72524121d0a92ac0f123e5494e23b8580a163124c13c4419a1622232142c419050a1902928c37318a53ea62a58fa8a49f22e446e50f381e2103c87981caa1830f0c860524d9f0613ba925c0cd214e4512924c3731821491e2078458a1370a2484d43b98b9a0ee2922c54b227d18fe26981d8884718fc21152438e6e14e28a3c373228d490633890e2a47f22dc34d523da09210ca7e0d2350865141627e8fc088fb14141e6847d08050f461cd83d0a4771f443a052398f6a047a91bc0cf0c9e10c291ac39f0d8e4792919c48304f11c460ac8710a4631c7c3928ca88f3b103c3ce522f86ee324a10bc40b00a2085a916c38b06b248ae419851b1f1148a62408f5e99b7103c431882f098e40e2651ccdb19460ddc6574cdb86e60de466d4215842a08f273bc5a90b4a0e7473b4a1d951e01c450e522790061d8a76dc04b1db51ee63dc811e869308041018348a44b13f47e0906d2195042e345810aa4473dcc29c522181e2116290fc055012d487690e8ece89b3174c15384d8a43b39640c38dbea437174c116521987aa11ca90bcc6f00de293a90acc4700de28fa909c58f10e1484632880cf0861483e4e089c5005146560e980eb08e545068ca91410ccd483629c86390d16108a8b0c7d110b2152c3289160a41723940cf51bd917220da5d0c37318a924fe8de893f1741451e2a5914724133ff41c647e78a0a11f43f3520786ee0d6428d87f6a1bb1d14306c51321b90216306850508fa0f342008409008a0212902c64b0e8147e61438597045d43661cd84a509dd407e327869685df0b0c15f877082930bbc0ba81489b8b135c27281a089bb137486c494189b6407a49fc37323f11e7624f854510a51e4e49f894100511926499892f0051164e3ce869880ff1e4c2c9407d80fa000403f43a38c920e8c216410b82163712901c95312ae00a2900c373147d25ae4b5896d005147fe1be915ca3fb0dd459f51fb8906160426d84df08da14d40ef513b8a8a44ea8fcc375172d18863698620a3ef152c8a3505389ea414a382c6d30e09215e1cb8856882b0e5c20a4799872e1e622f5c1ab0bd526062b589809cdb010c73643c180720f02840c4f10a7a4202865c4fd219547d617886fea2d719e48b58760a21f057c88751df8e3e0ddc42348278686209c412844511ce477a8f9cbbf03ad107e238846f07aa107a8f8cfbd23df223c45c869a88cf0f1422b40b98a7202e423343ef80b60fbc1eb48d1881e152c46851ed8b3a146c3c451eb837a15b4397855b0a7147a60de81dea3cf103c8484981894a0e6c28786fb09dd25fe4bd89811402193c50747118da61c424bdc97b0c9619444bf497b93fe19344bd51e589fa15446d551e387320e742a9848f088d475e24591d69cef1cec29c4e699cc239dc17f8e68a3c309941154f57a2b63d5a8efc1b723bb0de48edc75f23b3134c0ea465d8922197286bc37921ad19761cc839d0cb9475e1cc839b01221434201512787320e6c89351d58a7a408479751d384ce139a8e5c5010971471672683071c8d42ce2a390b30965432e2a884b890e7182c865474789ea21ca3a0c7410a261d1a8dcc64d0d2d460632085aa9ae700fc10d440b83fe102a6a8c0472301139e2e484d9808e08aa097c56709ce15b426c812f034135268028f2e9a3f048c1674d159a9234541468d1e9a930a2c1488d729a2334446a8828f1ab90bb635d82ec9a8335248e28d408013002410d47c38f86201a6a4cd491a8146a630c8782a34b172413580430455098613091ca9a93469409b856709ce15b426c91a89a8335241af91b91a8135262b585671a92)) (q (ReplayFast.packedGroup 6 0x224201535f837a31447a08b3a8813142c204531982ee4d7a44bc5b32631162e7d38f8b1ed2162c44b48a3914608e28f7d1ef0aed4e161c181110ee214cc29b847309d6079a7cbc3031f2d46a68d4871aa70705d491245ed865e055c03985ec9027204c05a5381893212dc24d45858b0a072a9bfc20b04120d6a9bec4a705f14dee216869107c54de6020819ea6ef0dcc62840d387c2034a46cc17911b10fce1f9805b07ad49e62df9278a41b15ac3b4920ca6eb0ddc0d5871f0fee4dce2698358a6e314041df45a784ce169a815c549205534260f48d08a6df375c29690548df316ac39b86e105e21be27cbc3331f2e4d2a9b6c02f0b620f8425683ab26d74384300535784c64d5a9b4c2a51cd945362a780cd25ca237c3ee886122994d9e33c871f20ea22d49b2c863100640e4267875ca4a7154c92952bf8a9e4afa2c7c58f22e9209e39381b706f2209a88ac15522294c862a793208887055422141a78e4a069a94ed29d071943a626190e891830cac46086d890371b1c805479ba0be0b94363832482831c941b981b70bd60a7c2a7882723ba0504184934b0d76235440d92e50f3616dc36c5363a11216aa9b0c111259711dc965535f83d614240d0535d8a221a5a912c33910954276997888887f720c41fd87e11006130c84e503fa07e47744445101a2021dc28c0c3771166232220cc4f7078a1062836c8e520d943fe2a888e5244923160f088c503cd3ec61ca90fe95a71294253852d0a5e4602531c5bd1f6128ce6ef8770943b2874519807300da298a50eca1d15a53ec62568fd31f621b729adc6b71c6f12b47e98fb10db10866182821890ff04d4072421990fe189c14687eb1f16086413d80ab1c6d4d6618283091d294d5e152831f045109f6313827ca6ab179c02f40618cbe112a02fc061047a017c27751b3a366086a43fc28d10fd4d4e6f386db1bf146ee15691baa6a30064008809aa69f0064008809687ff066c1ff809ca69b050c0b1534b8d760baa3d9c5bf062200ec10d40f78156195c07b87b310154d262da821aa68f090410d51638222458a95ac37705893f8627d8fe0825304a40dc81de9f13192c2a7871f1eea3e2443245ed8bda44ea873c8631ece06ac95a476589061d927dcc1a121ce067236dc143095a1aec0b18fb90db54b0e0b192c3075942d62e890b4a68b19e49974ce98a9a153c674534388724d064458576a67f07b47b1533d819e4bec99dd17f02394ce67d387d3236a163417553379e9e412a1a0cec71d520d0475c422d80861724116520b8a06482a779c54b019a3bcc89c53358b66102c1d488410ff14cce1368197012d0fa626284d107d14cc62818dd08faf1c7c1bb81ab177e0e3426987d6a65f218c401845a9e730ddc38f87611e7220ea996c54726154cae1958620a653153c3e8928f10e14c9e46a928f20bd4c968e586eea3f30c64150834f263a0be401091f89cc7398c1848ef8a6473a5472384ad1d154c860aa82c4a567218c7b392b2a5f714fc2bb4511916a22f44318da70aee15e428884c108ad427e25184a70ddd025630e80950fcd116e22e845b099e427a942c0b523f722547f38fe586ea0e323b2c10323f607b4290852508da13ac0ef445fa12a222497d928483b307640eb84d109a6146428d845f1fca1d9298fc17703d60792062c3950ff21ffc42087590f4a0ea40628078a63b004c008834f05420a1c2d182f8a63700b42d7842b26330f841d4531783562efa98ac339200d40168028576a627130c31a531186ee0cac1c5530f8a8615d2986c0e51c054c2e0ab82c4a5e706dc1b981d6a4330ddc979519582d213ac8ca410f821e486288dd193089d377e30886091bbd40fe0db8727207e15e23ccc79922354bce4018f6725e54c266548679194942564318f67212945e63f2917910d2130422e52858aee15e42889284a60f15042bb50a3a0ce222485153058a824b021dac6e707694c0e19582e8927f2e8449f51fb83da47ea89ec4f1227912be27884aea27713cc89d51df8a82477a383c4f30e0d161e2c384b68b9b17342245301899e1d9297fc68920d5484e2a0921322d947760db88031ece1c9c8ee52fd86ee19e4459522186ee3232851c0f125de15e428a85110982075c8519220a50b131494252fb8a2a15da942c0f1250a116a97cc6fb25ef1a2c97550bd81e24bbc2bb837111121dc47b388630ce242f2932d26511294bd60389030a5e7075c0ec851b09994bc61948390a5df15dc8338888a5db0f3c20051778656318a466c0f109ee3ef41e2888922ee218c46652eb86fe438a8ecc32720dd20f641e88328faf1f5c41848b39ece200c3b087630a364762082c67102090fee1bb8831107222cc4018da707f61332974c3270e352f864448576946728cc0378be0a5cf0e741cc844ea5cb1c7c3a24fdb9fb6063a971c4a9094e0bda970c8b923714b7e46086d6a2d71d8c267916a8507463c55640bf850602fa90cc4172431233e28588cea5bb14046ea48818d921b3c440506790c63d9c07881d903ae134483352db82da076296cc4f922d94b5e36486cf20c14b563458c4aa5a720242bc50438bde410a885c4a52215489e9138888a5a3113c225841709354b3e2a082caa59b17442274105820a11ec965c41708dd4b262a092c7a2da4b162c78744a5871f1442244af8a7a12ba960c725257f) (q (ReplayFast.packedGroup 6 0x1bc4269939289b729343bc8c970efa325438f8b3b021a2acc0ab854909b631dc06681c50fbe23843a2835d24c5136e3e78c811ec213ac26d47cf8ef2325c3be8c950e3e2cec283810d156613d40ab854923d21f3c1be909902d23f7c3e584390c0a1f440e284b1209e1d123e7c10d15660c9c1978bd5021a2acc27a8b3b02ae0df484c84ed1ef631b4037816909da062c38d87cf0bde213a8f4c57f23fd44862b18549093e06c43968727224104a60948c89149a323c9cb8c511676043455981570a8613e42ba888d0f9a222c3028c6103f647a40b484ed1fbe4e4e193832f27262f529d9c06300de01b49c58c6ca72f2cec0868ab32723055c2a191df89f23d042ba47898362451237cc3e318d904a66478a4d16760434559854309f215d4445843903f604a48ff8c5082531b1c59d81b1228a4b7463b410d82521be40868782853b06ac8ef410d821a1be464a8c610252325c59d81eb272104360869397191104360948c970df2325438f8c611676153c0868c1f0f121b4c26185eb0c6a2e4c1b88375053a31429cbc6f9192a31840948c9716764e4459d8129192e31840868c1f0df232549cb8375264e4ca44118833034e0e2c180830320964ec67f8900a8df31be423853979eca314237cd3a31676150c37c8a4d021a307c797815f111610e468581c5272e314237ccb3b0efa323c0868c1f0df22e4c88793a3a05a322237ccc610efa1be464752198faa10e4401888b0ebe3f962618574821b04347f28c9524322e4c9c6c1772449107e419838c821b0434647857f083d48666308b3b02521f5c64b4fe5821a11c63be8c8e821b4e346288129192e107c6308b3b0a8615dc444847101d648645c981010ade044408681071fca126a9c6c129192e318459d854326f347ec2bb4fe58252325c6308b3b0a8615dc444847101d648645c981770292483c0468fee88e331840948c9708e229349c68c511fca2e4c1bb9378a71b04a464b8b3b0a8615dc44491dd27614de62388a4d1676150c20f857711123d9c7f28b93035607540b4922502723fbe287833903453f960bb81e923d115562b7878288e304a464b8c611676150c2bb88951fce3f942388b930a1b05dc26dc37d213111c608a8129192e318459d8543083e15dc4448f670ade07441bb81ab20ce07540fb88b3190205a433884710342136c2868fef08e511c66308b3b0a8615dc44a8fe7064e0e3a20fcc610252325c59d89c1138a15546478543271a29349d98b9303ee0ddc0d5904125de477c6288c81192a05243768c891e5e22247b39219116607540758671274605a4238841f1bfe136c9bc53b398c215546478b3b0a8615dc44a8fe7013e04a464b8c610aaa323c59d85430aee22547f393b31fcb3f9462853b38aaa323c59d85430aee22543df83390a1e05dc9c68a4d213203ac807538da71a4ec698a8b92a73f4e3c62853158a1e4c529c6cb3b18c215546478129192e150c1bb900787f60e322aacc610252325c59d8509271a29340f785810aaa325419c900727231f5c5c9538d98c204a464b8b3b271a07ac5c9837703564e7c63b93b11ece22cc0eb867101d603c49c853b198c204a464b837711914e7e9c68b3b03d62e4c6308129192e1534066939f275f1df464a539f83560ddc0e587d51ece200c87b84d320f54e3659d85090b02154c63b80cd022a37fc15580e4a077022c0d148918dd64cc2094c12918c11be60bb81e901f627044e286f9010206e409381de8df3224463684f703d205dc81d8b3a82532cec3bc8c8f0df205dc4e089c5271a4e7c52681e9112231b427b812920770674193903b231504a60bb81e901f604a4040539f8ee62cec3bc8c8f0a864ebc6288577111610e40d881cb019a31dc06087d11112157c37c8177192a1c9482f86fb0a1e1d14363939f0c863744644849f205620bc60f840d0672113c0d191930e354ebe37c8177070242640758b3b0ef2323c2a193a58aee22543df8fe70a1e4e9a9c6cb3b0ef2323c2a1938d18a21be40bb8381213203ac6848a4d274a4eb699d8576a74b1be40bb938d18a20e0484c80eb1a1229343bc8c8f274a325428793aba60e4ea644a8fe70f7e4e9e1c8811f064e4af29d2ca4d16764e5e065836117f94e369cb938ca7472cec065836317f94e86075809f03cd4e5e59d81b10ef2323c2a1855f0e4a1bec287939f260e222444584390fa244e43a2905f0182190c3638dd11912127c417840d08524e5a9cfc779191e1be40bb856b0a3e13bc1e185250a460e0c3b881e70ce203ac2348c8122524c1a879c1ab019a43ca37cc6f90ef2323a9cbc44d18ed1be637c938d8ee6325237ccc610df62cec5c98543035627044e2938d09e216747978c1f1112222c446886308721f4442681c9272e0dc49bb90e30ce21a1c342868b0a1e0ce444d8c810e3617bc37c861118da0f14233939d8a2e0f8c9cdc4ad0e854e5e63092651e5d4e366308b3b0df62e4c2a181ab272e29348db8b3b0a860dc49bb90e30e6a4e329cbcc890a062cec0d589c1138a4e6c1b8937721c622b46ea8c77272e4c1a9cdcb3b2733150c0d591b6a72f222c21c926b05a62ff29cac0eb02314e4e0c584b300de1b1c7bd8c6ca7234b2c640538f820247fa9c6d0bd0d1632029c5d07317a94e263de8838a0ab142c82a538782ea212a9afcb3b0a864d7c2ba40898762) (ReplayFast.packedGroup 6 0x4540868ab31676270c4df8c950a9e131c644815709ea04a4647916d1112222c4468863087218143e887cd203241140e481c509621d1428c81ad035e030401c839f0c8610ac63b844b08f6122c6408c6d2122136c3c687b101e9136e027816f031504a66308c95098e3224094855318ee136c3bc8c97021a2acc59d81570a9e01a495a8b930eca32042079121273d136e2bd8129992a01a463084db03da04a226dcb3b192a01a4630810d1566131c644850702ae3d8c4718c6d18ee17b489d83a117aa21d4337885d11b64072263c4c7192a01a426d81ed18c204a65c981291676153c0868ab326ea4ad4195883b183d136e26384fd00d2238c63b84db05a601a26ebc16d03560ddc79d44db992a2cec5fe84c70a9e109493180d10cd6204426d486da0921d12408c7db0fbe217447087450e82145c7e044db96760344212855100d249ac0d58b93219614140f6933f216a380a263cc95191e20440868ab3167613e48b6888d109a222c3e884391112155c63b85250a46157c2a784db2022325c37d8c6110da2e4c8108bfd098e0c9c40983710ee219c41ae868b18a232040d8872519b5131e59d855718ee1404375902117fa1bec38d8383098d1be6172821f0649131e2f7855718ee148c2908b3b0a9e01a43b8867106ba31440d8872522721d14215842919b620bc64084c71bae1be2810d26b0a364912436c10d15662cec27c916d111610e40d5900924d621b49bb5011821a2acc27c916d11161f44630810d15662cec2a792e5250a404493144db821a2acc59d84f922da222c21c8069183e055488a904518a22e4c1be810103ce05a426d9134a03b3ea416e92629023323c64a8501102204345598b3b09f245b444587d10872153c60f81552032404e84987429fff15249554ff78aa213f44084f458cde146c8384a4d875e100244fc1c5113b10e494c43878722404c0c4406998c20e1c0348b3b021a2acc526877d0ef2325464b854f2016237c47087dd1fce213c60f883b038a342c065886d18a1213e19583909077141c0868ab31676055c644855110231bac6e8478981861e1441f83ac8b0b1bac96e43878f1201a40868ab31676323c2a180b511161f4421c8a4d18c207ec1c38c1f0b0a31440d881cb01962ff41b188711929161659d854300d229341ae835f17fa32540658584870f04345598b3b016a22547f3888d0f9a13e42a181551ce23144195818d02d243ac1c347898f1231dc0868ab31676323c05a888d0f9a222c21c88891ece13e42a18a4d172605b40d5883b21fa074c64080eb1e8a31b4037818b02aa307c0e580cb17fa31841ae93768f1304345598b3b191e02d44458439149a20443c48c50902304345598b3b191e02d44458a4d019a10e40e2884f00d204345598b3b191e150c27c80b5111618149558c89149a055460f8811192a4584436c35d17f9213e212810d15662934636849d00de213c4368041000921b60868b3b149a109424e80cd10d9213e5268b3b019a109424e810d109e0384436c1fb1bfd213e526810d156631b4037801900220264002447d873e12f2034cb3b021a2acc5268069172605b40d5884f08fa323c2a180b51112222c7b384391ffe074a23eca4d021a2acc427806f18da018c0348b930d8e11f463b81f11bb911f659d81ab021a2acc06685051912055c27a889f09fe0e7c3ea847d21ce3202427c06917261b1c526886d191214145268b3b109e31dc066854d00d22e4c0d5810d1566323c81080b4909f29340348b9310da213c644486d967606ac0868ab302da15240ab84f503161f243e587cd1ece10e4302888d21fa13fc7fb84b1016a32040608c77073e323c20b855308ee112227fc54902ae071a006c549087218140e384b1035a06bc2de800c830b1bec7bd41298ef2325a034c4ff191222746478069183e1b4c9d74069949a04a427f8c8900d22cec0868ab302ae03ac436818520230d746284185821a2acc59d81570a92342c0c287da90db2cec5fe80cb023e102680e81c4830b1eec08f406998c229340868ab300ca01bc44e8c8f09fe322427a8b3b02ae152436389c3137e01a420487cb0872181480884b10b7a447a034ca4d021a2acc0378c6d00ca01a4031889d191e13fc64484f51676055c2a4812901d6270c4df84d102d60614950886d10f212c41cf85bd08fa320422c840f08260032808c1c5167510260868ab300da2f540378c6d00c613d459d81570a923f7c193861d1ef647a4274839f081212c4243887918ee1f7c808489d821a2acc27f8c8909ea2cec0ab8549025203ac52689c3137e15bc7979081272e222c44688950b7a314421c87cd0f7e413c44e81fb248601bc032911fa23e4e4e0d681c8a4870434559818b02d23daa8f4c10d27662aca44ec11b113a01a40378065035a06bc006504f967604345598a4d09fe3224797888b0872055c80844ff825203ac9478111021a2acc64786c7167629346409381016a22543df84ff18ee12dc9218c6c89ff04345598b3b016a22543df888b10b2222443180cd081e1f3c22c91e702360e7c1e18c6d00c613fc201484f8d8e4b7226dc32b18c104a636381290a0a136a3e7c54d019a3d2a26dc129191231840868ab309ea2cec0ab85490d8e29343bc877d192e32543698c1f09b6314439683750faa1f6421c88030f9a19bc419907b0716))))) (q (q (q (ReplayFast.packedGroup 6 0xc141888ea71d6e17441b3804906de0d947da8351062d0d9e3a5835306cd01d60248031051201d410d43bb84a2093475887191d5101d63f987a5077601d408a8a6701c90eee0278e33042702bc109407d841a1bbc126830b254e1fcc3d28fcf00c606740c3803b051a0a446fb86430512271436c8b630b5a01241dd807b00fa013c08a90e51c650eee14682911bee190c144830b030e093495387f10fe63f3c36c8b630b5a3ebc1ec8a67051a0a446fb85bb15360eec32884ab0db92d8e7be8eaf15b3109443f49c58dde061c185824d00c6067495387f30f4a0a341488df70c8627147588eaf0d662a84326874f1545299e21e8eae938b018c0ce8a89007617bc13989c507b20f842d68eaf087a42d24e2c07b009e0b0471947978b5a3a2a377ce87051a3aa22f2c28922f6174c2f28615047e00ac0258043138a1e5c2d3825504c6299c7598e591dae1bbc90e8ea1040202941ca805100f61e843c281431e923b0a533c28f1c963ab47588ea91d2e0f8498d818700a221243d3807a938b08fc1448de71c0637f46ce85a704aa098c2dc8e011bea37ec1f085db00a2061c03d87a30f4e231e42088850752193c2ff46d99d6e0a34772466d9a720a346a545ad9dae0a3475645599de2392a0b2ceb1051a3b8204fc09f0512059414682890ab1168e2ed88a28ab303943368e0282cb03946fb409f8512027c2d1828b0ab1027e04f82890db21e5c02182651cda224c59d8f7905fa0c6418f85ad02ca0a3c75b8ead0783392c7538ea9095a1e1c1e041659dae3b9472c8ec31d9e00e40b247979b7e0a3c6d946d9851219b20b2c4ad0d76050c3c386d9075a231c068879702c9224e02191e08b473a0c144828f1125027e144809f0b460a3c14588938cda3a422d1c09f05123a0c2acc2910cda3aca04fc559013e0a242d1866d8ea249f22d1c28f1db600b403182891dae168c2e9832326ae169c8bd921d1dc21bbc11f82550b663a842ed80510b9f18048aa807a8b470a3c72c8edb1dae2d8c77245598b9e3aa404f8edb1d5a00b403182891c9606740c385590b46271475b45599db63ab4759866d0b720c8c2d3917b047e09542ac45cf813e3b6c756802d0512098c9ab831f044e16542e485cf001e3ac475983e108564cd44498e96944b467c3004a1b9f4e102a4e2c4ad1492033c56c466d80c606747598e4b1d6e3aa47568187085612b456c45599d663ac47568e9726360f842ed936a813f0a2404f83230f15027e031809f0ab219b2377cee107c23b5a2acc0d105124aa42ac8a270ca20dbc18f819d138a49f490e466da552148c29285590aa2299c512828914b20dbc1b58319063e0d6c0ce837114360e3440480b4813f0a2406580cf013e1564954409fa552148c292853b0aa22d945a6836b06de15dc18c889506b63f9c04f45a38b9e0c8c3aa917b0cd619b411f868f0b461bbc30c84ab1d6216cc1f083ab17ab43843014b63895a292406580cf16c52e4e14480e48d871b0c17c4b3b86461792559c4ad007a050c35d83091f75271650a80cf14e1135604784d4938703c40d580cb023a1ed43db92b3087249d21f4c835109a1f341f48fe09383433c45449bf865644d246dc7ad01a9232683681a291670ddc45948758a8606c406591a68997132c2648f3a88b71fa447687e510d203c433c845a8ec74b2c3388762899b239c3f18727099a1e3a41dc37523151dbe02584be8e5707ec0fb817721310b162a4815706e60b1235cc3770cc347744644629836e2efa26ac50f09a917b620792108ad3427479744d586760692263d17f220d11c60d58bbf071a134c4188833100610e480c875e8807153c89f43a58a8604a606593ac81ff055c258400d801a04a459d810d1566055c9d140db8efa04a2006c129001a11c2063c3772011003609493a3021a2acc59d8f51021a2acc59d800d111a02d2006c10d156613e459d854300d219bc258839f001a3204063818b00c6036c63683cd0902142c20140db9676150c0868ab309f212c41cf812900d227044e2913b18ee02d42ad847b082e222c07f84490872030406d80d9038e46ac01481b1172612a48f58c50818f15a459d8543021a2acc27c84b1073e04a403489c1138a05b45c98103018e31b489d8c770ab611ec20b846f08da03fc22484470bd2138406d80d90cc21cac7e58538818f01a40868ab302da2e4c08184d302d213e459d84811ebe4d7c33881e706e2031c64b876f0a164dba063d2270169003663083a518da2cec2a1810d156613e433784b1073e44f4363800d1fbe062c193832f00c64e2a006c10d15662cec05a888b0872150c27c866f0962003401c81c4801b0434559816f02d6222c337913d1676150c27c84b1073e31b426a85bd025201a44e189bf098e31dc00683a90916030441f844b0f0a19940638bfc898f222c21c888910c604345598b3b09a205ac0b7903908b202a426344d5821a2acc59d812900d21464206840f18ee156c24584490182444c27f43a59676150c0868ab3016a222c21c8f87021a2acc59d80b5111610e44448863078a150c27c866f09620e9489e85bd08ce424426d80a92726131a054c0a3015213fa263c49f1676150c2af8069022a043455989c3137e1e343d884c70bda418435c84d48bdb150c2af862909ab20bc0d580f4898f13e42af85dd01ea05b426a412980d2) (ReplayFast.packedGroup 6 0xd4c1d441658bb21a447e78164827f002409f8daf0463092c1b6413f8782176c004805b051e37cc2f785b90c4e0a2409885591d0e0efc71780e5084a391c02980ab04620e541008fb107521adc41f8fa70f0a3da409f81431d320c4c17b4559851e37cc02085db051209241fc8f6909cf439471743c180120d4e01e8e46842716e402d828f00120a2411f8353005600cc22085db042637cc6d7813121ca0f0471742138882176c11f85b9051e099410983c1944a3da21a9c3530bb6163402d828f00120a2422083c104c6095474d8df5008e2cec752809f061e39221e0c00906a6176c2ec84e686a715641e0823f0b72016c14782890b4609546fa8e310c02011c0578123114a038c42083528b4700242ac83c11c5e0b047404559847e0fe42dc805b051e00241448f690ab2229445388410f4a0ea42128441009e01e408a85a304aa03946f945a381ca37d22acc23f0b721802273ce8105863a4a220c4411b6209546d7444184b6099474043f98b721fe44638800878308fc1b6805b051e0024144821304ca37cc71783bf808204c48724213851236bc6ce8da5008e084a1ddcfa723690db62ed83e1006616e499a840b0c9e468218bc6b505c5085601e85b9032a298c71b8fcf0c9a16340b2c8a70bf5027e2dc803304a6027c1d486510c9e1b5c4618602813f21147e78faf114e1b5c326860280b7027c75481651d5a016c0048e830c860a2418f85e504c63adc18f8227055e08a40078013008637dc2ca85990b92392c6d9842b1d6212b418b8215049608f474b4215978e12dc5e4409f82ca3ab42dc805b07b20024741864305120c9c10a836d1d6e027c1138229008617247258db31eae3ac41878253030e2a221b6c09f0bc9085611f81651d5a16e402d83d900123a0c3218289013e17942d3936904aa3adc7588db31d2e176c9b68e4a832b00f47e9409f813e00f4725416580123a0c14485d502ca224c6d94165832a0594754419580123a0c02582890baa0c7c117416580123a0c1448f7902ca095474b416580123a0c02582890baa08bc17e8f79047e016c1ec80511c9600bc0c3807b0f4201d418c8ea680eb050c99c405b80123a0c02d8db300ea08fc12a82631d2e3aa40b28ead00960a242ea822f032a0efc96e8f8e8337050c7cb419585fa012c2ea83bf09560c747258ea7005e061c0a1934d26721f020b2c0091d0601d41338eb100b616bc13186431b660f84019809f0bca066c75b409f8646027c725407580123a0c1448f791d5a059475885a709ce37dc191842b1c963adc03a8f7c82cb016c6d980091d060a247bc8ead07c200cc72581651bee10ac98d8195002601d48bd82291d6e16642568215062f0c2417b8ea6842b30d461985570edd066e7258db31d5206740c3830f153101d61918074832b089c59d807580ea3ada0b2cf791d5a16e402384d9044e027e75b8fd300eb0c6418f8ea70f0e3aa202dc0091d060a240218e6d112609942e985d51d6e3ab402b8df706320c7c1e04057826201369a880de8013190c144866d0b760a341488d3b1bee01d46d980410262002413682e30d1e015c04f809b013a013402d8059033613bc74b870b02ca09142d1409f808204c4144809f01bd015e02b8195012d027e1ec826d02620a24171868f1a7619b400c80af269e38cc0ca819b0e32059404f82450bb6014c8d14009851a002401d8e4a813f085474b400980120bf410686ef051a01d46d982911bee16ec3218289013e1fac3f987f51f4e3f3c442836d02ca093c1dd83d9062e0f6414680751b6616ec321864f07523abc1fa85ac87770eec12d8e970bb604c402080df015e46bc71943bb8262010404d804d00b23f2474b436d8b760a341488df700ea36cc10686ef00120bf404f87f31f9e04c4020864304e20db41dd850f1f710eee14680751b660ff4757436d80820a2404e934f07b20fe4071879706a710941d4409f84364d1c1278e9704c23ac203ec74b0eae43c2004c20d0dde190c2dd828d052237dc03a8db3001204c40208d3b0cda0a2407280df00fa1104058874906dd01f614682911bee0a2403a8db30262039402080df0836190c223855b06dd00262ac8131008234ec336820d0512002436c80e501be109421e843f004202c43cb8f7d0f0e3a9c1a986c2801304c40208559061600ec69d866d0512039406f843d087e02c435f874b06da4c9419f83530b8a3a9c0b2824f0012221a03ac28d013e01d403e8e4a80eb083404f86ef049a190c03a879700620a341488df70b760bf495387eb0fe63f3c757813507760ea444b83d91d621acc72582fd1efa3adc2e2831b1d4e050c99c8e970ba309747eb43bb85120d9e21280e4813f0a341488df70512027c13786b107760b8a04fc643041a01d43cb828d052237dc0b2836707761744212809e8ba30f8412880310b762f541d443bb826a3aba1b3c643041a01d43cb83e1051a00c41488df705121a3c3278eaf026a0b8c12c93351d2d0c5e2ff85db0bb23a5c1618eb480eb0a24321828d077601d42ac81871d520c8436c83110f661fac3f887d31f5e0c5c1898ea705da0cfc8df836a862f1ecc3f587d306220a341488df7009234ec321866d05120dbc1b2833f0e5e0bb475383510ea60c5a176c14305d90c86190878a80eb0a34725828d052237dc69d85bb0c8619b4144807505fa)) (q (ReplayFast.packedGroup 6 0x426234ec77d17fd19b60aa83868c4f04448424615878a1c1a301c4ad039117fe7ff80ff0b7a4b7a2fdc32b252117963e4836c8bab1c9c04345d18c8642aa1a0c34125f516b606692fb1e9e07122d1c8b30ff516560bb81e91ed5156640188630cf245aa273c37703b11366325871f25ca19e4235d36511a9110643e91f6887f05dc08081de87ff0e44193931883b319e422d80f103b10fe6325914c87bf43e446a43db822247fa043c0870ec10f0638a840a81b71e0406d43ad86560564813436d89f63f321b3d08f03390d4e0d58746857306ac82282b903a90d067a7914485cf3a7c1278e8084eb30e40c5423d98723f7a115c033112d089600f802702fe43620e9c1d3111213142ba421588724512109c55708d5066e01180270386442a0c1c1ab0b3905e68bd876f044d04fe2a4930a80b706ac0b68ffa809b01bc3dc8fe08097170c34e8668801f0c0c9a540098012016c147804b1be6003c7458289009901f6403827e809701f4007805b051e0a240258dfd1d92011c59d8ed91daa04d4729813f06323af40a186b505c608fc1328f97030e36e209fcec90512011c59d8ed9026a394c1878d451a864da46dc819d030e1ad4550864f0c9a2a6c551843f0e9243c2025c07d00b6002402582890baa08bc18c8f79047e2cec147889302f200f46ce8dfb1c0e379c09f8df882f33b2c75f8edf044a395409fc187033500f609a803c80fb003c02d828f00120a2403e813f1bfa21ac7bc413f863e185415785d51e8d01f66f98e8b009b05e4746803d887a0392007c05b051e0024144800f007a013418f82630b4e0abc700404d9be63a3c137813e807b00f4031800f00b60a3c0048289009a37cc3778e8f033a01f4740825d027f3a34359813505c501f609f828f1be600cc1cf83951d1a391c0c38d371a6a0a2409a81831d0a01f474a9323047a0c3c54e407d8b8a03943608435087e4c943a5807d0a72004c1a88f708307091c0a18301042504fe723828f1be600cc2dc839505120bf409f831b0b8a3a140a18183107e3a34359813501ca10941d483d90ba23a0412382138402014411987f91f0a1d6413a82e68307028471782c11d02091c99c413f851e37cc1cf8289264604fc1cf93231d2a391c0c3828f1be616e4144818302f208f20c1c18315ce19343588ae4830721147d782fd0e7a1b720bcc1351d1904fe01985b9075a2b6474640a1840202ac0278784809b00f4007805b051e01347008289008e2cec7718ecd0066018c1cf8e57033a061c18784ad013e3b0418c8a9d1f0212fa04fc4ad0b72027a026c03d006616e402d828f051202846fd8de70b4e061c17e83230632381c6fc84ad26a6050c02640a18512474a04fc1430db6013632892c2807b003c02d828f00120a2401e804d013e36748e98dbc813f0a248d280431c023b3459d936902623b8c18c8e57027e3b02026c0091b5e00240078e8f0512016c1478df304e204c4171800f00121ac4747403d813e34d469b8df31b5e3a3c136804102620ffc1718617013a026c38588d8801f016c14780090512003c1ec83e1007a013404fc31f04c60abc11380431b3901366f98daf013e09b4020804c80af140c6d5403d801e0f841ec805b051e002401e8e471b52379c1328043026205e201ec00f07c20f641ca805b051e002401e80571be636bc04f804103060284742831b1d2a05e41478df31b5e0104144823f0882139c2ed85b900a63da445187f90c9e21047be40a18512050c6d780410402037c87280a126a238bc11f844100a6176c3ca87ff1ed1060e004805b051e015c00783e10dde0e7c1448183051234d469b828f1be60f8404f8daf008201f41b741839be6027c74a9323047a0c3c60d4057801e0f6c1ef83e1073e016c14786430512015c2f28213095a084c9b48d9d033a36dc6818d01055e027c30a830f042a060c11e8a49045604848c487b50de221ea11ec4bf0aae0392115c5010a0e292461d812122fe15e210acddb1539084e9b48dc280af003c1f083d900b60a3c14483230426370c02b8e068427003c1f083d900b60a3c14482131b6e37ec02bc2650086015a109c4ad06320bf401e800f07c20f642dc805b051e084c6ce8dff1bf2099409d8787013a0eb40c0865126a5084e023809f027e36d41328179813602740bc884a827f12b401e85b905121e1c1b383ac813f04c409a8dba801f084c02d862704020a2409f800f008e0abc26c822b05fa0c6418f8595013e0efc1a991c906da176c02982151cba3b4401e824907f208ea10ac5b9072a08547268e4f0d76176c124885e813f04fc109800f055e0c7c18c82fd09b208f46db809f1b8508f609f8213001e0abc17e84d9047a08c41b6423d842604fc00784d9055e0bf418c831f047a397404f8e4e847b084c09f800f09b20abc17e831f05820d4c027805b01560b0c15f8033063216e41ca8201047a3b147688ee70286094c34885d9221108f609f8213001e0abc18f831905fa16e404f819506823ae492d883e801f016c109813f0b720a3c32182890782179411393690452381c0078d9d0b2a379c0ca883f1f4e102c11e8df487830bf41918de7042a381a04fc2151b52393435d809e86db392410a8ea486a738f410a8e2c82cb092c74d413f80b60a3c00482891be604fc43f8e8c827f002409f8e810b7210941618e9302ca) (ReplayFast.packedGroup 6 0x19242b785ff0eae15dc44584390df615ac0d585d1044a140448488a3136917460d5856f0bfe26b43b987770aee222c44488630df64bac338837f0e6a17422d4c28106fe1cd42d480271175174628884250b52009c00689cb0e1646e423389790a2e0a042e8852511770d744634757a71e0e7425291eb037a15bc4d681e90eae246437d8735070237643a586710aae231426f8169124a272c2b785ff002e009c011801f117623f44a287930a2246e4995892906ba24aa45dc577111e22e445d891f123646e427891ed11fe0d7448048bb917646e400648bb926e22ec4bc832b06ba262249bc15702aa25f41ae898e924b24dc48b89f713e627bc27c815723da18dc896851113161b1c193835d0e362fc42f7864d0d2524663ab839d094a47ac2aa47578eee0e640f4856f0bfe0e7425291eb123249a432189430aee222c21c87d113964b943a289250eae40624a1c56f0bfe252c4a69307123b1c7c962491983d2005c0138023003e03044848649016a222c21c81c502ae05544c4858513691d5e0aa8757133123c60b680f122f24ac20e9c543035603c48bc909503a5234639a8381037a16a4013835d0502231e17b835a91871bc43ae48a38a86400244bc57f1cf517462a78399073a10e43e881cb0ba21d1242fc1e902ee217a443c54f20961f7c470887090ff1c9c43ec3750cf2021a435d175218e435242fc3832295211e0f4914a908b3cbc446884d1116216429e84f7078a103c1d0937b253d11063928561081e1102248c40f0a9a49ac06890a680c3124406e80608ff707b493647e580de26a23e0c5110d31070e078872703851d5e1cc81570eae28223dcc15713691c5638a8e6106060c1c731476f86163ae239dc399002e009c011801f12c219fc4b545ff8bfe250c2a785490e751c2e4d491d7135517fe2a085fe828305044d3463591c626aa2f8c1ed11c513363638870892b1bec11241c38fd223b43f288690cf20de4980845c82830504266877d1395050626681410f2e26b419f8017004e008c00f81c30c92153c3bc87250e7a159c0db833f0ac2129473b89d30aa6125420789aa8ab31c942a7913920961d1401a80a501aa3e548e344cd899a26f20a0c4cd028217c42ac8635137a1e040864635923a1e0448f45f186ea1c2c4e94559899a05044d685610be22474283875911fa246c0d8849f0a92156447881ed11c61df448c8923081e1c94220455991fa1d6448d854903620e3481a88311066030406685590fa2246449285530ee64b9c4918643228517c626689ad0be226f226ac1e909a917c626581eb0efa143c2b6817721b21bc41cc8017004e008c00f89d31396192483d854f09b218d44d586c71bba47944d485f1136913362668017004e008c00f876f24051e2e1ba819a8edf13343b7878b0f72274c4c081690f1e3d9c4448f2f0aee150c3e047b986e640fa3c5c7250a821e2c3cb8373036e211c4e94797802e009c011801f24051e2e4c08169002e009c011801f240618a61b986288edf050448444cd82821334385c4cb121113360a084cd12121c942b6850f02ee4364983888910061c2a266c4cd139517fe2a1853d0f8113360a089090a1e15b40bb90d90de20e6433f89d3136a1c9c1ba912f1e5d132e0bb898089730e64503867f141d050625c8141135912561ba84cd0996214a0eec495224d066e39386790ec105060c0819b03a20dcc5e187e911da1dbc162900902821e2c39d87270ace141c385822482830b143dc81410eb228220cdc76f033617fc3c581dd250a1cea3c5c399141219fc509473b87321fea2ffc39313a61c9c2b0872d0faa152424f81b1105e104421c88330fb219bc401882309ea0dd43b083490ebe0e2c33e86f3091b0cac2ff419b833607741cc89b5137a274c1ba87970fdd07763ac89b48337005c0138023003e192439287110a8e127c2d4833f0b4a1cf439d856103621cb40ab87d508721f7c401882f1116238420780b50e8a190c0cd878b0e4a1c2c2b6873d067e0e641ce84a51356274c2a9844706ea1d8473b848d0ce20772385c6f113a60dd43af41dd8e16077400689d30fff19e472d419b929e257c4b38d410aa6066a3fdca0b0cfe28123e0c399002e009c011801f0f2619fc4a547b9836e0dcc7df8bc30fc61f4421c839912861cb482f8a050f2f1b1c6ed44b989721de43b781570a921e2a25cc4b913691e1e197839089731bec2b583990cfe140486c81690ef212e425e876f0a761b1c375879710e21e1c46f81551b4e02d44c84797932645dc89a8a0a8f17005c0138023003e26f48ef86488f0f26f44c484f906563e7c8b6476f802e009c011801f0c911d661cc90ca8e2313d438847578a021bac25e472f8dd61cba3a5c56d037a442a397c50309791c567308e6906020c1477c470b8ace141c86c422d84d608b22cec4f30b3914a6297852909dd1c1e7048e11051a3882377d33b0ae91b760e5811b035242a236dc37319611b663198dca8daf16c41f081948d870f141d088d08c4b02d40aa90de878f0f141e388548be3239c3e88547258223a445c88250e4e158c24f81b1034e417c1a4885323ee1d141a286bb0d9e0e5c31280ad04f6201c4058f6d10ae19f42f886988d83369c98345dfa2da130c83d41ff83fe177c7ce44d582ee13522b4c6790ad11afe0f6938e8d6f46f434b46b382d2))) (q (q (ReplayFast.packedGroup 6 0xe0c060914518e6223c45c887517f2114c2b78115136226d40bb93a10a4a14d429b85ed001a0fd432186630cb23fa434b43f5889e113424d83f51eb117b63ba85ed19151a4e2a1857711123d9c9798b8f0d262abc3d8c17727491e5e0d8872706ea342c0e58343068a0e2c01a814301860c0413d87c302c51a4e05a8543111610e468591fb191a22543df86931fe64012349c69314920cfc3c9c73d0eaf0b4c1b5473b8eee3232274c68b02ee0e0c088938503ce13a483c470385a62fe2349c77319151a363b98c8c8c6b2fe414e8c8d0a9e1cd41bf863521c61a2c63e90bd0ccf0b4c524465d814603ce0798f528c6b0a7437d8c8c8bff19c43458c7d0be314448dc45ed98ba1ddc646838d053a2e3c0bb837106ea31340eb9099149203ac1d285a985aa2fe22d1cc5d0b462f042d2c6c11071168e62e829d171e05dc28781a2838f1524064815d038d167e38f92828b37150c31244b9819604720f9c1571ea9075e0bb8846828303ac99e406980d21e5c4d384b9135a005c0138023003e1e0490781f313a61df44e589330a9e0ddc33c871f0ec2239c3e892e509ce136432188f923c626aa070c1ab03ad01a607080691379044e0678e2680d3044c0a0878100d105060a08759135a16942cf868f0ef21a344e9867903d6225c48487b912650f2e1e583908283044c0a0877913a505060a089a10eb623e43be89ad0b4a167c7b280db0d1e1a344e58017003e4d9c4d58ddd013219e46e087e5121112e607089bc822703840a089ad022612e42d1859b0efa1e049c789df26ce27822cdc5a3028203842cd45a381c2168a25cc4b90b4707b44de44b98972166e9c789dc8973141c31a442d8a0e17c21e5d1311069044e08981f381c21de44de411381c2050450686bf13c503860f980e10226166c1e5877713a50f2e4d58757037a26b429f840f03a204542b789d30df61dcc6ec87350b5219c43a5897f253e14442ae857709562224445886310b21f448a79039085a10c41e580a3007203d43d88843075616cc2de86930e8212e22cdc141134207cc0708113135626b429f83990b2a24244998571111610e42cd85a30a361c7c45189cb0cfe26d22cdc67907270b6c00641dda65e2f82089c1f3135605044d08113001a077437d89ad0ee64bac33885ed1395077600689ad0f2e14fc2bb8889134e4bf44e94113802e009c011801f24061ddc4d389d301c207744d4837723222224401811309a641ec3bd89ca822746444448f67002e009c011801f21ee1922070c1f3135a23e407081130b360e4c4b68a010a7e43cc4a545a38a7e103c8c693650eba22247f2459b8ef6044e4d688f90ade0e641cd84990b361cf408980f112be25a439d8773108a3cbc4b7895d111e19e428584011172440a089c59b0ade126400f8023022626b447c85a50b3e17fc3b9868d1c8a19e42d1896e8bff15bc4b485a383ee38ea2cdc56f0932007c0118113135a23e40a085a50b36199c2d185550df61cd42ff8e430cba25a44ff853f2179197632e90a308be0dc4920465d92be192c4b645ff81e2257c4b4896d25d619c42f6c51120e9168e2cd85a50cce276c4f0895913be03c43258e42821b1cac8ff40e183e617b43ab89ad11f215bc00b85a50046167c2d180e10bfe1264346865d135615bc1b0810d019e0334494410d9bfe38a40fd86790219197600b802301c215bc501894d019a15cc6ff80eb06fa1caa2ffc77b0b4707cc2d189ca8bdb1d5c2d189ad0ade0e641cd86fb0eee1dcc2658dd90932283c50089230ce213e443585110d3227f42f7850b0801168e3ab873d0b3616942d186670ade12642f68edd12f623443c145ed8bda15bc0fd45ed8e7a168c2b784cb0f05168e4d688f907270e4c4d544958a16101a1c9c5410aee222c42c85ed05aa25e20f9c1f30b4623e20f9c1f3135a1d5c1c9849513a6428c1bb89a6892b15bc37d87350bfe42f21c9c01f00460e4c00b802724050e4e3ab85a3135a3d941ce84a523d6272c1c984cb13a50f261e48fb0872715bc2ff857711161f4444488030ada143c0bb90d90de2109438f875f06e21cac07583930732005c0138023003e19244da8557103636aa1c9c71f0ade17fc2bb888910061d7433e867b0cf2222c3e88393002e009c011801f0c9223bc972900b074a16dc32986c9115507ce48481f30e16168c00b8027003e02642b78023135219244da806f02ae07ec6d441f38ade07cc2d181fa83e707cc3ab84f90ade005c0138023003e17fc3858575111a1f3424a87b90c911256285839907363dac0b4818b00c601b4203861d12e107ce3ab85a30ade26b4011801f022617fc38581f30ffe142c45d8703124e25840ab865d1a4e1252381c4f90ade17fc2ba88891ece0e6400b80270046007c07888f102da419c87e8e391c5a19c41b881ab0f26251425686791c7a253438190e28fff13e42ba88891ece005c2b781f3003e02643ff816d21fa23340d589388fff2574493896100de1ffa45dc489224d1ffe0ab8da88eaf05044d045a38282168c4d0465d92de26b42d2859f0d1a1ffc4b445d18bf240c22d1c017004e008c00f86490eae17444d688bb13a6272c32e8399001a272c33c867f134e168c4da48bb8eae17444e9829d134d1d5e3ab87968ba31d5c00b80270046007c2e892028e170e642ab91ca8ba3005c0138023003e) (ReplayFast.packedGroup 6 0x35d48d68d62809315fc69c404185a600de0008d69008200dc682825103f900de020823f006e026c28f84d7026e04ec2c0404180a6010412e80011ad216241b7836b0fd60c4c19f87d31a520bb46b34041806e00046b4873d0efe1a740858d1300920b8c1368d0504de01046b740498a3e135c09a81330b01010601b877f04ba16fc0008d6905c6096405780411ac500fe251858c806f00046b4803704b2358c1378d6f007e341412e85bf0062012405780418782086a01bc03700922ef40858d130082026e04d82e2808304d46b6403f809200dc12e85bf000235a41368bbd0216344c098804105c60efc3528d231aea00fc05780532366358a085c2910ea235c2024c04901c7000438c8d68809300dc3a88d7104ba14b4251851f1ade09141288d631a0a34a401f8041008a344c6b5844f052212b42158c04807f00046b48059007d00de01b8d6c807f211c69c4037807e1ab46b884e10d6a1e0c0248d13006e0a441dd4049809204d421e80e3021612621ddc0011ad21c646b78783094a170412e85bf177a3ca413682590fd634141dd8d62807f1ab46b880011ad21c646b785c104ba16fc6b58d6d0d6a1e0c252803f0f0a193c2e546ad800235a438c8d6f0d5a1e0c33584a5084a1d546b5878584ba1e147e787f30b111e167be8d288eab1ab4335843b1ad9172e2fe88a50fda16222e0c5db0bb2358c1618d748b131ecc69444a58a5e138c12282ef1ac50c861f088ba84bb35dc00083211ad1096e09981fa807f35ac01f8d6f000235a45de8f2904da09643f58d051436358a0cbc1971a7107f638c8d6e815f0bf418380ae81d304f469c409b8d6a35b201ec93f239d000669c803d055600046b183270a62139426b813301ca0b0415f81e703e207dc0d180590082096c04d84871ad900f612e8d05049a344c01b803d01d200046b182c11a46013c05181fd1156061c69441fd83fa1e843d187ed043649e42c48d770f0a0c6c6b381431a5109760008d6304ba093c1308d6e84bb00046b1825b0586344c103852d0946147c69c81371a5209746b785e7232646ec5698d6b089e35c42e2842b094a2f8a12ec0011ac60b0c6ba825b04ba35c415686ad05c5097601b80e926921fd444285d90b6a09722c6c3d907c235ac9388d6c894b12b46bb403d807a3414694803b01d200046b182c31aea09846b785b5049e4d242ec87f5110a129411985839ae2097634885fc807b34a407480011ac60c9c27284d700c609340c381a3151200f412e84a5864e138c26b871a807b03a426b832709ca018c0d18d29030e0934544803b0002358c1198d71254e1fcc3d284a51a260b04691804f00f635b4155825d007a35bc1f08d6a894b03a412682331ae24a9c3f987a51a52061c4558d23000208e61608d6284671d542e54001800216fc2da8d770e1a35ba000c0010ff21fb4074934700a700ec694400181d2090425180530fa61fac0008fc9047235bc2c19347007e00c46b591931a09000612084a3000201449a393491a0a17046b791931ad503a617e82ff015f4b8c6b3405384823e44120858d00a6359c175800b0465014e2ed8d6f01d235d412084a70952082c17d82f706360d7c1ae8d291aee012c3d98d710fe63f3c11984a300a601446918d05232601546b58d1308563df202ac041094a12a4057805480eb01d43d048f18d6a1272477c42b1b1d172e2e5909e91a30d2c38a48c789e63faa166c38f059a1d821d5c3e107550fee1bb83fa917700cc99a48ab805a470a008c2a1002107ce27881f2912f153c97248758b7a2aca07fc4f501fd21ae27e90fe908f04dc99942ed86120bb2025c6310095211627a8ffe832b16f40ca483b86324c723ffc54319d1108e15391d285670acc6a840bd817a108a1dac5570769196e2ab865a8fcb158466d47e18a8e44123e1c4f9204d186e049861a8f730ddc8e647978a9a1e5c28c8517250245123cbc54d019a10c4925885d0a3623743a244c7898e3ef23c8c1ab24c11e3e5df838d098a4b4a3bac1b70a8246da3b7c18700f51d9e2ab92b880230c7c00846358ada14e427281e0802308a4113859700220a1a2ddcded1be20c0c6f5444d8b7646721d8c44d09360ec422745ff860a1dba2d1c3710ee6322c3bc8c8718ba1ddc00686fb0b4631348718767149234245c785ff0c6a2cda3b3c777001a31741b8877319161de464385410aee22547f3888f11721efc28786fb21c619c48dc8b370c6a2e3c0bb81bd27424e9a2d1cb3702c7150c0d88163171e114e1b991b682c7168c0b18a490362150c2298c8d0e4e0dd490c81cb019615dc44488951046200c7f383450f2e18b43b045a3816a22247b38bc3171e47ec64684538df61dcc64585a308a631f4331c68b2709058e55781b10a8626bc4d98663171e0dcc3f0838b0cce22244458f6708721e3c9798d0b039605a40b88173014600d43c887c502c60ca45e88693811e4322333c5430aed198e331885f1919198e393837520822e3c98a84d518362f441948fad1075168e5248101136226d43338663155e05dc0eb81e903be03ec1c18b370372323404085a28cc72fe427c916d11161f4498283928cb347dc2ac45ed87061a2c08893850ece4402229c54310ea15dc5fc88951fce0e442298aaf065e0b445e844538a8615dc44a8fe70362222c21c81cb0d260e4419380f1171e)) (q (ReplayFast.packedGroup 6 0x2d444687cd111610e42a1856f18ba306c1958155226a204c3e181c902d20dc45c781a91189062606581c482d70e4441b87bb106a1f3403783e91fc2062409083ed0bea05ac0b781530f1100d60d881a70a9e417c8259139202e00d2368c16d06ee1c7c98886cb0da20cac4188833106a1fdc1ac8f6711661f443e684c30dea06cc0da92db25ca3f6c8138623009e00bc83047078e3e150427c87ef22da2014444888b112a1bcc37a88030fa23f9c3b092e5071616dc31188c08e03491c36284c122bd1b1692390c11e950fa603783e90721103e33c871f0a96192c207936510b6235439f46af86f2066a2e8c4fb00e61742356c50903d605dc0cf42538aa63fd2128c25304a229ba355c28f1ba5065e0cb8bcc8d4f0ca41978a9688e711cc785870705163bda1cece2b061238621cdc39d073515161f0824a89ff497455544858a8a231a1cdc39b090a01a211ec1ab02da08f427f46a58ac21e72351c30f1d291216242846c8c7700247674597a19e18ea124c11100d108be124883b045d0b9e1bc813e8043008400980de850f0c0c6a942498b2e16647d582868087010c11342458d0e1c04975424184820b9c74d4241848a3b341208e8e848b09141248e868ccb17e481e463da6763caa31cc6911c0118ae72c8e5b0d22395a13bc2770c7a46c22fec8df0fba0712178c2f10d8912fe2ab84be8bb319942ad92d08b03141c2c045d38b6e3e822e5c5cb16f5173e2a090db23ed173621485588b972f4c5e58bcd0b830dcc3ba45bf8c960bb22dac54324c20e341d281a90b6916e639190cd0e8916d607590628b1f0cec864819d02ee07da2c6c88b25f5162639a835a8b070cbc1948a7e89fb0e3441888391006369c2ef44a58a9e033432582ed228912662a18f411e5d02ee05d922288e71c1c14782911dd5119619a903a887b138c31c8f928877153c83b443183d64e321f6c4fb109a1f3485683e4878316e401c83a88497092c01682168777171c1f6937109dd0ee60048e031d660a2c748431f8a0213ba18ecf0d1c4e0a2c77e43158a864d0c0e242ed8a32146c4368430858f06c486e42b38906421a13dc4fd1ba1099e2c791f684bf4c1432c425d8216454a129c15f02aa2b22128c15916a108e62a1915308723fe46294203836215343f287d51ff1050e2a18e70815b080c0d885410abe10e441287d110a649848a283450e861d141cb862b015a09ec35d85b7100e202c4068f6d10ae22c433b8652806b050c01a87c726950876394873506d107f6040819e832f0cac5454195907a0e420b3c1692269042e2a7871d0a461f4480940e98bc60f5a071c5cd0cd5035e2a187b0815f4ea42bb409f904620c204dc4a926f9025e0d8844080f72c6c03d87790d3a30043eb8b8080f71a7439e81eb1eca0daa03ac37d21a10166393837507161fdc874883880a723bc6cb404981461eb406a80d701de053c3ca4041866e462201fcd311b3212b46c8403b902a201a018c4e509ae068a000c0011a9e0a940008d4f00762fac0188d050002353c01d8d29005e08fc12a826304ce358c6b48d6f00a2176c01f8d6b07c21dbc95287a0807f01440008d4f1a5200bc2518f8d209a0f6417e831d0ede01d46b3403b9aee00046a7803b1ad200fc6b785c926ad00fe69480011a9e00ec6b482631ef235ac25680311a0a00bc25184e109ca135c2f783e1080e300c01f8181033e010468980470566089c6b882fd062a027c6b340418946300c296851f018201046718449089e04f435782e2808303445ad403f89c2135c01885ef080e34142518a1d1a7204f46b6403b80623414694802f0002353c25184e509ae0c9c0c381a3007608fc12a82671ac635bc02885db0b624db46b58f8d07b2173a01dc0311a0a061c0008d4f040a14bc29684a309c2138c7bc8d6b095a2a3c12382531ac635bc2e482c10bce0b0c177803f1aea11cc5748ae50cf22b82018c0011a9e0a9401880011a9e138c26b8893234a00de2e9871a806300046a78031063e39b2018c001054a353a000cd29006235dc000870f1ad100c60208037051200ec0718d6f0b6a0c4410e87eb1f4e00c40008d6900a635ac02c8d6304da038c6b785db048a01248d78d22809300c40228001009235a202cc031008a00046b4825f00b2065c04b4053806e0a2401d80e31ade16d4188821d0fe63f3c3f887c5006200046b484ad1efa06541ec826d084a128c524809d26a206040b380cd22a2344a024c197243d00fe35586a315a500c60008d690e32012468280311ade16d4128809b0fe61fd43d2888501d2045402983d9007e01bc6b68d13115602bc6918d7100f617f42ed823880f71a3c348849b08ca35d2029cd6f1a0a00c4128809b0fea22142da80531aea176430040539ade03a408a8d050062094404d87f30f4a012429884e500a6348c027807b1a7206040fc82c703cd014e6b78d050062094404d87eb1f4e014a074cd050062094404d87f30f4a1eb40248037051235b40fe8d7502161a9c68283d9007e344c074842501aa028c691812d223103a61ec80e9093907f668280310b6a094404d87f30f4a1fd44428d6d0fd63e9c2ec81fd015e160a0fec079009e014c691410b80f2013c02882391a4502be25183d907c235ac21d83b8809301246b6409b806e0a240008d691e5216fc2da8d770e2635ba029c2c90582) (q (ReplayFast.packedGroup 6 0xbae03481fb118a1e2429283b083c707ec39a81e28073022401c40b9a65a324201cc039001a02e417580f5816a4444445843901e90bae62782c5172102e637d92eb0d1619c43b980b9016a4444445889508721f447f38b9514561fcc1c88b81065e0b445bd40b982ae15245c881ab18fe292c84a8fa2807300e43968439111602d43ef88e110661dcc2a4800d19224b041c88bfb065e0b445e940398df6198c3b981d10eb602e439a8039075102e61c1877303f61bec2b584ab0ee20bac05c83a982ae1524629800d189e02d444584390fa240643a2864b18910bae0fd86fb0cc61dcc0e8875b03c600e621282eb07b2314c0ab8549189e07cc84083150d9e00e41d4883f10520dec09442eb8936055c0fd8e5483c71bec1c1877105924572044c77909a202240f1800d0d021bec1c187730cc62ad427885490aea223c45c888b0fa210e444488230abe045437d849f23da17440a7815d10322a9455681b10b9e44cc2ac872524b20d1c41786c905d6104c35e4819a57e1c7485c91b88ba313c42a4857511161f4430284391112218c08a86371a1612c40e281c920321b24367890b121e2afc1cf80c1007214640d792bf0e8a190c3258645157a035422587ab09163db42e88aba8d031bec6ec867107021cd40de937f0ee613c42a48575111e22e444a8fe70cc60914462868500d2137c340815f10322a8c3d7c89b0f5d210e1698bfe903313c42a48575111e22e440c46818df6198c6ec86710ee61a0455a47af8722476434c46818c6e13c42a485751116181425885bd0fa210e44448863022a40640e281c9257e1d1401c8519035e192c06a87ab10860ea423382d31529078e2688089156102e60de8f3303c6139405c40f98c9645bc3ed4089811203e405a888b08721cb4006847b0ee6314a23dc1f30a9202d4445860501fe16f41cf815708721cb44cd899f0fa2222443181150d92406445181c50e8a4afc28c81af018200e4321864b0c8a312406a844b0f5611ec2458f6d1896311c2e8c67708cd03e600680f90ee6324207cc549189e1cb43ef88e1258202a61698bfa8113045437d87731bb219c442380b51112222c4468863087218143e6800d01f2022463c81d10cc602a4641427da2061c6a044c0b5111a1dcc37d80f9139621340f986c707021cd40de937f1bb2198c46286850112320c26f816918de44b42e8832706562f5c38d8681184103e60f98549016a222c30280ff0b7a055c3e884391112218c6ec8671067e045480c88a3038a4afc3a28519035e00e432580d50f561ea44218f8b0f5e20a41d4827d08ce0e0419f81d1022a1d6c080866306f603e45fb82811c81211e00687731922211c433410382063e6a436c4f50e8a42cc46f88dd0d8e039c45c818d23b21a52433c6fb0e6a0e046ec8671037a4dfc0ab85490cc601a463a808918fe31ac1e288850392406428c845710ca219c3e8884d257e174443648858fb21f6c42688b90ba246e4436cbd305a22fea42dc39f01fd211e006877319221bec3b9838102ae13d4255864b23da307480684e5084a15746ec8735037a15ac90680b106ba19ac5fd80d11bdd20f635e82ea90774b5c3a140b98aba02e2268c77309a11e860af8a9689a31de42688a81001a06ac08a8ab109e24c3c444888b111e208c21c87d111722ad440c87a11549206637d92eb0ce246e41698a908f430dcc392825f068913463bc84d1001a055c5c880b5111610e43e88b9520324afc26dc2d317011346888877902da06ac0ab854903921f643e68fdf065e0b5c5e943a785a60dba07ac72d170902a62a480ff0742055c278914f2072136c268854901fe055c7ef83a703160cbc03c87a10f5e02a407a48158a922a9462383a101fd1e6e3cd81a690270cbc036839127120462406c3810219201e93783908feb0d845fc4089891606f446280bf09be13ac044907c842b085447347f38a9e1ca20b1cc4d02c6321a01ac82500691fc67fe83908fdf1b1c837459f8356167a3f2c2c700191e5e32587968f8f1f4421c90208f8b06c493547c384ce00320e1c1c321ad1ece95f924f23711ec62a792bf1fe249823d6c5410e4a4b1a3d1c3750e0d027e04f83428f3b0dd481a4789a2b2433c0f24785819640d206bc16301ad114e0d8854308a51dfe8208cd68e5701bc20c46bd91b620622d1c1b124c10a1633e86230ba50706444888b104610e401ac7d10069058e0b18c5c81af035c59b4129a4ca15da06bc0d7189903f633e85d281e7150c1b081290d79036614285aa817f036420d81c101fa02fa06bc0f30b4615bc5c78f650b2a0df439580eb18ba165406b8a48886f10dc7f7476fa62a2e3a01bc5c9006d168e0798c5d0ede1dd42d193988eeb323414e8c8a8edf1dcc1f6468185e221ca1f6d22127310fa6445930e81e70fb41f48aaf189a15bc6458b37016a222c44a888f0fa23f9c45c80f3037a0df446284ed0d0200343c18dd90ce246e4389c35d17f11a062768c5d0f0e2f443408c8b191a402c363875481e72cdc05a888f1172222c21c8c5d0a8226bc4d984f9171e031c0b681ab2106411464687130396028c0a9814b0e6a1bec3bb8771001a19c43458c7d217a46e4079475589da137c19b86190e351c4e1b8837f0e251cfe27590988e53498428d92be8e2740245db45f58c8e41821f6c3e906be31321f4cb37155e) (ReplayFast.packedGroup 6 0x41cc63883dd07c221ec34c85dd0ded158601c87828a6705a44df44cd98463074209c29d082512962529111156d1296917813f15dd0ec60de837d11890a0e28d8519156e0a0c55841739e5e222c3e888590a9202942d687cf0a364e6a0b8c6d3087501ae3ea8565093e1f7c47085b90fb61eec7b380f1212a43f4959811f218619dc0b98171023a029c035883a813f027c1c64293904a0ec2050c5490a3606b43a288df11ba1f7440781c5052a0a5c0ae80a10fd64d22052c0cd23a901f6326849f0faa1f6c21c87df101e22e441988e10d2a0e443a085b90bee093c2f986c905260a5c7b680a500f9117e21c87d10fe5115623b905687eb3cdc17b412b825607ea0f2c38303ca4564034859683cb0e0c331811109da07921f1cdd9070213b484c43d1870206f41ad40e986522dea01cc7770ef200e2033c68b00d2228201cc00d01d2019c01c83d103ee0f8c1f3821d0df615241fa877106e204a21fac4f10a9215d444788b90a1e1bec338868b0d3217bc1fa86370d8e1c6c193900487eb057c60c845f17050f9e515910f146d0f8e27885490aea223c45c83e309e215242ba88951fce0f9c2a4812906e2143c278857511123d9c44788b906721bec1fa81ab08a61ebc912877102d214cc87e919518950fd62a4812906e2143c2788575111610e43e8888f11720ce43b986fb0956255c5ca8b8507ea1294438872522661dc45c586c70e8a030429185330e36190c88d819c87cf0e349008a2a87c70ce428786fb25d619c4345806909a21a5c104800901110f46074806700720f8c1e843d9946e078c52743d1843a05dc27885490aea223c45c88950f7e3f9c44586050872143c37d856b0ee613a41c187710ce21a1c1ec83e7200a1a5c34c83270c8617bc38d86c70c6e12bc0af839f274e068c07580631e6e079c36e917d0a4a14c429a81bb018213bc46c844f07ae263404683d087cf13c42a48575111610e41f38437836240ac51b43e79472078c52a43e3807203a403387730672132c0bb84f10a9215d444788b9112a1efc44587d10a1e1bec1c183e707c60fd43b8853703ce1056075843687eb1ebc268820b040a2724266832487c713c42a48575111e22e41f3838309d21dcc19c84cb02ee222c21c855f0a1e1bec24f8a3f11ea291c52781b1226611043928853259203042688a45081a190c3b8852307e903a6074800c87631f443cd40e980ce03a420a83b10ee60f8a1d8ca4b0df64bac3458671172206ac60e83b118fd10563b983d907c732446278c1d02be1b4c44343d98df608741c18771058f0b2408640e980ce00e407481f7058e2e4462781ab06e62efc0b49224858f1dcc19c850f17220f8c64840e98ee60f9c26581770672143c37d854909d20e0c5258c4f1372324463f8725058e158463a83d909a21dc429b852903ce017407580e90d8e1d0c46f88e10f7a3f9c9d340e98df61dc4294852f0ad603a21ecc725036205dc2a4849f116a22dc45e88bf105e10e43e887bd1fce103489c87450182190c9d383f50a4a4e82074c71b07b203a21f3c381021a1bec1648dd880cf019c00640f9a07231d206ad02b1839019e3b980390df6152407c84f10aea22244458895111e218c21c86050fa23f9c45c838d07220dc41938659035641141b981cb029e0574033821d0ee219c4345910f09e2045428785490826260c4c38c190d7a115434c8c150bde0244845406789e215242ba888b0872072c44a8fe707220c9c1c68371111e22e4446884d0fa2222408a850f0d8605740a784f10abe1dcc37d8549093e26744d0899f1336314c2dc87af0ee21c743998731105e1d0c3a280a70d8e12b4325871b07b217bc4398c471796019c95f80d480cf1eac3d4878d082a0f1403383e68f5f26844ce84d18df619c4343868509a11b0e1c883270ee6143c37d92eb048a19c4345868500d21b0c35e89c90f5d1af632686bc8d871bec975868b00d21a1433882450112134235ec7410d031fbc34a46598cb21dcc42f82ea84bf06c412f8725068d19663b9885f172a127c27885490aea22547f3888f1172196417e888b0fa210e444488230abe217c08a8b850362173c12f87252266342c9608871105e0d1c053814f02ba1b2441e465987220c9c42f850f0df64bac12286710d161a14034895309a3226c13e40f9807213443b981150a92324407c84b5989e122e1b985d081f306ac37d854925d619c432c8c1d02be1b4c815859d08761f6463580f9106619bc0488c7525e212d42458bd3073e3d6a32cc50f06720f8e37d92eb0d1601a43428671048a06ac2a489b918fe226c8fa871b114217bc3088c6b09e60f1434c88b5116e22f443184390fa221441f145d18e4a06c41c688311066208c21c87d1068a4b0432c44d190be2e4222ac6c3078a197422e44139922443c61043e388ae4e740e442eb97222e0c5ca81e382be455a044c35d12e900e63bc80890072078c17543d98df6142c519871a876340ac84a87d485d70bac55883a99502114c55242eb8df6152439a92eb0d162ac450b8a81217a2ab20f1c0390112078c0068ab109e215242ba888f11722234426888b0fa210e44448aa50362342c89980c10df6198c0348773070613c42af849f120a2ab455a8441200a1c944388aab064e20bc3a286c7095a103432182eb09be1c6c2f786990ce2115451983e31551)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec44034183812e00e4528409588421902001c003035a158401c8c99012a3d345ca8c2101430ddc23840958072025c2b081ad000632645278f4d0a922e540d5837706ba1e1434e407d88ee41aa035c17106524a62001c00d035a158404b800300d601f47a687d70e3e15245c186d3222e05c40ca84c309e6239c194875d17122dec33c809480fb3d343eb871f00fa25540504095812a2e32035cf4d0fae28aa001c1ad0ac2025c01c8a5100063d345cb81ab1846060c0b8859d098a1f8c4198c7121fa4bc4642809517b1000e04b8561035a00e45288f4d067e000c5cb8bd900d601f61ae807a80d727344e881ab0aca152432680cb08be1e4403e87b110661edc3ed806b0ce2145c1c8880f10ba321491b829718f609349ca92ca800700e42a48b970aca06ac00187910435000e11f82fd03020cfc2a4849f0faa1f6c21c87df101e20cc47083910b720ccc40e881f1f161fb4001821b85a201ea001c64d01961d0414a82970d9e09fc001821a835f15240d741ad835a2ad404b81ad0072158464c8a4f02ae152495a8b9506fa093c0b782d117ad093e27a81570a921a7412780cb0fb21f6c21c87cd0cde1eec41980ff108a0e441cf86c7064e0cbc5eb83dd0232062c07586b287bb018c8399216849f062434e41ad801a158404b81ad07ba1c7c2a484b3120e0284548835d152e1b4c0ca86a705a2065a050c64d0196117c95f85f30f6217f43db88b711ba057c4078297256e093c05044b38e661c7c0ab85fd0fae12cc5c047338e3e1c440ab835d05a20cf45e286a71ce615fc72744b38e3e055c2fe871107f22fa42598bf48bfb032c2fe92be89671ccc259832f177912ce40c854902ae13d425986c70e3e0cdc414879525ca235446f880301ce1fca3cac97312ee055c2a486430c8a1e7c3ca885a90531f543ec88030f9a1fce3f9875c903319c433c936117ed1fce37884d31ef60db45f9479f8aa607240e285190182113c2258417090e15fc5fb8bf31ed619e41e2816908ae406c1b6479589ea055c2a4886f10f2200c03288810dea19d4850473386fa0f2c39981690cf242640888bf687bb1c7c2a48a1702ae4ad43888a2b146e0df41ee835d14691cce1c883cb1062134c40190a087bb055c2a492b514561c7c283864d257e235446f88030fba071483f837b0eba1bc4399437b8ce219e4523847722c506b604b803914a206b41c6883308be05c4611835d180106be3a38f45108906b60d68039156e0f745cb41ad83a20cfc01c8549156e27444e6837b02ae13d4415882d1eee01943f9816f865e01b41c340658f3e1f7c0e481c5035e06b4064879502de01940c547f389ea47b42a4887911c203fc42285bd1032193406587f30fb6203c6b9829690332f64403c2d1180105c60af81708143032c34d84b9014204823d7c37518211eae088850c882b05dc20a850c8d4b0f6452544a583c6308a1b3cbcb26f22f4a093c4a5172d025e01c8367012e15843d581ef024e32641b483390cb22e52093d1990eca049c0068c5303621c9c6418c790d4a1e2a30ac1771095049e093817709aa1d940f7919919d633b45f38cfd188604040ef8525205e339c2fc8614824f05dc0f7850f0672431409381df0a4a04ec2c047ab900e0d9c04b87ab0f5e1f5c5c2480780720d9c04b85610f5e3154006919900722e5c8a38c7a8f5f4c541b4478d98a611ee5ca90411921025e04b847b0a0e0d9c3c687af15e22b0c0d88375100e198454348078e4e1d940f68ae311c61e2c3528ade8f5f0d9c23d80970f1a1ebc0d8872d06ea1c9c89087470faa1f6421c83971046200c3378833068a0d0c1a487ef8c5e1aec27a85490ebe0e2c246c6f509191ebe1b3847b012e314c3c6c78d154a1eae3d5800c8d4b1a9447347ab86ea04542a485d08f1b1e343d4c72d06ea49da3c6c00d0a92055c95a85070d291cce0ab871f0a924284269886c8d2b2e143b281ed1896238c26c8c48812f00e464c836708f6003401c8ab70a0e00e42a4849f07ba2e5c3b281ed11c631ec62a8097190911ee1b3869508f61bde6488f2f111610e455a872d18a511ee23d800c8d87152435e447b8e3e045423d8ab11e5e2224445882308721f4444b92bf154a192c2ac81b11f8511ee08a854908f6313c35ec3750ba11a5601c8367001a326455b847b192517de2a486d32626445a093c50f0672049c86244b3a08e12ca1b3c3670072158464c85f70d7e2e541bb8695184211c60af84708d2b1afc5ca81ef067219661bb81ab177e05a442545f7807215841b38c99156a055c2a486bf256a2e521b3c56100721afc1b3815f0da647b421d84c309e620cc47385f70e3e17ac3ae800d171219e49788b8d20b62dea2fbc6d323da13d455b9199172e06ac815800d18f617763ef88e124090d9e2b085dd0fae00342fb86bf170607bc8cc86bf0a9212ac19c8b8b09b22e3424185810a423cfc5c48367250d17de3eb800d0e3e1afc54082d716f60cbc26dc4db0be71fc495f45dd8ac200e42ee800d0be6308c0d581ef233231ec325835d00f619ac068926b100e380c3ed82d70262203c5ec8dbf049a0a5a2f9c6bf172d177635f8039172e003401c8ab707bb06ac2b280390a92127c0ab84f506a605b40e486c70d921b3c4e889cd0faa1f643ed87df0f9a19bc45c88e1204e062c07f85b9064e0cbc031839f17b2) (ReplayFast.packedGroup 6 0x1b2444b871f0872222441184f10ac6127c5528907120606c41ba83452272214c2dc8805051e10a401d40658072000c05080f301ea1bdc0f985491e5e222c30280ff0b7a0e7c1ca84390e5a055c3e8888910c6225427888971146071421585190182190c347899b189249a42258a3f08f2122406580651896311c45784670cf6194a07ac039014203cc55887a9189d03ce14b8ab681ab1e6c10f836a8143000c1d8837d05b6043407586b105aa02845588a91074a285a050c4ed02d2137c06a8c9103e6028489640d589da05a426f81af0d8e1c6c19383ca81431b1c9744097886a0392001c00d00061df4050803901ea025c06a80f30a9204a449f854902520dd41b88f2f111610e40bb85491822057c8159019035214640f3918f0222312a06ac0d501e5027e0d8872706ea027a06acc4f03620dd406a838c81e7324c797888b0872108204bc0f50142025c0018039023a03cc0eb83610a9204a41bb8b811706032c0af831481e7143c0bb83610a1a03ac08881e11e5e225407987bf0676403a0f0cc1d17f631fc0af80cb0cf2071499787d4823b12041b0850d01d604740d6c3a5180104766078c3f0196057c204811c81eb028404b80390a9211c40d6829503c20ce407a42958a92324c0f0c93f025106b600183630072000c04b80a108e206b40bb854903c23cbc445889508723f9c2da937917dd07865fd8c4f019606c43ce41ad86c605dc6498f2f1116225421c8fe70b6a300207ac11503ee19645c840a180061df404b803903c206b407a80a109e2152494e8127200a0ddc2c18a7f14f6057c18a82d1019629f2050c039150a049c0508a9e81eb06b40f08097000600e414a80f505890a560ab8549052a4444802831506560d840658b7e852b049c0ebc48d172106b60f08097000600e41a48401012e0a540f0800303e61b1c01c8349035a075a14ac003012e078414a8349822a07ec8ff8f6b06c203ac0b4834909e20e9454888cb17d10d2655884f511963072162c73d00720b1422f41e18072000c04b81e10692152449f81290072000c04b81e1052a0d26093834909e2152494e83771502055c18a80cb06c2030a1a4c127156215240ab92b51721078600186e5012e00e41af81d7052a06b679788951fce22343e6888b087213c408a81fb0a92100494e900502ae1cb4451878706e20c9c0d48367035a078214ac73d00720d2420041d780720a5c200409780061df404b800300720a541f385691e5e222c21c81d7086e28fa0ebc0390ad2075c797888b08720f74210cc55036240ac61143dd88420f720ebc1d706e2158419388168ad3292c2b48549189e324c1ee91dd183a1f540af8d0a8ad305dc0eb81e902020dc40ef81a90ac20c9c1c580d5906610e406a456183d218521f3c097052a00e42a483e709e215842b4929d0b3b0dd451f442189e215242104569a62a13c42a4893f253915861f384f10a9215845d0929c8ac3294498a8b9687cf0f9c6518c930cc2313a1f3cb91262a292a14ac0390006025c14a84710ac20f9c52545618072152424083dd06ee1234259c4f1253912360508c1c87bb15245c884f11e5e222c44a84390c0a3f9c5c1815f20564bc431b9019038a12c428c8b7b0d8e03041cf918f011e0cec8398b8d17120f748698b8a89032e5c611910f192511c61af800288430ddc94e43cd86ee0e3214ac5950a1a03ac088829514a1025e001877d012e00e41e684210801117e5608a850d722bba210c0030e7a1082162c4f502ae00e42a482c5256a2e6c4b2896303621cb489083750e4e1d1c3ea87d90872208c401866f10660d0c1a2875f07161aec317848c858b2ee41628cae884303d41a443cd812e000c01c83cd0803152455884f1154a2adc1ffc37525390f361e68a4b272228fa1e6c1010072055c39e8549052e0d24797888b111e10e430288b90e5a40640e481c501fe1464060839f231e312c1ee8c49102a10ac285848124520f34821840087bb156c6e6434980720a5c62789bb136e06c4396912106ea1c9c3a387d50fb210e441188030cde20cc1a287ef06850a5e649939118a9025e0018039012d0a0e50b8a2b2222292a061d10d1701025e3be80970506030c0fd837d22ba03ac0888295949615a4523428385060a542a48a8106ee401c55842958a92055c95a8b911e5e22547f38391065e0b5c5bd42838a920d841d884eb052a2ac4797888b08720a0c1af87a0850707240e28283020613fa14ac3b102d2055c27a88cb206e0cbc1af82d71789030e50b854902ae4ad45154097824e0ec40b48ab709ea232c1af8c2280771bd42e94003801a025c001803b0185060e4108332818700e42a4849f149e314c0d88c990ac60dd439385d5206a0e343c286730cf203340618831104620bc3cc83448077000c2b0803b03060a5c3eb83f90a0e0a545c28c4902ee07ac9298c4b21f220c41ff429787f21c7c2b18549093e06c41ba85d524ae40d41c686730cea19e436486cf018620c4411882f06920e5c42a42958e3e2a940ab824f82de17f45e582d117dd06b60b484ed03163dec90a41838076000c04b86c3147d00ee0c180030ac200e40d68549127e0e344188833104610e43e8845f02e231540d8872524ae069c1a28d0b22661d140a780c30076471a0d6c1ad043710c41b441ad835a2f6455b815702dd06b662a81b10e4a)) (q (ReplayFast.packedGroup 6 0x2b5a081c07f15da2bac0818ada82e705cc37d8dd90ce21cd40de838126fe3424280866300d20b5c456833d0e3617bc00680b5111e22e434c417398ea1bec6ec867105ae0476169811c82cf1ffc0b98166838f46142bb417b8c9611f47d441738dd647d437d8dd90ce21cd40de838126fe34241ae866300ce05cc0bd81af15e22ffc571864f26b906be006864b230615da0bdca9315be2b5c2f88adc82e7140405a88951fce0e4425e83270b8e1c6a0b3cd090dd647d437d8dd90ce21cd40de838126fe14041ae806718ea0104558811d824e047467c8be517fe1e1c32786b6824f0cbc5e9411d820630343e392988207192c35b8390817b02e400180d9074e1bec6ec867118e6040c37d8dd90ce20e040de873526fe15743a58d0918e61ffc2b6835d0bda1a1c1d8868509be139444d8539017a0f44189871b0bde15dc445888f11721a6467a87c71811040e6778cf106ba301c80f87c7116d02e621682db000602e408c885f084a040a08cc85f0f0502e600180b9084a1dcc081d02d017d04062a180b50aea13dc56a40b981721d5a07ac32b184503ce48288ac81b3000c0b140b9800602e2061c6330cd102e605c8782817f035c67940b9876213ac081806902f605f41be80bf020206f4212873507c64dfc01480a1015b035c64340a1876e22b425f403b873e00ea046d2bd02310206401907a80771034223403982ce0ec2001c0030f02023401c8003007602043bd80a108260ddc26685f719210286050877b1729028639e82ea8103000c3c08081011a00ec00180a1015a1dec3c640ad8fae0232050c03b0102023400180a10ef611ec5cf40a1811a00ec01c8081127e13f45c8408180061e0404680030076020405083770a921f5c259877b192102860508b911e5e222c3e884390ef62e545c59021015902862a48b911e5e222c3e882db03ee1dec19c850f12ae254c5ca900b25ca1b1c32180a109ba1c6a056c2d51701028630786070d421c2439b82f101b1023601c800300761dec3c08c99172e152464984f1011a0b54600408da2da222c21c879105b62942040c0030ef6000c01d8039010202340508f2f112a3f9c06a8a810f0e2dea046c0ad172e1e0404640818072000c01d80b9010202842b78f2f111610e406a8a8102ae071416880cb0185035614e80c7156902e60508003007615bc1708282815b15bc09340a18072000c01d8081000600ec3c080a1172202e455840a186ee2e42046d22f177233ec9968aee81031e04093403b80061dec01d407f97a60ca460e406b86ea313a01dc0030f02000c01c806b0076020404680a109e245b444588891006208c0f1849f015a01fc60840ad89e245b4445843903c6152461285a305aa2fb2046c081011a0286797888b0872314c0d8902b18410236278916d11161f4421c88891046078c2af8549093e308c38f8897182206c41ba9133105e0d1414785cc810332446498c4f06ea17dc60e407f8e3e02b201dc08d00d600ec001854900fe13c404083ff18a50206040807f1e5e222c44488031046127c38f80a1015b06c41ba8343015a1d82050cf2f11161f4480586c91112200c44a87bf1fce2234426843909e20ce40bb850f0a920b645e580d502e60284625847f188d03564cf899b20161b1c44b871f0d1e31243138c4b0b6a035437882850eb90356467871b188e17bc97a408180fe020498a8a4e81031a3c98a8f2f11161f4480586c9112e2224401871f0872208c27885630a92127c479859d147e23dc4028761036244cc37a862310a60d1414784290ba501fe64882fd0102313c1ba92770a920dd40d8871f1a1645140a789bb136e31d43138087013e495c63f867b26961b24367867d00fd032641287d101a90206525833902ee143c0f4810101f64e0c862839b13720202046c06b0072023464c84f122da22543df8fe711161f4421c88890abe00ec0bb850f00061a3c01c8549093e4c545288c5513a227340d88ef30e4a168c685913310e216e40e38c7b0e8a1b3c3298627115e321402493a6811b00e4649406b81ea00ec001868f00720234079806b023a0f64797888b0c0a10e4444886309e200ec2a4850d0f5603ac6108c83138e057c81586550b5a07142588519265e1b5436680c9212219ec33e8fb0823b1a94797888b0fa2402c364888903c6260c4c38897112a3f9c21c81770a1a1eac0758c1902e64cbc2da828480d7324416c8c1d00d62f4a07ec3c5212241a4923841101f903ce649811d094a06bc5f38c4302be13c42a4850d0f5603ac676857319d615d484084c7112a0e7c07987bf0c2e1224202811e835f186419d8c4302be13c428785490a1a1eac0758ced0aea18dc840888911161b1c1cf886308721c6c8158f310a32424407941ad895a106208eca6903c628f2046c0f50076000c01c811d0f5605242a4850d01d60b540d68f2f1112222c44a886308721f443df808d17fe0e94527408da0161054075806902ee152452388f5219e3fbc031808d1486424420c85190c0506b628680eb00d205240bb8a4b13722fec63f90cf01963fbc031808d023231ac3da87b710c610e47f19090823b143407582d5192606b452840f58b2a00ea079cce7186e078c67240a180e245f201dc0030f02000c3bd803a80cb0304934403b8072000c05080f30d1e03d403286f71e5e222c3e885490596) (ReplayFast.packedGroup 6 0x3152126d2fb06820794445851b073e1f4493f874283cb033479692fa8143066c06c8c93003700e41ca854300361bec0bb8285043a132c280877707061dc4338800d200a15dc193888b111e1f4445c86990bde1c6c36388ad139221c44ce401b83f6150c37d85010eee198c0508577111610e40f281b1228a4014193916506d60da415282d10dd616141928e8d0e3612f41de8bcf049a006a0f2c777001a150c2bb88951fce2a9462980a90722312419585851821028637d866300d21ddc00683830a0228fc52788f5142e173c0f2825d148a02843b8439580720e521e5d2dd18e90e563bb83690a021bac1cd9266850b1404375872f06720a121c9c3bd0e350a162c2918681b303640cdc0390006066c81680030072066c142839507260f2c06685430a024bec445843910b21f448a285190a3610bc1cf84bd0d8e1d0c64c43cb850a29421c9c285072614340758177037a15b428084a313a632644e78c7b076a155c1898367190a0d261a484ee87270a1428081bd0ada07ec4e98c99156e273c63d80b50aae2224445886306861e0c10991ff190a03ac22c909107860e4c638439583360a1464942f189460ed42ab873726c50a16280880d0eee03ac1ca8285035f150c00685771116225442c87d10f7e06bc79a8a4e850b0e542a186fb1bb219c439a81bd07024dfc40680eb0a02128c2b6828502ee132c27783c308d23e0c2f482eb015e0bc2142c80d01d607ec1428fdd148a2aac0b489bf0c7a0e9460b835d20450e563bb8395073715340068a4b015232421cac6fb1bb21cd40de838126fe203428084a30ada0e540bb84cb09de3e0c2f482eb18e90e560fd828518e90d261e183488727185c2448a4c8693150c2bb88890692222a1b3c6fd1f261cdc844434990c611641a1c4a3081a042c29c4315887a3d742f484ee86273fd439c87371f264aba142c3811e6606f439a937f0df63764385828485e32994894857685d7155c2c342858aae18d420d80a120f9066e346873b017329240068c8b190e153c06b80a9819a16fc86e4039817200e428387810efa10b435f80a903da42c43b2811503a20034142819a8153000c05c8039085a1d943be87810151066e6298c8318f231bc1ba916903350a162a786bd0d2902a6639854d001a322c26c8c7c807302e40018039015240b401c828506d200e4142931515620a5e5528ab5006b1c7c2a18375038248642ef803511cd0a168168297050a14043ad859507622a5c55a82eb067a2a2c19482f10d8e1fc480542f189da4742175cab50e3e150c3ad857711161f4480586c7156a13ac2808dd10aae2aac3c1861b155213dc964865105c30b445484297a62a1bac14285430a022ad46ea82d30e3e2aac54884ff2506194417642858b2a2ac2054c003017202a401c902d050a0a5c162c0b5111610e42a182e102aa0cac0e48da103520b12170cc11130e260c3d18c20858b06041b887af0a66231214bc0390a020a1405a86eb052a22547f38889100613e40c08297250a1e1c5e542978eb6078411c88c50de20dc43af88050e4e314a14ac5251ba10a1601c902d050a075e0358c4f183a1c9c0eb428580720a0e648806b0ac6153c38f8c4f03620324093838b0fee20c441984c9105e10e43e885852266225c2148c7481931d6c19b82390de241ec06488e684730cdc3758501235102a600180b9015200e48168239007202d444587d1030214041d88169137e308496786c71ba2155c60b87c705a62fa211cc039205a08e212fc78717ad08e605a88951fce00e43ad86eb030214041d884ed07220c9c8e841e18dd61d543c140a9800602e40f08039183a0cac0544203a52a071a054c5011f8a324438f82030151087e3ad8782840717cc1c941e1800602e401c86eb0a020b4c5fd8dd518ea40b40688c910e3e4a0c92286510a32237c43084bd0ffe0e7c21940398072058a0ebc1550656071e3fb838b09a6130c80a403983ae00e41af81c70072075e0de8119155d00e60c08c870072306a0e3c1c718e607443b78c8b190e2abc05a888b0f8e1c0a0e3c425015904660f4843e817302e43be86bf06d202e47fb811882e7174400641198172040e00180bd8ef2323205cc003017a02e48168c8c81730b6c05c87ff017a000c0818c9318f6140408c816680730cac01c4167956e326400680b5111621643e881ae820733dc05f8cf30aee222c3e382d3181502f63b98777020602e405e8167043a1bec42f83830cc61dc403481c7156200340b981d7124222b20ebc85f0df6198c555806902e6173c48688ac838f14040e381d7016a222c42c87d1001a06bc11c8c2083af1bec10e8771192219c460e8c7f189e1c9410141c798ea305c0a18c4882cf217c3758167156200340b9c7ff155614042bb888b10b21f440bd8ab482cf1bec331838302ce00340b980b511161f4442c84390dd614040bd8c530f8a210a0b9cc79001a02d444a8fe711161f4421c888910461bac08a878718922f3c982825f066e1be45fa416798ea003464886eb0a021ffc37d864b02ce20cc3c38c4f18fe2f4c0d88441066e01047bd9141092e36520b3c8590fa205ea081c0bd0172059c0b98102835f4814363817a8207342437d8dd90ce21cd40de838126fe14043ff866300d20b5c456833d0e3617bc08181d7038e06bc57841c7838e1a620ebcadd0f82))) (q (q (ReplayFast.packedGroup 6 0xcec5e892f1183501ae37d80d71916153c9758671001a192c2bb888b111e1f4445c8681240901660b689bf183500ae00d800302c600ac026c777190e00e63ba8b8e805700343c186fb25d61a2c034867100560ce4287803880571e0c37d8aaf25d600ac345806880571e0c37d92eb0ce202b40fa800d009a00ac5e08ecb065e0b5c5e8404d801a1e0c37d92eb0d1619c421284970a1600ac1c883270073321c4d88c7d0a221342015c837107222e46d38697016a192c678401b80361df400d803900060134015821a809b000c01c801b0056013402c87791932314c55a83751fee01ac6104059803601340018039005601643c087790056022455b80a1154902263bc802b01121c7c00683f90142027c6088155049d02861ba9329083d02267fb8c55265220cc4278c22810b0b445ec405980361e0400d87790072153c5288a3f0b3a05ca026c0031916006c3c080850222000c01c8a49003600ac02c871f009a31346398375259619c40434085800600e400d802b00b21c7c626800d10fa31f202cc103003501362a780a9001900ae7a6804d00563fdc3ac8a4f156a016463c8c21019a0554195889e80b306f42b689c9184200d419592170cd900ae3c0802b009a02147fb8059120a00341fc8aab0ada06f43ac80350e3e153c54b890712062aa428286c70dbe402c0ca82f111aa237419485d711722a2c044814d02b60284556811107a63d82050c80310c619e41e290bb08ae428434b80ef01da104437985f4811317f417040858056013402c800d07f23fdc04281552196141460b839f075e1b1c60a900b00de13ec46f88510f7a0f9408f83c3078a03ac7b08c18810b00ac0268059001a3fdc38f85fd02de153c28286c7032a0cac5e282d117d101667fb854f0eb2154425181bd142e28dc00688f502aa0cac101837100b2291426c864b148e4b9408888e121323cdc0448fe709d609ec27d8787083a1b7c5218a2f046a021202cca17146e055447a87590aa206f4283856d006a0dec52184fb011203ac0888a47078a0162044c551213205a413d818d0d8e10ec3e540598e3e117499788650f920d0c0c684d3215d01367a68781149200ac0268c7319160fe4006404d991629240158059001a44ac0448aaf0e3e306c0aa816f0bfa0132044c71f18fa19e43d9871280b3016403fc477082e0df4088873f08d901660068a490e3e109455789af136631a463e816b0cf20cbc3d9804d97a20b445fc402b9e9a00ac3bc8ab6805702f47fb802b0f021d640de87790ada01345088c4302aa0cac1c8866d106601bc21c8ce7038a00d40668cea809b1de4026800d0a9e02a463d404d8ef208dc21280f5009a03d41c3806f18e101360aa8997132a31040b58c36806b141c24383af096e1b7c38692ed05e100ae3bc8a508037000c015801b205a058a00dc02b003600e4001804d0a8600d49bc8c52806b058c280807f00b20604044803480ff01640c0807e80b30164162829680b3058c280805903021cbc2c2839f00fe00d40f28c78806b02fc01a8c4880ff28fc01a8a4e80b3058c03f805918a606c41a0858518f101662808543017e027c1ba8059006a03241978585179d027e2c28c4880ff293c50b859d11e623dc383406b86560554101404d8056000c01c801b02c601340bb807f00d6313c6488c1d0a9e06c404f925724ee405a03fc585050a01ac5258c4f192231d437881b1042a41ea026cab10506075c558402b8072000c015902d009a05dc5248c8701ae4bec445889508723f9c2da87f4809b40b40fd8a49190e035c1b091ff02822fe2015c0390006006c050802b009a01fc527850d01d605dc2a18501015d02fe97d81e511160e7c3e8881b097901fe03f850d01d605dc28093aa81133754363900b0d82237a03fc50d01d6140447a807f148a06bc983888b0f8e0b5451a407f8aae0ed428680eb0f5601a40bb8501094606f42b683670692291a015c01b000600e402680a1005607ec55a8a4f076205a405f89bf184100ae01c81fb0036000c02680a1076247fc0b480eb00fe00ac48289bf130a0e94044402b8072000c00d80a1009a07ec1d8816900fe47fc088806901d60df48ac81070a0206f483e802b017e03644df890712062ab498383a51112222c99790bb0fa219ec33e900b112e1b2c2b985d281b31c7c54b8c1909f202d4964888911160e9443188590fa22fa480582810d8e16dc6e885230aae0d6c60b82f723ce1f3c9ad85ac817f47fc075854306ba16141d29023275901fe50b80b5137e222c51b835d146a16143e38a44809b02840268c910a1a03ac3d58a4b017e036416c807f072220cc41b87d10f76402c79a86c70795036606c8c1d18fe00345e990bb10624bc206cc58f18fe003403190bb247102fe0bb81bd0e5e05244de89b91fde01d60228074809b02840fd8a4b137a26e455880bf183a0554195820306e20434799810701d605a483e816f0cda01345e9806318d618741d9915a817f07ec3ad8a4b15620ec48ff835d03c203ac5fd8bd30196204a050cc8701ae4bec4458c8b0f8e16a405c401b8072000c0cd801b01421dcc05f867f073e1b8c2808a5103ca375463d40bf8ee6324a050ca490ee602fc6798cad03620d0200dc19b0072036400d80a10a0229441ca81b10682326463d8dd50d8e484c27b823718e10e560cd80d90036) (ReplayFast.packedGroup 6 0xe455b405b896e1f5c6118ab700b631c2001c0150efa003400d80af009a005400180b904f207c40508b9515022e0c38f832b09b502e60508b9512aa25445408b830a9e0cac04f8a2b015205ac5c582371711027e2418493091e027a057c0151fee0132056c2d1170102863bc8b96813f2e245c68f891715013600a877d002a000c026877919161f5c646404d8036000c5c7401580360054001902d009a1dcc1f68b8e809b40b464340398656227444c401d8142292200ac0150036000c00e8039015e027c02681f70eee150c0d5850f017a02b422983410172326463c837707f64bbc1c58c83064e1a0c23c906b09d6068205cc29d139e274c62a8c7b0aae02e40638c850cb611e4087906b1f8e13ac90540c78a864c1c444888b25761f449458742817319c434181d3190902be04f8c910eee040a04fc04d17222e3c2a1850f0eee28ac5ca8b97017e2e2c983888b0fa24a2c16540398006006c00a801d009a07dc01c809f015e02e43c140bd94a20a7452740b9843a1bec2a1850f08a600340948577200a0dc4445888f064e1dc421c88b90ce2411434c85ef1096067438d81750dbe1b9c8cb80b906160c049b48e84817303b460840af8036005400e8003009a00e404f8107003a087437d856b00360054001804d0072027c0d584a30a1e07dc648854f149600344dc839b18ea155c057877106e24c5c1c690350f0a49540b4883701822fec63f82d109de067c90588b908ea3fb2057c9bd115a375204fc7831722150c28786fb043a00344ab8953025215dc8028371111e0c9c3b888b90ce222b413e404d809a027c3bb80f4813f01345c885430eee2a045c18b95172e189436380b8809b00e4026809f0eb603d204fc501009a06ac04f8543001a031c37d821d0f1e15dc8028371111e0c9c3b888b90ce21a642f7871b0dbe1b9c05780ef075102be37d832b01da03ca04fc04d192202bc04f8c92809b2e442a18a8117060cac802401d803600540fb8003003a01340128a49171e321c056c1ab0141013602680bd015a03543ad811c817b01345c786eb172a02e65c785010eb62e442a18a8112ae25544a8895314561c1c05f893f17160a5425b84bf04262e241cf872b1719013602680ad02961ddc64c86eb0356040425b8a51068231ea056c1ab1492321c050c34101ad01363bb8b96803b087c00d801503ee000c00e80b9004b0ce428786eb0b0a1cbc0ce84dd0725007600d80150006007405c804d004a02b405080d915e502b693d81ab24a22efa050c6fb0a861cd4975868b149e42f464140258172013405e8025064e0282012c0b9009a1bac28086fb004a1c6c05080ad0c3a172c19783a8815b1bec28080c92012150c1b8837324022a94623816d04ba233496a87708143150c802404d99221bac4dc811d01421bec04483b5073631d200ec01b002a000c056801d009902b65248c8b015a1e5c5da414b8eee324a0a0c16d06560d6207ac0c701e9049e32880d12506100c28c923c802b0b6c00a4101853a04044458ab7201216145d08c7b06ba1f1c600411d8282049c91781ab26e60472093c1271561050611c86f1023b32446498ab10e3e375a00ac015074d041e64881038fae324a063c103018e035457940c7818e05b44df8c4282070a7455b829d02da26fc61140f5956205b407a8cfb187a03e61bb85fa81eb3074917932081e705b480489bf249103be37d856b0a02089407992ea81db261403540af956230749818c4e80b70cac27d805a813f06ac37d856b0a022ac411289b902da4bac456868b0ce2307463f889906563fec3ea84c109f6218c63584b701f100ae36f86e700d50056015801b013e00543c186eb26621cbc19c85430a021bec142871b02d2171c07681ab01de02bc92881d51ece2f82077c0ed0e5e140419c86eb0df61c6c2e385ef266216142a18115015e00342458c490c9647ba076cb95001a1bac2c2872f26620ce428086fb0e3603b45c285cf171503b62e386fb015d005604f802b0036005400e80bd156a03660638c98817b0a7428081670b0a31ea00ac01b013e00ac001801d002a1bec3758501017a49448048ab4817b045405e800d019212dc55585cf154903265528aa906e607048c840bd8356150c27c816d016a402412e90831116223c1b88373001a266c4cf843910b21f4445c87710d1605ec82281cb0ce2312c0a9814b2372197200ac025156a00946a080b5112a3f9c00a825e804b003401286fb0dd64bac3458671120a2ab40448511076a1a5c3258aaa802b0cdc00a40258df61bac28080b5001a222c44a88590fa23f9c0bd87871baa37445e78041015d00765ca8a810dd6140405a888b10b21f4400e817b001900762c28b8a802b140437d86eb0e364bac3458685048a08948fa84a30082061443980af003a00540128dab02fe0f5c1dd409f8056013404f87830dd64cc42c287ff0e5e0ce428081150df61c6c2e380af192212d400640af8a4a148c1bf937f0111027e3c1809f1922028637585011562313c1b98bc305d21f8c0938dd5097a0c9c14981851f1d027e37d86eb0a0226e497580890ce20ed40208ab1023a31d2044d1f500d7019c975404d80362e42015c01b000601340154059a08a0ae421c84c507d100ae001802b003600e60b18c871916153c5c78059155e143c2bb88951fce022403580388113)) (q (ReplayFast.packedGroup 6 0x6d44188833106a071c7b392fd116621643e692db16da19c4339818f01d6013c0178f43259641845ae83a316d10a5e3be8a76852b193c713428389c241aa13ec0031665044e327811284f7002415d91fe84bf05b4314403b82ae153c0d581c90fb21f7c33788e111a600ea12ec7d90fbe19bc01d425383561c7c9418c58849f000c57c424980062cfa11cc00314d9085610a8d9e82cb36dc0b28ecc846b000c59e42258006087e7a68a6c84370ddc57c42158d56372206ac03301a908460a282f28033006489141d5836e41440ea4199851a0662101c0b3054644720ffc2a7223906662c587eb0899037e14480de805b0144016419382ee079a069c4a3063d028e051811701a501e60cc819309dd00b6016807883fb04ec24e40d38b5e10ac06941e189ea0eb20efc6d105963ff498841d7a55a2d620e9cb2f23fa2cb20e6c28905c5070e35c8b6e8383084429c41afa5362d041bc8b58834347dc8928bc2833f152c972406d80da28620cdc19f03361b6c66f4195832a33820c6c18d198e0dcc655419f975a2eec1ba8b9c83370ddc1bc8ca4832b0de41bb8ca6831b0ddc1bc8c9c82ff05fc58f8b670ca22dda0bfc17f0d3a193c5b4417f8c9a43ea0bec0030a9a153c662417b80063354639859f175105d65d18ba482e7002472c40fb993e03ec9b2416f800631645c3800d02d747dc8ee88d481f301bc27d884d0f9a03e201dc49f018a00ec28e416782ae127c0d8854f23ee235446f882f0fba21dc0e684270189058e24f854f0faa1f643ef882f0cde238420680c521ea1d120adc003173232945298ca7193e06ac081415380062f320a6cdf31c0e0ee4183834f1bf103fe8ee8a5281e703cc326864f198903ce66e8651198501f63d9867918b50016002807d000603cc62f80ff0297000c08ec77d18c503fe0d580031826041c44c8c5d0fbe1544470900b0d8e09ea03ec0ff0efa01f2087cca103863322042c00318ad01f6002807d021102068ee8ca080fb000c63180f30f0203d403e8081021e0212040c003001a1ee40408a41233200e462c840f18b50216042807d800601f43dc8c45010204468ee9326821f000c3c0870f01ea01f463181ab0006153c38f8a41001a466462c864b0e8a237c3ee80032056141462e40858356000c2a7871f148200348cc8c590c961d1446f87dd03de4664001902b18ba42c4042407d8356000c4d289a718c600342a780a918b2040c62d807d18ba1b4c9d8902a80fb43bc23b85530a0e159c25180bd076a01f47e383130e6e13ac97f410b8aa60ab415584548207116c33c90fd217e134c43488e921410016081800480e717e46de406d80da28c40398a5680db01bc0368bda81f74c2464f40f9a12e0db2002c0fb01fe03e400281098006304a002c0050006318c079871f0e2204060018c5c800b04040798551000600143c08109001a042c99f8a408217000c0858a5719661d942078cb48217000c08587651481042e0018c5b00063e2462c410980061fec52040058a9e000c3c08005001a02660548c58800b03cc3c080db000a4a3c0aa8003110e3112002c3b5046e01fc0018c5702aa000c62d806f037a04540c08679000a15fc8ff8f6b01d605a485d85e4800b1d642a884a30a0e159c73d8f5d000a1684472831502fa0262083c4f523d903ee07d81038efa03fa07dc0fb01ff000c62f40fb81f6000c07a80f902ee07ac079810101fe040c1b8931f02221e040068c130006041c62e8c5b07be1f82083c0031942327c36990f911aa402a081c003182602060018c450102317207fc10303d605dc2a880ff24160dc498f82490f11040e00189a48203000c63140ff8f0200340f581770aa2482c25185090ace000c6229327134e269440190f920f6316c3788111021213bc0ef83d51f9503ee07a8f4d01f3000c5c34081a22e1f84261808111a903d60018aa681e7000c63240ef85ae07da046c0cb011903b638f92be81d32aa41d08aaa81b307fc40040418dd2010206ac5b30755032639a83d0818f10ac1e040c58a9203fa05ec5030ecd02e601680c4815f0e5c1e340a18df628ca04fc54f0f210216435819c809b1944026405b8cf2164c7ba404d8a9e0344408926a803705dc0f480fb03f9005691a9204800700543c08015009a006c001805b001a02143bc81ab0aa2141c3be8c9906ee46045df838d23e619c433c816909a620c40758c830a0a200c7a187630e1e2322042c7790a9e06ac2a888910946141c04f80a101521f5c4e98c23139e31ec0429255071a40d46428833018211dc20b93290216112462a83b700f902162a780a90ef21f5c63d83b5139e274c0d585510946141c2b38ba1010a321420b90ef0ece01f47e3873702160c4c34487e3232902163bc87d71386300428286c7010a03c42a7832925e206548618830815b3f1c17840a18fae294204fc7790356466401c87d718f63214325849105a6300203ed0ef1f8e094a02dc00d00b61df45ca405b8aa222445c18779172e153c38f805b145602a45c585050d8e0b2c0ca88df11ba238407487bd11723f9c04f85070ce219e45c692cb00fa03ac27593a6813f46e4056405b83de027c13c403983de48ca001c015009a000c057877d001a1de401c927b1932308407c8ab4807306ac01c85050d8e17ac6118ab718f6177444c40398356016c36385eb1846) (q (ReplayFast.packedGroup 6 0x43c0ad8ca8821f06ac0d3816d01023fdc0878cd6810313d40ab82752095003e040821f14820e840f8857b00e6087c3c08779001a08f4632835d11220bf45c38331188a317440e829f104e47743e9814f11aa003c80543a181021de40398327043e1e0400685070a9e06745678a83143202a40d58ac50206494c563439b974a494c5d34395a6b23b141888e84872736dc6fd81171c690e16160827281871b6484680c286f32ea41bc8ca080e703fc039837f8ade0d163bc8004866f451466241db8ece45642cb407380e60202070cff719a902063be821f18c501ce07f8081043e01cc8cc81db154d03768cc81150a9e154c212873d06d62ae406e91dd0222235456492e501c2190c22a8ac681c32454488873d06d62ae4144829f06f24774357815d029e1f544759139088a197407041db891e154c12e81db0b0a317212ec42d170d076e0b685650076055c7ef8c39203101ce283877901fe036c040821f0f0201cc0ed9253020a290412e835d17e201f45d88ccf0356027c07887d521861ec203ec71f00f909761c28c650e7a056c55383391d8e0de45c341db8ef2087c2bf810503e20ce452081db06ba08f65f88c650e3e1ec40d58b8683b70e146328b870f723c6a082c6ad154d01ce07f80db0102087c0c0810503e22e1c52081ab0f021de428392531bba087c0d380731b6e0d741bf41a780de32f40818cb4820b1de407f80db01021cf410f8105034e087c1ae8a4100e7377462281db18ae01bc6db83370e323fdc0398bdc83b7055c2a781b111ae01bc62b41058ef203fc06d80810e7a087c08281a786d629045f8816398ca04fe38f80ed0bfa23740ab88b91fee0a7403f8cc8820b03fc040821f14821de410f8c65043e1de41ae92310afe04147ea8c56820b0d742a9823718ba158c62280f78362153c0ab904b01ee0ad40b1410196b21c7c5a081af216e1fa447686af0ec204145a740ff843e2cba07bc25d2001020608080db043e1e043bc8c5901022cbc07b8acf06721e5c53081ef033903de0d5871f03be23547b38823100603fc07b928317e103de08a82fd05120d74622800b8e3e06ac1bc86af034e41ec3b0834509a61bcc0ed80f70cae002c7db40ff83be23542a7839306ba02a407f408181023162073ccc7031a327409f811118e502062a5864b165e06ac040835d17e20344941804d047a1c7c66b408182da48c43a288d511be039c7ef8ff70102335a0cfc111027e334a080c0db0202087c3bc819f072a2a0c0f7833903390e563568765159e2b149b38ac6833f087c597854f033e0dce5d280a91459067e2a786ad158a02a450c410181b6087c3c0877906e6067c0808b8682cf2e9438f856302ce075e7fb8ba882031afc62c8ff701f748c43b2854f0c961d1446a810101f632a2080c7650a9e06c40808ccf19ae127c22041018ac6059c080419f95fa2d345ac87650c96067c38f8b4f03ae11aa1b9c21f06e62cba1c9c73d17e219ac072864d20fe38841bfc33705c50dce2a7809981322902189cb31046e2cda178cb0123ee2bea10fc18f00061e043bc82f1043e0c4c59f43598c9a0e341bf8bbe8283000c5918af9126224b40a04313885a021c00642e180062be459682e11669087e10f80030ef22cfa10fc18f05e2036c10f808784361c7c0018373010e0e3457c867110624b2c7b3880301d618fc83d421b8006086a10fc0db031e1cf41ac836905e200d60de800300fe087c034871f0006159c1898a1f164624bc59a8831106a0cac388867910061f3459b875d006a134c7f08b3086b31de41ac824886ff145491543598f02063c3bc82f1001a0d641bf835d070f000c57c8b1b038e0d241bb91810c9a11dc20b92e50ce211bc28a80eb23e50dfe3c0818f0ef20bc41ac837b80062be435c8b2c86e71c7c00180870cf22cd21acc00d06b20d7403f81c78e3e000c58d864d038e2cd21acc71f001a000c179c1d30006021c338867926c22cd2178c779031e1e041ac82f0802b1f4400a82f286b300341ac824900062ccc1a481de86b31afc3c9427d84fa1d94001936716690d2600188e11fce0f3457c42f18ef2000c59f80db05e21de40c7873d00061e0418f835d02fe19ac0728a1f0687000c5998b1b019e044c2bf8e02863f000c0e98003036b0e3441981b516650bc63bc818f0e7a0da406d82f1044a063c3bc80db062b09f418a82f311c23f9c1894315831e036c13e801510660c4e001884f16450bc600182f104fa192c17988df11ba238443b88b91fce0ba45858af7160a4d9c3698b030d3612142f787e715fd0bce00181df240a2cac3698b7485e3000c13e8af9002a20cc174c38d0547000c94b40158c961f4400a82a2858b000c53c81df06ee482215cc0030506192c178816d05d20cac16282b90c422dd2178c00316162bdc0ef832b0fe10ae632582e906560ae2174c003058a2caa15cc39110660ae4865428380062dac49e893b1602050459240e38ace105c22a80e30c620a0c31942e1836e0b6633c8f38858b1c7c1bb816d177e0e3428a925e85730e7c151c8590fa23ea20a0c37702810a7633c91b883bf192c0cf41c78cf246e445a88b710c6200c3e8875d25ca133c95141b58c961f440cf414183be14540a041b39e9a2c220c7c77d046900be1bb816d000625244a3920706b20e2c26186f30dea145428c851b0366) (ReplayFast.packedGroup 6 0x38c9418ac4807700ec0a5407b89ea40cc0ab82748077319424785530aca1c7c7fb8aa70076317200ccbf103a21a3c08a80cb03e2006433580f3261900660e8811503e22fc40658ddd24a600647bf81911bc603c40ad8ccc801700541b4807b001629bc0898b4114461de45ac810102d5002e00a836900f61de41b48015001e018c0058ce1159e32a40b680811fee335a005c01501220dac144836905fa030c06e8acd158a2ae40ef88d51ece208c401800a81bb05f407081d101ce059c0ef40c386d2005406180e11599030e24785530aca005406e9231007631740888c4481230a7452f8a61029e286203dc1d1022a07c403d81130ef2141c0cd407b83a204540f8877900f604540e8868f19c2043c567407b835604540e8868f0eb6141c0ca8103021e2b1c92980c280b7033c1c69389024100563be80148073000c0e18b46802b01ec1b48187001e018c085808f01221de48cc8003002a2ca45bc8b6903662c5c5ae8377065217e41c4805b106a2db4426803916e606fc27983ea802b466400186bf036a041457a8aff002a2c020dac00316d62c645af80158c9617e400a923e820b07bc8cc871f06ee06d424180390b02148429d81eb03be235440181050ec107ae0018b25162231cc19486d307123ff416541b58e3e000c0da936703be2c9c58988e10652400a0dac003164a2d84588867906520b32085c07b06d2061c0858779036a07aa0d9c003036507ae0c08225049d06d60018b3d05d220cc001801516d6000c1bb81b482171de40c38003056607ac08582b51611042e0c38003001e018c0858a2716f2086c1bb9181071a2db4338883725961eec075811e82170acc0f581870006042c0438a288217003c15981eb00f60dbc0c3806302160a7a159c07b06d2061c0018509001e018c9298f4d05662c24513821b16d90ace15982b58006021c58542b38006018c50f81d10a12494c14fc0030436021c5b7421b81e2047c3da82a320cd061e03d816f86fe2cba093c00316162bec43f8b0280f701ec0c7807b0239044e3be8b5680fb000c58d407b80f601f207fc3c5071a20c44198835106e218c3e8884d0f761d141f290310242190c1cf86910182371c22b407d8ef20924632407b80fa01ec3c9835d262a07bc8cc800f0122023c39e868f00c603fc0bf8b2f0436044c2c0853b25ca235446f880310a241ec5868b31166e2ccc2618664822704ec00740ff8eb61cf40018bf104a6049a03ec551112101ee0b7835d00fa003c0f5857f0e7a1a3c031818701ca19ac14f817f02260d2407f807a82272d345f8811314450a7e001854f17e2094c1b94187870e2fc45208b2f01da032c46f87bd024101f61ae8f4d0e7a1424347807d01ca061c0bf8b2f0692077c58e80ff8e3e491407f41878d1e1cf4335800317e203cc83f8e0280fb494c03e838714462fc40398b4e80fb000c03e8bf082df05bc0c3423d8d720e347fe82f082d705ac5a64175888e0ad4224416f83d61a3c11e837b165e05bc0f5837b047a1cf41b581b1170e29040858174830f10c40c3421f80062cb20c3c509030d075e5d480031609061e10f818703ae0dec62c8797165d061e11e9253030d0a765298003144108f61bd8c44843f093c5c34187830e075e50f81c9800629020c3c1b702eb040c1bd8c5a820b19c415940c395722b3c0618acc81ff4b942a38c72818705d45414073853a22d49a280f1170d003e10f8b2f0efa1de4007810503da15ec2be857f01fe01cc10f87810ade00140c3835d17e2030c631821f0f0203cc0be856f000a07245d88ba501c6034417641c9843e1e04079856f000a06ac0718cc702f7034485240e382fa4b9446f87dd0392055c7fb817a8187052c2b7800506ba2fc4193854f047a2eb45d880ed0e3e235446f88030fba21dc0eb8bad0ace055c06281c9038a0e7c0d480c101c611242258ba70a5a030c33c88c2847b15bc0028c650aca1c7c01d81a79fee31720c3c757001d059e0d588d511be3d9c3ee91490392055c7fb837919ad0416007821f0ade1de43be8005020a0d7435f850711c62fc46318b8704a6319207dc0fb18b1038665382e701c1058e2b78005175a2ec45d78167173103fe007821f01fe058a06ecab901ba05d68ee8ac511aa077a0b1c21f154e01cc193819c824f05f45d88ba502ea1c7c0934105801e1df43ab40ff83de2a9a007c0ff043e29042b78779000a1df4039821f0f02069c1ae8bf10196041400780e50cd603cc6d181871bdd003e3c0800d043e1df4631821f0ade1de400281a706ba2fc40828163001d041610f8105001d069e3be800f06d6087c3c08105001a15bc3bc80051fee069a0ecc0a9198d069e3bc877d043e1e040ec857f0af631140d38c6518ba1c9c2b180f718c50766622819f034f318c3f28c58833f141c6ee925318ba06c42a4815703921f543ec87cd18ca318c62b8c5b06da05a487c400f843e2cbc007837e83372d645a081af23ba076446a8b4f03be494c5a6400f81fe003c0a54195835633840ca8ca703b2477466687d524a60cda007c21f001e29020a7c11105ce2922007c21f170e003c0c081f1043e06ac0b6814f06ba2fc404f87d51ece43f43bc850701b6056e04f87df11c21e5c0768cc724a6333a0a7c00f030207c410f87810ef2043c652819b033e337a087c5070e7a1e5c0738ddd24a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac33886e9006e1c6c02586110b8e1cbc2bb8099111610e403380810356072c0608325069e0ee403c81f681032d540548b5080f315042bb888f1172222c21c835d17e206ac04081cb018204f48dc844b1985019e5d680a9175101364d28c6301b601244d3875706d6013400581f70b96009437d83390a1e01e438d86c70dc21ba418d832300ce0904047829b055a0afc1608e511d123aac76982191d7501e638685ef0a821bec03c86710ed21a2c0448c5b217a2902044cbad0f822e9a03cc00b03ee4e0c37d83390a1e15ac05b807904420a84158819d1b8a3ee446c86091bbe00a404a808880f3311419c832510960b940b48078816f002c0fb93830df60ce4287837101421dc439882fb016e08847dc40b786720c9204cc4f12381023e1b887710e3a03942788c5c8113088c18c86ff0b5501e639281d50a822bf41499340809b01ec06d8335013201e4103820513ea27c44eb854106ba2fc449a864d009a23ec04782730bde18748f889e480f301e437d80db0a1e01041b5806b8df601ac370808880f30264070404981b6012498a8079188a0d7417140918416082405b407981b6143c0bb84650092132c37d8339070601e438d831b0106419404889c1016f03244eb407989d205dc37d84d50ad6002c30e849b0c3a182c11f833903020bf47f7884b010609ac13083d700f235946c381831ab10296287871b0d8e484a048c209016e22a2024c00b18be036c42f84e9070605dc37d828501ce0cfc1b5850f0ad63cbc44a87bf00922d5c52f81b1014a33147f78063023e03ac0f385250a6214d429b84ef0ee217a41f983ef02e90126797888f117213c4274838309961bec19c850f02ee15ac90980490d8e24d45aa871b0bde1a643388771014214bc29b85290bc643b40f3404983621c9429e84f10abe127c14486fb0672143c0bb8f2f2426222444588950d8e208c417809108721f443df871b0396412c3a285b9014e05742148fef00c6098414d82a5064a3ba41728347238e156440588570092047a073c00b19a22d440d89315003903962a0859081b7002c62f80db154d038e326817a815302a479740db8eee318c06d8c45165e0d745f880b501c6222c3e3858518b1036e5538c630eee036c2c284f90f863162071c0b5111610e43e88c4506ba2fc43e380d702ae406495f800c81c30d7462240db965e13e405a888b0872030c06d40dd8416081419240db81b6099c66940db81ae030e0d888a281534b84447409985a24172049c5011fa212fa048c397094200ea039c00300e501be03781ad06d9021e3e3858c81031944068854f0aea222c42c87d10c1a100a03fc09f148101ee0058c5e809b153c026407380162ce202dc7c711150136333888b08721f44394403b8e4a06c4417402f805e29b201cd02d251900d68168250805f0cac591401996da000c6664015975e000c584400f8646469438d400b81b61df43bc802f0032002c00a800f006a000c14b8b7916121d942168b6d16d200e435f8b48807319e400183750e4e1e2c9b288e9106221a47ba8b5d01262c5c197838e806b006401a8003167e10b413e40358032000c0058af8805f00e43bc877d06d20064005802f00062cf4001803b167e00d418a403b80062c2c04382b880731df43bc80190006002c01c835d049e2cf40018b3f0006287c001868f038e2c6c03f864d01ca19ac1a14039803208d400a800b0032141c01c82490e3e000c179831e8073000c5848b0b03e22bec1ba812724a608f2017c0150472006608e8b2f0ade0d14005802f00321afc5c34019805e00643bc835d17e2153c01c907f007607143ef88e101da0764530403b8a9e055c7fb8c730152292201cc01500160d745f88507007231941ae8bf1027e290201cc54f145a07c45d8807301520e6a017c02f0032002c3bc873d0d1e003c12e816301f607b409d8278805f00643bc854f01323194005873d06d62e1c918802f0afe31142b1855301ee069a017c73d188a29047fb819e80330054553400b8ef2002c00c8039005e00e40b6800b0032000c0e8800f00c600ec595832b20a62dd402d82830c96152c026405b80062cac195816d046e4a5c5af838b09f640a2026d297245900be3be800316522de4195802e807707440a040198016000c00c803902da016c01d804d00062cb40d08b3280b7063c005403b82da002c001803b009b0d740268b21252e0d62026c16d00060ddc1ac8b1a8077002c0018b3f0016003c24785530b02049400181d105c22cb496581b70ce23ce201cc0150472002a00cc00b0006074400a800f00c607c43be8507003200e401d8b790d72289c5b483771692016c939403b82da0054005800303a207c4347803b06ba19ac0bf80e51c064a5c1ac90228077000c0d7838d1066097c3e88b4b03be2d1201cc5070efa074400a81f10016000c929803916f2289c2738b6c8073002c0078063002a000c0e8877d03e2141c00c85531bba494c01c835d02da4a5c0438359164100e600181af007200ec5bc86b9169100ee001803b009a06dc5a1404d89f6000c01d85150a3606dc07f8a208077000c92a82d9145100660018a7714f2285416284e714e2494c539400b8efa05bc597800b0ef20d745f88015001e018c2838019148200ec63181ab01022b3c663816d009a01ec66b40818d1e03cc0d581d10e3e) (ReplayFast.packedGroup 6 0x74797888b0872168c03fc2d517e100ee03e808700760724281808509ee40b400181b1068231646ea86c72426318a01dc03b010e01fa046c087039100ee01d8777003500ee001801b0ef63194001808700fa05dc01d408785b6006e043801a811308dc62c40878ee6020619f80708037006c0078555205a01fe0d880031826020400e403b8076318a00dc003134a01f403f850f00fa04640dc801a80ff000c4d3407d81ea021c03e807f00061ddc3b98a41001a318c083808d18b9021e043807d00fe000c07a8155016a223452080930ef6318c2cd86c70b5a0222049c00318ba041c3bd8c62811b02d444681550006166c3cb86c70113316425f84b7073e03e462b4087800601f407a80b5111610e42b7807f02aa29040c48bf1028631141b087828103057c24c407f81ea15bc001807d028631141d88169226a466c16b819680fb003c084402f800600ba03dc243033101e6007836e80eb003c1b24071801e0da2037c00f046501b6007936880d7003c15740698a7e1c02033c4e306cd01362a79260809703ac2a180cb0ddd01260688294801f002c0078018808b2ccc598929f1669003e02480450006003c1af8b2d008a000c007835f03a60e3441888390096200c6d384ab0492011400187270ebe130c8c8917506262cca025c8391b4e4a4a024c773001d01165978049001e1dcc63280670092012c0d88045001e1bb42a1836317e20074797888b0872168c520404ba62a01160228049801e0d7c6224045801e2a9c05a888b0872030c8168c5c804b0ddc044400f804a000c0078b3c804b003c63140198092317a007c00b001e2ce4005800318be003e00c800f00960922007c01900d6003c025806101022d645f88045009a002c16d8a6103ee027c01284390e9a335a022c04b0032092402240619616000c5d8404b80c20d74025806580fa2fc2025c065009601340328b2f04a6161462e8f2f111610e416d807e80cb003c127800f170d0186035821f00c9012e1bb84fc808b2cbc022835d17e201840078541154e02d444584390f8e012c03d809f14b1012e5168ba5019607140ab8070808b0184007806b009a00640548b9915722fc4529816d09f201e484181ab201203ac0788341031a421464f400f801e006412480db001f003c036806f009605240bb81bd0a1e14343d5837d01d601a403a833902ee1bac3978fef01ba011486840758006287c59b93a91e5d01be0368595009701b400780030e3e013400583b1047213e48b680e5112a1b1c7f38755009501b6035821f001f003c28086eb00ca06f403681770672052439781a301ba0e6403a406d80ca003c0358061165e002c0fd835d17e2140403680a1069a0aec086406d86ba2fc44898917010e2b1479e81da80c30b6c026405b878a024a007c05b00c201941ae8bf1001e01b45a8400f965e290479788950f7e1c7c27880e50d8e0d74287833902ee3fbc03783710696201419286f1001d01be0bb835d17e2143c19c800b021a03ac046406580d63112030c05b00d6013400581fb00c22cbc1ae8bf100ca01b604380d680cb0d745f8871f0a82002c2788f2f01ca222c44686c708721f443e692e500120d34799816909da1d545538157225a07140c583270196233c0364061801607ec2a0868f157227644ea8ca116820dac52981f302ae02d414486c90b5a2224445888d193a218c21c86050fa21f3432f9033038a031497281a901820e7c22584790912327c64d806f22e603f202dd315165e0134035806106ba2fc40328ac901ae016c05a406586ba2fc4797888b0f8e31642a08f2f11161f4497286430c0a10e45538157018a07141cf806480c3150455c8ca106d6055c05a888b087218143e881c5018a4b94215839f00c23272035c06b0032092400c8c6500d702dc0528bf105aa013201dc50f067206c401d858514820d0462c403b836215042af801d0132127c797921300d62224445888d0d921b3c256803b08721f4442681a303964b942dc80631346315c0538429015e0f9206dc01918c902de1ba84fc81530a241b540a585124172050c541016a002448e40959756000c583408f871a022641883fb1ece200c28a851323b502061ae8ca880f706ac2b8888b087240cc038407986ba2d02038c58501ad01ae99b916c80cf2e1c8208b2e809b002c00c8782808316545304019808201cc00c404980062ce2020c7770032000c020836b167a003437d92eb0d1619c40018b1b0be22cd2020c0190006010459e835d00062cb42e0824e80831bec020817700920dac1c08dd905924262024c0410032000c3bb8b3d06ba000c59683830df6198c42f854102ee0a1426583390302000c17e892f126224b450f800d166e2cd4802857709e2223444780a524261eb442688b90bde1b2436786450d3219c433b80a111062cc440e903100e20cca020c01900920dac11a86fb037a1cd41c0937f0006002c1d8806b09be0104536800309f245b444a8fe700970e441978b0c809300640018b3d047215040019005065e0b4458640198eee01ec024804d19ba27d406d83390a1e1bec975806b0ce21a2c37480190e3614448814049809a0d745f880db0672012402589f112b624d40d580e313d2161403386c701b9012e025804c80cf193407187410d3e035a025c54106ba2fc437d80db0672143c024800b25d6)) (q (ReplayFast.packedGroup 6 0x3fa040c26f084601ce07f80c10012012c1a7807480b73c24790828f1c3d009603980810049011635480e4806f00dc07c4025800601cc59e808f0eee087c012800300e62cf404786fb0e6a002c00c892d0182003402d83710ee24bdc3388b35260e2224445889510c618147f392f1161a0cec0228b370e0a049c36991570a2e1c8c39086470c9612bc0b0814a808b002c00c809301da011202dc00300e62cf400580190182016c06d809080b7000c005801900e62cf42a0821f004a023c19d805b09662cda02dc6fb00160064049802b008b1bec0018185166213dc8c8888d109a4bac97b8671166a016c022408f801600640018b3f054613f2039c00b0032000c3b98b3f0546023a01ccf2f1012053a012c02500062cdc03980030182027c5364025843e01cc01c823901820cac012824880731ddc11c803925b2222c42c854102920dc400180930282003428086fb25ee03b459a92dd097a2ccc1cf9058807308d43b980c104720cac012816d09f2000c0078039206d053e97880c08297119c1e484568293030427c816d065644da0a0c6fb21c503060a08003018105060078c12805f00bc597413f8006006c66c41279e5e1b4c91d41258a1e00740ce84dd045a1c6a090c289062d02fe14480be823f0a24789411d851205e204bc289012d010e144804282370a2488e40658bb20192010c289004102ee14480ba82330a2459d411385122faa088c289077d043e144904c82170a242d341098512073a083c2891ee50416154806482070a940324101854e019207fc2ab00c903f614c806481f70a6c03240f9851208a207bc289044d03d616f806481e70b540324075851201d2078c2dd00c902b65b8800319a5005e00b80ac81db005c4564029802e00a2073c4d709ca0692072c00b0ea21e0a071c2fd000903860cb8329065a2a9a06ecba500062c0200ec01d01ba0c2c35140dd9da20c44743406980d22c32025c0dd0bfe012a06ece4d1c9e0bfc723401d803a3972034c00b000603345ef8bdd00d22f6a066c00b000603345ef4079855a01e206dcb2f06522c32066c00301ae443c5be40c98192355c6c683071af5032606482871abd032617f830d1b010316287871a8187456417b80c88183003c59140b781360702057c0af016e3c441848f22817f003c11740b7815e0c3c1808f18815f39fc73783031ce902a618683111ce9029e0538e5e814b029477740a79cce0a3c6f440a59e020a3c70640a19ab2356c29c409f9e5e3e640f040938126269204cc2d100c9024e001892e804f0d84032402383ee0ee200fc2d300c9005e00b80270046007c4d380030c9100960129024812316941c8408d9982000c5b2408985a601d2042cb7d00062bd203fc13d0afe23c203ecd151a21007600e8e4e80cf0c1c74340578a063e948b8921b00ad018e00d8004809b166417b404b9d0a0c0474340418e3e13e4072403b8262067200ec30d1c8d006e033800300361ddc4fc877b0081006e00e81bd009a045403e850f02ee006c2b6856f000600ec02589810ee61bec40680911bb2034c075867107863e0c23485e905d601fc66e8063198501fe00186671112218c22e8ccd0f2e32fa025c03b205a155201dc00300961dcc007803b00961bec3318003009a012c3b9807f01ae1e5c66a407f803a0e040de80030ade013408a880d01d6199c44a87bf09722fc414085891112218c03e800f0df63764338877302ee143c2b6807f08ba0f0c97184ee80ff000c042404b80ce000c66b84f10aaa0074026807d00060d84286804b17e1019e00e807d0f56019a034c15f21a5019e026800300ce150c2bb88950f7e007403e83610a1a2fc407584b880cf150c2bb8889003a1d6c03e8003008227b428680eb268a01e416a89f0809b007403e80030b2a2902020c00f0aaa01f4287801b02ee15b42a180030082013465489fb19c230c40de81e319ae018c66382130aae0ed4667806701a615dc1e188891116143443187d101d611646ea851708a1018e2a1824c809b0104007855500fa143c2a18003003a14343d580eb0112013466685771112222c44a886308721efc0348617046e018c662406980fa1eac0018ccd0a1a03ac2a18cbb21221464930807e809b01f400e850d011203ac3d5868f0a1e150c001804d00d208dc05f8cbf13ce27ac0ee85770cfa19ec44587d125ca4b3c36585d3010f0a2403c40698a86000c2bb88891116218c21c87d125ca4b3c36386cb097a37541cf81e5197e279c4f580871965013603e850d01d61eac2878543000630ac2bb88891116225443184390f7e013430b82371852018e066811b00c601a2026c07d0f56000c615850d01d6309c8488519009a01fa044c003011230bc66a815f1e5e222c21c818900fd022603e850d01d61eac1be850f02ee150c00180891992035c97d80cd1112222c44a8863087221643df91e70dba32dc03186170d89022600181e31825021e84880fd0a320132042cc2b03c63332020c00f0aaa006c03e8003010a0104654408580fa000c00e85951476297c0f18a49010a1eac52d408580fa1c7c28680eb0b2a143c2a18003010a295c11b8a590aee222c3e3807e810b13dc7de80e511121b1c4318dd523ce296201dccd3185a078c66e401d8006311400dc01b011a00ec0d883410006022200dc08d0036021c0d885430006) (q (ReplayFast.packedGroup 6 0x87419f87090e1a02ac060800b01f60bbc00f82c903ee04841fe807a815702ac08140af818206c40578ba91e5e3d3c81540af8182443c3bf406580060192055c00f0215022605585ba80cf02d403340778182002c0fa801c80cb009457c4021815e1ac42e385c50b921664308802100e21dcc038807501fe0304007800b05ea022403288f101ca01dc01e40218c22184c38c8717015e008435885c50b92166400780bb00fe033c17b81450171033e2e485c50e32031e38a80c08187009459740bb8182002c01387830282007c164868b021a126c0fb81208173068c09b884a815f17142e485990e3202ba010c5c50b92166438c8021015f030400788d10175008606080af0e3202e42e285c30b92166406080c30e2a01d4007834f07ea11cc091802105ed030e007871901721ac42e285c90b32030400580fb0e2a031c1fa80270f0604ac06140c78b8a17242cc80c1001e02ee17a8714817317142e480c1001607d438c801c815f184c070407b815e3a1c7548e351d9e3a6c03d8db6815f02bc1868eb71c7a370c772807b1d4902be7178e8102c609dc74140ab8156386c1808e2481570c3c1848e16807f0c740558291007d00b61f0802c815b38541468e2a8157382c713828d1c2502a61888e5881470b5c06f809880b301645c3406f8a5a427c03792cc813b2f7c0018b14811f030477b874f01523c8a03fc04f039901de03181d280b702dc05d4053873a37ba027c0f30ef6021a01fceed051e382a009c47300b6004c0368214802700fc029847300660f8403f8013051e031c78188490f4e030473582c11c7e045c02780a302aa01da009ce0f1c22095400780c1022603e407b8e251bda166400983090dae0b0470b883f0586379417c8f8b1c460cfc055407f807e08c4029c47300a60a3c0bf8f0680a711cc0bf8e1c807f11cc7858e2104020304036817f042a3c741f085b3007e3c8c7b7823f04aa39d4782805108161fe405c884102a2035201fc17f1e3a16cc060800f0d8e00fc02680ae807f0f8411f82551e0a00b62ed860107c2229445388410f4a08ac067802c806316cc2d885af1e4d00465158025148100060b7805300020994098935103fd00060298001002204cc005803103f500466a38053026a00040298101008e00fc00880e7094605ac1fb816880a700fc0088001094605bc7c6852d0a3e113c6398053011e03a4056807f006205ac2bf921d0c961df40be407f8a3e128c0b78f8d0002004401f852d089e31cc02982650276027403f8dc481d305bc2518f8d007e0044296851f089e31cc0298001011e127409e81fd01ce05ac90e8d430856343a047c4a30a5a147c2278c730d6a014e0298d1c80d70b5c0fd4011802200fe007810509c6135c000810b00de1c6a008c011094e12a400782f6802300040088d8b02ba0302008c06d0a5a147c251816f1f1a00442278103000200c4251816f1f1a003c060810b007e361468c8d071a56362421583e102b22b4201fc4a302de3e3401f806b02b20c040748d7c80d7128c0b78f8d1a5a34bc67f842b07c2319a01fc4a302de3e3468d8d0d02b203a2008c101008e128c0b78f8d0022046401f40118002002c035806d006a00c412d40018002098c035400184c6128c0b78f8d0a6214b425384e50a3e003c084844f0182040c7b7801102f205ec147800123f20d3415d817503ce10ac63980dd011e00948878b4c82f7030425384a905ee05ea0bcc4a709520bdc0bc40118182129c25482f9002205e40bd828f00010426084810482ff003c0bf416f801e05bc0bfc10f020505be007816e82fb2dcc0018cd482f7343469083091a2d05e66988d99061235fa0bacd931a5a0c246be416f89c2135c03684070216040a0b6cad30bce0b3a0b5cac9000629d20b4c0092439059e31c8e0482c73a041238dae809b03dc07c80130099036606c823a81870e0406140fd801e0cf205fc0bf01f905360a680c0816302c408d41619f4a047c084844a815718b4055827e82bb35fc1808d3082b706f403a40f5805e1dcc03140b5864e1c52030c061061a0bfc6c140619ac20c0c6aa404b8356150c22180c08083003c0ad80410676012c9c3919680831b1c049806102ba1b8c038802b0081018600580f50d8e024c060874f00e21e0c0308a6f16a61ff40158b5080c301c400586c70126018404a8acb06a600ac668406180e21b1c04980c100c22a0c887802b15910186060859b02aa02d494480148083002c0018025012a29ac03080411611012e08180c102b6012a0aec0c10016000c0128b0714d61ff40eb402b8df600aa0adc00b01e207da0abc69303ed053e19d80c480d301a4060414b872a471472e414995ea009458740c981360322033ced100ce3ae2093c0d719a10336060800f00c60332090cedf1d960c3474640ed81da399477f830f1de903b60768e7d061a39ca076c30b06223c7a072cf251df60c1c78a409f8a5e4b8c1ad40978182443c06b40918dbe12da047c00b176600946604081801200d403580c100ea021c5c9835506ae0d3c2ad8081011e14e404b8e8d01220c1472a409182423afa047cd351a4a0c1469e40819a6e349c1828d3e80e705043c1403585ae023c04080ff0c860024101807306760c9c07f82bd010e1dec81680c1001600343158035000600945838d491609023e07f807504f6) (ReplayFast.packedGroup 5 0x2c15d8075069a04340088393019600ba014c07f006200b43a487530e9e007406080091d1e34d469b8e951be616bc01480671d0a096413686bb1d0236bc2ed805105760af47178e93022e188c47b80d88053003c0144035801200b2019c34f017d00c63a78751005a0a440188081041a053403a403180ea0304107938f05ae054c0a4402d805a1d443a780c11dca02a4748402d8ea21d243a9874f003a003c0878035047e3b846a68d4b1dae00c401d8ecf04d2095c6df8ea1005a011c019811521361094190402d9b7e00b4701403b9dca03041878e58806700cc1f08216806b1d4400e803b006a3b8201dc11500fd00d6007804d001e047c021810f0ea21d3c0608053006a00ec2a287511d420adc3a880c10e9e003c087803b023e014c3a9811d0e7a002c022803f000603440af8126808b1d440b9403f9dca21d4761403b9e4e39e41848f16806b37846d683091b9d00a61a7810700b5008e537801b1595008605280ad05160a44787401d8d621c6438680ab001e008401f802300521d443b9803b004e0d3c022817700c600bc00e808f08e604cc01a4045801601dc13880ef033900a60148020804700840118029810e0262011c03f00421c6438487170e1a02ac3a9874900c2011401380230ada13bc30e860b012601e404181a307ae022c03e8147037600a203ec0c10a721184076407981e20076060800b03f60072030c00b00ea0d2c0228f33213209c40d1812a808b002c03b8157109500fe38c870d0156031a011c0c1001e0322010c02101561c3438b87090e32008c060800f0e2a026c01f80450ada178c30f83f101d90116055870d0e32008c01f80c10e2e002c03b884b034607dc09c80ec807f030438a803b801e0842011c7190e1a02ac007800b00f201143c187530e92009c01185e1018e0d441a5803b00c600fc2b68351069e030400583b109ca3d7406d83db04b611ca01fc2c9032500ee063834f004e00ec03e812f00ed00ee063834b06a20d3c007809f018e0d442f080c11eba14e423180ec8047002c03c8783004e011438c87090e2e1c34055800f0182008c2b6806301b61c54007834f06964b8c23993551a3e01fa011c00b00f21e0c3a48753008a1c6438487170e1a02ac01080c10176033c05a802700c20d3c011807700fe04cc01d40238126002c011803f025a0b3c0b6935480c30304030834f00fa02846ae830d1b350286295852701aa028409a807e81ab0c341468d78819f02ac386871900f201140058783004e031c1a7847300fe04cc31d40bb91a2030203cc70925d61dcc3b68079010e002c03dc01f058d01e60108fb30e321dcc03c8087001e)))) (q (q (ReplayFast.packedGroup 4 0x26005802315062b2c8208773159d001e007800b16a232846688063015d000600480070ea21d243a9874f003a003c014802d0002004c01081e901e9008600e874f0ea2001c0048029005a1d4c3a48001004201b400581fb00fe05dc86440218042004a000c56d00ea0304005813300fe0004468810d02220e12000c001016100b6014815b00ea00243a7800f00160d3401682bb021a079c16b84df09da00da016c34f018d00a6003800b03ee07d4004874f003a143c06284ed017100860608021061a0c3c053400980120cec0048007001601aa004c00700fe04f4099800903d203f2004c77b0e9e001c00581f509761d44060800f0ee60034004800301c6012404b80cd01ae2e94107815f02c23992004c1490186002c04a81d700722bf2003c07500524e3c3bd800d006a0d3c0038029022a00b43a8874f003a0304007814b205a043c03682b705ae0af40b3862b001203f44a0849500d200bc34885f91b82092c751402f9dc60c2476040098182003c0928fd900d203840b240078ea61d240168031000e1d3c060814b005a0024059800f023e011c0514029805a1d3c0608029005e0024059811b029500be0148031005a1d243a98007801e0024019834f000e34dc08380b6805300b43a7802900fe098c03680c1001200cc044819d001e) (ReplayFast.packedGroup 3 0x3ca002c0090016000c62f801d0012000404386fb000a000c0078777001a08740098011001601c40608543002a42f497b8c5a802b1bec287856b03ee024c00a80850f2e078c06e80d70aae128c02b92f9048a00ac02f93811d39004e0008087003d00265978065000f0004038837d010e002c027807b00e50016020814e800300043b9801880032cbc00387730002009c0078b2f000a004c0048ab8800f1dcc0018001004e1d3c060802102be12ec00340138182003c03181430025006600580190006000401381d3000604a41c68513106220e44018da70af2130c3af8b3e8043003c0028063007a0162009c04b1731)) (q (ReplayFast.packedGroup 2 0x142b68177027e018c00d8d090702297440680eb0026143c00681410df61e5c338808d002233440af91ed0da605c426084f310ca32e400a905522ce147c02a806f1a65005622e8cca80231bec25180d3017a00441e7805d0122005a009c005001e00243bb806280231dac92640058002002c0028783010e) (q (ReplayFast.packedGroup 1 0x2c027801f0f0607e437d800525d60b0c1208085013a0524012804b151900260008086800b000403840038002003c049801d0182002c004800300e2) (ReplayFast.packedGroup 0 0x1000603f400480988003002404c80090206001c0018001003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31725 : (runProg 6 (evenMask 217) (s31725,get4 s31725 0) p31725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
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
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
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
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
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
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h40 h64 h74 h78 h87 h88 h91 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4644,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1884,(R (R Z5453 u27 27) u91 91),Z1884,Z1884⟩,⟨(R Z2652 u60 60),(R Z6927 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z172,Z3735,Z172,Z172⟩,⟨(R u87 Z1070 87),(R (R Z4925 u27 27) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2082,(R (R Z5689 u27 27) u91 91),Z2082,Z2082⟩,⟨(R u87 Z2822 87),(R Z7293 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u87 Z334 87),Z4072,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1310,(R Z5065 u78 78),Z1310,Z1310⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5965 u16 16),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u107 Z3042 107),Z7484,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z565,Z4364,Z565,Z565⟩,⟨Z1614,(R (R Z5210 u27 27) u91 91),Z1614,Z1614⟩,⟨Z2483,Z6526,Z2483,Z2483⟩,(R u128 (R u124 Z3307 124) 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z4757 u78 78),Z926,Z926⟩,⟨(R u109 Z1936 109),(R (R Z5596 u27 27) u91 91),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,Z6997,Z2681,Z2681⟩⟩,⟨⟨Z194,Z3774,Z194,Z194⟩,⟨(R u94 Z1126 94),Z4987,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5711 u96 96),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u128 Z2871 128),(R Z7316 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z4114,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u94 Z1346 94),(R Z5101 u78 78),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u109 Z2315 109),Z6094,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3111 45),Z7759,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z614 u74 74),(R (R Z4472 u27 27) u91 91),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1742,Z5267,Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R Z6725 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z991,(R (R (R Z4839 u27 27) u91 91) u96 96),Z991,Z991⟩,⟨Z1987,Z5649,Z1987,Z1987⟩,⟨Z2731,Z7099,Z2731,Z2731⟩⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5007,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u43 Z2212 43),(R Z5763 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),(R Z7348 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4168 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1477,(R (R Z5138 u78 78) u96 96),Z1477,Z1477⟩,⟨(R u45 Z2332 45),(R Z6264 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u109 Z664 109),(R (R Z4498 u27 27) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,(R Z5317 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6776 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1025,(R Z4867 u96 96),Z1025,Z1025⟩,⟨Z2023,(R (R (R Z5668 u27 27) u91 91) u96 96),Z2023,Z2023⟩,⟨Z2777,(R Z7191 u74 74),Z2777,Z2777⟩⟩,⟨⟨(R Z295 u78 78),Z3879,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u88 Z1246 88),Z5036,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u107 Z2232 107),(R Z5788 u96 96),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2976 124),(R Z7388 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z479,Z4232,Z479,Z479⟩,⟨(R u94 Z1554 94),(R Z5165 u78 78),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6344,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z773,Z4548,Z773,Z773⟩,⟨Z1853,Z5384,Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z6879,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3522,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1888,Z5495,Z1888,Z1888⟩,⟨(R u124 Z2662 124),Z6936,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z180,Z3758,Z180,Z180⟩,⟨Z1095,Z4939,Z1095,Z1095⟩,⟨Z2087,(R (R Z5694 u27 27) u91 91),Z2087,Z2087⟩,⟨(R u87 Z2832 87),(R Z7299 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z341,(R (R Z4076 u27 27) u91 91),Z341,Z341⟩,⟨Z1317,(R Z5071 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2275 107),(R Z6006 u40 40),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7592,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4424 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R Z5249 u27 27) u91 91),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2493 49),Z6550,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z931,(R Z4767 u78 78),Z931,Z931⟩,⟨Z1953,(R Z5609 u96 96),Z1953,Z1953⟩,⟨(R u49 Z2692 49),(R Z7024 u40 40),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3800,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u88 Z1134 88),(R (R Z4993 u27 27) u91 91),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5716 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2877 128),(R Z7322 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z386,(R Z4132 u78 78),Z386,Z386⟩,⟨Z1424,(R Z5125 u78 78),Z1424,Z1424⟩,⟨(R u109 Z2320 109),(R Z6182 u74 74),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z618,(R (R Z4480 u27 27) u91 91),Z618,Z618⟩,⟨Z1754,(R Z5271 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R (R Z6748 u16 16) u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z998,(R (R Z4843 u27 27) u91 91),Z998,Z998⟩,⟨Z1991,(R (R Z5655 u27 27) u91 91),Z1991,Z1991⟩,⟨Z2746,(R (R Z7174 u16 16) u74 74),Z2746,Z2746⟩⟩,⟨⟨Z258,Z3849,Z258,Z258⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z5015 u96 96),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u43 Z2217 43),(R Z5768 u96 96),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2952,(R Z7355 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z455 u74 74),(R Z4183 u78 78),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1492,(R Z5146 u78 78),Z1492,Z1492⟩,⟨(R u45 Z2336 45),(R (R Z6272 u16 16) u40 40),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4506 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),Z5346,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2552 113),Z6808,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩⟩,⟨⟨⟨Z152,Z3684,Z152,Z152⟩,⟨Z1029,Z4903,Z1029,Z1029⟩,⟨Z2041,(R (R Z5674 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2782,(R Z7200 u74 74),Z2782,Z2782⟩⟩,⟨⟨(R Z299 u78 78),Z3884,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1276 u27 27),Z5046,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u107 Z2238 107),Z5830,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2987 124),Z7398,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,Z4240,Z512,Z512⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),(R Z5170 u78 78),(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6410,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u128 Z3239 128)⟩,⟨⟨Z808,(R Z4558 u96 96),Z808,Z808⟩,⟨(R Z1862 u40 40),(R (R Z5431 u27 27) u91 91),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2613 113),(R Z6902 u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z896,Z4730,Z896,Z896⟩,⟨(R u45 Z1904 45),(R (R Z5587 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2668 124),Z6961,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z185,Z3762,Z185,Z185⟩,⟨Z1114,(R (R Z4954 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2091,(R (R Z5700 u27 27) u91 91),Z2091,Z2091⟩,⟨Z2841,(R Z7303 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u87 Z346 87),(R Z4081 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1327,(R Z5080 u78 78),Z1327,Z1327⟩,⟨(R u45 Z2299 45),Z6044,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3092 124),Z7693,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4452,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z5253 u27 27) u91 91),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2500 49),Z6638,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z936,(R Z4789 u96 96),Z936,Z936⟩,⟨(R Z1967 u40 40),(R Z5616 u96 96),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2708 113),(R Z7054 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3817,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1139 94),(R (R Z4997 u27 27) u91 91),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2177,Z5749,Z2177,Z2177⟩,⟨(R u128 (R u88 Z2884 88) 128),(R Z7327 u16 16),(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1436 u27 27) u60 60),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u109 Z2324 109),(R Z6218 u74 74),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z628 45),(R (R Z4490 u27 27) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1770,(R Z5276 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2524 49),(R Z6765 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R (R Z4848 u27 27) u91 91),Z1005,Z1005⟩,⟨Z1995,(R (R Z5659 u27 27) u91 91),Z1995,Z1995⟩,⟨Z2754,(R (R Z7180 u16 16) u74 74),Z2754,Z2754⟩⟩,⟨⟨Z267,Z3866,Z267,Z267⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5021,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u43 Z2223 43),(R Z5774 u96 96),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2964,(R Z7360 u16 16),Z2964,Z2964⟩⟩,⟨⟨Z469,(R (R Z4205 u27 27) u91 91),Z469,Z469⟩,⟨(R u94 Z1498 94),(R (R Z5151 u78 78) u96 96),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 Z2356 109),Z6300,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨Z724,(R (R Z4511 u27 27) u91 91),Z724,Z724⟩,⟨(R u107 Z1819 107),(R (R Z5357 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z6842 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3437⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,⟨(R u88 Z1034 88),(R Z4913 u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2047,(R (R Z5679 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2787,(R Z7246 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z309,Z3976,Z309,Z309⟩,⟨Z1287,Z5052,Z1287,Z1287⟩,⟨(R u43 Z2243 43),Z5855,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,Z7434,Z2999,Z2999⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4268 u27 27) u91 91),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1572,(R Z5179 u78 78),Z1572,Z1572⟩,⟨(R (R Z2456 u40 40) u64 64),Z6434,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3263⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z4574 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1869,(R (R (R Z5444 u27 27) u91 91) u96 96),Z1869,Z1869⟩,⟨Z2634,(R Z6915 u74 74),Z2634,Z2634⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,(R Z4741 u96 96),Z906,Z906⟩,⟨(R u109 Z1924 109),(R (R Z5591 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 Z2672 124),Z6988,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z189,Z3767,Z189,Z189⟩,⟨(R u88 Z1122 88),Z4982,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2099,(R (R Z5707 u27 27) u91 91),Z2099,Z2099⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7309 u16 16),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4092,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u94 Z1338 94),(R Z5087 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u45 Z2310 45),Z6062,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7728,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z609,Z4468,Z609,Z609⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5258 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z6694,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u27 27),Z4827,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1979,Z5628,Z1979,Z1979⟩,⟨(R u113 Z2718 113),(R Z7061 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5002 u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R Z2203 u74 74),(R Z5756 u96 96),(R Z2203 u74 74),(R Z2203 u74 74)⟩,⟨(R u49 Z2898 49),(R Z7343 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z397,(R Z4156 u78 78),Z397,Z397⟩,⟨(R u124 Z1455 124),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2328 109),(R Z6242 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z4494 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,Z5306,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z6772 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1020 88),(R Z4860 u96 96),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z2018 u40 40),(R (R (R Z5664 u27 27) u91 91) u96 96),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2770,(R (R Z7184 u16 16) u74 74),Z2770,Z2770⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨(R u88 (R u87 Z1234 87) 88),Z5030,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u107 Z2227 107),(R Z5781 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2970 u60 60),(R Z7381 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z475,Z4212,Z475,Z475⟩,⟨Z1503,(R (R Z5156 u78 78) u96 96),Z1503,Z1503⟩,⟨(R u109 Z2361 109),(R Z6326 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u94 Z3204 94)⟩,⟨⟨(R Z749 u16 16),(R Z4515 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,(R (R Z5362 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z6869 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3454⟩⟩,⟨⟨⟨Z164,Z3715,Z164,Z164⟩,⟨(R Z1064 u23 23),(R Z4920 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2078,(R (R Z5685 u27 27) u91 91),Z2078,Z2078⟩,⟨Z2795,(R Z7274 u74 74),Z2795,Z2795⟩⟩,⟨⟨(R Z324 u23 23),(R (R Z4004 u27 27) u91 91),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1305,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1305,Z1305⟩,⟨(R u43 Z2249 43),Z5864,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7451,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4324 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1588,(R Z5192 u78 78),Z1588,Z1588⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6444,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨(R Z828 u96 96),(R Z4586 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1879,(R (R Z5448 u27 27) u91 91),Z1879,Z1879⟩,⟨Z2647,(R Z6921 u16 16),Z2647,Z2647⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4648,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1885,Z5475,Z1885,Z1885⟩,⟨(R Z2653 u60 60),(R Z6928 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z175,Z3739,Z175,Z175⟩,⟨(R u87 Z1082 87),(R Z4927 u96 96),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2084,(R (R Z5691 u27 27) u91 91),Z2084,Z2084⟩,⟨(R u87 Z2823 87),(R Z7294 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z335,(R (R Z4073 u27 27) u91 91),Z335,Z335⟩,⟨Z1311,(R Z5066 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2272 107),(R Z5967 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7491,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z568,(R (R Z4421 u27 27) u91 91),Z568,Z568⟩,⟨(R u87 Z1618 87),(R (R Z5235 u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2490 49),Z6528,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R Z3314 u96 96) 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z927,(R (R Z4758 u78 78) u96 96),Z927,Z927⟩,⟨Z1939,(R (R Z5597 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z6998,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1127,Z4989,Z1127,Z1127⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5712 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2873 88),(R Z7317 u16 16),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4116,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u94 Z1351 94),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u109 Z2316 109),Z6118,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3113 45),Z7764,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z615 u74 74),(R (R (R Z4473 u27 27) u91 91) u96 96),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1743,(R Z5268 u96 96),Z1743,Z1743⟩,⟨(R u113 Z2515 113),Z6727,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R (R Z4840 u27 27) u91 91),Z992,Z992⟩,⟨Z1988,Z5652,Z1988,Z1988⟩,⟨Z2734,(R Z7159 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z249,Z3843,Z249,Z249⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5010,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u43 Z2213 43),(R Z5764 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),(R Z7349 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4172 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1489 u30 30),(R Z5139 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2333 45),(R Z6266 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z4499 u27 27) u91 91),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1784,Z5326,Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z6777 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3415⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R u88 Z1026 88),Z4870,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2025,(R (R (R Z5670 u27 27) u91 91) u96 96),Z2025,Z2025⟩,⟨Z2779,(R Z7192 u74 74),Z2779,Z2779⟩⟩,⟨⟨Z296,Z3880,Z296,Z296⟩,⟨(R (R u88 Z1253 88) u96 96),Z5040,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u107 Z2233 107),Z5790,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z2984 124),(R Z7390 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z483,Z4233,Z483,Z483⟩,⟨(R u94 Z1563 94),(R Z5166 u78 78),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6350,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z774,Z4552,Z774,Z774⟩,⟨(R Z1858 u40 40),Z5391,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2603 113),(R Z6885 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4704,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1889,Z5498,Z1889,Z1889⟩,⟨(R u124 Z2663 124),(R Z6940 u40 40),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z1101,(R (R Z4940 u27 27) u91 91),Z1101,Z1101⟩,⟨Z2088,(R (R Z5696 u27 27) u91 91),Z2088,Z2088⟩,⟨(R u87 Z2833 87),(R Z7300 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z342 87),Z4077,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1321,(R Z5072 u78 78),Z1321,Z1321⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6008 u40 40),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3087 124),Z7593,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4432 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5250 u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),Z6554,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3320⟩⟩,⟨⟨⟨Z35,Z3609,Z35,Z35⟩,⟨Z932,(R (R Z4772 u27 27) u91 91),Z932,Z932⟩,⟨Z1962,(R Z5610 u96 96),Z1962,Z1962⟩,⟨(R u49 Z2693 49),Z7032,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3810,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u94 (R u88 Z1135 88) 94),(R (R Z4994 u27 27) u91 91),(R u94 (R u88 Z1135 88) 94),(R u94 (R u88 Z1135 88) 94)⟩,⟨Z2155,Z5731,Z2155,Z2155⟩,⟨(R u88 Z2879 88),(R Z7324 u16 16),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 Z387 88),(R Z4140 u78 78),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1425,(R Z5126 u78 78),Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R Z6194 u74 74),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z622 45),(R (R Z4484 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,(R Z5272 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R (R Z6758 u40 40) u74 74),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,(R (R Z4844 u27 27) u91 91),Z999,Z999⟩,⟨Z1992,(R (R Z5656 u27 27) u91 91),Z1992,Z1992⟩,⟨Z2748,(R (R Z7175 u16 16) u74 74),Z2748,Z2748⟩⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,⟨(R u87 Z1190 87),(R Z5016 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2218 43),(R Z5769 u96 96),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2953,(R (R Z7356 u16 16) u40 40),Z2953,Z2953⟩⟩,⟨⟨Z460,(R Z4184 u78 78),Z460,Z460⟩,⟨(R u94 Z1493 94),(R Z5147 u78 78),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2337 45),(R Z6278 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u94 Z3191 94)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4508 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u43 Z1802 43),(R (R Z5352 u27 27) u91 91),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2553 113),(R Z6812 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩,⟨⟨⟨Z153,Z3686,Z153,Z153⟩,⟨Z1031,(R Z4904 u78 78),Z1031,Z1031⟩,⟨Z2043,(R (R Z5675 u27 27) u91 91),Z2043,Z2043⟩,⟨Z2784,(R Z7217 u74 74),Z2784,Z2784⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨(R Z1278 u27 27),Z5047,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2239 107),Z5837,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2988 124),Z7413,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u43 Z516 43),Z4246,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R Z5171 u78 78),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6422,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u128 Z3242 128)⟩,⟨⟨Z810,(R Z4559 u96 96),Z810,Z810⟩,⟨(R Z1863 u40 40),Z5435,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2616 113),(R Z6906 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4732,Z898,Z898⟩,⟨(R u45 Z1905 45),(R (R (R Z5588 u27 27) u91 91) u96 96),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2669 124),(R Z6965 u40 40),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z186,Z3763,Z186,Z186⟩,⟨(R (R Z1117 u24 24) u30 30),Z4958,(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2093,(R (R Z5701 u27 27) u91 91),Z2093,Z2093⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7304 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z348,(R Z4082 u96 96),Z348,Z348⟩,⟨(R u94 Z1334 94),(R Z5081 u78 78),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u45 Z2300 45),Z6050,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3093 124),Z7695,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z596,Z4464,Z596,Z596⟩,⟨Z1678,(R (R Z5254 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z6646,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z4793,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1968,Z5617,Z1968,Z1968⟩,⟨(R u113 Z2712 113),(R Z7055 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,(R (R Z4998 u27 27) u91 91),Z1140,Z1140⟩,⟨Z2178,(R Z5753 u96 96),Z2178,Z2178⟩,⟨(R u88 Z2885 88),(R Z7328 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u109 Z2325 109),(R Z6226 u74 74),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z631 45),(R (R Z4491 u27 27) u91 91),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1772,Z5287,Z1772,Z1772⟩,⟨(R u49 Z2525 49),(R Z6766 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1009,(R Z4849 u96 96),Z1009,Z1009⟩,⟨Z1996,(R (R Z5661 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2757,(R (R Z7181 u16 16) u74 74),Z2757,Z2757⟩⟩,⟨⟨Z269,Z3868,Z269,Z269⟩,⟨(R u88 (R u87 Z1230 87) 88),Z5023,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u43 Z2224 43),(R Z5775 u96 96),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2965,(R Z7373 u16 16),Z2965,Z2965⟩⟩,⟨⟨Z470,(R (R Z4206 u27 27) u91 91),Z470,Z470⟩,⟨(R u94 Z1499 94),(R (R Z5152 u78 78) u96 96),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 Z2357 109),Z6306,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z4512 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5358 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),Z6844,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩,⟨⟨⟨Z161,Z3710,Z161,Z161⟩,⟨Z1039,(R Z4914 u78 78),Z1039,Z1039⟩,⟨Z2048,(R (R Z5681 u27 27) u91 91),Z2048,Z2048⟩,⟨Z2789,(R (R Z7251 u40 40) u74 74),Z2789,Z2789⟩⟩,⟨⟨Z318,(R (R Z4001 u27 27) u91 91),Z318,Z318⟩,⟨(R Z1301 u91 91),Z5056,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2244 43),Z5856,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3011 43),Z7442,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4321 u27 27) u91 91),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1575,(R Z5181 u78 78),Z1575,Z1575⟩,⟨(R (R Z2457 u16 16) u40 40),Z6436,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R Z825 u78 78),(R Z4576 u96 96),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1870,(R (R Z5445 u27 27) u91 91),Z1870,Z1870⟩,⟨Z2635,(R Z6917 u16 16),Z2635,Z2635⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z4743,Z907,Z907⟩,⟨(R u109 Z1925 109),(R (R Z5592 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,Z6990,Z2673,Z2673⟩⟩,⟨⟨Z190,Z3769,Z190,Z190⟩,⟨(R u94 (R u88 Z1123 88) 94),Z4983,(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,⟨Z2100,(R Z5708 u96 96),Z2100,Z2100⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7310 u16 16),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4100,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u94 Z1340 94),(R (R (R Z5090 u27 27) u78 78) u91 91),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u45 Z2311 45),Z6074,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 Z3102 124),(R Z7742 u40 40),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z611,(R (R Z4469 u27 27) u91 91),Z611,Z611⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5263,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z6696,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4828 u96 96),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1981,Z5638,Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R (R Z7062 u16 16) u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5003,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R Z2204 u74 74),(R Z5759 u96 96),(R Z2204 u74 74),(R Z2204 u74 74)⟩,⟨(R u49 Z2902 49),(R Z7345 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4157 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u124 Z1459 124),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2329,(R Z6244 u16 16),Z2329,Z2329⟩,Z3153⟩,⟨⟨(R u109 Z659 109),(R (R Z4495 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,Z5309,Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R (R Z6773 u16 16) u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3671,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1021 88),(R Z4861 u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z2020 u40 40),(R (R (R Z5665 u27 27) u91 91) u96 96),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2772,(R (R Z7185 u16 16) u74 74),Z2772,Z2772⟩⟩,⟨⟨Z286,Z3876,Z286,Z286⟩,⟨(R u88 (R u87 Z1237 87) 88),Z5031,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u107 Z2228 107),(R Z5782 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2971,(R (R Z7383 u16 16) u40 40),Z2971,Z2971⟩⟩,⟨⟨Z476,(R Z4214 u96 96),Z476,Z476⟩,⟨Z1518,(R Z5159 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2363 109),(R Z6328 u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3211⟩,⟨⟨Z750,Z4524,Z750,Z750⟩,⟨Z1840,(R Z5373 u96 96),Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R Z6870 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3455⟩⟩,⟨⟨⟨Z165,Z3716,Z165,Z165⟩,⟨(R Z1065 u23 23),Z4921,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2079,(R (R Z5686 u27 27) u91 91),Z2079,Z2079⟩,⟨Z2801,(R (R Z7280 u40 40) u74 74),Z2801,Z2801⟩⟩,⟨⟨Z328,(R Z4010 u96 96),Z328,Z328⟩,⟨(R Z1306 u91 91),(R Z5062 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2251 43),Z5868,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7462 u40 40),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4340,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5196 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u128 Z2477 128),Z6494,(R u128 Z2477 128),(R u128 Z2477 128)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z4588 u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1880,(R (R Z5449 u27 27) u91 91),Z1880,Z1880⟩,⟨(R Z2649 u60 60),(R Z6922 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4676,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1886,Z5482,Z1886,Z1886⟩,⟨(R Z2654 u60 60),(R Z6929 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z177,Z3741,Z177,Z177⟩,⟨(R u87 Z1083 87),Z4932,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2085,(R (R Z5692 u27 27) u91 91),Z2085,Z2085⟩,⟨(R u87 Z2828 87),(R Z7296 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4074 u27 27) u91 91),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1315,(R Z5067 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2273 107),Z5978,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3080 124),Z7527,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z573,(R (R Z4422 u27 27) u91 91),Z573,Z573⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z5247 u27 27) u91 91),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u49 Z2491 49),Z6542,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,(R Z4760 u78 78),Z929,Z929⟩,⟨Z1943,Z5607,Z1943,Z1943⟩,⟨(R u49 Z2687 49),Z6999,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3794,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u88 Z1132 88) 94),(R (R Z4991 u27 27) u91 91),(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5713 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 (R u88 Z2875 88) 128),(R Z7318 u16 16),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨Z384,Z4120,Z384,Z384⟩,⟨(R Z1357 u74 74),(R Z5119 u78 78),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u109 Z2317 109),(R (R Z6170 u16 16) u74 74),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3115 45),(R Z7806 u40 40),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z616,(R (R (R Z4474 u27 27) u91 91) u96 96),Z616,Z616⟩,⟨Z1746,(R Z5269 u96 96),Z1746,Z1746⟩,⟨(R u113 Z2516 113),(R Z6732 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,(R (R Z4841 u27 27) u91 91),Z993,Z993⟩,⟨Z1989,(R (R (R Z5653 u27 27) u91 91) u96 96),Z1989,Z1989⟩,⟨Z2736,(R Z7160 u40 40),Z2736,Z2736⟩⟩,⟨⟨Z251,Z3847,Z251,Z251⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z5013 u96 96),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u43 Z2214 43),(R Z5766 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,(R Z7351 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R Z4176 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1490 u30 30),(R Z5140 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2334 45),(R Z6268 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4500 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1789 43),(R (R Z5340 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z6787 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3417⟩⟩,⟨⟨⟨Z146,Z3682,Z146,Z146⟩,⟨(R u88 Z1027 88),Z4876,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2032,(R (R (R Z5671 u27 27) u91 91) u96 96),Z2032,Z2032⟩,⟨Z2780,(R (R Z7196 u40 40) u74 74),Z2780,Z2780⟩⟩,⟨⟨(R Z297 u78 78),Z3881,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1254,Z5043,Z1254,Z1254⟩,⟨(R u107 Z2234 107),Z5810,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z2985 124),(R Z7393 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z484,Z4235,Z484,Z484⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R Z5167 u78 78),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6378 u40 40),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3237⟩,⟨⟨Z775,(R Z4554 u96 96),Z775,Z775⟩,⟨(R Z1859 u40 40),Z5410,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2604 113),Z6891,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3525,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4708,Z883,Z883⟩,⟨Z1890,Z5499,Z1890,Z1890⟩,⟨Z2664,Z6944,Z2664,Z2664⟩⟩,⟨⟨Z182,Z3760,Z182,Z182⟩,⟨Z1102,(R Z4942 u96 96),Z1102,Z1102⟩,⟨Z2089,(R (R Z5697 u27 27) u91 91),Z2089,Z2089⟩,⟨Z2834,(R (R Z7301 u16 16) u40 40),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z343 87),Z4078,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1322,(R (R (R Z5076 u27 27) u78 78) u91 91),Z1322,Z1322⟩,⟨(R u107 Z2277 107),(R Z6034 u74 74),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7619 u40 40),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z588 u16 16),Z4438,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R Z5251 u27 27) u91 91),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z6562,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R Z4774 u96 96),Z933,Z933⟩,⟨(R Z1964 u40 40),(R Z5613 u96 96),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u49 Z2694 49),(R (R Z7037 u16 16) u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3813,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u88 Z1136 88) 94),(R (R Z4995 u27 27) u91 91),(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,⟨Z2175,Z5742,Z2175,Z2175⟩,⟨(R u128 (R u88 Z2881 88) 128),(R Z7325 u16 16),(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u88 Z389 88),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1427,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1427,Z1427⟩,⟨(R u109 Z2322 109),(R Z6206 u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 Z625 45),(R (R Z4488 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1756,(R Z5273 u96 96),Z1756,Z1756⟩,⟨Z2522,(R Z6760 u74 74),Z2522,Z2522⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨Z1003,(R (R Z4845 u27 27) u91 91),Z1003,Z1003⟩,⟨Z1993,(R (R Z5657 u27 27) u91 91),Z1993,Z1993⟩,⟨Z2749,(R (R Z7177 u16 16) u74 74),Z2749,Z2749⟩⟩,⟨⟨Z262,Z3855,Z262,Z262⟩,⟨(R u87 Z1194 87),(R Z5019 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2221 43),(R Z5772 u96 96),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2956,(R Z7357 u16 16),Z2956,Z2956⟩⟩,⟨⟨Z465,(R Z4188 u78 78),Z465,Z465⟩,⟨(R u94 Z1494 94),(R (R Z5149 u78 78) u96 96),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2338 45),(R Z6280 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u94 Z3193 94)⟩,⟨⟨(R Z696 u30 30),(R (R Z4509 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1815 107),(R (R (R Z5353 u27 27) u91 91) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z6833 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨Z158,Z3688,Z158,Z158⟩,⟨(R u88 Z1032 88),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2044,(R (R Z5676 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2785,(R Z7238 u74 74),Z2785,Z2785⟩⟩,⟨⟨Z304,Z3886,Z304,Z304⟩,⟨Z1279,Z5049,Z1279,Z1279⟩,⟨(R u107 Z2240 107),Z5852,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2991,(R Z7417 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R u43 Z519 43),Z4248,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z5176 u78 78),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6426 u40 40),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u128 Z3246 128)⟩,⟨⟨Z812,(R Z4562 u96 96),Z812,Z812⟩,⟨Z1866,Z5442,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R Z6907 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R Z4733 u78 78),Z904,Z904⟩,⟨Z1913,(R (R Z5589 u27 27) u91 91),Z1913,Z1913⟩,⟨Z2670,Z6969,Z2670,Z2670⟩⟩,⟨⟨Z187,Z3764,Z187,Z187⟩,⟨(R (R Z1119 u24 24) u30 30),Z4959,(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2094,(R (R Z5703 u27 27) u91 91),Z2094,Z2094⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7305 u16 16),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z353,(R Z4083 u96 96),Z353,Z353⟩,⟨Z1335,(R Z5083 u78 78),Z1335,Z1335⟩,⟨(R u45 Z2301 45),Z6052,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3094 124),(R Z7706 u40 40),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z599,Z4465,Z599,Z599⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5256 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6657 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4801 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1973,Z5619,Z1973,Z1973⟩,⟨(R u113 Z2713 113),(R Z7058 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 Z1141 94),(R (R Z5000 u27 27) u91 91),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2180,(R Z5754 u96 96),Z2180,Z2180⟩,⟨(R u128 (R u88 Z2886 88) 128),(R Z7329 u16 16),(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R u88 Z395 88),(R (R Z4150 u78 78) u96 96),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1453,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1453,Z1453⟩,⟨(R u109 Z2326 109),(R Z6234 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z633 45),(R (R Z4492 u27 27) u91 91),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1774,Z5299,Z1774,Z1774⟩,⟨(R u49 Z2526 49),(R Z6768 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1016 88),Z4857,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2008,(R (R Z5662 u27 27) u91 91),Z2008,Z2008⟩,⟨Z2759,(R (R (R Z7182 u16 16) u40 40) u74 74),Z2759,Z2759⟩⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5028,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u43 Z2225 43),(R Z5777 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2966,(R (R Z7377 u16 16) u40 40),Z2966,Z2966⟩⟩,⟨⟨Z471,(R (R Z4207 u27 27) u91 91),Z471,Z471⟩,⟨(R u94 Z1500 94),(R (R Z5153 u78 78) u96 96),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u109 Z2358 109),Z6308,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u94 Z3202 94)⟩,⟨⟨(R Z747 u16 16),(R Z4513 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1828 107),(R (R Z5359 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z6857 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3451⟩⟩,⟨⟨⟨Z162,Z3712,Z162,Z162⟩,⟨Z1050,(R Z4915 u78 78),Z1050,Z1050⟩,⟨Z2076,(R (R Z5682 u27 27) u91 91),Z2076,Z2076⟩,⟨Z2792,(R Z7253 u74 74),Z2792,Z2792⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4002 u27 27) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1302 u91 91),(R Z5057 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2246 43),Z5858,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3016 43),(R Z7447 u40 40),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4322 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1576,(R Z5182 u78 78),Z1576,Z1576⟩,⟨(R (R Z2458 u16 16) u64 64),Z6438,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u128 Z3292 128)⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z4582 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1876,(R (R Z5446 u27 27) u91 91),Z1876,Z1876⟩,⟨Z2640,(R Z6918 u16 16),Z2640,Z2640⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z4745,Z908,Z908⟩,⟨(R u109 Z1930 109),(R (R Z5593 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 Z2674 124),Z6994,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z192,Z3771,Z192,Z192⟩,⟨(R u88 Z1124 88),Z4985,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2101,(R Z5709 u96 96),Z2101,Z2101⟩,⟨Z2867,(R (R Z7314 u16 16) u40 40),Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4104,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1342,(R Z5094 u78 78),Z1342,Z1342⟩,⟨(R u45 Z2312 45),(R Z6078 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3105,Z7750,Z3105,Z3105⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4470 u27 27) u91 91),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5264,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6715 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z986 u91 91),Z4837,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1982,Z5645,Z1982,Z1982⟩,⟨(R u113 Z2720 113),(R Z7066 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5004,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R Z2205 u74 74),(R Z5760 u96 96),(R Z2205 u74 74),(R Z2205 u74 74)⟩,⟨(R u49 Z2908 49),(R Z7346 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u88 Z399 88),(R Z4159 u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R (R Z5136 u27 27) u78 78) u91 91),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u45 Z2330 45),(R Z6250 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3158⟩,⟨⟨(R u109 Z660 109),(R (R Z4496 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1780,(R (R Z5315 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6774 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1022 88),(R Z4863 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z2021 u40 40),(R (R (R Z5666 u27 27) u91 91) u96 96),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2774,(R (R Z7186 u16 16) u74 74),Z2774,Z2774⟩⟩,⟨⟨Z289,Z3877,Z289,Z289⟩,⟨(R u88 Z1239 88),Z5032,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u107 Z2229 107),(R Z5784 u96 96),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2972 u60 60),(R (R Z7384 u16 16) u40 40),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z477,Z4220,Z477,Z477⟩,⟨(R u94 Z1550 94),(R Z5163 u78 78),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2381 u78 78),Z6336,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3232 u64 64)⟩,⟨⟨Z751,Z4536,Z751,Z751⟩,⟨Z1841,(R Z5376 u96 96),Z1841,Z1841⟩,⟨(R u49 Z2586 49),(R Z6871 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3456⟩⟩,⟨⟨⟨Z166,Z3719,Z166,Z166⟩,⟨Z1067,Z4922,Z1067,Z1067⟩,⟨Z2080,(R (R Z5687 u27 27) u91 91),Z2080,Z2080⟩,⟨Z2804,(R (R Z7281 u40 40) u74 74),Z2804,Z2804⟩⟩,⟨⟨(R u87 Z329 87),(R Z4052 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1307,(R (R Z5063 u78 78) u96 96),Z1307,Z1307⟩,⟨(R u107 Z2269 107),Z5871,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7475 u40 40),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4348,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1612 87),(R Z5198 u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u128 Z2480 128),Z6506,(R u128 Z2480 128),(R u128 Z2480 128)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4616,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1882,(R (R Z5450 u27 27) u91 91),Z1882,Z1882⟩,⟨(R Z2650 u60 60),(R Z6925 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4680,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1887,Z5494,Z1887,Z1887⟩,⟨(R u124 Z2659 124),(R Z6930 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z1093,Z4935,Z1093,Z1093⟩,⟨Z2086,(R (R Z5693 u27 27) u91 91),Z2086,Z2086⟩,⟨(R u87 Z2831 87),(R Z7297 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4075 u27 27) u91 91),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1316,(R Z5068 u78 78),Z1316,Z1316⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5990,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3082 124),Z7590,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z579,(R (R Z4423 u27 27) u91 91),Z579,Z579⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z5248 u27 27) u91 91) u96 96),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u49 Z2492 49),(R Z6546 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z930,(R Z4766 u78 78),Z930,Z930⟩,⟨Z1950,(R Z5608 u96 96),Z1950,Z1950⟩,⟨(R u49 Z2688 49),(R Z7023 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1133 88),(R (R (R Z4992 u27 27) u91 91) u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5715 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2876 88),(R Z7321 u16 16),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4124 u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1413,(R Z5120 u78 78),Z1413,Z1413⟩,⟨(R u109 Z2319 109),(R (R Z6172 u16 16) u74 74),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3121 45),Z7828,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z617 u74 74),(R (R (R Z4476 u27 27) u91 91) u96 96),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1749,(R Z5270 u96 96),Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R Z6742 u40 40),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z997,(R (R Z4842 u27 27) u91 91),Z997,Z997⟩,⟨Z1990,(R (R Z5654 u27 27) u91 91),Z1990,Z1990⟩,⟨Z2745,(R (R Z7173 u16 16) u74 74),Z2745,Z2745⟩⟩,⟨⟨Z255,Z3848,Z255,Z255⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5014 u96 96),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u43 Z2216 43),(R Z5767 u96 96),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,(R Z7354 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z449 65),(R Z4181 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1491 u30 30),(R Z5141 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2335 45),(R (R Z6270 u16 16) u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4505 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u43 Z1792 43),Z5344,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),(R Z6800 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3418⟩⟩,⟨⟨⟨Z151,Z3683,Z151,Z151⟩,⟨(R u88 Z1028 88),Z4878,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2038,(R (R Z5672 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2781,(R Z7198 u74 74),Z2781,Z2781⟩⟩,⟨⟨(R Z298 u78 78),Z3882,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1275 u27 27),Z5045,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2237 107),Z5816,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2986 124),(R Z7395 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z485,Z4236,Z485,Z485⟩,⟨(R (R u94 Z1567 94) u96 96),(R Z5168 u78 78),(R (R u94 Z1567 94) u96 96),(R (R u94 Z1567 94) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6406,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u128 Z3238 128)⟩,⟨⟨Z776,(R Z4557 u96 96),Z776,Z776⟩,⟨Z1861,Z5417,Z1861,Z1861⟩,⟨(R u113 Z2605 113),(R (R Z6901 u16 16) u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,Z4716,Z894,Z894⟩,⟨(R u45 Z1892 45),Z5502,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2665 124),Z6949,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z184,Z3761,Z184,Z184⟩,⟨Z1105,Z4946,Z1105,Z1105⟩,⟨Z2090,(R (R Z5698 u27 27) u91 91),Z2090,Z2090⟩,⟨Z2840,(R Z7302 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u87 Z345 87),Z4079,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1323,(R (R Z5078 u78 78) u96 96),Z1323,Z1323⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6038 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7628,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4448,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z5252 u27 27) u91 91),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2499 49),(R Z6630 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R (R Z4787 u27 27) u91 91),Z934,Z934⟩,⟨(R Z1965 u40 40),(R Z5615 u96 96),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u49 Z2700 49),(R Z7053 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3816,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1138 94),(R (R Z4996 u27 27) u91 91),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2176,Z5746,Z2176,Z2176⟩,⟨(R u88 Z2882 88),(R (R Z7326 u16 16) u40 40),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z390,(R (R (R Z4142 u27 27) u78 78) u91 91),Z390,Z390⟩,⟨Z1430,(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),Z1430,Z1430⟩,⟨(R u109 Z2323 109),(R Z6214 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u45 Z627 45),(R (R Z4489 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1768,(R Z5275 u96 96),Z1768,Z1768⟩,⟨(R u49 Z2523 49),(R Z6764 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,(R (R Z4847 u27 27) u91 91),Z1004,Z1004⟩,⟨Z1994,(R (R Z5658 u27 27) u91 91),Z1994,Z1994⟩,⟨Z2750,(R (R Z7178 u16 16) u74 74),Z2750,Z2750⟩⟩,⟨⟨Z263,Z3861,Z263,Z263⟩,⟨(R u87 Z1200 87),(R Z5020 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2222 43),(R Z5773 u96 96),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2963,(R Z7358 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z466,Z4204,Z466,Z466⟩,⟨(R u94 Z1497 94),(R (R Z5150 u78 78) u96 96),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2339 45),Z6298,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4510 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),(R (R Z5355 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),Z6835,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3436⟩⟩,⟨⟨⟨Z159,Z3707,Z159,Z159⟩,⟨(R u88 Z1033 88),(R (R Z4911 u78 78) u96 96),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2046,(R (R Z5678 u27 27) u91 91),Z2046,Z2046⟩,⟨Z2786,(R Z7244 u74 74),Z2786,Z2786⟩⟩,⟨⟨Z307,(R (R Z3926 u27 27) u91 91),Z307,Z307⟩,⟨Z1286,Z5050,Z1286,Z1286⟩,⟨(R u107 Z2241 107),Z5853,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2997,Z7421,Z2997,Z2997⟩⟩,⟨⟨(R u43 Z521 43),Z4252,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),(R Z5177 u78 78),(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,⟨Z2435,Z6430,Z2435,Z2435⟩,Z3255⟩,⟨⟨Z821,(R Z4568 u96 96),Z821,Z821⟩,⟨Z1867,(R (R Z5443 u27 27) u91 91),Z1867,Z1867⟩,⟨Z2628,(R Z6913 u74 74),Z2628,Z2628⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R (R Z4739 u27 27) u91 91),Z905,Z905⟩,⟨(R u109 Z1918 109),(R (R Z5590 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2671 124),Z6982,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z188,Z3765,Z188,Z188⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z4979 u27 27) u91 91),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2096,(R (R Z5704 u27 27) u91 91),Z2096,Z2096⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7307 u16 16),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z354,(R Z4084 u96 96),Z354,Z354⟩,⟨Z1337,(R Z5086 u78 78),Z1337,Z1337⟩,⟨(R u45 Z2309 45),Z6058,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7714,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z608,Z4467,Z608,Z608⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5257 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6658 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u23 23),(R (R Z4826 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1976,Z5624,Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R Z7060 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5001 u27 27) u91 91),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2202,(R Z5755 u96 96),Z2202,Z2202⟩,⟨Z2893,(R Z7330 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4152 u78 78) u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u124 Z1454 124),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2327 109),(R Z6236 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z634 45),(R (R Z4493 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,Z5302,Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R Z6769 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1017,(R Z4859 u96 96),Z1017,Z1017⟩,⟨(R Z2017 u40 40),(R (R (R Z5663 u27 27) u91 91) u96 96),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2764,(R (R Z7183 u16 16) u74 74),Z2764,Z2764⟩⟩,⟨⟨Z272,Z3874,Z272,Z272⟩,⟨(R u88 (R u87 Z1233 87) 88),Z5029,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u107 Z2226 107),(R Z5778 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2968 u60 60),(R Z7379 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z472,(R (R Z4208 u27 27) u91 91),Z472,Z472⟩,⟨(R u94 Z1501 94),(R (R Z5155 u78 78) u96 96),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 Z2360 109),Z6310,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u94 Z3203 94)⟩,⟨⟨(R Z748 u16 16),(R Z4514 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,(R (R Z5361 u27 27) u91 91),Z1833,Z1833⟩,⟨Z2575,(R Z6863 u40 40),Z2575,Z2575⟩,Z3452⟩⟩,⟨⟨⟨Z163,Z3713,Z163,Z163⟩,⟨(R Z1063 u23 23),(R Z4919 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2077,(R (R Z5683 u27 27) u91 91),Z2077,Z2077⟩,⟨Z2793,(R Z7255 u74 74),Z2793,Z2793⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4003 u27 27) u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1304 u91 91),(R Z5060 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2247 43),Z5862,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3021 u27 27) u60 60),Z7449,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4323 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,(R Z5188 u78 78),Z1582,Z1582⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6442,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z4584 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1877,(R (R Z5447 u27 27) u91 91),Z1877,Z1877⟩,⟨Z2641,(R Z6919 u16 16),Z2641,Z2641⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z920,(R (R (R Z4756 u27 27) u78 78) u91 91),Z920,Z920⟩,⟨(R u109 Z1931 109),(R (R Z5594 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2677,Z6996,Z2677,Z2677⟩⟩,⟨⟨Z193,Z3773,Z193,Z193⟩,⟨(R u88 Z1125 88),Z4986,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5710 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2870 88),(R Z7315 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z4108,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u94 Z1344 94),(R Z5098 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u109 Z2314 109),Z6088,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3108 45),(R Z7757 u40 40),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z613 u74 74),(R (R Z4471 u27 27) u91 91),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1731,Z5266,Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z6721,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R (R Z4838 u27 27) u91 91),Z989,Z989⟩,⟨Z1984,Z5646,Z1984,Z1984⟩,⟨(R u113 Z2726 113),Z7097,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z244,Z3832,Z244,Z244⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5005,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R Z2206 u74 74),(R Z5761 u96 96),(R Z2206 u74 74),(R Z2206 u74 74)⟩,⟨(R u113 Z2924 113),(R (R Z7347 u16 16) u40 40),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z406,(R Z4166 u78 78),Z406,Z406⟩,⟨Z1466,(R (R (R Z5137 u27 27) u78 78) u91 91),Z1466,Z1466⟩,⟨(R u45 Z2331 45),(R Z6252 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z4497 u27 27) u91 91),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,Z5316,Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6775 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1023,(R Z4866 u96 96),Z1023,Z1023⟩,⟨Z2022,(R (R (R Z5667 u27 27) u91 91) u96 96),Z2022,Z2022⟩,⟨Z2776,(R Z7189 u74 74),Z2776,Z2776⟩⟩,⟨⟨(R Z294 u78 78),Z3878,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1240 88),Z5034,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u107 Z2230 107),(R Z5785 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2975 124),(R (R Z7386 u16 16) u40 40),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z478,Z4224,Z478,Z478⟩,⟨(R u94 Z1552 94),(R Z5164 u78 78),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6342,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z772,Z4540,Z772,Z772⟩,⟨Z1851,(R Z5377 u96 96),Z1851,Z1851⟩,⟨(R u49 Z2588 49),(R Z6872 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3458⟩⟩,⟨⟨⟨Z167,Z3733,Z167,Z167⟩,⟨(R Z1068 u23 23),Z4924,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2081,(R (R Z5688 u27 27) u91 91),Z2081,Z2081⟩,⟨Z2819,(R Z7288 u74 74),Z2819,Z2819⟩⟩,⟨⟨Z333,Z4064,Z333,Z333⟩,⟨Z1309,(R Z5064 u78 78),Z1309,Z1309⟩,⟨(R u107 Z2270 107),(R Z5962 u74 74),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3037 107),(R Z7477 u40 40),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z559 u91 91),Z4356,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1613 87),Z5209,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u128 Z2481 128),Z6518,(R u128 Z2481 128),(R u128 Z2481 128)⟩,(R u128 Z3304 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4636,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1883,(R (R Z5452 u27 27) u91 91),Z1883,Z1883⟩,⟨Z2651,(R (R Z6926 u16 16) u40 40),Z2651,Z2651⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31725 ok31725)
